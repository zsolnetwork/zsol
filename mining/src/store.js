// Storage. Two shapes behind one interface: Mongo, and append only files for a single local process.
// insert never overwrites: it returns null when the document went in, or the name of the unique field that was taken.
import fs from 'node:fs';
import path from 'node:path';

// Unique fields besides id. They make the rules (one test once, one number once, the daily cap) hold in the storage itself.
export const UNIQUE = { tests: ['n', 'key', 'hash', 'slot'], accounts: ['owner'], challenges: [], sessions: [], nonces: [], findings: [], closes: [], claims: [], attempts: [], done: [], keys: [], memos: [], reviews: [] };
const INDEX = { tests: ['wallet', 'account', 'day', 'app'], claims: ['wallet'], attempts: ['of'], nonces: ['until'], challenges: ['until'], sessions: ['until'] };
const COLLECTIONS = Object.keys(UNIQUE);
const matches = (doc, where) => Object.entries(where).every(([k, v]) => doc[k] === v);

export class FileStore {
  constructor(dir) {
    this.dir = dir; this.data = {}; this.taken = {}; this.fd = {};
    fs.mkdirSync(dir, { recursive: true, mode: 0o700 });
    for (const c of COLLECTIONS) {
      this.data[c] = new Map(); this.taken[c] = Object.fromEntries(UNIQUE[c].map((f) => [f, new Set()]));
      const file = path.join(dir, `${c}.jsonl`);
      if (fs.existsSync(file)) {
        const raw = fs.readFileSync(file);
        const whole = raw.lastIndexOf(10) + 1; // a line cut short by a crash never counted, so it goes
        if (whole < raw.length) fs.truncateSync(file, whole);
        for (const line of raw.subarray(0, whole).toString('utf8').split('\n')) if (line) { const e = JSON.parse(line); if (e.del) this.#drop(c, e.del); else this.#keep(c, e); }
      }
      this.fd[c] = fs.openSync(file, 'a', 0o600);
    }
  }
  #keep(c, doc) { this.data[c].set(doc.id, doc); for (const f of UNIQUE[c]) if (doc[f] !== undefined) this.taken[c][f].add(doc[f]); }
  #drop(c, id) { const d = this.data[c].get(id); if (d) { for (const f of UNIQUE[c]) this.taken[c][f].delete(d[f]); this.data[c].delete(id); } }
  #write(c, e) { fs.writeSync(this.fd[c], `${JSON.stringify(e)}\n`); fs.fsyncSync(this.fd[c]); }
  async insert(c, doc) {
    if (this.data[c].has(doc.id)) return 'id';
    for (const f of UNIQUE[c]) if (doc[f] !== undefined && this.taken[c][f].has(doc[f])) return f;
    this.#write(c, doc); this.#keep(c, structuredClone(doc)); return null;
  }
  async get(c, id) { const d = this.data[c].get(id); return d ? structuredClone(d) : null; }
  async find(c, where = {}, { limit = 0, sort = null, dir = -1, below } = {}) {
    let out = [...this.data[c].values()].filter((d) => matches(d, where) && (below === undefined || d[sort] < below));
    if (sort) out.sort((a, b) => (a[sort] < b[sort] ? -dir : a[sort] > b[sort] ? dir : 0));
    if (limit) out = out.slice(0, limit);
    return structuredClone(out);
  }
  async count(c, where = {}) { if (!Object.keys(where).length) return this.data[c].size; let n = 0; for (const d of this.data[c].values()) if (matches(d, where)) n++; return n; }
  async take(c, id) { const d = await this.get(c, id); if (d) { this.#write(c, { del: id }); this.#drop(c, id); } return d; }
  // Only for records with an `until`: they stop counting at that time and are deleted after it.
  async expire(c, now) { for (const d of [...this.data[c].values()]) if (d.until < now) { this.#write(c, { del: d.id }); this.#drop(c, d.id); } }
  async close() { for (const fd of Object.values(this.fd)) fs.closeSync(fd); }
}

export class MongoStore {
  static async open(uri, prefix, dbName) {
    const { MongoClient } = await import('mongodb');
    const s = new MongoStore(); s.client = new MongoClient(uri, { writeConcern: { w: 'majority' }, serverSelectionTimeoutMS: 10_000 }); await s.client.connect();
    s.db = s.client.db(dbName || undefined); s.prefix = `${prefix}_mining_`;
    for (const c of COLLECTIONS) {
      for (const f of UNIQUE[c]) await s.#c(c).createIndex({ [f]: 1 }, { unique: true, partialFilterExpression: { [f]: { $exists: true } }, name: `unique_${f}` });
      for (const f of INDEX[c] || []) await s.#c(c).createIndex({ [f]: 1 });
    }
    return s;
  }
  #c(c) { return this.db.collection(this.prefix + c); }
  async insert(c, { id, ...doc }) {
    try { await this.#c(c).insertOne({ _id: id, ...doc }); return null; } catch (e) { if (e.code !== 11000) throw e; const f = Object.keys(e.keyPattern || {})[0] || 'id'; return f === '_id' ? 'id' : f; }
  }
  #out(d) { if (!d) return null; const { _id, ...r } = d; return { id: _id, ...r }; }
  async get(c, id) { return this.#out(await this.#c(c).findOne({ _id: id })); }
  async find(c, where = {}, { limit = 0, sort = null, dir = -1, below } = {}) { let q = this.#c(c).find({ ...this.#q(where), ...(below === undefined ? {} : { [sort]: { $lt: below } }) }); if (sort) q = q.sort({ [sort]: dir }); if (limit) q = q.limit(limit); return (await q.toArray()).map((d) => this.#out(d)); }
  #q({ id, ...w }) { return id === undefined ? w : { _id: id, ...w }; }
  async count(c, where = {}) { return this.#c(c).countDocuments(this.#q(where)); }
  async take(c, id) { return this.#out(await this.#c(c).findOneAndDelete({ _id: id })); }
  async expire(c, now) { await this.#c(c).deleteMany({ until: { $lt: now } }); }
  async close() { await this.client.close(); }
}
export const openStore = (config) => (config.mongoUri ? MongoStore.open(config.mongoUri, config.codename, config.mongoDb) : new FileStore(path.join(config.data, 'store')));
