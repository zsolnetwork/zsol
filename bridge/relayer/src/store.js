// Storage: documents keyed by id inside named collections. Amounts are decimal strings.
// insert() never overwrites, which is what makes deposits and withdrawals idempotent.
import fs from 'node:fs';
import path from 'node:path';

export const COLLECTIONS = ['deposits', 'withdrawals', 'unread', 'meta'];

/** Append-only journal on local disk, fsynced on every write. One process per directory. */
export class FileStore {
  #fd; #data = new Map(COLLECTIONS.map((c) => [c, new Map()]));
  constructor(dir) {
    fs.mkdirSync(dir, { recursive: true });
    const file = path.join(dir, 'bridge.journal');
    if (fs.existsSync(file)) {
      const bytes = fs.readFileSync(file);
      // A crash can leave half a line at the end; everything before the last newline is complete.
      const end = bytes.lastIndexOf(10) + 1;
      for (const line of bytes.subarray(0, end).toString('utf8').split('\n')) if (line) this.#apply(JSON.parse(line));
      // Written again with the present state only, so that what was forgotten is gone from the disk as well.
      const tmp = `${file}.tmp`, fd = fs.openSync(tmp, 'w', 0o600);
      for (const [c, docs] of this.#data) for (const { id, ...doc } of docs.values()) fs.writeSync(fd, JSON.stringify([c, id, doc]) + '\n');
      fs.fsyncSync(fd); fs.closeSync(fd); fs.renameSync(tmp, file);
    }
    this.#fd = fs.openSync(file, 'a', 0o600);
  }
  #apply([c, id, patch]) { this.#data.get(c).set(id, { ...this.#data.get(c).get(id), ...patch, id }); }
  #write(entry) {
    fs.writeSync(this.#fd, JSON.stringify(entry) + '\n');
    fs.fsyncSync(this.#fd);
    this.#apply(entry);
  }
  async insert(c, id, doc) {
    if (this.#data.get(c).has(id)) return false;
    this.#write([c, id, doc]);
    return true;
  }
  async update(c, id, patch) {
    if (!this.#data.get(c).has(id)) throw new Error(`${c}/${id} not found`);
    this.#write([c, id, patch]);
  }
  async get(c, id) { const d = this.#data.get(c).get(id); return d ? structuredClone(d) : null; }
  async all(c, where = {}) { return structuredClone([...this.#data.get(c).values()].filter((d) => Object.entries(where).every(([k, v]) => d[k] === v))); }
  async count(c) { return this.#data.get(c).size; }
  async close() { fs.closeSync(this.#fd); }
}

/** Touches only the four collections named `<codename>_bridge_*`. */
export class MongoStore {
  #client; #c;
  static async open(url, codename, dbName) {
    const { MongoClient } = await import('mongodb');
    const client = await new MongoClient(url, { writeConcern: { w: 'majority', journal: true }, readConcern: { level: 'majority' } }).connect();
    const s = new MongoStore();
    s.#client = client;
    s.#c = Object.fromEntries(COLLECTIONS.map((n) => [n, client.db(dbName).collection(`${codename}_bridge_${n}`)]));
    await Promise.all([s.#c.deposits, s.#c.withdrawals].flatMap((x) => [x.createIndex({ signature: 1 }), x.createIndex({ status: 1 })]));
    return s;
  }
  static #out(d) { if (!d) return null; const { _id, ...rest } = d; return { ...rest, id: _id }; }
  async insert(c, id, doc) {
    try { await this.#c[c].insertOne({ ...doc, _id: id }); return true; }
    catch (e) { if (e.code === 11000) return false; throw e; }
  }
  async update(c, id, patch) {
    const r = await this.#c[c].updateOne({ _id: id }, { $set: patch });
    if (!r.matchedCount) throw new Error(`${c}/${id} not found`);
  }
  async get(c, id) { return MongoStore.#out(await this.#c[c].findOne({ _id: id })); }
  async all(c, where = {}) { return (await this.#c[c].find(where).toArray()).map(MongoStore.#out); }
  async count(c) { return this.#c[c].countDocuments(); }
  async close() { await this.#client.close(); }
}
