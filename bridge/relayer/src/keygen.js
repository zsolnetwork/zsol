// node src/keygen.js <file>  writes a new key, refuses to touch an existing file, prints the address.
import { createKeyFile } from './keys.js';
const file = process.argv[2];
if (!file) { console.error('usage: npm run keygen -- <file>'); process.exit(2); }
try { console.log(createKeyFile(file)); }
catch (e) { console.error(e.code === 'EEXIST' ? `${file} already exists, left as it is` : e.message); process.exit(1); }
