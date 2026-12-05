// Make the HB_ADMIN_HASH secret for the admin page:  node site/scripts/admin-hash.mjs  (reads the password from stdin)
//   then:  wrangler secret put HB_ADMIN_HASH  (the printed line)  and  wrangler secret put HB_ADMIN_KEY  (any long random string)
import { webcrypto as crypto } from 'node:crypto';
const ITER = 100000;   // the most the Workers runtime allows for PBKDF2
const chunks = [];
for await (const c of process.stdin) chunks.push(c);
const password = Buffer.concat(chunks).toString('utf8').replace(/\r?\n$/, '');
if (!password) { console.error('no password on stdin'); process.exit(1); }
const salt = crypto.getRandomValues(new Uint8Array(16));
const key = await crypto.subtle.importKey('raw', new TextEncoder().encode(password), 'PBKDF2', false, ['deriveBits']);
const bits = await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt, iterations: ITER }, key, 256);
const b64 = (u) => Buffer.from(u).toString('base64');
console.log(`pbkdf2$${ITER}$${b64(salt)}$${b64(new Uint8Array(bits))}`);
