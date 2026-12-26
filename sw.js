// Keeps the page, the program and the sounds in this browser, so the game also starts without internet. Saves are not here but in IndexedDB.
const SOUND = 'pvzh-sound-03f86a895c', BUILD = 'pvzh-build', PAGE = 'pvzh-page', KEEP = new Set(["/Build/WebBuild.0a9c49055d.wasm", "/Build/WebBuild.73a8600cbb.data", "/Build/WebBuild.framework.cbbf942fcf.js", "/Build/WebBuild.loader.923398b49c.js", "/Build/pvzaudio.a1de6a3319.js", "/Build/wem.e514052657.js"]), FRESH = ['/', '/files.json', '/preload.json'];
self.addEventListener('install', (e) => { self.skipWaiting(); e.waitUntil((async () => {
  const p = await caches.open(PAGE), b = await caches.open(BUILD);
  await Promise.all(FRESH.map(async (u) => { const r = await fetch(u, {cache: 'no-cache'}); if (r.status === 200) await p.put(u, r); }));
  await Promise.all([...KEEP].filter((u) => u.endsWith('.js')).map(async (u) => { if (!await b.match(u)) { const r = await fetch(u); if (r.status === 200) await b.put(u, r); } }));
})().catch(() => {})); });
self.addEventListener('activate', (e) => e.waitUntil((async () => { // drop files of older versions
  for (const n of await caches.keys()) if (n.startsWith('pvzh-') && ![SOUND, BUILD, PAGE].includes(n)) await caches.delete(n);
  const b = await caches.open(BUILD); for (const r of await b.keys()) if (!KEEP.has(new URL(r.url).pathname)) await b.delete(r);
  await self.clients.claim();
})()));
self.addEventListener('fetch', (e) => {
  const u = new URL(e.request.url); if (e.request.method !== 'GET' || u.origin !== location.origin) return;
  if (FRESH.includes(u.pathname)) return e.respondWith((async () => { // newest version first, the kept one without internet
    const c = await caches.open(PAGE), stop = new AbortController(), t = setTimeout(() => stop.abort(), 10000);
    try {
      const r = await fetch(u.pathname, {cache: 'no-cache', signal: stop.signal}); if (r.status >= 500) throw r.status;
      if (r.status === 200) { const k = r.clone(); e.waitUntil(c.put(u.pathname, k).catch(() => {})); }
      return r;
    } catch (x) { return await c.match(u.pathname) || Response.error(); } finally { clearTimeout(t); }
  })());
  const name = KEEP.has(u.pathname) ? BUILD : u.pathname.startsWith('/StreamingAssets/Audio/') ? SOUND : null; if (!name) return;
  e.respondWith((async () => {
    let c; try { c = await caches.open(name); const hit = await c.match(u.pathname); if (hit) return hit; } catch (x) {}
    const r = await fetch(e.request);
    if (c && r.status === 200) { const k = r.clone(); e.waitUntil(c.put(u.pathname, k).catch(() => {})); } // storage full: just play on
    return r;
  })());
});
