// Wwise Vorbis (.wem) -> Ogg Vorbis, so the browser can decode it. Wwise strips the Vorbis headers; the missing
// codebooks come from codebooks.bin.
(function (root) {
  'use strict';
  var CB = null;
  var CRC = new Uint32Array(256);
  for (var i = 0; i < 256; i++) { var r = i << 24; for (var j = 0; j < 8; j++) r = r & 0x80000000 ? (r << 1) ^ 0x04c11db7 : r << 1; CRC[i] = r >>> 0; }
  function setCodebooks(buf) {
    var v = new DataView(buf), n = v.getUint32(0, true), o = [];
    for (var i = 0; i < n; i++) o.push(4 + 4 * n + v.getUint32(4 + 4 * i, true));
    CB = { b: new Uint8Array(buf), o: o };
  }
  function Rd(b, p) { this.b = b; this.p = p * 8; }
  Rd.prototype.g = function (n) { var v = 0, m = 1; for (; n > 0; n--) { if (this.b[this.p >> 3] >> (this.p & 7) & 1) v += m; m *= 2; this.p++; } return v; };
  function Wr() { this.a = []; this.c = 0; this.n = 0; }
  Wr.prototype.w = function (v, n) { for (; n > 0; n--) { if (v % 2) this.c |= 1 << this.n; v = Math.floor(v / 2); if (++this.n === 8) { this.a.push(this.c); this.c = 0; this.n = 0; } } };
  Wr.prototype.s = function (t) { for (var i = 0; i < t.length; i++) this.w(t.charCodeAt(i), 8); };
  Wr.prototype.end = function () { if (this.n) { this.a.push(this.c); this.c = 0; this.n = 0; } return Uint8Array.from(this.a); };
  function ilog(v) { var r = 0; while (v) { r++; v >>>= 1; } return r; }
  function codebook(id, o) {
    var r = new Rd(CB.b, CB.o[id]), dim = r.g(4), ent = r.g(14), i, c, t, v, bits;
    function cp(n) { var x = r.g(n); o.w(x, n); return x; }
    o.w(0x564342, 24); o.w(dim, 16); o.w(ent, 24);
    if (cp(1)) { cp(5); for (c = 0; c < ent;) c += cp(ilog(ent - c)); }
    else {
      var l = r.g(3), sparse = cp(1);
      for (i = 0; i < ent; i++) if (!sparse || cp(1)) o.w(r.g(l), 5);
    }
    t = r.g(1); o.w(t, 4);
    if (t) {
      cp(32); cp(32); bits = cp(4) + 1; cp(1); v = 1; while (Math.pow(v + 1, dim) <= ent) v++;
      for (i = 0; i < v; i++) cp(bits);
    }
  }
  function parse(u8) {
    var v = new DataView(u8.buffer, u8.byteOffset, u8.byteLength), p = 12, f = null;
    if (v.getUint32(0) !== 0x52494646) return null;
    while (p + 8 <= u8.length) {
      var id = v.getUint32(p), n = v.getUint32(p + 4, true); p += 8;
      if (id === 0x616b6420 && f) f.norm = v.getFloat32(p, true); // 'akd ': loudness gain
      if (id === 0x666d7420) f = { tag: v.getUint16(p, true), ch: v.getUint16(p + 2, true), rate: v.getUint32(p + 4, true), at: p };
      if (id === 0x64617461) {
        f.data = p; f.end = Math.min(u8.length, p + n);
        if (f.tag === 0xffff) {
          f.samples = v.getUint32(f.at + 24, true); f.setup = v.getUint32(f.at + 40, true); f.audio = v.getUint32(f.at + 44, true);
          f.loopStart = v.getUint32(f.at + 28, true);
          f.b0 = u8[f.at + 64]; f.b1 = u8[f.at + 65]; f.uid = v.getUint32(f.at + 60, true);
        }
        return f;
      }
      p += n + (n & 1);
    }
    return null;
  }
  function toOgg(u8) {
    var f = parse(u8); if (!f || f.tag !== 0xffff) return null;
    var out = [], size = 0, seq = 0;
    function page(pk, gran, flags) {
      var segs = Math.floor(pk.length / 255) + 1;
      if (segs > 255) throw new Error('packet too long');
      var b = new Uint8Array(27 + segs + pk.length), d = new DataView(b.buffer);
      d.setUint32(0, 0x4f676753); b[5] = flags; d.setUint32(6, gran, true); d.setUint32(14, 1, true); d.setUint32(18, seq++, true); b[26] = segs;
      for (var i = 0; i < segs - 1; i++) b[27 + i] = 255; b[27 + segs - 1] = pk.length % 255;
      b.set(pk, 27 + segs);
      var c = 0; for (i = 0; i < b.length; i++) c = ((c << 8) ^ CRC[((c >>> 24) ^ b[i]) & 255]) >>> 0;
      d.setUint32(22, c, true); out.push(b); size += b.length;
    }
    var w = new Wr(); w.w(1, 8); w.s('vorbis'); w.w(0, 32); w.w(f.ch, 8); w.w(f.rate, 32); w.w(0, 32); w.w(0, 32); w.w(0, 32); w.w(f.b0, 4); w.w(f.b1, 4); w.w(1, 1);
    page(w.end(), 0, 2);
    w = new Wr(); w.w(3, 8); w.s('vorbis'); w.w(0, 32); w.w(0, 32); w.w(1, 1); page(w.end(), 0, 0);
    // setup header
    var o = new Wr(), r = new Rd(u8, f.data + f.setup + 2), i, j, k, n, m;
    function cp(n) { var x = r.g(n); o.w(x, n); return x; }
    o.w(5, 8); o.s('vorbis');
    var ncb = cp(8) + 1; for (i = 0; i < ncb; i++) codebook(r.g(10), o);
    o.w(0, 6); o.w(0, 16);
    n = cp(6) + 1;
    for (i = 0; i < n; i++) {
      o.w(1, 16); var parts = cp(5), cl = [], mx = -1, dims = [];
      for (j = 0; j < parts; j++) { cl[j] = cp(4); if (cl[j] > mx) mx = cl[j]; }
      for (j = 0; j <= mx; j++) { dims[j] = cp(3) + 1; var sub = cp(2); if (sub) cp(8); for (k = 0; k < 1 << sub; k++) cp(8); }
      cp(2); var rb = cp(4);
      for (j = 0; j < parts; j++) for (k = 0; k < dims[cl[j]]; k++) cp(rb);
    }
    n = cp(6) + 1;
    for (i = 0; i < n; i++) {
      o.w(r.g(2), 16); cp(24); cp(24); cp(24); var cls = cp(6) + 1; cp(8); var cas = [];
      for (j = 0; j < cls; j++) { var lo = cp(3), hi = 0; if (cp(1)) hi = cp(5); cas[j] = hi * 8 + lo; }
      for (j = 0; j < cls; j++) for (k = 0; k < 8; k++) if (cas[j] & 1 << k) cp(8);
    }
    n = cp(6) + 1;
    for (i = 0; i < n; i++) {
      o.w(0, 16); var subm = 1; if (cp(1)) subm = cp(4) + 1;
      if (cp(1)) { var st = cp(8) + 1, b = ilog(f.ch - 1); for (j = 0; j < st; j++) { cp(b); cp(b); } }
      cp(2); if (subm > 1) for (j = 0; j < f.ch; j++) cp(4);
      for (j = 0; j < subm; j++) { cp(8); cp(8); cp(8); }
    }
    var modes = cp(6) + 1, flag = []; m = ilog(modes - 1);
    for (i = 0; i < modes; i++) { flag[i] = cp(1); o.w(0, 16); o.w(0, 16); cp(8); }
    o.w(1, 1); page(o.end(), 0, 0);
    // audio packets: Wwise drops the packet-type bit and the neighbour-window bits; put them back
    var p = f.data + f.audio, prev = 0, last = 0, g = 0, mask = (1 << m) - 1;
    while (p + 2 <= f.end) {
      var len = u8[p] | u8[p + 1] << 8, q = p + 2; p = q + len; if (p > f.end) break;
      if (!len) { page(new Uint8Array(0), g, 0); continue; }
      var first = u8[q], mode = first & mask, long = flag[mode], head = mode << 1, hn = 1 + m, more = p + 2 < f.end && (u8[p] | u8[p + 1] << 8) > 0;
      if (long) { var next = more ? flag[u8[p + 2] & mask] : 0; head |= prev << hn | next << hn + 1; hn += 2; }
      head |= first >> m << hn; hn += 8 - m;
      // the rest of the packet moves up by hn-8 bits
      var sh = hn - 8, pk = new Uint8Array(len + (sh > 0 ? 1 : 0)); pk[0] = head & 255; var carry = head >> 8;
      if (sh > 0) { for (i = 1; i < len; i++) { var by = u8[q + i]; pk[i] = (by << sh | carry) & 255; carry = by >> 8 - sh; } pk[len] = carry; }
      else for (i = 1; i < len; i++) pk[i] = u8[q + i];
      var bs = 1 << (long ? f.b1 : f.b0); if (last) g += (last + bs) >> 2; last = bs; prev = long;
      var end = p + 2 > f.end || p >= f.end;
      page(pk, end ? Math.min(g, f.samples) : g, end ? 4 : 0);
    }
    out[out.length - 1][5] |= 4;
    var res = new Uint8Array(size), at = 0; out.forEach(function (x) { res.set(x, at); at += x.length; });
    return res;
  }
  root.PvzWem = { setCodebooks: setCodebooks, parse: parse, toOgg: toOgg };
})(typeof window !== 'undefined' ? window : module.exports);
