// The game's sound in the browser. Plays the Wwise 2018.1 project (audio.json, made by audio_data.py) with Web Audio:
// events, containers, buses, states, game parameters, ducking, MIDI instruments and interactive music.
(function () {
  'use strict';
  var H = null, STMG = null, ctx = null, master = null, base = '', ready = false, waiting = [];
  var RATE = 44100, LOOK = 0.25, stats = { posted: 0, voices: 0, dropped: 0, missing: {}, errors: 0, notes: 0, segs: 0 };
  function now() { return ctx.currentTime; }
  function num(i) { return H[i]; }
  function P(o, k, d) { return o.p && o.p[k] !== undefined ? o.p[k] : d; }
  function rnd(a, b) { return a + Math.random() * (b - a); }
  function pr(o, k, d) { var v = P(o, k, d), r = o.r && o.r[k]; return r ? v + rnd(r[0], r[1]) : v; }
  function fnv(s) { var h = 2166136261; s = s.toLowerCase(); for (var i = 0; i < s.length; i++) { h = Math.imul(h, 16777619) >>> 0; h = (h ^ (s.charCodeAt(i) & 255)) >>> 0; } return h; }
  function id(x) { return typeof x === 'string' ? fnv(x) : x >>> 0; }
  function err(e) { if (stats.errors++ < 5) console.error('[PvzAudio]', e); }

  // ---- curves -------------------------------------------------------------------------------------------------
  function shape(k, i) {
    switch (i) {
      case 0: return 1 - Math.pow(1 - k, 3); case 1: return Math.sin(k * Math.PI / 2); case 2: return 1 - (1 - k) * (1 - k);
      case 3: return k < .5 ? .5 * Math.sin(k * Math.PI) : 1 - .5 * Math.sin(k * Math.PI);
      case 5: return .5 - .5 * Math.cos(k * Math.PI); case 6: return k * k; case 7: return 1 - Math.cos(k * Math.PI / 2);
      case 8: return k * k * k; case 9: return 0; default: return k;
    }
  }
  function curve(p, x) {
    var n = p.length; if (!n) return 0; if (x <= p[0][0]) return p[0][1];
    for (var i = 1; i < n; i++) if (x < p[i][0]) { var a = p[i - 1], b = p[i]; return a[1] + (b[1] - a[1]) * shape((x - a[0]) / (b[0] - a[0]), a[2]); }
    return p[n - 1][1];
  }
  function lin(y) { return y <= 0 ? Math.max(0, 1 + y) : 1 / Math.max(.001, 1 - y); }       // a "dB scaled" curve value -> gain
  function todB(y) { return 20 * Math.log10(Math.max(1e-5, lin(y))); }

  // ---- game parameters, states, switches ----------------------------------------------------------------------
  var rt = new Map(), rtObj = new Map(), slews = new Map(), states = new Map(), switches = new Map(), offs = new Map(), hist = new Map();
  function getR(i, obj) {
    var m = rtObj.get(obj), v = m && m.get(i); if (v !== undefined) return v;
    v = rt.get(i); if (v !== undefined) return v;
    v = STMG.rtpc[i]; return v ? v[0] : 0;
  }
  function setR(i, v, obj, ms) {
    var s = STMG.rtpc[i], m = rt;
    if (obj) { m = rtObj.get(obj); if (!m) rtObj.set(obj, m = new Map()); }
    var key = i + '/' + (obj || 0); slews.delete(key);
    if (ms > 0 || (s && s[1] === 1 && m.has(i))) {
      var from = getR(i, obj), rate = ms > 0 ? Math.abs(v - from) * 1000 / ms : (v > from ? s[2] : s[3]);
      if (rate > 0 && from !== v) { m.set(i, from); slews.set(key, { m: m, i: i, to: v, rate: rate }); return; }
    }
    m.set(i, v); recheck();
  }
  function stateOf(g) { var s = states.get(g); return s ? s.to : 0; }
  function setState(g, v) {
    var s = states.get(g), from = s ? s.to : 0; if (from === v) return;
    var d = STMG.states[g], ms = d ? d[0] : 1000;
    if (d) d[1].forEach(function (t) { if (t[0] === from && t[1] === v) ms = t[2]; });
    states.set(g, { from: from, to: v, t0: ctx ? now() : 0, dur: ms / 1000 }); recheck();
  }
  function setSwitch(g, v, obj) { var m = switches.get(obj); if (!m) switches.set(obj, m = new Map()); m.set(g, v); recheck(); }
  function switchOf(g, type, obj) {
    if (type === 1) return stateOf(g);
    var d = STMG.switches[g];
    if (d && d[0]) { var x = getR(d[0], obj), p = d[2], v = p.length ? p[0][1] : 0; for (var i = 0; i < p.length; i++) if (x >= p[i][0]) v = p[i][1]; return v; }
    var m = switches.get(obj); return m && m.get(g) || 0;
  }
  var watchers = new Set(), dirty = false;
  function recheck() { dirty = true; }

  // ---- media --------------------------------------------------------------------------------------------------
  var media = new Map(), banks = new Map(), buffers = new Map(), bufBytes = 0, MAXBYTES = 220e6;
  function loadBank(u8) {
    var v = new DataView(u8.buffer, u8.byteOffset, u8.byteLength), p = 0, S = {}, bid = 0;
    while (p + 8 <= u8.length) { var t = v.getUint32(p), l = v.getUint32(p + 4, true); S[t] = [p + 8, l]; p += 8 + l; }
    if (S[0x424b4844]) bid = v.getUint32(S[0x424b4844][0] + 4, true);
    var ids = [], d = S[0x44494458], a = S[0x44415441];
    if (d && a) for (var i = d[0]; i < d[0] + d[1]; i += 12) {
      var m = v.getUint32(i, true), o = a[0] + v.getUint32(i + 4, true); ids.push(m);
      media.set(m, u8.subarray(o, o + v.getUint32(i + 8, true)));
    }
    banks.set(bid, ids); return bid;
  }
  function unloadBank(b) {
    var ids = banks.get(b); if (!ids) return; banks.delete(b);
    var keep = new Set(); banks.forEach(function (l) { l.forEach(function (m) { keep.add(m); }); });
    ids.forEach(function (m) { if (!keep.has(m)) media.delete(m); });
  }
  // effects sit in small packs (web_banks.py): sfx.json says which pack and where; a pack is fetched when one of its sounds is first needed
  var SFX = {}, packs = new Map();
  function fromPack(q) {
    var p = packs.get(q[0]);
    if (!p) { p = fetch(base + 'sfx/' + q[0] + '.bin').then(function (r) { if (!r.ok) throw r.status; return r.arrayBuffer(); }); packs.set(q[0], p); p.catch(function () { packs.delete(q[0]); }); }
    return p.then(function (b) { return new Uint8Array(b, q[1], q[2]); });
  }
  function getBuf(mid, stream, cb) {
    var e = buffers.get(mid);
    if (e) { e.used = now(); if (e.buf || e.fail) cb(e.buf); else e.cbs.push(cb); return; }
    e = { buf: null, cbs: [cb], used: now(), fail: false }; buffers.set(mid, e);
    function done(b) {
      e.buf = b; e.fail = !b; if (b) { bufBytes += b.length * b.numberOfChannels * 4; if (bufBytes > MAXBYTES) trim(); } else buffers.delete(mid);
      var c = e.cbs; e.cbs = []; c.forEach(function (f) { try { f(b); } catch (x) { err(x); } });
    }
    function decode(u8) {
      var nf = PvzWem.parse(u8), norm = nf && nf.norm > 0 ? 20 * Math.log10(nf.norm) : null;
      var ogg; try { ogg = PvzWem.toOgg(u8); } catch (x) { err(x); }
      if (!ogg) { done(null); return; }
      ctx.decodeAudioData(ogg.buffer, function (b) { b.norm = norm; done(b); }, function () { stats.missing[mid] = 'undecodable'; done(null); });
    }
    var u = media.get(mid);
    if (u && u[0] === 0x52) decode(u);
    else if (SFX[mid]) fromPack(SFX[mid]).then(decode, function (x) { stats.missing[mid] = 'pack ' + x; done(null); });
    else if (stream === 2) fetch(base + 'wem/' + mid + '.wem').then(function (r) { if (!r.ok) throw r.status; return r.arrayBuffer(); }).then(function (b) { decode(new Uint8Array(b)); }, function (x) { stats.missing[mid] = 'http ' + x; done(null); });
    else { stats.missing[mid] = 'not in a loaded bank'; setTimeout(function () { done(null); }, 0); }
  }
  function trim() {
    var l = []; buffers.forEach(function (e, k) { if (e.buf) l.push([e.used, k, e]); }); l.sort(function (a, b) { return a[0] - b[0]; });
    for (var i = 0; i < l.length && bufBytes > MAXBYTES * .7; i++) { bufBytes -= l[i][2].buf.length * l[i][2].buf.numberOfChannels * 4; buffers.delete(l[i][1]); }
  }

  // ---- timers on the audio clock ------------------------------------------------------------------------------
  var timers = [];
  function at(t, f) { if (t <= now() + .03) { f(Math.max(t, now())); return null; } var e = { t: t, f: f }; timers.push(e); return e; }

  // ---- groups: a running piece of the hierarchy that can be stopped as one -------------------------------------
  function Grp(up) { this.kids = new Set(); this.up = up; this.stopped = false; if (up) up.kids.add(this); }
  Grp.prototype.stop = function (ms, t) { if (this.stopped) return; this.stopped = true; this.kids.forEach(function (k) { k.stop(ms, t); }); if (this.up) this.up.kids.delete(this); };
  Grp.prototype.each = function (f) { this.kids.forEach(function (k) { if (k instanceof Grp) k.each(f); else f(k); }); };

  // ---- node lookups -------------------------------------------------------------------------------------------
  var chainC = new Map();
  function chain(i) { // the node and its ancestors, then the buses it plays through
    var c = chainC.get(i); if (c) return c;
    var n = [], b = [], bus = 0, x = i, g = 0;
    while (x && H[x] && g++ < 40) { n.push(x); if (!bus && H[x].bus) bus = H[x].bus; x = H[x].up; }
    while (bus && H[bus] && g++ < 80) { b.push(bus); bus = H[bus].up; }
    c = { n: n, b: b, all: new Set(n.concat(b)) };
    c.stat = {}; n.forEach(function (k) { var o = H[k]; for (var q in { 0: 1, 2: 1, 3: 1, 4: 1, 6: 1, 12: 1 }) c.stat[q] = (c.stat[q] || 0) + P(o, q, 0); });
    c.busdB = 0; b.forEach(function (k) { c.busdB += P(H[k], 5, 0) + P(H[k], 0, 0); });
    c.dyn = n.concat(b).filter(function (k) { return H[k].rt || H[k].st; });
    c.aux = 0; for (var j = 0; j < n.length; j++) if (H[n[j]].aux) { c.aux = H[n[j]].aux; break; }
    c.auxdB = [0, 1, 2, 3].map(function (q) { var s = 0; n.forEach(function (k) { s += P(H[k], 19 + q, 0); }); return s; });
    c.filt = !!c.stat[3] || !!c.stat[4];
    c.dyn.forEach(function (k) { (H[k].rt || []).forEach(function (r) { if (r[3] === 3 || r[3] === 4) c.filt = true; }); (H[k].st || []).forEach(function (g) { g[1].forEach(function (s) { var o = H[s[1]]; if (o && o.p && (o.p[3] || o.p[4])) c.filt = true; }); }); });
    chainC.set(i, c); return c;
  }
  function stateProp(o, out) {
    o.st.forEach(function (g) {
      var s = states.get(g[0]); if (!s) return;
      var k = s.dur > 0 ? Math.min(1, (now() - s.t0) / s.dur) : 1;
      g[1].forEach(function (e) {
        var w = e[0] === s.to ? k : e[0] === s.from ? 1 - k : 0; if (!w) return;
        var p = H[e[1]] && H[e[1]].p; if (p) for (var q in p) out[q] = (out[q] || 0) + p[q] * w;
      });
    });
  }
  var MIDIP = { 129: 'vel', 128: 'vel', 130: 'key', 2: 'key' };
  function rtVal(r, v) {
    if (r[1] === 0) return getR(r[0], v.x.obj);
    if (r[1] === 1) { if (r[0] === 129) return v.x.note ? v.x.note.vel : 127; if (r[0] === 131) return 64; if (r[0] === 2) return 127; return 127; }
    return null;
  }

  // ---- voices -------------------------------------------------------------------------------------------------
  var voices = new Set(), byNode = new Map(), duckLvl = new Map(), duckers = [], reverbs = new Map(), noiseB = null;
  function noise() {
    if (noiseB) return noiseB; noiseB = ctx.createBuffer(1, RATE * 2, RATE); var d = noiseB.getChannelData(0);
    for (var i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1; return noiseB;
  }
  function reverb(b) {
    var r = reverbs.get(b); if (r) return r;
    var len = Math.floor(RATE * 2.4), ir = ctx.createBuffer(2, len, RATE);
    for (var c = 0; c < 2; c++) { var d = ir.getChannelData(c); for (var i = 0; i < len; i++) d[i] = (Math.random() * 2 - 1) * Math.exp(-4.5 * i / len) * (i < 400 ? i / 400 : 1); }
    var n = ctx.createConvolver(); n.buffer = ir; var g = ctx.createGain(); g.gain.value = Math.pow(10, chain(b).busdB / 20 + 0) * Math.pow(10, P(H[b], 5, 0) / 20);
    n.connect(g); g.connect(master); reverbs.set(b, n); return n;
  }
  function calc(v) {
    var c = v.c, dB = c.stat[0] + c.busdB + v.rdB, pit = c.stat[2] + v.rpit + v.keycents, lp = c.stat[3] + v.rlp, hp = c.stat[4], i, k, o, s;
    for (i = 0; i < c.dyn.length; i++) {
      o = H[c.dyn[i]];
      if (o.st) { s = {}; stateProp(o, s); dB += (s[0] || 0) + (s[5] || 0); pit += s[2] || 0; lp += s[3] || 0; hp += s[4] || 0; }
      if (o.rt) for (k = 0; k < o.rt.length; k++) one(o.rt[k]);
    }
    function one(r) {
      if (r[1] === 2) return; var y = curve(r[5], rtVal(r, v));
      switch (r[3]) {
        case 0: case 5: case 40: dB += r[4] === 2 ? todB(y) : y; break;
        case 2: pit += y; break; case 3: lp += y; break; case 4: hp += y; break; case 11: pit += 100 * y; break;
      }
    }
    v.x.mods.forEach(function (m) { if (m.g) dB += 20 * Math.log10(Math.max(1e-5, m.g(v))); if (m.rt) m.rt.forEach(one); });
    if (offs.size) c.all.forEach(function (n) { o = offs.get(n); if (o) { dB += o.dB.v + (o.mute ? -200 : 0); pit += o.pit.v; lp += o.lp.v; } });
    if (duckLvl.size) c.b.forEach(function (b) { o = duckLvl.get(b); if (o) dB += o.v; });
    v.dB = dB; v.pit = pit; v.lp = Math.max(0, Math.min(100, lp)); v.hp = Math.max(0, Math.min(100, hp));
  }
  function apply(v, first) {
    calc(v); var t = now(), g = v.x.P.paused || v.dB < -90 ? 0 : Math.pow(10, Math.min(24, v.dB) / 20), r = Math.pow(2, v.pit / 1200);
    if (first) { v.g.gain.value = g; if (v.src.playbackRate) v.src.playbackRate.value = r; if (v.lpn) v.lpn.frequency.value = lpf(v.lp); if (v.hpn) v.hpn.frequency.value = hpf(v.hp); }
    else {
      if (Math.abs(g - v.lg) > 1e-4) v.g.gain.setTargetAtTime(g, t, .015);
      if (v.src.playbackRate && Math.abs(r - v.lr) > 1e-5) v.src.playbackRate.setTargetAtTime(r, t, .01);
      if (v.lpn && v.lp !== v.llp) v.lpn.frequency.setTargetAtTime(lpf(v.lp), t, .02);
      if (v.hpn && v.hp !== v.lhp) v.hpn.frequency.setTargetAtTime(hpf(v.hp), t, .02);
    }
    v.lg = g; v.lr = r; v.llp = v.lp; v.lhp = v.hp;
  }
  function lpf(x) { return x <= 0 ? 20000 : 20000 * Math.pow(10, -2 * x / 100); }
  function hpf(x) { return x <= 0 ? 10 : 20 * Math.pow(10, 2.6 * x / 100); }

  // envelope generator: level at a time, and its breakpoints
  function envAt(e, t) {
    if (e.rel !== undefined && t >= e.rel) return e.r > 0 ? Math.max(0, e.relv * (1 - (t - e.rel) / e.r)) : 0;
    var x = t - e.t0; if (x < 0) return 0; if (x < e.a) return Math.pow(x / e.a, Math.pow(3, (50 - e.ac) / 50));
    x -= e.a; if (x < e.d) return 1 + (e.s - 1) * x / e.d; return e.s;
  }
  function ramps(par, e, map, from, to, n) { for (var i = 1; i <= n; i++) { var t = from + (to - from) * i / n; par.linearRampToValueAtTime(map(envAt(e, t)), t); } }
  function envStart(v, r, par, map) {
    var m = H[r[0]], e = { t0: v.t0, a: Math.max(0, pr(m, 9, 0)), ac: pr(m, 10, 50), d: Math.max(0, pr(m, 11, .2)), s: pr(m, 12, 100) / 100, r: Math.max(0, pr(m, 14, .5)), stop: P(m, 1, 1), sus: P(m, 13, -1), par: par, map: map };
    par.setValueAtTime(map(e.a > 0 ? 0 : 1), v.t0);
    if (e.a > .001) ramps(par, e, map, v.t0, v.t0 + e.a, 6);
    if (e.d > .001 && e.s < 1) ramps(par, e, map, v.t0 + e.a, v.t0 + e.a + e.d, 6);
    v.envs.push(e); if (e.sus >= 0) at(v.t0 + e.a + e.d + e.sus, function (t) { envRelease(v, e, t); });
  }
  function envRelease(v, e, t) {
    if (e.rel !== undefined || v.dead) return; t = Math.max(t, v.t0, now()); e.relv = envAt(e, t); e.rel = t;
    e.par.cancelScheduledValues(t); e.par.setValueAtTime(e.map(e.relv), t); if (e.r > .001) ramps(e.par, e, e.map, t, t + e.r, 6); else e.par.setValueAtTime(e.map(0), t + .005);
    if (e.stop) { try { v.src.stop(t + e.r + .02); } catch (x) { } }
  }
  function limit(v, c) { // how many copies of a sound may play at once
    for (var i = 0; i < c.n.length; i++) {
      var k = c.n[i], a = H[k].adv, max = a && a[2];
      if (max) {
        var l = byNode.get(k), n = 0, old = null;
        if (l) l.forEach(function (o) { if (o.ending || o.x.root === v.x.root && !v.x.note) return; if (!(a[0] & 4) && o.x.obj !== v.x.obj) return; n++; if (!old) old = o; });
        if (n >= max) { if (a[0] & 1) return false; old.stop(20); }
      }
      if (a && a[0] & 8) break;
    }
    return true;
  }
  // plays one sound object. x: {P, obj, note, grp, mods, root}; o: offset/len/loop for music clips
  function voice(nid, src, x, t, done, o) {
    var plug = src[0], dead = false; o = o || {};
    if (x.grp.stopped) return;
    if (plug === 0x650002) { var d = hexf(src, 0) + rnd(hexf(src, 1), hexf(src, 2)); at(t + Math.max(.001, d), function (q) { if (!x.grp.stopped) done(q); }); return; }
    if ((plug & 15) === 1 && plug !== 0x40001) { at(t, done); return; }
    if ((plug & 15) === 2) { start(null); return; }
    var hold = { stop: function () { dead = true; } }; x.grp.kids.add(hold);
    getBuf(src[2], src[1], function (b) { x.grp.kids.delete(hold); if (dead || x.grp.stopped) return; if (!b) { at(t, done); return; } start(b); });
    function start(buf) {
      var c = chain(nid), v = { x: x, c: c, id: nid, t0: Math.max(t, now()), envs: [], osc: [], rdB: 0, rpit: 0, rlp: 0, keycents: 0, dead: false };
      var so = H[nid], loops = P(so, 58, 1), late = v.t0 - t;
      if (ctx.state !== 'running' && !o.music) { stats.dropped++; setTimeout(function () { if (!x.grp.stopped) done(now()); }, buf ? buf.duration * 1000 : 100); return; }
      if (!o.music && !limit(v, c)) { stats.dropped++; at(v.t0 + (buf ? buf.duration : .1), done); return; } // a looping container would otherwise retry at once, hundreds of times a second
      if (voices.size > 110 && !o.music) { stats.dropped++; at(v.t0 + (buf ? buf.duration : .1), done); return; }
      if (!o.music) c.n.forEach(function (k) { var r = H[k].r; if (r) { if (r[0]) v.rdB += rnd(r[0][0], r[0][1]); if (r[2]) v.rpit += rnd(r[2][0], r[2][1]); if (r[3]) v.rlp += rnd(r[3][0], r[3][1]); } });
      var root = 60, track = false;
      if (x.note) {
        for (var i = 0; i < c.n.length; i++) { var q = H[c.n[i]]; if (q.b & 8 || i === c.n.length - 1) { track = !!(q.b & 16); root = P(q, 45, 60); break; } }
        if (track) v.keycents = (x.note.key - root) * 100;
      }
      if (buf && buf.norm !== null && buf.norm !== undefined) v.rdB += buf.norm + (c.stat[6] || 0); // loudness-normalised sound: its own gain and the make-up gain
      var s, end = null, tg = null;
      if (buf) {
        s = ctx.createBufferSource(); s.buffer = buf;
        if (o.music) { if (o.loop) s.loop = true; }
        else if (loops !== 1) { s.loop = true; if (loops > 1) end = loops * buf.duration; }
      } else if (plug === 0x660002 || plug === 0x940002) {
        tg = plug === 0x660002 && tone(src); v.keycents = 0;
        if (tg && tg.wave > 3) { s = ctx.createBufferSource(); s.buffer = noise(); s.loop = true; } else s = ctx.createOscillator();
        if (tg) {
          v.rdB += tg.gain; if (track && x.note) v.keycents = (x.note.key - root) * 100; end = tg.dur; v.tone = tg;
          if (s.frequency) {
            s.type = ['sine', 'triangle', 'square', 'sawtooth'][tg.wave]; var f0 = Math.max(10, tg.f0 + rnd(tg.r0, tg.r1)); s.frequency.setValueAtTime(f0, v.t0);
            if (tg.sweep) { var f1 = Math.max(10, tg.f1 + rnd(tg.s0, tg.s1)); if (tg.log) s.frequency.exponentialRampToValueAtTime(f1, v.t0 + end); else s.frequency.linearRampToValueAtTime(f1, v.t0 + end); }
          }
        } else { s.type = 'triangle'; s.frequency.value = x.note ? 440 * Math.pow(2, (x.note.key - 69) / 12) : 220; v.rdB -= 14; }
        if (!tg) end = x.note ? 4 : 1;
      } else { // SoundSeed wind / whoosh: filtered noise that swells and fades
        s = ctx.createBufferSource(); s.buffer = noise(); s.loop = true; end = Math.min(20, Math.max(.05, hexf(src, 0) || 1)); v.rdB -= 20; v.swell = end;
      }
      v.src = s; var n = s;
      if (v.swell) { var bp = ctx.createBiquadFilter(); bp.type = 'bandpass'; bp.frequency.value = 900; bp.Q.value = .8; n.connect(bp); n = bp; }
      if (c.filt || v.rlp) { v.lpn = ctx.createBiquadFilter(); v.lpn.type = 'lowpass'; v.lpn.Q.value = 0; n.connect(v.lpn); v.hpn = ctx.createBiquadFilter(); v.hpn.type = 'highpass'; v.hpn.Q.value = 0; v.lpn.connect(v.hpn); n = v.hpn; }
      // modulators
      c.n.forEach(function (k) {
        (H[k].rt || []).forEach(function (r) {
          if (r[1] !== 2) return; var m = H[r[0]]; if (!m) return; var par, map, pit = r[3] === 2;
          if (r[3] === 0 || r[3] === 40) { var gn = ctx.createGain(); n.connect(gn); n = gn; par = gn.gain; map = function (z) { return r[4] === 2 ? lin(curve(r[5], z)) : Math.pow(10, curve(r[5], z) / 20); }; }
          else if (pit && s.detune) { par = s.detune; map = function (z) { return curve(r[5], z); }; } else return;
          if (m.t === 20) { if (pit && v.pitEnv) return; if (pit) v.pitEnv = 1; envStart(v, r, par, map); }
          else {
            var lf = ctx.createOscillator(), ws = ctx.createWaveShaper(), cv = new Float32Array(129), dep = pr(m, 2, 100) / 100;
            var top = 0; for (var i = 0; i < 129; i++) { cv[i] = map(.5 + (i / 64 - 1) * .5 * dep); top = Math.max(top, Math.abs(cv[i])); }
            var am = ctx.createGain(); am.gain.value = top || 1; for (i = 0; i < 129; i++) cv[i] /= top || 1;
            lf.type = ['sine', 'triangle', 'square', 'sawtooth', 'sawtooth'][P(m, 5, 0)] || 'sine'; lf.frequency.value = Math.min(500, Math.max(.01, pr(m, 4, 1)));
            ws.curve = cv; lf.connect(ws); ws.connect(am); if (!pit) par.value = 0; am.connect(par); lf.start(v.t0); v.osc.push(lf);
          }
        });
      });
      v.g = ctx.createGain(); n.connect(v.g); v.f = ctx.createGain(); v.g.connect(v.f); n = v.f;
      var pan = c.stat[12]; if (pan && ctx.createStereoPanner) { var pn = ctx.createStereoPanner(); pn.pan.value = Math.max(-1, Math.min(1, pan / 100)); n.connect(pn); n = pn; }
      n.connect(o.out || x.P.out);
      if (c.aux) for (i = 0; i < 4; i++) { var ab = c.aux[i], adB = c.auxdB[i]; if (ab && H[ab] && adB > -50) { var ag = ctx.createGain(); ag.gain.value = Math.pow(10, Math.min(0, adB) / 20); n.connect(ag); ag.connect(reverb(ab)); v.auxn = ag; } }
      apply(v, true);
      // fades: the play action's fade-in, a clip's own fades
      var fi = x.P.fadeIn; if (fi && v.t0 < fi[0] + fi[1]) { v.f.gain.setValueAtTime(Math.max(0, (v.t0 - fi[0]) / fi[1]), v.t0); v.f.gain.linearRampToValueAtTime(1, fi[0] + fi[1]); }
      if (o.fadeIn && v.t0 < o.fadeIn[0] + o.fadeIn[1]) { v.f.gain.setValueAtTime(Math.max(0, (v.t0 - o.fadeIn[0]) / o.fadeIn[1]), v.t0); v.f.gain.linearRampToValueAtTime(1, o.fadeIn[0] + o.fadeIn[1]); }
      if (tg && tg.env) { // the generator's own attack / decay / sustain / release
        var T = v.t0, G = v.f.gain; G.setValueAtTime(tg.a > 0 ? 0 : 1, T); T += tg.a; G.linearRampToValueAtTime(1, T); T += tg.d; G.linearRampToValueAtTime(tg.sl, T); T += tg.s; G.linearRampToValueAtTime(tg.sl, T); G.linearRampToValueAtTime(0, T + Math.max(tg.r, .001));
      }
      if (v.swell) { v.f.gain.setValueAtTime(0, v.t0); v.f.gain.linearRampToValueAtTime(1, v.t0 + end * .4); v.f.gain.linearRampToValueAtTime(0, v.t0 + end); }
      v.done = done; v.stop = function (ms, tt) { stopVoice(v, ms, tt); };
      s.onended = function () { finish(v); };
      if (buf) { var ofs = (o.offset || 0) + (o.music ? late : 0); if (o.loop) ofs %= buf.duration; if (ofs >= buf.duration) { at(now(), done); return; } s.start(v.t0, ofs); if (o.until) s.stop(Math.max(v.t0, o.until)); else if (end) s.stop(v.t0 + end / (v.lr || 1)); }
      else { s.start(v.t0); if (end) s.stop(v.t0 + end); }
      voices.add(v); x.grp.kids.add(v); stats.voices++;
      c.all.forEach(function (k) { var l = byNode.get(k); if (!l) byNode.set(k, l = new Set()); l.add(v); });
      if (x.note) { if (x.note.off !== undefined) noteOff(v, x.note.off); else { x.note.vs.push(v); } }
    }
  }
  function noteOff(v, t) { var had = false; v.envs.forEach(function (e) { envRelease(v, e, t); if (e.stop) had = true; }); if (!had && v.src.loop) stopVoice(v, 60, t); }
  function stopVoice(v, ms, t) {
    if (v.dead || v.ending) return; v.ending = true; v.stopped = true; t = Math.max(t || 0, now()); var d = Math.max(.008, (ms || 0) / 1000), g = v.f.gain;
    if (g.cancelAndHoldAtTime) g.cancelAndHoldAtTime(t); else { g.cancelScheduledValues(t); g.setValueAtTime(g.value, t); }
    g.linearRampToValueAtTime(0, t + d); try { v.src.stop(t + d + .01); } catch (x) { finish(v); }
  }
  function finish(v) {
    if (v.dead) return; v.dead = true; voices.delete(v); v.x.grp.kids.delete(v); v.c.all.forEach(function (k) { var l = byNode.get(k); if (l) l.delete(v); });
    v.osc.forEach(function (o) { try { o.stop(); } catch (x) { } }); v.src.disconnect(); v.f.disconnect(); if (v.auxn) v.auxn.disconnect();
    if (!v.stopped && !v.x.grp.stopped) v.done(now());
  }
  var hexC = new Map();
  function hexf(src, i) {
    var o = H[src[2]], d = src[3] || o && o.data || ''; if (d.length < 8 * i + 8) return 0; var k = d + i, r = hexC.get(k);
    if (r === undefined) { var b = new DataView(new ArrayBuffer(4)); for (var j = 0; j < 4; j++) b.setUint8(j, parseInt(d.substr(8 * i + 2 * j, 2), 16)); r = b.getFloat32(0, true); hexC.set(k, r); } return r;
  }

  function tone(src) { // Wwise tone generator settings
    var o = H[src[2]], d = src[3] || o && o.data || '', n = d.length >> 1, b = new DataView(new ArrayBuffer(Math.max(72, n))), F = function (i) { return b.getFloat32(i, true); }; for (var j = 0; j < n; j++) b.setUint8(j, parseInt(d.substr(2 * j, 2), 16));
    var t = { gain: F(0), f0: F(4), f1: F(8), r0: F(12), r1: F(16), sweep: b.getUint8(20), log: b.getUint32(21, true), s0: F(25), s1: F(29), wave: b.getUint32(33, true), env: b.getUint32(37, true) === 1, dur: F(41), a: F(45), d: F(49), s: F(53), sl: Math.pow(10, F(57) / 20), r: F(61) };
    if (t.env) t.dur = t.a + t.d + t.s + t.r; t.dur = Math.max(.002, t.dur); return t;
  }

  // ---- sound hierarchy ----------------------------------------------------------------------------------------
  function accepts(o, note) {
    if (!note) return true; var p = o.p; if (!p) return true;
    if (note.key < (p[49] === undefined ? 0 : p[49]) || note.key > (p[50] === undefined ? 127 : p[50])) return false;
    if (note.vel < (p[51] === undefined ? 0 : p[51]) || note.vel > (p[52] === undefined ? 127 : p[52])) return false;
    if (p[53] !== undefined && !(p[53] >> note.ch & 1)) return false;
    return !(p[46] === 2);
  }
  function play(i, x, t, done) {
    var o = H[i]; if (!o || x.grp.stopped) { at(t, done); return; }
    if (!accepts(o, x.note)) { at(t, done); return; }
    var dl = pr(o, 59, 0); if (dl > 0) t += dl;
    if (x.note && o.p && o.p[47]) x = Object.assign({}, x, { note: Object.assign({}, x.note, { key: x.note.key + o.p[47], vs: x.note.vs }) });
    function go(f) { if (t > now() + .15) at(t - .1, function () { if (!x.grp.stopped) f(); }); else f(); }
    if (o.t === 2) go(function () { voice(i, o.s, x, t, done); });
    else if (o.t === 5) go(function () { ranseq(i, o, x, t, done); });
    else if (o.t === 6) go(function () { switcher(i, o, x, t, done); });
    else if (o.t === 7 || o.t === 9) {
      var ch = o.ch || [], left = ch.length; if (!left) { at(t, done); return; }
      ch.forEach(function (c) {
        var y = x;
        if (o.la && o.la.length) {
          var m = []; o.la.forEach(function (l) { var cv = l[2][c]; if (cv) { if (cv.length) m.push({ g: function (v) { return Math.max(0, Math.min(1, curve(cv, rtVal([l[0], l[1]], v) || 0))); } }); if (l[3].length) m.push({ rt: l[3] }); } });
          if (m.length) y = Object.assign({}, x, { mods: x.mods.concat(m) });
        }
        play(c, y, t, function (q) { if (--left === 0) done(q); });
      });
    } else at(t, done);
  }
  function pick(i, o, x) { // which child a random or sequence container plays next
    var key = i + (o.rb & 16 ? '' : '/' + x.obj), h = hist.get(key), l = o.li, n = l.length; if (!n) return 0; if (!h) hist.set(key, h = { last: [], pos: 0, left: null });
    if (o.md === 1) { var c = l[h.pos % n]; h.pos = (h.pos + 1) % n; return c[0]; }
    if (n === 1) return l[0][0];
    var av = o.rm === 1 ? n : Math.min(o.av, n - 1), can = l.filter(function (e) { return h.last.indexOf(e[0]) < 0; });
    if (o.rm === 1 && !can.length) { h.last = h.last.slice(-1); can = l.filter(function (e) { return h.last.indexOf(e[0]) < 0; }); }
    if (!can.length) can = l;
    var w = 0, use = o.rb & 1; can.forEach(function (e) { w += use ? e[1] : 1; }); var r = Math.random() * w, k = can[can.length - 1];
    for (var j = 0; j < can.length; j++) { r -= use ? can[j][1] : 1; if (r < 0) { k = can[j]; break; } }
    h.last.push(k[0]); while (h.last.length > av) h.last.shift(); return k[0];
  }
  function ranseq(i, o, x, t, done) {
    if (!(o.rb & 8)) { var c = pick(i, o, x); if (c) play(c, x, t, done); else at(t, done); return; }
    var n = o.li.length, loop = o.loop[0], total = loop === 0 ? Infinity : n * loop, k = 0, live = 0, over = false; if (!n) { at(t, done); return; }
    var g = new Grp(x.grp), y = Object.assign({}, x, { grp: g }), step = Math.max(20, o.tr[0] + rnd(o.tr[1] || 0, o.tr[2] || 0)) / 1000;
    if (o.rb & 2) hist.delete(i + (o.rb & 16 ? '' : '/' + x.obj));
    function end(q) { if (over && !live) { if (g.up) g.up.kids.delete(g); done(q); } }
    function next(t) {
      if (g.stopped) return; if (k++ >= total) { over = true; end(t); return; }
      live++; var c = pick(i, o, x), began = t;
      play(c, y, t, function (q) { live--; if (o.tm === 5) end(q); else if (q - began < .004 && total === Infinity) at(q + .05, next); else next(o.tm === 3 ? q + step : q); });
      if (o.tm === 5) at(t + step, next);
    }
    next(t);
  }
  function switcher(i, o, x, t, done) {
    var g = new Grp(x.grp), cur = null, live = 0, w = null, val;
    function list() { val = switchOf(o.g, o.gt, x.obj); var l = o.sw[val]; if (!l || !l.length) l = o.sw[o.def]; return l || []; }
    function run(l, t) {
      cur = new Grp(g); var me = cur, y = Object.assign({}, x, { grp: cur }); live = l.length;
      if (!live) { if (!w) at(t, end); return; }
      l.forEach(function (c) { play(c, y, t, function (q) { if (me === cur && --live === 0) end(q); }); });
    }
    function end(q) { if (w) watchers.delete(w); if (g.up) g.up.kids.delete(g); if (!g.stopped) done(q); }
    if (o.cont && !x.note) { w = function () { if (g.stopped) { watchers.delete(w); return; } var was = val, old = cur; var l = list(); if (val === was) return; cur = null; old.stop(60); run(l, now()); }; watchers.add(w); }
    run(list(), t);
  }

  // ---- MIDI ---------------------------------------------------------------------------------------------------
  var midiC = new Map();
  function midi(mid) { // -> {ev:[seconds, type, key, vel, ch], ...}. Header: ticks per beat, tempo; then one track
    var m = midiC.get(mid); if (m) return m; var u = media.get(mid); if (!u || u.length < 8 || u[0] === 0x52) return null;
    var v = new DataView(u.buffer, u.byteOffset, u.byteLength), div = v.getUint16(0), bpm = v.getFloat32(2, true), p = 6, t = 0, st = 0, ev = [], k = 60 / bpm / div, on = {};
    function vl() { var x = 0, c; do { c = u[p++]; x = x << 7 | c & 127; } while (c & 128); return x; }
    while (p < u.length) {
      t += vl(); var c = u[p];
      if (c === 0xff) { var ty = u[p + 1]; p += 2; var n = vl(); p += n; if (ty === 0x2f) break; continue; }
      if (c & 128) { st = c; p++; } var hi = st >> 4, a = u[p], b = u[p + 1]; p += hi === 12 || hi === 13 ? 1 : 2;
      if (hi === 9 && b > 0) { var e = { t: t * k, key: a, vel: b, ch: st & 15, off: t * k + .5 }; ev.push(e); on[a + 128 * (st & 15)] = e; }
      else if (hi === 8 || hi === 9) { e = on[a + 128 * (st & 15)]; if (e) { e.off = t * k; delete on[a + 128 * (st & 15)]; } }
    }
    m = { ev: ev, len: t * k }; midiC.set(mid, m); return m;
  }
  function gather(i, key, vel, out, d) { // the media a note could use, for loading ahead
    var o = H[i], n = { key: key, vel: vel, ch: 0 }; if (!o || d > 8 || !accepts(o, n)) return;
    if (o.p && o.p[47]) key += o.p[47];
    if (o.t === 2) { if (o.s[0] === 0x40001) out.set(o.s[2], o.s[1]); return; }
    (o.t === 5 ? o.li.map(function (e) { return e[0]; }) : o.ch || []).forEach(function (c) { gather(c, key, vel, out, d + 1); });
  }

  // ---- music --------------------------------------------------------------------------------------------------
  var ENTRY = 43573010, EXIT = 1539036744, players = new Set(), calls = [], subHist = new Map();
  function entryOf(s) { for (var i = 0; i < s.mk.length; i++) if (s.mk[i][0] === ENTRY) return s.mk[i][1] / 1000; return 0; }
  function exitOf(s) { for (var i = 0; i < s.mk.length; i++) if (s.mk[i][0] === EXIT) return s.mk[i][1] / 1000; return s.dur / 1000; }
  function gridOf(path) { for (var i = path.length - 1; i >= 0; i--) if (H[path[i]].go) return H[path[i]].grid; return [1000, 0, 120, 4, 4]; }
  function decide(o) { // walk a music switch container's decision tree
    var T = o.tree, k = 0, n = T[0], d;
    for (d = 0; d < o.gs.length; d++) {
      var first = n[1] & 65535, cnt = n[1] >>> 16, v = switchOf(o.gs[d], o.gty[d], this_obj), any = null, hit = null;
      for (k = first; k < first + cnt; k++) { if (T[k][0] === v && v) hit = T[k]; if (T[k][0] === 0) any = T[k]; }
      n = hit || any; if (!n) return 0;
    }
    return n[1];
  }
  var this_obj = 0;
  function resolve(i, obj) { // the containers from i down to the playlist or segment that should be playing
    var path = [i], o = H[i], g = 0; this_obj = obj;
    while (o && o.t === 12 && g++ < 8) { var c = decide(o); if (!c || !H[c]) return path; path.push(c); o = H[c]; }
    return path;
  }
  function* walk(root) {
    var l = root.li, k = 0; function node() { var e = l[k++], n = { e: e, ch: [] }; if (!e[0]) for (var i = 0; i < e[2]; i++) if (k < l.length) n.ch.push(node()); return n; }
    if (!l.length) return; var tree = node();
    function* go(n) {
      var e = n.e, loop = e[4] === 0 ? Infinity : e[4] + (e[5] || e[6] ? Math.round(rnd(e[5], e[6])) : 0), c, i;
      if (e[0]) { for (i = 0; i < loop; i++) yield e[0]; return; }
      var ty = e[3], st = n.st || (n.st = { pos: 0, last: [] }); if (!n.ch.length) return;
      function rand() { var av = e[10] ? n.ch.length : Math.min(e[8], n.ch.length - 1), can = n.ch.filter(function (q) { return st.last.indexOf(q) < 0; }); if (!can.length) { st.last = st.last.slice(-1); can = n.ch.length > 1 ? n.ch.filter(function (q) { return st.last.indexOf(q) < 0; }) : n.ch; } var w = 0; can.forEach(function (q) { w += q.e[7]; }); var r = Math.random() * w, k = can[0]; for (var j = 0; j < can.length; j++) { r -= can[j].e[7]; if (r < 0) { k = can[j]; break; } } st.last.push(k); while (st.last.length > av) st.last.shift(); return k; }
      for (i = 0; i < loop; i++) {
        if (ty === 0) for (c = 0; c < n.ch.length; c++) yield* go(n.ch[c]);
        else if (ty === 1) { yield* go(n.ch[st.pos % n.ch.length]); st.pos++; }
        else if (ty === 2) for (c = 0; c < n.ch.length; c++) yield* go(rand());
        else yield* go(rand());
      }
    }
    yield* go(tree);
  }
  function rule(cid, src, dst) { // last matching transition rule wins
    var r = H[cid] && H[cid].ru || []; function m(l, p) { return l.some(function (x) { return x === -1 ? true : x === 0 ? !p.length : p.indexOf(x >>> 0) >= 0; }); }
    for (var i = r.length - 1; i >= 0; i--) if (m(r[i][0], src) && m(r[i][1], dst)) return r[i];
    return [[-1], [-1], [0, 4, 0, 7, 0, 255], [0, 4, 0, 0, 0, 0, 255, 0], null];
  }
  function Music(P, root, x, t, done) {
    this.P = P; this.root = root; this.x = x; this.done = done; this.segs = []; this.next = null; this.path = null; this.it = null; this.startAt = t; players.add(this);
    this.grp = new Grp(x.grp); var me = this; var st = this.grp.stop; this.grp.stop = function (ms, t) { st.call(this, ms, t); me.segs.forEach(function (s) { s.g.gain.cancelScheduledValues(now()); s.g.gain.setTargetAtTime(0, now(), Math.max(.005, (ms || 0) / 3000)); }); players.delete(me); };
  }
  Music.prototype.fresh = function (path) { var l = path[path.length - 1], o = H[l]; return o.t === 13 ? walk(o) : o.t === 10 ? [l][Symbol.iterator]() : [][Symbol.iterator](); };
  Music.prototype.take = function (path, it) { for (var g = 0; g < 50; g++) { var n = it.next(); if (n.done) return null; if (H[n.value]) return { id: n.value, path: path[path.length - 1] === n.value ? path : path.concat(n.value) }; } return null; };
  Music.prototype.begin = function (seg, tE, r) { // seg's entry cue sounds at tE
    var s = H[seg.id], d = r ? r[3] : null, S = new Segment(this, seg, s, tE, d && d[0] > 0 ? [tE + d[2] / 1000, d[0] / 1000] : null, !d || d[6]); this.segs.push(S); stats.segs++; return S;
  };
  Music.prototype.tick = function (t) {
    var me = this, cur = this.segs[this.segs.length - 1], p;
    if (!cur) { // nothing playing: start if there is something to play
      if (t < this.startAt - LOOK) return; if (ctx.state !== 'running') return;
      if (this.check || !this.path) { this.check = false; p = resolve(this.root, this.x.obj); this.path = p; this.it = this.fresh(p); this.dry = false; }
      if (this.dry) return; var n = this.take(this.path, this.it);
      if (!n) { this.dry = true; if (H[this.root].t !== 12) this.finish(); return; }
      this.begin(n, Math.max(this.startAt, t + .35), null).pre(); return;
    }
    if (this.check) {
      this.check = false; p = resolve(this.root, this.x.obj);
      if (p.join() !== this.path.join()) {
        var k = 0; while (p[k] === this.path[k] && p[k]) k++; var was = this.path; this.path = p; this.it = this.fresh(p); this.dry = false;
        if (this.trans) { this.trans = null; }
        if (cur.tE > t + .12 && !cur.first) { cur.kill(0); this.segs.pop(); cur = this.segs[this.segs.length - 1]; if (cur) { cur.cut = null; cur.nexted = false; } else return this.tick(t); }
        var r = rule(p[Math.max(0, k - 1)], cur.path.slice(k), p.slice(k)); this.trans = { r: r, t: cur.sync(r[2][3], t + .06, r[2][4]) };
      }
    }
    var T = this.trans, nx;
    if (T) {
      if (t > T.t - .6) {
        this.trans = null; nx = this.take(this.path, this.it); var r2 = T.r[2], tS = Math.max(T.t, t + .02);
        cur.end(tS + r2[2] / 1000, r2[0] / 1000, r2[3] === 7 && r2[5]);
        if (T.r[4] && H[T.r[4][0]]) { var ts = { id: T.r[4][0], path: this.path.concat(T.r[4][0]) }, S = this.begin(ts, tS, null); S.nexted = true; if (nx) { S.end(S.tX, 0, true); this.begin(nx, S.tX, T.r); } }
        else if (nx) this.begin(nx, T.r[3][5] === 1 ? tS : tS, T.r); else this.dry = true;
      }
    } else if (!cur.nexted && t > cur.tX - 1.2) {
      cur.nexted = true; nx = this.take(this.path, this.it);
      if (nx) { var pl = this.path[this.path.length - 1], q = rule(pl, [cur.id], [nx.id]); if (q[2][3] !== 7) q = [q[0], q[1], [0, 4, 0, 7, 0, 255], [0, 4, 0, 0, 0, 0, 255, 0], null]; cur.end(cur.tX, q[2][0] / 1000, q[2][5]); this.begin(nx, cur.tX, q); }
      else { this.dry = true; }
    }
    this.segs.forEach(function (s) { s.tick(t); });
    this.segs = this.segs.filter(function (s) { return !s.over(t); });
    if (!this.segs.length && this.dry && H[this.root].t !== 12) this.finish();
  };
  Music.prototype.finish = function () { players.delete(this); if (this.grp.up) this.grp.up.kids.delete(this.grp); if (!this.grp.stopped) this.done(now()); };
  Music.prototype.sting = function (trig) {
    var cur = this.segs[this.segs.length - 1]; if (!cur) return; var hit = null; cur.path.concat([]).reverse().some(function (n) { return (H[n].sti || []).some(function (s) { if (s[0] === trig) { hit = s; return true; } }); });
    if (!hit || !H[hit[1]]) return; var S = new Segment(this, { id: hit[1], path: [hit[1]] }, H[hit[1]], cur.sync([0, 1, 2, 3, 4, 5, 6, 7][hit[2]] || 0, now() + .05, 0), null, true); S.nexted = true; this.segs.unshift(S);
  };

  function Segment(M, seg, s, tE, fade, pre) {
    this.M = M; this.id = seg.id; this.path = seg.path; this.s = s; this.en = entryOf(s); this.ex = Math.max(this.en + .01, exitOf(s)); this.tE = tE; this.t0 = tE - this.en; this.tX = this.t0 + this.ex; this.tEnd = this.t0 + s.dur / 1000;
    this.from = pre ? 0 : this.en; this.fade = fade; this.cut = null; this.grid = gridOf(seg.path); this.beat = 60 / this.grid[2] * 4 / this.grid[4]; this.g = ctx.createGain(); this.g.connect(M.P.out); this.grp = new Grp(M.grp); this.q = []; this.tracks = []; this.nb = 0; this.mk = s.mk.slice(); this.on = [];
    if (fade) { this.g.gain.setValueAtTime(0, Math.max(0, fade[0])); this.g.gain.linearRampToValueAtTime(1, fade[0] + fade[1]); }
    var me = this; (s.ch || []).forEach(function (i) { var o = H[i]; if (o && o.t === 11 && o.cl.length) me.tracks.push(me.track(i, o)); });
  }
  Segment.prototype.track = function (i, o) {
    var me = this, T = { id: i, o: o, sub: 0, tgt: 0, clips: [] };
    if (o.tt === 1) T.sub = Math.floor(Math.random() * o.ns); else if (o.tt === 2) { T.sub = (subHist.get(i) || 0) % o.ns; subHist.set(i, T.sub + 1); } else if (o.tt === 3) T.sub = this.which(o);
    var x = i; while (x && H[x] && !T.tgt) { T.tgt = P(H[x], 56, 0); x = H[x].up; }
    o.cl.forEach(function (c, ci) {
      var src = null; o.src.forEach(function (s) { if (s[2] === c[1]) src = s; }); if (!src) return; if (o.tt !== 3 && c[0] !== T.sub) return;
      var a = (c[2] + c[3]) / 1000, b = (c[2] + c[5] + c[4]) / 1000, C = { sub: c[0], src: src, at: c[2] / 1000, a: a, b: b, len: c[5] / 1000, auto: o.auto.filter(function (e) { return e[0] === ci; }) }; T.clips.push(C);
      if (src[0] === 0x100001) {
        var m = midi(src[2]); if (!m) { stats.missing[src[2]] = 'midi'; return; } if (C.len < .01) return;
        for (var rep = Math.floor((a - C.at) / C.len); C.at + rep * C.len < b && rep < 500; rep++) m.ev.forEach(function (e) {
          var q = C.at + rep * C.len + e.t; if (q < a - .002 || q >= b || q < me.from - .002) return;
          me.q.push({ t: me.t0 + q, off: me.t0 + Math.min(b, C.at + rep * C.len + e.off), key: e.key, vel: e.vel, ch: e.ch, T: T, sub: C.sub });
        });
      }
    });
    this.q.sort(function (x, y) { return x.t - y.t; }); return T;
  };
  Segment.prototype.which = function (o) { var v = switchOf(o.sw[1], o.sw[0], this.M.x.obj), k = o.sw[3].indexOf(v); if (k < 0) k = o.sw[3].indexOf(o.sw[2]); return k; };
  Segment.prototype.pre = function () { // load what this segment needs
    if (this.loaded) return; this.loaded = true; var need = new Map(), seen = {}, me = this;
    this.q.forEach(function (n) { var k = n.T.tgt + '/' + n.key + '/' + (n.vel >> 3); if (!seen[k]) { seen[k] = 1; gather(n.T.tgt, n.key, n.vel, need, 0); } });
    this.tracks.forEach(function (T) { T.clips.forEach(function (c) { if (c.src[0] === 0x40001) need.set(c.src[2], c.src[1]); }); });
    var left = need.size; this.wait = left > 0; if (!left) return; need.forEach(function (st, m) { getBuf(m, st, function () { if (--left === 0) me.wait = false; }); });
  };
  Segment.prototype.shift = function (d) { ['tE', 't0', 'tX', 'tEnd'].forEach(function (k) { this[k] += d; }, this); this.q.forEach(function (n) { n.t += d; n.off += d; }); };
  Segment.prototype.sync = function (type, t, cue) {
    var g = this.grid, u = 0, me = this, best = null; if (type === 0) return t;
    if (type === 1) u = g[0] / 1000; if (type === 2) u = this.beat * g[3]; if (type === 3) u = this.beat;
    if (u > 0) { var n = this.tE + Math.ceil((t - this.tE) / u - .001) * u; return Math.min(Math.max(n, t), Math.max(this.tX, t)); }
    if (type === 4 || type === 5) this.s.mk.forEach(function (m) { if (type === 5 && (m[0] === ENTRY || m[0] === EXIT)) return; if (cue && fnv(m[2]) !== cue) return; var q = me.t0 + m[1] / 1000; if (q >= t && (best === null || q < best)) best = q; });
    if (type === 6 && this.tE >= t) best = this.tE;
    return best !== null ? best : Math.max(this.tX, t);
  };
  Segment.prototype.end = function (t, fade, post) {
    if (fade > .001) { this.fo = [t, fade]; this.cut = t + fade; } else this.cut = post ? this.tEnd : t;
    var c = this.cut, me = this; if (this.fo) { var g = this.g.gain; at(this.fo[0], function (q) { g.cancelScheduledValues(q); g.setValueAtTime(g.value, q); g.linearRampToValueAtTime(0, q + fade); }); }
    if (c < this.tEnd - .001) at(c, function (q) { me.grp.stop(15, q); });
  };
  Segment.prototype.kill = function () { this.grp.stop(5); this.g.disconnect(); };
  Segment.prototype.over = function (t) { var e = this.cut === null ? this.tEnd : this.cut; if (t < e + .1) return false; if (!this.grp.stopped && this.grp.kids.size && t < e + 6) return false; this.grp.stop(30); var g = this.g; setTimeout(function () { g.disconnect(); }, 300); return true; };
  Segment.prototype.tick = function (t) {
    var me = this; this.pre();
    if (this.wait && !this.first && t > this.tE - this.en - .1 && (this.waited = (this.waited || 0)) < 2.5 && this.M.segs.length === 1) { this.shift(.05); this.waited += .05; return; }
    if (this.tE - this.en + this.from > t + LOOK && this.tE > t + LOOK) return; this.first = true; var lim = t + LOOK, stopAt = this.cut === null ? this.tEnd : this.cut;
    while (this.q.length && this.q[0].t <= lim) {
      var n = this.q.shift(); if (n.t < t - .15 || n.t >= stopAt || this.grp.stopped) continue; if (n.T.o.tt === 3 && n.sub !== this.which(n.T.o)) continue;
      var note = { key: n.key, vel: n.vel, ch: n.ch, vs: [] }, x = { P: this.M.P, obj: this.M.x.obj, note: note, grp: this.grp, mods: [], root: note }; stats.notes++;
      (function (note, n) { play(n.T.tgt, x, n.t, function () { }); me.on.push({ off: n.off, note: note }); })(note, n);
    }
    this.on = this.on.filter(function (n) { if (n.off > lim) return true; n.note.off = n.off; n.note.vs.forEach(function (v) { noteOff(v, n.off); }); return false; });
    this.tracks.forEach(function (T) {
      var sub = T.o.tt === 3 ? me.which(T.o) : T.sub;
      if (T.o.tt === 3 && T.cur !== undefined && T.cur !== sub) { var ms = T.o.swt ? T.o.swt[0] : 0; T.clips.forEach(function (c) { if (c.grp) { c.grp.stop(Math.max(30, ms)); c.grp = null; c.on = false; c.redo = true; } }); }
      T.cur = sub;
      T.clips.forEach(function (c) {
        if (c.on || c.src[0] !== 0x40001 || c.sub !== sub) return; var a = Math.max(c.a, me.from), ts = me.t0 + a, te = me.t0 + c.b; if (te <= a + me.t0) { c.on = true; return; }
        if (ts > lim) return; c.on = true; if (te < t + .02 || ts >= stopAt) return; if (ts < t) { a += t - ts; ts = t; }
        c.grp = new Grp(me.grp); var x = { P: me.M.P, obj: me.M.x.obj, grp: c.grp, mods: [], root: c }, off = a - c.at, loop = c.b - c.at > c.len + .02; if (off < 0) off += c.len * Math.ceil(-off / c.len);
        var clipG = me.g, fi = null; c.auto.forEach(function (z) {
          if (z[1] !== 3 && z[1] !== 4 && z[1] !== 0) return; var gn = ctx.createGain(); gn.connect(clipG); clipG = gn; var pts = z[2], cs = me.t0 + c.a; gn.gain.setValueAtTime(val(ts - cs), ts);
          function val(q) { var y = curve(pts, q); return z[1] === 0 ? lin(y) : Math.max(0, y); }
          pts.forEach(function (p, i) { if (!i) return; var A = pts[i - 1], n = p[2] === 9 && A[2] === 9 ? 1 : 5; for (var j = 1; j <= n; j++) { var q = A[0] + (p[0] - A[0]) * j / n; if (cs + q > ts) gn.gain.linearRampToValueAtTime(val(Math.min(q, p[0]) - (j === n && i < pts.length - 1 ? 0 : 0)), cs + q); } });
        });
        voice(T.id, c.src, x, ts, function () { }, { music: true, offset: off, loop: loop, until: te, out: clipG, fadeIn: c.redo && T.o.swt ? [ts, Math.max(.03, T.o.swt[5] / 1000)] : fi });
      });
    });
    // beats, bars and cues for the game
    if (this === this.M.segs[this.M.segs.length - 1] || this.cut !== null) {
      var fl = this.M.P.flags;
      while (this.tE + this.nb * this.beat <= t && this.tE + this.nb * this.beat < Math.min(this.tX, stopAt) - .01) { if (fl & 0x200 && this.nb % this.grid[3] === 0) this.call(0x200, ''); if (fl & 0x100) this.call(0x100, ''); this.nb++; }
      while (this.mk.length && this.t0 + this.mk[0][1] / 1000 <= t) { var m = this.mk.shift(); if (fl & 0x2000 && m[2] && m[0] !== ENTRY && m[0] !== EXIT && this.t0 + m[1] / 1000 < stopAt + .01) this.call(0x2000, m[2]); }
    }
  };
  Segment.prototype.call = function (type, name) { if (calls.length < 200) calls.push({ pid: this.M.P.inst.pid, type: type, beat: this.beat, bar: this.beat * this.grid[3], cue: name }); };

  // ---- events -------------------------------------------------------------------------------------------------
  var pids = 1, insts = new Map(), plays = new Set();
  function off(n) { var o = offs.get(n); if (!o) offs.set(n, o = { dB: { v: 0 }, pit: { v: 0 }, lp: { v: 0 }, mute: false }); return o; }
  function glide(o, to, ms) { if (ms > 0) { o.to = to; o.rate = Math.abs(to - o.v) * 1000 / ms; } else { o.v = to; o.rate = 0; } }
  function act(a, inst, obj, t) {
    var k = a.a >> 8, lo = a.a & 255, d = Math.max(0, pr(a, 15, 0)) / 1000, ms = Math.max(0, pr(a, 16, 0)), all = lo === 2 || lo === 4;
    if (a.p && a.p[17] !== undefined && Math.random() * 100 >= a.p[17]) return;
    if (d > 0) { inst.open++; at(t + d, function (q) { inst.open--; run(q); check(inst); }); } else run(t);
    function run(t) {
      if (inst.dead) return;
      switch (k) {
        case 4: startPlay(a.to, inst, obj, t, ms); break;
        case 1: stopAct(a, obj, all, lo >= 4, function (g) { g.stop(ms, t); }); break;
        case 2: case 3: plays.forEach(function (p) { if ((all || p.obj === obj) && (lo >= 4 || p.chain.has(a.to))) p.paused = k === 2; }); break;
        case 0x21: if (H[a.to]) H[a.to].ac.forEach(function (i) { act(H[i], inst, obj, t); }); break;
        case 0x12: setState(a.set[0], a.set[1]); break;
        case 0x19: setSwitch(a.set[0], a.set[1], obj); break;
        case 0x13: var v = a.val[1] + (a.val[2] || a.val[3] ? rnd(a.val[2], a.val[3]) : 0), who = lo === 3 ? obj : 0; setR(a.to, a.val[0] === 2 ? getR(a.to, who) + v : v, who, ms); break;
        case 0x14: if (lo === 3 && rtObj.get(obj)) rtObj.get(obj).delete(a.to); else rt.delete(a.to); recheck(); break;
        case 6: off(a.to).mute = true; break; case 7: off(a.to).mute = false; break;
        case 0xa: case 0xc: glide(off(a.to).dB, a.val[0] === 2 ? off(a.to).dB.v + a.val[1] : a.val[1], ms); break; case 0xb: case 0xd: glide(off(a.to).dB, 0, ms); break;
        case 8: glide(off(a.to).pit, a.val[0] === 2 ? off(a.to).pit.v + a.val[1] : a.val[1], ms); break; case 9: glide(off(a.to).pit, 0, ms); break;
        case 0xe: glide(off(a.to).lp, a.val[1], ms); break; case 0xf: glide(off(a.to).lp, 0, ms); break;
        case 0x1c: voices.forEach(function (v) { if (v.c.all.has(a.to) && v.src.loop) v.src.loop = false; }); break;
        case 0x1d: players.forEach(function (m) { m.sting(a.to); }); break;
        case 0x22: hist.forEach(function (_, h) { if (h === '' + a.to || h.indexOf(a.to + '/') === 0) hist.delete(h); }); break;
      }
    }
  }
  function stopAct(a, obj, all, every, f) {
    var not = (a.exc || []).map(function (e) { return e[0]; }); function spared(c) { return not.some(function (e) { return c.has(e); }); }
    plays.forEach(function (p) {
      if (!all && p.obj !== obj) return; if (spared(p.chain)) return;
      if (every || p.chain.has(a.to)) { f(p.grp); p.over(); } else p.grp.each(function (v) { if (v.c && v.c.all.has(a.to) && !spared(v.c.all)) { f(v); if (v.done) { var d = v.done; v.done = null; d(now()); } } });
    });
  }
  function startPlay(target, inst, obj, t, ms) {
    var o = H[target]; if (!o) return; var out = ctx.createGain(); out.connect(master);
    var p = { inst: inst, obj: obj, target: target, chain: chain(target).all, out: out, grp: new Grp(null), paused: false, flags: inst.flags, fadeIn: ms > 0 ? [t, ms / 1000] : null }, x = { P: p, obj: obj, note: null, grp: p.grp, mods: [], root: p }, over = false;
    inst.open++; plays.add(p); p.over = function () { if (over) return; over = true; plays.delete(p); inst.open--; setTimeout(function () { out.disconnect(); }, 4000 + ms); check(inst); };
    if (o.t >= 10 && o.t <= 13) new Music(p, target, x, t, p.over); else play(target, x, t, p.over);
  }
  function check(inst) { if (inst.open <= 0 && !inst.dead && !inst.busy) { inst.dead = true; insts.delete(inst.pid); if (inst.flags & 1) calls.push({ pid: inst.pid, type: 1, beat: 0, bar: 0, cue: '' }); } }
  function post(e, obj, flags) {
    e = id(e); if (!H) { waiting.push(function () { post(e, obj, flags); }); return pids++; }
    var o = H[e]; if (!o || o.t !== 4) return 0; stats.posted++; if (api.log) console.log('[PvzAudio] event', e, obj);
    var inst = { pid: pids++, open: 0, flags: flags || 0, ev: e, dead: false, busy: true }; insts.set(inst.pid, inst); var t = now() + .01;
    o.ac.forEach(function (i) { try { act(H[i], inst, obj, t); } catch (x) { err(x); } }); inst.busy = false; check(inst); return inst.pid;
  }

  // ---- the clock ----------------------------------------------------------------------------------------------
  var lastT = 0;
  function tick() {
    if (!H || !ctx || ctx.state !== 'running') return; var t = now(), dt = Math.min(.5, t - lastT); lastT = t;
    try {
      for (var i = 0; i < timers.length; i++) if (timers[i].t <= t + .06) { var e = timers[i]; timers.splice(i--, 1); try { e.f(Math.max(e.t, t)); } catch (x) { err(x); } }
      slews.forEach(function (s, k) { var v = s.m.get(s.i), d = s.rate * dt; if (Math.abs(s.to - v) <= d) { s.m.set(s.i, s.to); slews.delete(k); dirty = true; } else s.m.set(s.i, v + (s.to > v ? d : -d)); });
      offs.forEach(function (o) { [o.dB, o.pit, o.lp].forEach(function (q) { if (q.rate) { var d = q.rate * dt; if (Math.abs(q.to - q.v) <= d) { q.v = q.to; q.rate = 0; } else q.v += q.to > q.v ? d : -d; } }); });
      if (dirty) { dirty = false; Array.from(watchers).forEach(function (w) { w(); }); players.forEach(function (m) { m.check = true; }); }
      // ducking: a bus with something playing pushes other buses down
      var want = new Map(); duckers.forEach(function (b) { var l = byNode.get(b.id), on = false; if (l) l.forEach(function (v) { if (!v.ending) on = true; }); b.duck.forEach(function (d) { var w = want.get(d[0]) || { v: 0, dn: 100, up: 300 }; if (on && d[1] < w.v) { w.v = d[1]; w.dn = d[2]; } w.up = Math.max(w.up, d[3]); want.set(d[0], w); }); });
      want.forEach(function (w, b) { var c = duckLvl.get(b) || { v: 0, low: -6 }; if (w.v < 0) c.low = w.v; var r = dt * Math.abs(c.low) * 1000 / (w.v < c.v ? Math.max(20, w.dn) : w.up); c.v = Math.abs(w.v - c.v) <= r ? w.v : c.v + (w.v > c.v ? r : -r); duckLvl.set(b, c); });
      voices.forEach(function (v) { if (!v.ending) apply(v, false); });
      players.forEach(function (m) { m.tick(t); });
    } catch (x) { err(x); }
  }
  function unlock() { if (ctx && ctx.state === 'suspended' && !api.paused && !document.hidden) ctx.resume(); }

  var api = window.PvzAudio = {
    stats: stats, log: false, paused: false, hash: fnv,
    init: function (url) {
      if (ctx) return; base = url; var AC = window.AudioContext || window.webkitAudioContext; if (!AC) return;
      try { ctx = new AC({ sampleRate: RATE, latencyHint: 'interactive' }); } catch (x) { ctx = new AC(); } RATE = ctx.sampleRate;
      master = ctx.createGain(); master.gain.value = .8; var c = ctx.createDynamicsCompressor(); c.threshold.value = -4; c.knee.value = 4; c.ratio.value = 16; c.attack.value = .002; c.release.value = .15; master.connect(c); c.connect(ctx.destination); api.ctx = ctx; api.out = c;
      ['pointerdown', 'pointerup', 'touchend', 'keydown'].forEach(function (e) { window.addEventListener(e, unlock, true); });
      document.addEventListener('visibilitychange', function () { if (document.hidden) ctx.suspend(); else unlock(); });
      setInterval(tick, 25);
      api.loading = Promise.all([fetch(url + 'audio.json').then(function (r) { return r.json(); }), fetch(url + 'codebooks.bin').then(function (r) { return r.arrayBuffer(); }), fetch(url + 'sfx.json').then(function (r) { return r.json(); })]).then(function (r) {
        SFX = r[2];
        PvzWem.setCodebooks(r[1]); STMG = r[0].stmg; var h = r[0]; delete h.stmg;
        for (var k in h) { var o = h[k]; if (o.t === 1) o.p = o.p || {}; if ((o.t === 8 || o.t === 18) && o.duck) { o.id = +k; duckers.push(o); } }
        H = h; ready = true; waiting.forEach(function (f) { try { f(); } catch (x) { err(x); } }); waiting = [];
      }).catch(function (x) { err(x); });
    },
    ready: function () { return ready; }, loadBank: loadBank, unloadBank: unloadBank, post: post,
    setState: function (g, v) { g = id(g); v = id(v); if (H) setState(g, v); else waiting.push(function () { setState(g, v); }); },
    setSwitch: function (g, v, o) { g = id(g); v = id(v); if (H) setSwitch(g, v, o); else waiting.push(function () { setSwitch(g, v, o); }); },
    setRtpc: function (i, v, o) { i = id(i); if (H) setR(i, v, o, 0); else waiting.push(function () { setR(i, v, o, 0); }); },
    getRtpc: function (i, o) { return H ? getR(id(i), o) : 0; },
    stopAll: function (o) { plays.forEach(function (p) { if (!o || p.obj === o) { p.grp.stop(30); p.over(); } }); },
    stopPlaying: function (pid, ms) { plays.forEach(function (p) { if (p.inst.pid === pid) { p.grp.stop(ms || 10); p.over(); } }); },
    forget: function (o) { rtObj.delete(o); switches.delete(o); },
    suspend: function () { api.paused = true; if (ctx) ctx.suspend(); }, resume: function () { api.paused = false; unlock(); },
    poll: function () { return calls.shift(); },
    debug: function () { var m = []; players.forEach(function (p) { m.push({ path: p.path, segs: p.segs.map(function (s) { return [s.id, +(now() - s.t0).toFixed(2), s.q.length]; }) }); }); return { state: ctx && ctx.state, t: ctx && now(), voices: voices.size, plays: plays.size, timers: timers.length, buffers: buffers.size, MB: Math.round(bufBytes / 1e6), music: m, stats: stats, top: Array.from(voices).slice(0, 12).map(function (v) { return [v.id, +v.dB.toFixed(1), Math.round(v.pit)]; }) }; },
    reset: function () { api.stopAll(); players.clear(); states.clear(); rt.clear(); rtObj.clear(); switches.clear(); offs.clear(); hist.clear(); duckLvl.clear(); subHist.clear(); timers.length = 0; }, // for tests
    H: function () { return H; }
  };
})();
