// ==UserScript==
// @name         AgarPilot
// @namespace    local
// @version      1.1
// @description  Agar.io autopilot: chase smaller cells, flee bigger ones, avoid viruses
// @match        *://agar.io/*
// @grant        none
// @run-at       document-start
// ==/UserScript==

(function () {
  'use strict';
  if (window.__agarPilot) return;
  window.__agarPilot = true;

  const EAT_RATIO = 1.15;
  const PREY_RATIO = 1.3;
  const SEND_MS = 50;
  const CELL_STALE_MS = 15000;

  let enabled = true;
  let cells = new Map();
  let owned = new Set();
  let world = { w: 0, h: 0, minX: 0, maxX: 0, minY: 0, maxY: 0 };
  let lastAim = { x: 0, y: 0 };
  let status = 'starting';
  let threatCount = 0;
  let preyCount = 0;
  let wander = { x: 0, y: 0, at: 0 };
  let activeSocket = null;

  const probe = { opcodes: {}, samples: {}, parseErrors: 0, lastError: '', total: 0 };

  function notePacket(dv) {
    if (dv.byteLength < 1) return;
    const op = dv.getUint8(0);
    probe.total++;
    probe.opcodes[op] = (probe.opcodes[op] || 0) + 1;
    if (!probe.samples[op]) {
      const n = Math.min(dv.byteLength, 32);
      const bytes = [];
      for (let i = 0; i < n; i++) bytes.push(dv.getUint8(i).toString(16).padStart(2, '0'));
      probe.samples[op] = 'len=' + dv.byteLength + ' ' + bytes.join(' ');
      console.log('[AgarPilot] first packet op=' + op + ': ' + probe.samples[op]);
    }
  }

  function now() { return Date.now(); }

  function myCells() {
    const list = [];
    for (const c of cells.values()) if (owned.has(c.id) && c.size > 0) list.push(c);
    return list;
  }

  function ensureWorld(mine) {
    if (world.w > 0) return;
    let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
    for (const c of cells.values()) {
      if (c.size < 40) continue;
      if (c.x - c.size < minX) minX = c.x - c.size;
      if (c.x + c.size > maxX) maxX = c.x + c.size;
      if (c.y - c.size < minY) minY = c.y - c.size;
      if (c.y + c.size > maxY) maxY = c.y + c.size;
    }
    if (mine.length) {
      for (const c of mine) {
        if (c.x - c.size < minX) minX = c.x - c.size;
        if (c.x + c.size > maxX) maxX = c.x + c.size;
        if (c.y - c.size < minY) minY = c.y - c.size;
        if (c.y + c.size > maxY) maxY = c.y + c.size;
      }
    }
    if (minX < Infinity && maxX - minX > 400) {
      world.minX = minX; world.maxX = maxX;
      world.minY = minY; world.maxY = maxY;
      world.w = maxX - minX;
      world.h = maxY - minY;
    }
  }

  function parseName(dv, o, end) {
    let s = '';
    while (o < end && dv.getUint8(o) !== 0) {
      s += String.fromCharCode(dv.getUint8(o));
      o++;
    }
    return { name: s, next: o + 1 };
  }

  function parseUpdate(dv, o, end, idBytes) {
    const out = [];
    while (o + idBytes + 1 <= end) {
      const id = idBytes === 2 ? dv.getUint16(o) : dv.getUint32(o);
      o += idBytes;
      const flags = dv.getUint8(o); o += 1;
      if (o + 12 > end) break;
      const x = dv.getFloat32(o);
      const y = dv.getFloat32(o + 4);
      const size = dv.getFloat32(o + 8);
      o += 12;
      if (flags & 1) {
        if (flags & 4) { if (o + 3 <= end) o += 3; }
        if (flags & 8) {
          while (o < end && dv.getUint8(o) !== 0) o++;
          o++;
        }
      }
      out.push({ id, x, y, size, own: !!(flags & 2), virus: !!(flags & 0x10) });
      if (o > end) break;
    }
    return out;
  }

  function applyUpdate(list) {
    const t = now();
    for (const c of list) {
      const prev = cells.get(c.id);
      cells.set(c.id, {
        id: c.id, x: c.x, y: c.y, size: c.size,
        virus: c.virus, seen: t,
        own: c.own || (prev && prev.own) || owned.has(c.id)
      });
      if (c.own) owned.add(c.id);
    }
  }

  function parsePacket(dv) {
    const end = dv.byteLength;
    if (end < 1) return;
    const t = dv.getUint8(0);
    if (t === 0x20 || t === 0x21) {
      applyUpdate(parseUpdate(dv, 1, end, t === 0x20 ? 2 : 4));
    } else if (t === 0x02 && end >= 3) {
      const count = dv.getUint16(1);
      const per = count > 0 && (end - 3) >= count * 4 && (end - 3) % count === 0 ? 4
        : count > 0 && (end - 3) >= count * 2 ? 2 : 4;
      let o = 3;
      for (let i = 0; i < count && o + per <= end; i++, o += per) {
        const id = per === 2 ? dv.getUint16(o) : dv.getUint32(o);
        cells.delete(id);
        owned.delete(id);
      }
    } else if (t === 0x11 && end >= 3) {
      const count = dv.getUint16(1);
      const per = count > 0 ? Math.floor((end - 3) / count) : 0;
      let o = 3;
      if (per >= 12) {
        for (let i = 0; i < count && o + per <= end; i++, o += per) {
          const id = dv.getUint32(o);
          const prev = cells.get(id);
          if (!prev) continue;
          prev.x = dv.getFloat32(o + 4);
          prev.y = dv.getFloat32(o + 8);
          if (per >= 16) prev.size = dv.getFloat32(o + 12);
          prev.seen = now();
        }
      }
    } else if (t === 0x03 && end >= 5) {
      owned.add(dv.getUint32(1));
    } else if (t === 0x22 && end >= 5) {
      const count = dv.getUint32(1);
      const next = new Set();
      let o = 5;
      for (let i = 0; i < count && o + 4 <= end; i++, o += 4) {
        const id = dv.getUint32(o);
        next.add(id);
        owned.add(id);
      }
      if (count > 0 && next.size === count) {
        for (const id of owned) if (!next.has(id) && cells.has(id)) cells.get(id).own = false;
      }
    } else if (t === 0x23 && end >= 5) {
      const count = dv.getUint16(1);
      let o = 3;
      for (let i = 0; i < count && o + 2 <= end; i++, o += 2) {
        owned.add(dv.getUint16(o));
      }
    } else if (t === 0x64 && end >= 5) {
      world.w = dv.getUint16(1);
      world.h = dv.getUint16(3);
      world.minX = 0; world.minY = 0;
      world.maxX = world.w; world.maxY = world.h;
    } else if (t === 0xFF && end >= 3 && dv.getUint8(1) === 0x01) {
      try {
        let o = 2;
        const a = parseName(dv, o, end); o = a.next;
        const b = parseName(dv, o, end); o = b.next;
        if (o + 5 <= end) {
          o += 1;
          const w = dv.getUint16(o);
          const h = dv.getUint16(o + 2);
          if (w > 400 && h > 400 && w < 30000 && h < 30000) {
            world.w = w; world.h = h;
            world.minX = 0; world.minY = 0;
            world.maxX = w; world.maxY = h;
          }
        }
      } catch (_) {}
    }
  }

  function threatPathBlocked(fromX, fromY, toX, toY, myMax) {
    for (const c of cells.values()) {
      if (owned.has(c.id) || c.virus || c.size < myMax * EAT_RATIO) continue;
      const abx = toX - fromX, aby = toY - fromY;
      const len2 = abx * abx + aby * aby;
      let t = len2 > 0 ? ((c.x - fromX) * abx + (c.y - fromY) * aby) / len2 : 0;
      t = Math.max(0, Math.min(1, t));
      const px = fromX + abx * t, py = fromY + aby * t;
      const d = Math.hypot(c.x - px, c.y - py);
      if (d < c.size * 1.5 + myMax) return true;
    }
    return false;
  }

  function computeAim() {
    const mine = myCells();
    if (!mine.length) return null;
    ensureWorld(mine);

    let mx = 0, my = 0, area = 0, maxSize = 0, biggest = mine[0];
    for (const c of mine) {
      const a = c.size * c.size;
      mx += c.x * a; my += c.y * a; area += a;
      if (c.size > maxSize) { maxSize = c.size; biggest = c; }
    }
    mx /= area; my /= area;

    let vx = 0, vy = 0;
    threats = 0; prey = 0;
    let bestPrey = null, bestPreyScore = 0;

    for (const c of cells.values()) {
      if (owned.has(c.id) || c.size <= 0) continue;
      const dx = c.x - biggest.x, dy = c.y - biggest.y;
      const d = Math.max(1, Math.hypot(dx, dy));
      if (d > 3000 + c.size) continue;

      if (c.virus) {
        if (maxSize > c.size * 1.1 && d < c.size * 5) {
          const w = 900000 / (d * d + 1000);
          vx -= dx / d * w; vy -= dy / d * w;
        }
        continue;
      }
      if (c.size > maxSize * EAT_RATIO) {
        threats++;
        const w = c.size * c.size / (d * d + 1000);
        vx -= dx / d * w * 2.2; vy -= dy / d * w * 2.2;
        continue;
      }
      if (maxSize > c.size * PREY_RATIO) {
        prey++;
        if (!threatPathBlocked(biggest.x, biggest.y, c.x, c.y, maxSize)) {
          const score = c.size / d;
          if (score > bestPreyScore) { bestPreyScore = score; bestPrey = c; }
        }
      }
    }
    threatCount = threats; preyCount = prey;

    if (bestPrey) {
      const dx = bestPrey.x - biggest.x, dy = bestPrey.y - biggest.y;
      const d = Math.max(1, Math.hypot(dx, dy));
      const w = 1 + Math.min(3, bestPrey.size / 200);
      vx += dx / d * w * 60; vy += dy / d * w * 60;
    }

    const threatMag = Math.hypot(vx, vy);
    if (threatMag < 0.5) {
      const t = now();
      if (t > wander.at || Math.hypot(wander.x - biggest.x, wander.y - biggest.y) < 200) {
        const spanX = world.maxX > world.minX ? world.maxX - world.minX : 1600;
        const spanY = world.maxY > world.minY ? world.maxY - world.minY : 1600;
        const baseX = world.maxX > world.minX ? world.minX : biggest.x - 800;
        const baseY = world.maxY > world.minY ? world.minY : biggest.y - 800;
        wander = {
          x: baseX + spanX * (0.15 + Math.random() * 0.7),
          y: baseY + spanY * (0.15 + Math.random() * 0.7),
          at: t + 5000
        };
      }
      const dx = wander.x - biggest.x, dy = wander.y - biggest.y;
      const d = Math.max(1, Math.hypot(dx, dy));
      vx = dx / d * 30; vy = dy / d * 30;
      status = 'wander';
    } else {
      status = threatMag > 40 ? 'fleeing' : 'hunting';
    }

    if (world.maxX > world.minX) {
      const m = maxSize * 2 + 120;
      if (biggest.x < world.minX + m) vx += (world.minX + m - biggest.x) * 0.4;
      if (biggest.x > world.maxX - m) vx -= (biggest.x - (world.maxX - m)) * 0.4;
      if (biggest.y < world.minY + m) vy += (world.minY + m - biggest.y) * 0.4;
      if (biggest.y > world.maxY - m) vy -= (biggest.y - (world.maxY - m)) * 0.4;
    }

    let ax = mx, ay = my;
    const mag = Math.hypot(vx, vy);
    if (mag > 0.01) {
      ax = biggest.x + vx / mag * Math.min(1400, 300 + mag * 20);
      ay = biggest.y + vy / mag * Math.min(1400, 300 + mag * 20);
    }
    return { x: ax, y: ay, mine, biggest, bestPrey };
  }

  let threats = 0, prey = 0;

  function cleanup() {
    const t = now();
    for (const [id, c] of cells) {
      if (t - c.seen > CELL_STALE_MS) cells.delete(id);
    }
    for (const id of [...owned]) {
      const c = cells.get(id);
      if (!c || c.size <= 0 || t - c.seen > CELL_STALE_MS) owned.delete(id);
    }
  }

  function mousePacket(x, y) {
    const buf = new ArrayBuffer(9);
    const dv = new DataView(buf);
    dv.setUint8(0, 0x10);
    dv.setFloat32(1, x);
    dv.setFloat32(5, y);
    return buf;
  }

  function tick() {
    if (!activeSocket || activeSocket.readyState !== 1) return;
    cleanup();
    if (!enabled) return;
    const mine = myCells();
    if (!mine.length) { status = 'dead - click to spawn'; return; }
    const aim = computeAim();
    if (!aim) return;
    lastAim = aim;
    try { activeSocket.send(mousePacket(aim.x, aim.y)); } catch (_) {}
  }

  function attach(ws) {
    if (ws.__pilot) return;
    ws.__pilot = true;
    activeSocket = ws;
    ws.binaryType = 'arraybuffer';
    const origSend = ws.send.bind(ws);
    ws.send = function (data) {
      try {
        let buf = null;
        if (data instanceof ArrayBuffer) buf = data;
        else if (ArrayBuffer.isView(data)) {
          buf = data.buffer.slice(data.byteOffset, data.byteOffset + data.byteLength);
        }
        if (enabled && myCells().length && buf && buf.byteLength >= 1 &&
          new Uint8Array(buf)[0] === 0x10) return;
      } catch (_) {}
      return origSend(data);
    };
    ws.addEventListener('message', function (e) {
      if (e.data instanceof ArrayBuffer) {
        handleFrame(e.data);
      } else if (typeof Blob !== 'undefined' && e.data instanceof Blob) {
        e.data.arrayBuffer().then(handleFrame).catch(() => {});
      }
    });
    ws.addEventListener('close', function () {
      if (activeSocket === ws) {
        activeSocket = null;
        cells.clear(); owned.clear();
      }
    });
    console.log('%c[AgarPilot] hooked — press B toggle, D dump diagnostics', 'color:#6f6');
  }

  function handleFrame(buf) {
    let dv;
    try { dv = new DataView(buf); } catch (_) { return; }
    notePacket(dv);
    try { parsePacket(dv); }
    catch (err) {
      probe.parseErrors++;
      if (probe.parseErrors <= 5) {
        probe.lastError = String(err && err.message || err);
        console.warn('[AgarPilot] parse error #' + probe.parseErrors, err);
      }
    }
  }

  const OrigWS = window.WebSocket;
  window.WebSocket = function (...args) {
    const ws = new OrigWS(...args);
    attach(ws);
    return ws;
  };
  window.WebSocket.prototype = OrigWS.prototype;
  Object.defineProperty(window.WebSocket, 'CONNECTED', { value: OrigWS.CONNECTED });
  Object.defineProperty(window.WebSocket, 'CONNECTING', { value: OrigWS.CONNECTING });
  Object.defineProperty(window.WebSocket, 'CLOSING', { value: OrigWS.CLOSING });
  Object.defineProperty(window.WebSocket, 'CLOSED', { value: OrigWS.CLOSED });

  window.addEventListener('keydown', function (e) {
    if (e.code === 'KeyB' && !e.repeat) {
      enabled = !enabled;
      status = enabled ? 'on' : 'off';
      console.log('[AgarPilot] ' + (enabled ? 'ON' : 'OFF'));
    }
    if (e.code === 'KeyD' && !e.repeat) {
      dumpDiagnostics();
    }
  });

  function dumpDiagnostics() {
    console.log('[AgarPilot] DIAGNOSTICS');
    console.log('  socket:', activeSocket ? 'readyState=' + activeSocket.readyState + ' url=' + activeSocket.url : 'NONE (hook never fired?)');
    console.log('  packets total:', probe.total, ' parseErrors:', probe.parseErrors, probe.lastError ? ' last:' + probe.lastError : '');
    console.log('  opcode counts:', JSON.stringify(probe.opcodes));
    console.log('  opcode samples:');
    for (const op of Object.keys(probe.samples)) {
      console.log('    op=' + op + ' ' + probe.samples[op]);
    }
    console.log('  cells:', cells.size, ' owned:', owned.size, ' world:', JSON.stringify(world));
    const mine = [...cells.values()].filter(c => owned.has(c.id));
    console.log('  my cells:', JSON.stringify(mine.map(c => ({ id: c.id, x: Math.round(c.x), y: Math.round(c.y), size: Math.round(c.size) }))));
    console.log('  any cell examples:', JSON.stringify([...cells.values()].slice(0, 5).map(c => ({ id: c.id, size: Math.round(c.size), own: c.own, virus: c.virus }))));
    try { console.log('  agarApp:', typeof window.agarApp, window.agarApp ? Object.keys(window.agarApp).join(',') : ''); } catch (_) {}
  }

  setInterval(tick, SEND_MS);

  setInterval(function () {
    if (probe.total > 0 && Object.keys(probe.opcodes).length) {
      console.log('[AgarPilot] probe: total=' + probe.total + ' cells=' + cells.size +
        ' owned=' + owned.size + ' errs=' + probe.parseErrors +
        ' ops=' + JSON.stringify(probe.opcodes));
    }
  }, 5000);

  function hud() {
    requestAnimationFrame(hud);
    let cv = document.getElementById('agarpilot-hud');
    if (!cv) {
      cv = document.createElement('canvas');
      cv.id = 'agarpilot-hud';
      cv.style.cssText = 'position:fixed;inset:0;pointer-events:none;z-index:999999';
      document.body.appendChild(cv);
    }
    if (cv.width !== window.innerWidth || cv.height !== window.innerHeight) {
      cv.width = window.innerWidth; cv.height = window.innerHeight;
    }
    const ctx = cv.getContext('2d');
    ctx.clearRect(0, 0, cv.width, cv.height);
    ctx.font = '14px monospace';
    ctx.fillStyle = enabled ? '#6f6' : '#f66';
    ctx.fillText('AgarPilot ' + (enabled ? 'ON' : 'OFF') + ' [B]  ' + status +
      '  threats:' + threatCount + '  prey:' + preyCount, 12, 22);
    ctx.fillStyle = '#ccc';
    ctx.fillText('cells:' + cells.size + ' owned:' + owned.size +
      ' pkts:' + probe.total + ' errs:' + probe.parseErrors +
      (activeSocket ? '' : '  NO SOCKET!'), 12, 40);
    if (!enabled || !lastAim.mine || !lastAim.mine.length) return;
    const all = [...cells.values()].filter(c => !owned.has(c.id) && c.size > 0);
    const mx = lastAim.biggest.x, my = lastAim.biggest.y;
    const scale = Math.min(0.08, 240 / Math.max(mx, my, 1));
    const sx = x => (x - mx) * scale + cv.width / 2;
    const sy = y => (y - my) * scale + cv.height / 2;
    ctx.lineWidth = 1;
    for (const c of all) {
      const r = Math.max(2, c.size * scale);
      if (Math.hypot(c.x - mx, c.y - my) * scale > Math.max(cv.width, cv.height)) continue;
      ctx.strokeStyle = c.virus ? '#fa0' : c.size > lastAim.biggest.size * 1.15 ? '#f44' :
        lastAim.biggest.size > c.size * 1.3 ? '#4cf' : '#888';
      ctx.beginPath();
      ctx.arc(sx(c.x), sy(c.y), r, 0, Math.PI * 2);
      ctx.stroke();
    }
    ctx.strokeStyle = '#2f2';
    for (const c of lastAim.mine) {
      ctx.beginPath();
      ctx.arc(sx(c.x), sy(c.y), Math.max(2, c.size * scale), 0, Math.PI * 2);
      ctx.stroke();
    }
    ctx.strokeStyle = '#fff';
    ctx.beginPath();
    ctx.arc(sx(lastAim.x), sy(lastAim.y), 4, 0, Math.PI * 2);
    ctx.stroke();
  }
  if (document.body) hud();
  else window.addEventListener('DOMContentLoaded', hud);
})();
