// Statement browser: one page, hash routes.
//   #m=<module>&d=<declaration>   a declaration (the module is optional)
//   #m=<module>                   a module
//   #v=book[&ch=..&verdict=..&status=..&faith=..] | #v=roots | #v=leaves&r=<k> | #v=crucial[&kind=..] | #v=item&i=<id>
(function () {
  'use strict';
  const $ = (s, el = document) => el.querySelector(s);
  const esc = s => String(s ?? '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  const enc = encodeURIComponent;

  let IDX, META, KINDS;
  const byName = new Map();          // name -> row index
  const bySuffix = new Map();        // last component -> [row index]
  const modDecls = [];               // module index -> [row index] (source order)
  const modByName = new Map();
  const modCache = new Map(), itemCache = new Map();
  let SEARCH = null, itemsById = new Map(), rootsByName = new Map();
  let curModule = null, curDecl = null;

  const KABBR = { theorem: 'thm', def: 'def', abbrev: 'abb', structure: 'str', class: 'cls', inductive: 'ind',
    instance: 'ins', field: 'fld', constructor: 'ctr', axiom: 'ax', opaque: 'opq', quot: 'quo', recursor: 'rec', notation: 'not' };
  const VERDICT_TEXT = { same: 'same', restated: 'restated', explicit: 'explicit', stronger: 'stronger', narrower: 'narrower',
    extra: 'extra', nothing: 'nothing', sign: 'sign', gap: 'not formalized', closed: 'closed' };

  // ------------------------------------------------------------------ data
  const getJSON = url => fetch(url).then(r => { if (!r.ok) throw new Error(url + ': ' + r.status); return r.json(); });
  const rowName = i => IDX.decls[i][0];
  const rowKind = i => KINDS[IDX.decls[i][1]];
  const rowMod = i => IDX.modules[IDX.decls[i][2]];
  const rowDeg = i => IDX.decls[i][3];
  const rowFlags = i => IDX.decls[i][4];
  const display = n => { const i = byName.get(n); const u = i != null ? IDX.decls[i][5] : null; return u || n; };
  const short = n => { const p = META.libPrefix; const s = display(n); return s.startsWith(p + '.') ? s.slice(p.length + 1) : s; };
  const modShort = m => m.startsWith(META.libPrefix + '.') ? m.slice(META.libPrefix.length + 1) : m;

  async function loadModule(m) {
    if (!modCache.has(m)) modCache.set(m, getJSON('data/mod/' + m + '.json').then(mod => {
      const nt = mod.nt.map(x => typeof x === 'number' ? IDX.decls[x][0] : x);
      const nm = xs => (xs || []).map(k => nt[k]);
      for (const d of mod.decls) {
        d.sd = nm(d.sd); d.pd = nm(d.pd); d.ub = nm(d.ub); d.up = nm(d.up);
        d.ax = d.ax || META.standardAxioms;
      }
      return mod;
    }));
    return modCache.get(m);
  }
  async function loadItem(id) {
    const row = itemsById.get(id); if (!row) return null;
    const ch = String(row[1]).padStart(2, '0');
    if (!itemCache.has(ch)) itemCache.set(ch, getJSON('data/item/ch' + ch + '.json'));
    return (await itemCache.get(ch))[id];
  }

  // ------------------------------------------------------------------ prose: small Markdown + KaTeX
  function tex(s, display) {
    if (window.katex) {
      try { return katex.renderToString(s, { throwOnError: false, displayMode: display, output: 'html' }); } catch (e) { }
    }
    return `<span class="mono">${esc(display ? '$$' + s + '$$' : '$' + s + '$')}</span>`;
  }
  function inline(s) {
    // protect math and code, then emphasis
    const keep = [];
    const put = h => { keep.push(h); return '\u0000' + (keep.length - 1) + '\u0000'; };
    s = s.replace(/\$\$([\s\S]+?)\$\$/g, (_, t) => put(tex(t, true)))
      .replace(/\$((?:\\\$|[^$])+?)\$/g, (_, t) => put(tex(t, false)))
      .replace(/`([^`]+)`/g, (_, t) => put(`<code>${esc(t)}</code>`));
    s = esc(s)
      .replace(/\*\*([^*]+)\*\*/g, '<b>$1</b>')
      .replace(/(^|[^\w*])\*([^*\s][^*]*?)\*(?!\w)/g, '$1<i>$2</i>')
      .replace(/\[([^\]]+)\]\((https?:[^)\s]+)\)/g, '<a href="$2" rel="noopener">$1</a>');
    return s.replace(/\u0000(\d+)\u0000/g, (_, k) => keep[+k]);
  }
  function md(text) {
    if (!text) return '';
    const blocks = String(text).trim().split(/\n\s*\n/);
    return blocks.map(b => {
      const lines = b.split('\n');
      if (lines.every(l => /^\s*[-*] /.test(l) || /^\s{2,}\S/.test(l))) {
        const items = []; for (const l of lines) { if (/^\s*[-*] /.test(l)) items.push(l.replace(/^\s*[-*] /, '')); else items[items.length - 1] += ' ' + l.trim(); }
        return '<ul>' + items.map(x => '<li>' + inline(x) + '</li>').join('') + '</ul>';
      }
      if (/^#{1,4} /.test(b)) return '<p><b>' + inline(b.replace(/^#+ /, '')) + '</b></p>';
      return '<p>' + inline(b.replace(/\n/g, ' ')) + '</p>';
    }).join('');
  }

  // ------------------------------------------------------------------ routing
  function parseHash() {
    const h = location.hash.replace(/^#/, ''); const p = {};
    for (const kv of h.split('&')) { if (!kv) continue; const k = kv.indexOf('='); p[decodeURIComponent(k < 0 ? kv : kv.slice(0, k))] = k < 0 ? '' : decodeURIComponent(kv.slice(k + 1)); }
    return p;
  }
  const declHref = (n, extra = '') => { const i = byName.get(n); return '#m=' + enc(i != null ? rowMod(i) : '') + '&d=' + enc(n) + extra; };
  const modHref = m => '#m=' + enc(m);
  const docsHref = n => META.mathlibDocs + enc(n);
  const ghHref = (file, a, b) => `${META.repo}/blob/${META.commit}/${file}` + (a ? `#L${a}` + (b && b !== a ? `-L${b}` : '') : '');

  async function route() {
    const p = parseHash();
    document.querySelectorAll('.views a').forEach(a => a.toggleAttribute('aria-current', false));
    if (p.v) {
      const a = document.querySelector(`.views a[data-v="${p.v === 'leaves' ? 'roots' : p.v}"]`); if (a) a.setAttribute('aria-current', 'page');
      showView(true);
      const fn = { book: viewBook, roots: viewRoots, leaves: viewLeaves, crucial: viewCrucial, item: viewItem }[p.v] || viewHome;
      await fn(p);
      $('#view').scrollTop = 0;
      return;
    }
    let d = p.d, m = p.m;
    if (d && !m && byName.has(d)) m = rowMod(byName.get(d));
    if (!m) { showView(true); await viewHome(p); return; }
    showView(false);
    await showModule(m, d || null, p.i);
  }
  function showView(on) {
    $('#layout').classList.toggle('viewing', on);
    $('#view').hidden = !on;
    $('#tree').classList.remove('open');
  }

  // ------------------------------------------------------------------ tree
  function buildTree() {
    const root = { dirs: new Map(), mods: [] };
    IDX.modules.forEach((m, k) => {
      const parts = modShort(m).split('.');
      let node = root;
      for (const p of parts.slice(0, -1)) { if (!node.dirs.has(p)) node.dirs.set(p, { dirs: new Map(), mods: [] }); node = node.dirs.get(p); }
      node.mods.push([parts[parts.length - 1], k]);
    });
    const count = node => node.mods.reduce((s, [, k]) => s + modDecls[k].length, 0) + [...node.dirs.values()].reduce((s, n) => s + count(n), 0);
    const natural = (a, b) => a.localeCompare(b, undefined, { numeric: true });
    const render = (node, path) => {
      let h = '';
      for (const [name, sub] of [...node.dirs].sort((a, b) => natural(a[0], b[0])))
        h += `<details data-dir="${esc(path + name)}"><summary>${esc(name)}<span class="cnt">${count(sub)}</span></summary>${render(sub, path + name + '.')}</details>`;
      for (const [name, k] of node.mods.sort((a, b) => natural(a[0], b[0])))
        h += `<details class="mod" data-mod="${k}"><summary>${esc(name)}<span class="cnt">${modDecls[k].length}</span></summary><ul></ul></details>`;
      return h;
    };
    $('#tree').innerHTML = render(root, '');
    $('#tree').addEventListener('toggle', e => {
      const d = e.target; if (!d.classList || !d.classList.contains('mod') || !d.open) return;
      const ul = d.querySelector('ul'); if (ul.childElementCount) return;
      const k = +d.dataset.mod;
      ul.innerHTML = modDecls[k].filter(i => rowKind(i) !== 'constructor').map(i => {
        const n = rowName(i), f = rowFlags(i);
        const nm = short(n);
        const marks = (f & 2 ? '<span class="mk root" title="root"></span>' : '') + (f & 1 ? '<span class="mk book" title="numbered statement"></span>' : '') +
          (f & 4 ? '<span class="mk ax" title="non-standard axiom"></span>' : '');
        return `<li><a href="${declHref(n)}" data-n="${esc(n)}" title="${esc(display(n))}"><span class="k">${KABBR[rowKind(i)] || ''}</span><span class="nm">${esc(nm)}</span>${marks}</a></li>`;
      }).join('');
      markTree();
    }, true);
  }
  function openTreeTo(m) {
    const k = modByName.get(m); if (k == null) return;
    const el = document.querySelector(`#tree details.mod[data-mod="${k}"]`); if (!el) return;
    for (let p = el; p && p.id !== 'tree'; p = p.parentElement) if (p.tagName === 'DETAILS') p.open = true;
    document.querySelectorAll('#tree .mod.cur').forEach(x => x.classList.remove('cur'));
    el.classList.add('cur');
  }
  function markTree() {
    document.querySelectorAll('#tree li a.cur').forEach(a => a.classList.remove('cur'));
    if (!curDecl) return;
    const a = document.querySelector(`#tree li a[data-n="${CSS.escape(curDecl)}"]`);
    if (a) { a.classList.add('cur'); const t = $('#tree'); const r = a.getBoundingClientRect(), tr = t.getBoundingClientRect(); if (r.top < tr.top || r.bottom > tr.bottom) a.scrollIntoView({ block: 'center' }); }
  }

  // ------------------------------------------------------------------ source pane
  async function showModule(m, d, itemHint) {
    let mod;
    try { mod = await loadModule(m); } catch (e) { $('#source').innerHTML = `<div class="empty">No module ${esc(m)}.</div>`; $('#card').innerHTML = ''; return; }
    if (curModule !== m) {
      curModule = m;
      const lines = LeanHL.highlightLines(mod.src);
      const warn = mod.state !== 'commit' ? ` <span class="warn" title="the file differs from the commit">(${esc(mod.state)})</span>` : '';
      $('#source').innerHTML = `<div class="srchead"><span class="path">${esc(mod.file.replace(/[^/]+$/, ''))}<b>${esc(mod.file.replace(/^.*\//, ''))}</b>${warn}</span>` +
        `<a href="${ghHref(mod.file)}" target="_blank" rel="noopener">source at ${esc(META.commit.slice(0, 7))} ↗</a></div>` +
        `<pre class="code">${lines.map((l, k) => `<span class="ln" id="L${k + 1}"><span class="no">${k + 1}</span>${l || ' '}</span>`).join('')}</pre>`;
      for (const el of $('#source').querySelectorAll('.t-i')) {
        const id = el.dataset.id; const last = id.split('.').pop();
        if (byName.has(id) || byName.has(META.libPrefix + '.' + id) || bySuffix.has(last)) el.classList.add('link');
      }
      openTreeTo(m);
      $('#source').scrollTop = 0;
    }
    curDecl = d;
    for (const el of $('#source').querySelectorAll('.ln.sel')) el.classList.remove('sel', 'pf', 'first');
    const dec = d ? mod.decls.find(x => x.n === d) : null;
    if (dec && dec.r) {
      const [a, b] = dec.r;
      for (let k = a; k <= b; k++) { const el = document.getElementById('L' + k); if (!el) continue; el.classList.add('sel'); if (dec.pf && k >= dec.pf) el.classList.add('pf'); if (k === a) el.classList.add('first'); }
      const first = document.getElementById('L' + a);
      if (first) { const s = $('#source'); s.scrollTop = Math.max(0, first.offsetTop - s.clientHeight * 0.22); }
    }
    markTree();
    document.title = (d ? short(d) : modShort(m)) + ' · ' + META.library;
    if (dec) await renderCard(mod, dec, itemHint); else await renderModuleCard(mod);
  }

  function resolveIdent(id) {
    if (byName.has(id)) return id;
    for (const pre of [META.libPrefix + '.'].concat(curDecl ? namespaces(curDecl) : [])) if (byName.has(pre + id)) return pre + id;
    const parts = id.split('.');
    for (let k = 0; k < parts.length; k++) {
      const suf = parts.slice(k).join('.'); const last = parts[parts.length - 1];
      const cands = (bySuffix.get(last) || []).map(rowName).filter(n => n === suf || n.endsWith('.' + suf));
      if (cands.length) {
        cands.sort((x, y) => score(y) - score(x));
        return cands[0];
      }
    }
    return null;
    function score(n) { let s = 0; const i = byName.get(n); if (rowMod(i) === curModule) s += 10; if (curDecl && namespaces(curDecl).some(p => n.startsWith(p))) s += 5; return s - n.length / 100; }
  }
  function namespaces(n) { const p = n.split('.'); const out = []; for (let k = p.length - 1; k > 0; k--) out.push(p.slice(0, k).join('.') + '.'); return out; }

  // ------------------------------------------------------------------ declaration card
  function statusBadge(st) {
    st = st || 'unread';
    const cls = st.startsWith('checked') ? 'st-checked' : st === 'AI-drafted' ? 'st-ai' : 'st-unread';
    return `<span class="badge ${cls}" title="status of the reading">${esc(st)}</span>`;
  }
  function axiomBadge(ax) {
    const std = new Set(META.standardAxioms); const extra = ax.filter(a => !std.has(a));
    if (!extra.length) return `<span class="badge ok" title="${esc(ax.join(', ') || 'no axioms')}">axioms: ${ax.length ? 'standard only' : 'none'}</span>`;
    return `<span class="badge bad" title="${esc(ax.join(', '))}">axioms: ${esc(extra.join(', '))}</span>`;
  }
  function depList(names, opts = {}) {
    if (!names || !names.length) return `<p class="note">None.</p>`;
    const lib = names.filter(n => byName.has(n)), ext = names.filter(n => !byName.has(n));
    let h = '';
    if (lib.length) h += (opts.titles ? `<div class="sub">${esc(META.library.split(',')[0])} (${lib.length})</div>` : '') +
      `<ul class="deps">${lib.map(n => `<li><a href="${declHref(n)}">${esc(short(n))}</a> <span class="muted">${KABBR[rowKind(byName.get(n))]}</span></li>`).join('')}</ul>`;
    if (ext.length && opts.ext !== false) h += `<div class="sub">Mathlib and core (${ext.length})</div><ul class="deps">${ext.map(n => `<li><a class="ext" href="${docsHref(n)}" target="_blank" rel="noopener">${esc(n)}</a></li>`).join('')}</ul>`;
    return h;
  }
  function collapsibleList(names, limit = 40) {
    if (!names || !names.length) return `<p class="note">None.</p>`;
    const li = n => `<li><a href="${declHref(n)}">${esc(short(n))}</a> <span class="muted">${KABBR[rowKind(byName.get(n))] || ''}</span></li>`;
    const head = names.slice(0, limit).map(li).join(''), rest = names.slice(limit);
    return `<ul class="deps">${head}</ul>` + (rest.length ? `<details><summary class="linkbtn">${rest.length} more</summary><ul class="deps">${rest.map(li).join('')}</ul></details>` : '');
  }

  async function renderCard(mod, d, itemHint) {
    const i = byName.get(d.n);
    const siblings = mod.decls.filter(x => x.k !== 'constructor');
    const pos = siblings.findIndex(x => x.n === d.n);
    const prev = siblings[pos - 1], next = siblings[pos + 1];
    const h = d.h || {};
    const items = await Promise.all((d.items || []).map(loadItem));
    const isRoot = rootsByName.has(d.n);
    const [a, b] = d.r;

    let html = `<div class="cardhead"><div><div class="kind">${esc(d.k)}${isRoot ? ' · root' : ''}</div><h1>${esc(display(d.n))}</h1></div>
      <div class="cardnav">${pos + 1} of ${siblings.length}
        <button ${prev ? `data-go="${esc(prev.n)}"` : 'disabled'} aria-label="previous declaration">‹</button>
        <button ${next ? `data-go="${esc(next.n)}"` : 'disabled'} aria-label="next declaration">›</button></div></div>`;

    // badges
    const verdicts = [...new Set(items.filter(Boolean).map(it => it.verdict))];
    const fIt = items.find(it => it && it.faith);
    const faith = h.faithfulness || (fIt && fIt.faith), faithBy = h.faithfulness ? 'hand' : (fIt && fIt.faithBy);
    html += `<div class="badges">${axiomBadge(d.ax)}` +
      verdicts.map(v => `<span class="badge v" data-v="${esc(v)}" title="verdict of the comparison">${esc(VERDICT_TEXT[v] || v)}</span>`).join('') +
      (items.length || h.faithfulness ? faithBadge(faith, faithBy) : '') +
      (h.status || items.length ? statusBadge(h.status || (items[0] && items[0].h && items[0].h.status)) : '') +
      (rowDeg(i) ? `<span class="badge" title="used by this many library declarations">in-degree ${rowDeg(i)}</span>` : '') + `</div>`;
    html += `<div class="tools"><button data-copy>copy link</button><a href="${ghHref(mod.file, a, b)}" target="_blank" rel="noopener">GitHub @ ${esc(META.commit.slice(0, 7))} ↗</a>` +
      (isRoot ? `<a href="#v=leaves&r=${rootsByName.get(d.n)[3]}">leaves of this root</a>` : '') + `</div>`;

    // Lean
    const srcLines = mod.src.split('\n');
    const full = srcLines.slice(a - 1, b).join('\n');
    let stmt = null;
    if (d.pe) { const ls = srcLines.slice(a - 1, d.pe[0]); ls[ls.length - 1] = ls[ls.length - 1].slice(0, d.pe[1]); stmt = ls.join('\n').replace(/\s+$/, ''); }
    let leanText = stmt != null ? stmt : full, leanNote = '';
    if (stmt != null) leanNote = `Proof omitted: lines ${d.pf}–${b} of the source.`;
    else if (b - a > 80) { leanText = srcLines.slice(a - 1, a + 79).join('\n'); leanNote = `First 80 of ${b - a + 1} lines; the rest is in the source pane.`; }
    html += `<div class="box lean"><h2>Lean · lines ${a}–${stmt != null ? d.pe[0] : Math.min(b, a + 79)}</h2><pre class="stmt">${LeanHL.highlightLines(leanText).join('\n')}</pre>` +
      (leanNote ? `<p class="note" style="padding:0 12px 8px">${esc(leanNote)}</p>` : '') + `</div>`;

    // per-declaration reading
    if (h.reading) html += `<div class="box reading"><h2>Reading ${statusBadge(h.status)}</h2><div class="in prose">${md(h.reading)}</div>` +
      (h.notes ? `<div class="in note">${md(h.notes)}</div>` : '') + `</div>`;

    // numbered statements this declaration belongs to
    for (const it of items) {
      if (!it) continue;
      const others = it.decls.filter(x => x && x !== d.n);
      const ih = it.h || {};
      const open = !itemHint || itemHint === it.id;
      html += `<div class="box reading" id="item-${esc(it.id)}"><h2>${it.id.startsWith('G') ? 'Not a literal translation' : 'Numbered statement'} · reading ${statusBadge(ih.status)}</h2><div class="in">
        <div class="itemhead"><a class="vid" href="#v=item&i=${enc(it.id)}">${esc(it.id)}</a><span class="lbl">${inline(it.label)}</span><span class="badge v" data-v="${esc(it.verdict)}">${esc(VERDICT_TEXT[it.verdict] || it.verdict)}</span>${faithBadge(it.faith, it.faithBy)}</div>
        <div class="prose"><b>${inline(it.title)}</b></div>
        <div class="prose">${md(it.reading)}</div>
        ${it.chips && it.chips.length ? `<div class="chips">${it.chips.map(c => `<span class="chip">${inline(c)}</span>`).join('')}</div>` : ''}
        ${ih.notes ? `<div class="note">${md(ih.notes)}</div>` : ''}
        ${others.length ? `<p class="note">This reading covers ${others.length + 1} declarations. <button class="linkbtn" data-toggle="cov-${esc(it.id)}">show</button></p><div id="cov-${esc(it.id)}" hidden>${collapsibleList(others, 60)}</div>` : ''}
      </div></div>
      <details class="box book" ${open ? 'open' : ''}><summary>The book · ${inline(it.label.split(',')[0])}</summary><div class="in prose">${md(it.book)}${it.bookNote ? `<p class="note">${inline(it.bookNote)}</p>` : ''}</div></details>` +
        (it.diff && it.diff.length ? `<details class="box"><summary>How the Lean statement differs (${it.diff.length})</summary><div class="in prose"><ul>${it.diff.map(x => '<li>' + inline(x) + '</li>').join('')}</ul></div></details>` : '');
    }

    if (d.doc) html += `<div class="box"><h2>Docstring</h2><div class="in prose">${md(d.doc)}</div></div>`;
    html += `<details class="box"><summary>Elaborated type</summary><pre class="ty">${esc(d.ty)}</pre></details>`;

    html += `<div class="box"><h2>Depends on (statement)</h2><div class="in">${depList(d.sd, { titles: true })}` +
      (d.nsi ? `<p class="note">${d.nsi} Mathlib instances not shown.</p>` : '') + `</div></div>`;
    if (d.pd && d.pd.length) html += `<details class="box"><summary>${d.k === 'theorem' ? 'Used in the proof' : 'Used in the body'} (${d.pd.length})</summary><div class="in">${depList(d.pd, { titles: true })}</div></details>`;
    html += `<details class="box" ${(d.ub || []).length && (d.ub || []).length < 15 ? 'open' : ''}><summary>Used by · statements (${(d.ub || []).length})</summary><div class="in">${collapsibleList(d.ub)}</div></details>`;
    html += `<details class="box"><summary>Used by · proofs only (${(d.up || []).length})</summary><div class="in">${collapsibleList(d.up)}</div></details>`;
    html += `<details class="box"><summary>Axioms (${d.ax.length})</summary><div class="in"><ul class="deps">${d.ax.map(x => `<li>${esc(x)}</li>`).join('')}</ul></div></details>`;

    const card = $('#card'); card.innerHTML = html; card.scrollTop = 0;
    if (itemHint) { const el = document.getElementById('item-' + itemHint); if (el) el.scrollIntoView({ block: 'start' }); }
  }

  async function renderModuleCard(mod) {
    const docm = mod.src.match(/\/-!([\s\S]*?)-\//);
    const tagged = mod.decls.filter(x => x.items);
    let html = `<div class="kind">module</div><h1>${esc(mod.m)}</h1>
      <div class="badges"><span class="badge">${mod.decls.length} declarations</span><span class="badge">${tagged.length} in numbered statements</span>${mod.state !== 'commit' ? `<span class="badge bad">${esc(mod.state)}</span>` : ''}</div>
      <div class="tools"><button data-copy>copy link</button><a href="${ghHref(mod.file)}" target="_blank" rel="noopener">GitHub @ ${esc(META.commit.slice(0, 7))} ↗</a></div>`;
    if (docm) html += `<div class="box"><h2>About this file</h2><div class="in prose">${md(docm[1])}</div></div>`;
    html += `<div class="box"><h2>Declarations</h2><div class="in">${collapsibleList(mod.decls.filter(x => x.k !== 'constructor').map(x => x.n), 200)}</div></div>`;
    $('#card').innerHTML = html; $('#card').scrollTop = 0;
  }

  // ------------------------------------------------------------------ views
  function tally(pairs) { return `<div class="tally">${pairs.map(([k, v]) => `<span class="t"><b>${v}</b> ${esc(k)}</span>`).join('')}</div>`; }

  async function viewHome() {
    const c = META.counts;
    document.title = META.library;
    $('#view').innerHTML = `<h1>${esc(META.library)}</h1>
      <p class="dek">Every declaration of the library has its own link, beside the book's statement and a plain reading where one exists. Start from a root (a main theorem), read what it says, and walk down to the definitions it rests on.</p>
      ${tally([['declarations', c.declarations], ['modules', c.modules], ['numbered statements', c.numberedItems], ['places not translated literally', c.gItems], ['roots', c.roots], ['with non-standard axioms', c.nonStandardAxioms], ['readings checked', c.checked]])}
      <h2>Getting around</h2>
      <div class="prose"><ul>
        <li><b>Book order</b> lists the numbered statements in the book's order, with the comparison's verdict and the status of each reading.</li>
        <li><b>Roots</b> are the main statements of the reviewer checklist. Each has a page of <i>leaves</i>: the library definitions its statement depends on, grouped by module, down to the Mathlib names.</li>
        <li><b>Crucial nodes</b> are the declarations most others depend on.</li>
        <li>The left pane lists the modules. A declaration opens with its file in the middle (the declaration highlighted, its proof shaded) and its card on the right. Underlined names in the code open their declarations.</li>
        <li>Readings marked <span class="badge st-ai">AI-drafted</span> were written by a model and have not been checked by a person; <span class="badge st-unread">unread</span> means no one has read the entry yet.</li>
        <li>Press <kbd>/</kbd> to search names, book numbers (e.g. <code>3.1.22</code>, <code>V2.14</code>) and words of the readings.</li>
      </ul></div>`;
  }

  async function viewBook(p) {
    const chs = [...new Set(IDX.items.map(r => r[1]))].sort((a, b) => a - b);
    const ch = p.ch === 'all' ? 'all' : (p.ch ? +p.ch : chs[0]);
    const verdicts = [...new Set(IDX.items.map(r => r[4]))];
    const statuses = [...new Set(IDX.items.map(r => r[5]))];
    const faiths = [...new Set(IDX.items.map(r => r[6] || 'not classified'))];
    const sel = (name, vals, cur, label) => `<label>${label} <select data-f="${name}"><option value="">all</option>${vals.map(v => `<option ${String(cur) === String(v) ? 'selected' : ''} value="${esc(v)}">${esc(VERDICT_TEXT[v] || v)}</option>`).join('')}</select></label>`;
    let rows = IDX.items.filter(r => (ch === 'all' || r[1] === ch) && (!p.verdict || r[4] === p.verdict) && (!p.status || r[5] === p.status) && (!p.faith || (r[6] || 'not classified') === p.faith));
    document.title = 'Book order · ' + META.library;
    let h = `<h1>Book order</h1><p class="dek">The numbered statements (V) and the places not translated literally (G), in the book's order. The verdict is the comparison's; the status is that of the reading.</p>
      <div class="filters"><label>chapter <select data-f="ch"><option value="all" ${ch === 'all' ? 'selected' : ''}>all</option>${chs.map(c => `<option ${c === ch ? 'selected' : ''} value="${c}">${c}</option>`).join('')}</select></label>
      ${sel('verdict', verdicts, p.verdict, 'verdict')}${sel('status', statuses, p.status, 'status')}${sel('faith', faiths, p.faith, 'faithfulness')}<span>${rows.length} shown</span></div>`;
    h += `<table class="rows"><thead><tr><th>Item</th><th>Book</th><th>Title</th><th>Verdict</th><th>Status</th></tr></thead><tbody>`;
    const LIMIT = 600;
    for (const r of rows.slice(0, LIMIT)) {
      const href = r[7].length ? declHref(r[7][0], '&i=' + enc(r[0])) : '#v=item&i=' + enc(r[0]);
      h += `<tr><td class="id"><a href="${href}">${esc(r[0])}</a></td><td>${inline(r[2].split(' (')[0])}</td><td>${inline(r[3])}</td>
        <td><span class="badge v" data-v="${esc(r[4])}">${esc(VERDICT_TEXT[r[4]] || r[4])}</span></td><td>${statusBadge(r[5])}</td></tr>`;
    }
    h += `</tbody></table>` + (rows.length > LIMIT ? `<p class="note">First ${LIMIT} of ${rows.length}; choose a chapter to see the rest.</p>` : '');
    $('#view').innerHTML = h;
    $('#view').querySelectorAll('select[data-f]').forEach(s => s.addEventListener('change', () => {
      const q = parseHash(); q[s.dataset.f] = s.value; if (!s.value) delete q[s.dataset.f];
      location.hash = Object.entries(q).map(([k, v]) => k + '=' + enc(v)).join('&');
    }));
  }

  async function viewRoots() {
    document.title = 'Roots · ' + META.library;
    let h = `<h1>Roots</h1><p class="dek">The main statements, as listed by the project's reviewer checklist (<code>${esc(META.rootsSource || '')}</code>), by tier. For each: how many library definitions its statement rests on, and how many Mathlib names lie at the boundary.</p>`;
    for (const [key, title] of IDX.tiers) {
      const rs = IDX.roots.filter(r => r[2] === key);
      h += `<h2>${esc(title)}</h2><table class="rows"><thead><tr><th>Book</th><th>Lean name</th><th>Library definitions</th><th>Mathlib names</th><th></th></tr></thead><tbody>` +
        rs.map(r => `<tr><td class="id">${esc(r[1])}</td><td class="nm"><a href="${declHref(r[0])}">${esc(short(r[0]))}</a></td><td class="num">${r[4]}</td><td class="num">${r[5]}</td><td><a href="#v=leaves&r=${r[3]}">leaves</a></td></tr>`).join('') + `</tbody></table>`;
    }
    $('#view').innerHTML = h;
  }

  async function viewLeaves(p) {
    const r = IDX.roots.find(x => String(x[3]) === String(p.r));
    if (!r) { $('#view').innerHTML = '<div class="empty">No such root.</div>'; return; }
    const c = await getJSON('data/cone/' + r[3] + '.json');
    document.title = 'Leaves of ' + short(r[0]) + ' · ' + META.library;
    const mods = Object.keys(c.lib);
    const kindsCount = Object.create(null); for (const m of mods) for (const [, k] of c.lib[m]) kindsCount[k] = (kindsCount[k] || 0) + 1;
    const showThm = p.thm === '1';
    let h = `<h1>Leaves of ${esc(r[1])}</h1><p class="dek"><a href="${declHref(r[0])}"><code>${esc(display(r[0]))}</code></a>. Everything its statement depends on in the library, transitively: through the statements of the declarations it names and through the bodies of the definitions, not through proofs. Grouped by module, in the library's order; then the Mathlib and core names where the walk stops.</p>
      ${tally(Object.entries(kindsCount).sort((a, b) => b[1] - a[1]).map(([k, v]) => [k, v]).concat([['modules', mods.length], ['Mathlib and core names', c.mathlib.length]]))}
      <div class="filters"><label><input type="checkbox" ${showThm ? 'checked' : ''} data-thm> show theorems and fields too</label></div>`;
    for (const m of mods) {
      const ds = c.lib[m].filter(([, k]) => showThm || !['theorem', 'field', 'constructor'].includes(k));
      if (!ds.length) continue;
      h += `<div class="modgroup"><h3><a href="${modHref(m)}">${esc(modShort(m))}</a></h3><ul class="deps cols">${ds.map(([n, k]) => `<li><a href="${declHref(n)}">${esc(short(n))}</a> <span class="muted">${KABBR[k] || k}</span></li>`).join('')}</ul></div>`;
    }
    h += `<h2>At the Mathlib boundary (${c.mathlib.length})</h2><ul class="deps cols">${c.mathlib.map(n => `<li><a class="ext" href="${docsHref(n)}" target="_blank" rel="noopener">${esc(n)}</a></li>`).join('')}</ul>`;
    $('#view').innerHTML = h;
    const cb = $('#view input[data-thm]'); if (cb) cb.addEventListener('change', () => { location.hash = `v=leaves&r=${r[3]}` + (cb.checked ? '&thm=1' : ''); });
  }

  async function viewCrucial(p) {
    const groups = { definitions: ['def', 'abbrev', 'structure', 'class', 'inductive', 'opaque'], theorems: ['theorem'], instances: ['instance'], all: null };
    const g = groups.hasOwnProperty(p.kind) ? p.kind : 'definitions';
    const ks = groups[g];
    const rows = [];
    for (let i = 0; i < IDX.decls.length; i++) if (!ks || ks.includes(rowKind(i))) rows.push(i);
    rows.sort((a, b) => rowDeg(b) - rowDeg(a));
    document.title = 'Crucial nodes · ' + META.library;
    let h = `<h1>Crucial nodes</h1><p class="dek">Declarations by in-degree: the number of library declarations whose statement or proof uses them.</p>
      <div class="filters">${Object.keys(groups).map(k => `<a href="#v=crucial&kind=${k}" ${k === g ? 'aria-current="page"' : ''}>${k}</a>`).join(' · ')}</div>
      <table class="rows"><thead><tr><th>#</th><th>Declaration</th><th>Kind</th><th>Module</th><th>In-degree</th></tr></thead><tbody>` +
      rows.slice(0, 400).map((i, k) => `<tr><td class="num">${k + 1}</td><td class="nm"><a href="${declHref(rowName(i))}">${esc(short(rowName(i)))}</a></td><td class="id">${rowKind(i)}</td><td class="id">${esc(modShort(rowMod(i)))}</td><td class="num">${rowDeg(i)}</td></tr>`).join('') +
      `</tbody></table>`;
    $('#view').innerHTML = h;
  }

  function faithBadge(f, by) {
    if (!f) return '<span class="badge" title="faithfulness">faithfulness: not classified</span>';
    const t = by === 'verdict' ? 'faithfulness, following the comparison\'s verdict; not set by hand' : 'faithfulness, set by hand';
    return `<span class="badge" title="${esc(t)}">${esc(f)}${by === 'verdict' ? ' (by verdict)' : ''}</span>`;
  }

  async function viewItem(p) {
    const it = await loadItem(p.i);
    if (!it) { $('#view').innerHTML = '<div class="empty">No such item.</div>'; return; }
    const ih = it.h || {};
    document.title = it.id + ' · ' + META.library;
    $('#view').innerHTML = `<div class="itemhead"><span class="vid">${esc(it.id)}</span><span class="lbl">${inline(it.label)}</span><span class="badge v" data-v="${esc(it.verdict)}">${esc(VERDICT_TEXT[it.verdict] || it.verdict)}</span>${faithBadge(it.faith, it.faithBy)}${statusBadge(ih.status)}</div>
      <h1>${inline(it.title)}</h1>
      <div class="box book"><h2>The book</h2><div class="in prose">${md(it.book)}</div></div>
      <div class="box reading"><h2>${it.id.startsWith('G') ? 'How it is formalized' : 'Reading of the Lean statement'} ${statusBadge(ih.status)}</h2><div class="in prose">${md(it.reading)}</div></div>
      ${it.diff && it.diff.length ? `<div class="box"><h2>How the Lean statement differs</h2><div class="in prose"><ul>${it.diff.map(x => '<li>' + inline(x) + '</li>').join('')}</ul></div></div>` : ''}
      <div class="box"><h2>Declarations (${it.decls.filter(Boolean).length})</h2><div class="in">${collapsibleList(it.decls.filter(Boolean), 100)}
      ${it.decls.some(x => !x) ? `<p class="note">Not found in this build: ${it.refs.filter((_, k) => !it.decls[k]).map(esc).join('; ')}</p>` : ''}</div></div>`;
  }

  // ------------------------------------------------------------------ search
  let resSel = -1, resList = [];
  async function ensureSearch() { if (!SEARCH) SEARCH = await getJSON('data/search.json'); return SEARCH; }
  function searchNow(q) {
    q = q.trim(); const box = $('#results');
    if (!q) { box.hidden = true; return; }
    const lq = q.toLowerCase();
    const out = [];
    // items by number or id
    const numLike = /^[vg]?\.?\d+(\.\d+)*$/i.test(q) || /\d+\.\d+/.test(q);
    if (numLike) {
      const qq = q.replace(/^([vg])\.?/i, (_, c) => c.toUpperCase() === 'G' ? 'G.' : 'V');
      const re = new RegExp('(^|[^\\d.])' + q.replace(/^[vg]\.?/i, '').replace(/\./g, '\\.') + '(?![\\d])');
      for (const r of IDX.items) { const m = re.exec(r[2]); if (r[0] === qq || r[0].toLowerCase() === lq || m) out.push({ t: 'item', r, s: r[0].toLowerCase() === lq || r[0] === qq ? -1 : m.index + (/and|with|after|before|proof/.test(r[2].slice(0, m.index)) ? 100 : 0) }); }
      out.sort((a, b) => a.s - b.s);
    }
    // names
    const names = [];
    const terms = lq.split(/\s+/).filter(Boolean);
    for (let i = 0; i < IDX.decls.length; i++) {
      const n = (IDX.decls[i][5] || IDX.decls[i][0]).toLowerCase();
      let s = 0, ok = true;
      for (const t of terms) { const k = n.indexOf(t); if (k < 0) { ok = false; break; } s += k; }
      if (!ok) continue;
      const last = n.slice(n.lastIndexOf('.') + 1);
      if (last === lq) s -= 1000; else if (last.startsWith(lq)) s -= 500;
      s += n.length * 0.5 - Math.min(rowDeg(i), 200) * 0.2;
      names.push([s, i]);
    }
    if (names.length < 8 && terms.length === 1 && lq.length > 2) {
      // fuzzy: subsequence of the last component
      for (let i = 0; i < IDX.decls.length && names.length < 40; i++) {
        const n = IDX.decls[i][0].toLowerCase(); const last = n.slice(n.lastIndexOf('.') + 1);
        let k = 0; for (const c of last) if (c === lq[k]) k++;
        if (k === lq.length && !names.some(x => x[1] === i)) names.push([1e4 + last.length, i]);
      }
    }
    names.sort((a, b) => a[0] - b[0]);
    for (const [, i] of names.slice(0, 24)) out.push({ t: 'decl', i });
    // words of the readings
    if (SEARCH && lq.length > 2) {
      let k = 0;
      for (const [id, text] of SEARCH.items) {
        if (terms.every(t => text.includes(t))) { const r = itemsById.get(id); if (r && !out.some(o => o.t === 'item' && o.r === r)) { out.push({ t: 'item', r, w: 1 }); if (++k >= 12) break; } }
      }
      for (const [n, text] of SEARCH.readings || []) if (terms.every(t => text.includes(t)) && byName.has(n)) out.push({ t: 'decl', i: byName.get(n), w: 1 });
    }
    resList = out.slice(0, 60); resSel = resList.length ? 0 : -1;
    let h = '', sec = '';
    resList.forEach((o, k) => {
      const s = o.t === 'item' ? (o.w ? 'Readings' : 'Book numbers') : (o.w ? 'Readings' : 'Declarations');
      if (s !== sec) { h += `<div class="sec">${s}</div>`; sec = s; }
      if (o.t === 'item') { const r = o.r; h += `<a href="${r[7].length ? declHref(r[7][0], '&i=' + enc(r[0])) : '#v=item&i=' + enc(r[0])}" data-k="${k}"><div class="rn">${esc(r[0])} · ${esc(r[2].split(',').slice(0, 2).join(','))}</div><div class="rt">${inline(r[3])}</div></a>`; }
      else { const n = rowName(o.i); h += `<a href="${declHref(n)}" data-k="${k}"><div class="rn">${esc(short(n))}</div><div class="rm">${rowKind(o.i)} · ${esc(modShort(rowMod(o.i)))}</div></a>`; }
    });
    box.innerHTML = h || '<div class="empty">Nothing found.</div>';
    box.hidden = false; markRes();
  }
  function markRes() { $('#results').querySelectorAll('a').forEach(a => a.classList.toggle('on', +a.dataset.k === resSel)); const a = $('#results a.on'); if (a) a.scrollIntoView({ block: 'nearest' }); }

  // ------------------------------------------------------------------ events
  function wire() {
    window.addEventListener('hashchange', route);
    document.addEventListener('click', e => {
      const t = e.target;
      const go = t.closest('[data-go]'); if (go) { location.hash = declHref(go.dataset.go).slice(1); return; }
      if (t.closest('[data-copy]')) { navigator.clipboard.writeText(location.href).then(() => { const b = t.closest('[data-copy]'); b.textContent = 'copied'; setTimeout(() => b.textContent = 'copy link', 1200); }); return; }
      const tg = t.closest('[data-toggle]'); if (tg) { const el = document.getElementById(tg.dataset.toggle); el.hidden = !el.hidden; tg.textContent = el.hidden ? 'show' : 'hide'; return; }
      const id = t.closest('.t-i.link');
      if (id && t.closest('#source, #card')) { const n = resolveIdent(id.dataset.id); if (n) location.hash = declHref(n).slice(1); return; }
      if (!t.closest('.searchbox')) $('#results').hidden = true;
      if (t.closest('#results a')) { $('#results').hidden = true; $('#q').blur(); }
      if (t.closest('#tree li a')) $('#tree').classList.remove('open');
    });
    const q = $('#q'); let timer;
    q.addEventListener('focus', () => { ensureSearch().then(() => { if (q.value) searchNow(q.value); }); if (q.value) searchNow(q.value); });
    q.addEventListener('input', () => { clearTimeout(timer); timer = setTimeout(() => searchNow(q.value), 60); });
    q.addEventListener('keydown', e => {
      if (e.key === 'ArrowDown') { resSel = Math.min(resSel + 1, resList.length - 1); markRes(); e.preventDefault(); }
      else if (e.key === 'ArrowUp') { resSel = Math.max(resSel - 1, 0); markRes(); e.preventDefault(); }
      else if (e.key === 'Enter') { const a = $('#results a.on'); if (a) { location.hash = a.getAttribute('href').slice(1); $('#results').hidden = true; q.blur(); } }
      else if (e.key === 'Escape') { $('#results').hidden = true; q.blur(); }
    });
    document.addEventListener('keydown', e => {
      if (e.key === '/' && document.activeElement !== q && !/input|textarea|select/i.test(document.activeElement.tagName)) { e.preventDefault(); q.focus(); q.select(); }
    });
    $('#themeToggle').addEventListener('click', () => {
      const cur = document.documentElement.getAttribute('data-theme') || (matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light');
      const nxt = cur === 'dark' ? 'light' : 'dark';
      document.documentElement.setAttribute('data-theme', nxt); localStorage.setItem('sb-theme', nxt);
    });
    $('#treeToggle').addEventListener('click', () => $('#tree').classList.toggle('open'));
  }

  function footer() {
    const c = META.counts;
    $('#foot').innerHTML = `<span><b>${esc(META.library)}</b></span>
      <span>commit <a href="${META.repo}/tree/${META.commit}" target="_blank" rel="noopener">${esc(META.commit.slice(0, 7))}</a></span>
      <span>Lean <b>${esc(META.lean)}</b></span><span>Mathlib <b>${esc(META.mathlib)}</b></span>
      <span>generated <b>${esc(META.generated)}</b></span>
      <span><b>${c.declarations}</b> declarations · <b>${c.modules}</b> modules · <b>${c.numberedItems}</b> numbered statements · <b>${c.roots}</b> roots</span>`;
  }

  async function init() {
    IDX = await getJSON('data/index.json');
    META = IDX.meta; KINDS = META.kinds; META.libPrefix = META.libPrefix || (IDX.modules[0] || '').split('.')[0];
    IDX.modules.forEach((m, k) => { modByName.set(m, k); modDecls.push([]); });
    IDX.decls.forEach((r, i) => {
      byName.set(r[0], i); modDecls[r[2]].push(i);
      const last = (r[5] || r[0]).split('.').pop();
      if (!bySuffix.has(last)) bySuffix.set(last, []); bySuffix.get(last).push(i);
    });
    IDX.items.forEach(r => itemsById.set(r[0], r));
    IDX.roots.forEach(r => rootsByName.set(r[0], r));
    $('#libname').textContent = META.library;
    footer(); buildTree(); wire();
    // wait briefly for KaTeX (deferred) so the first card renders its formulas
    for (let k = 0; k < 40 && !window.katex; k++) await new Promise(r => setTimeout(r, 50));
    await route();
  }
  init().catch(e => { document.body.insertAdjacentHTML('beforeend', `<div class="empty">Could not load the data: ${esc(e.message)}</div>`); console.error(e); });
})();
