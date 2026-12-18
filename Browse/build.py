#!/usr/bin/env python3
"""Rebuild the statement browser: extract (Lean), then post-process into the static site's data.

    python3 Browse/build.py                 # extract + post-process, using Browse/config.json
    python3 Browse/build.py --skip-extract  # post-process the last extraction only
    python3 Browse/build.py --config other.json

Reads:  the extractor's output (build/decls.jsonl), the library's sources at HEAD, the project's
        existing metadata (the comparison JSON, the reviewer checklist's main statements), and the
        human sidecar files (human/*.json).
Writes: site/data/ (index, per-module files, per-item files, per-root cones); seeds missing
        sidecar entries in human/ (never overwrites an existing entry).
"""
import argparse, collections, datetime, json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))


def sh(args, cwd):
    return subprocess.run(args, cwd=cwd, capture_output=True, text=True, check=True).stdout


# ---------------------------------------------------------------------------------------------
# configuration


def load_config(path):
    cfg = json.load(open(path))
    cfg['root'] = os.path.normpath(os.path.join(os.path.dirname(path), cfg.get('root', '..')))
    return cfg


# ---------------------------------------------------------------------------------------------
# step 1: extraction


def extract(cfg, out):
    root = cfg['root']
    run = os.path.join(HERE, 'build', '_run.lean')
    os.makedirs(os.path.dirname(run), exist_ok=True)
    body = open(os.path.join(HERE, 'extract', 'Extract.lean')).read()
    with open(run, 'w') as f:
        f.write(''.join(f'import {m}\n' for m in cfg['imports']) + body)
    env = dict(os.environ, SB_LIBS=','.join(cfg['libs']), SB_OUT=out)
    t = time.time()
    subprocess.run(['lake', 'env', 'lean', run], cwd=root, env=env, check=True)
    print(f'extraction: {time.time() - t:.0f} s', file=sys.stderr)


# ---------------------------------------------------------------------------------------------
# Lean source: where the statement ends and the proof begins

OPEN, CLOSE = '([{⟨⦃', ')]}⟩⦄'


def body_start(text, pos):
    """Offset of the first top-level `:=`, `where` or `|` alternative at or after `pos`, or None."""
    depth, i, n = 0, pos, len(text)
    while i < n:
        c = text[i]
        if text.startswith('--', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
            continue
        if text.startswith('/-', i):
            d, i = 1, i + 2
            while i < n and d:
                if text.startswith('/-', i):
                    d, i = d + 1, i + 2
                elif text.startswith('-/', i):
                    d, i = d - 1, i + 2
                else:
                    i += 1
            continue
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
            i += 1
            continue
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0:
            if text.startswith(':=', i):
                return i
            if text.startswith('where', i) and (i == 0 or not (text[i-1].isalnum() or text[i-1] in '_.')) \
                    and (i + 5 >= n or not (text[i+5].isalnum() or text[i+5] in "_'")):
                return i
            if c == '|' and text[text.rfind('\n', 0, i) + 1:i].strip() == '':
                return i
        i += 1
    return None


def line_offsets(text):
    offs = [0]
    for i, c in enumerate(text):
        if c == '\n':
            offs.append(i + 1)
    return offs


# ---------------------------------------------------------------------------------------------
# existing metadata: the comparison (numbered statements, G-items), the main statements

SECTION = re.compile(r'§(\d+)\.(\d+)')
NUMBER = re.compile(r'(?:Definition|Lemma|Proposition|Theorem|Corollary|Remark|Example|Exercise)s?\s+(\d+)\.(\d+)\.(\d+)'
                    r'|\((\d+)\.(\d+)\)')


def book_key(label, page, idnum):
    s = SECTION.search(label)
    sec = (int(s.group(1)), int(s.group(2))) if s else (99, 99)
    m = NUMBER.search(label)
    if m and m.group(1):
        num = (int(m.group(1)), int(m.group(2)), int(m.group(3)))
    elif m:
        num = (int(m.group(4)), 0, int(m.group(5)))
    else:
        num = (99, 99, 99)
    return [sec[0], sec[1], num[1], num[2], page or 0, idnum]


def load_items(cfg):
    path = os.path.join(cfg['root'], cfg['comparison'])
    data = json.load(open(path))
    items = []
    for it in data['items']:
        items.append({'id': it['id'], 'title': it['title'], 'verdict': it['verdict'],
                      'label': it['book']['label'], 'page': it['book'].get('page'),
                      'book': it['book']['statement'], 'bookNote': it['book'].get('note'),
                      'reading': it['lean']['statement'], 'refs': it['lean']['decls'],
                      'chips': it.get('chips', []), 'diff': it.get('diff', [])})
    pos = 0
    for g in data.get('notFormalized', []):          # numbering as in Exposition/build_comparison.py
        if isinstance(g.get('g'), int):
            k = g['g']
        else:
            pos += 1
            k = pos
        done = g.get('formalized') or []
        items.append({'id': f'G.{k}', 'title': g['title'],
                      'verdict': 'closed' if done else ('nothing' if g.get('nothing') else 'gap'),
                      'label': g['label'], 'page': g.get('page'), 'book': g['book'], 'bookNote': None,
                      'reading': g['instead'], 'refs': g.get('decls', []),
                      'chips': [f'proved in {v}' for v in done], 'diff': []})
    for i, it in enumerate(items):
        it['key'] = book_key(it['label'], it['page'], i)
        ch = SECTION.search(it['label'])
        idm = re.match(r'V(\d+)\.', it['id'])
        it['chapter'] = int(ch.group(1)) if ch else int(idm.group(1)) if idm else 0
    return items


def load_roots(cfg):
    if not cfg.get('roots'):
        return []
    data = json.load(open(os.path.join(cfg['root'], cfg['roots'])))
    out = []
    for t in data['tiers']:
        for label, name in t['mains']:
            out.append({'tier': t['key'], 'tierTitle': t['title'], 'label': label, 'name': name})
    return out


# ---------------------------------------------------------------------------------------------
# human layer

FIELDS = ('reading', 'book', 'faithfulness', 'status', 'notes')


def load_human(hdir):
    per_decl, items = {}, {}
    if not os.path.isdir(hdir):
        return per_decl, items
    for fn in sorted(os.listdir(hdir)):
        if not fn.endswith('.json'):
            continue
        d = json.load(open(os.path.join(hdir, fn)))
        if fn == '_items.json':
            items = d
        else:
            per_decl.update(d)
    return per_decl, items


def seed_human(hdir, modules_decls, decl_items, items, per_decl, item_h):
    """Create entries that do not exist yet; never change an existing one."""
    os.makedirs(hdir, exist_ok=True)
    added = 0
    p = os.path.join(hdir, '_items.json')
    for it in items:
        if it['id'] not in item_h:
            item_h[it['id']] = {'status': 'AI-drafted', 'faithfulness': None, 'notes': ''}
            added += 1
    json.dump(dict(sorted(item_h.items(), key=lambda kv: next((x['key'] for x in items if x['id'] == kv[0]), [999]))),
              open(p, 'w'), ensure_ascii=False, indent=1)
    for m, names in modules_decls.items():
        tagged = [n for n in names if n in decl_items]
        if not tagged:
            continue
        p = os.path.join(hdir, m + '.json')
        cur = json.load(open(p)) if os.path.exists(p) else {}
        changed = False
        for n in tagged:
            if n not in cur:
                cur[n] = {'reading': None, 'book': decl_items[n], 'faithfulness': None,
                          'status': 'unread', 'notes': ''}
                per_decl[n] = cur[n]
                changed = True
                added += 1
        if changed:
            json.dump(cur, open(p, 'w'), ensure_ascii=False, indent=1)
    return added


# ---------------------------------------------------------------------------------------------
# main


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--config', default=os.path.join(HERE, 'config.json'))
    ap.add_argument('--skip-extract', action='store_true')
    ap.add_argument('--no-seed', action='store_true', help='do not create missing sidecar entries')
    a = ap.parse_args()
    cfg = load_config(a.config)
    root = cfg['root']
    raw = os.path.join(HERE, 'build', cfg['id'] + '.jsonl')
    if not a.skip_extract:
        extract(cfg, raw)
    t0 = time.time()

    # --- read the extraction
    header, decls = None, []
    with open(raw) as f:
        for line in f:
            o = json.loads(line)
            if 'header' in o:
                header = o['header']
            else:
                decls.append(o)
    # declarations without a source range are generated by Lean (`mk.inj`, `sizeOf_spec`, `eq_def`, ...)
    generated = [d['n'] for d in decls if not d.get('r')]
    decls = [d for d in decls if d.get('r')]
    by_name = {d['n']: d for d in decls}

    # --- provenance
    commit = sh(['git', 'rev-parse', 'HEAD'], root).strip()
    lean_v = open(os.path.join(root, 'lean-toolchain')).read().strip().split(':')[-1]
    manifest = json.load(open(os.path.join(root, 'lake-manifest.json')))
    mathlib = next((p for p in manifest['packages'] if p['name'] == 'mathlib'), {})
    tracked = set(sh(['git', 'ls-files'], root).split('\n'))
    dirty = set(l[3:] for l in sh(['git', 'status', '--porcelain'], root).split('\n') if l)

    # --- modules and their sources (the text at HEAD when the file is committed and unchanged)
    modules = collections.OrderedDict()
    for m in header['modules']:
        modules[m] = []
    for d in decls:
        modules.setdefault(d['m'], []).append(d['n'])
    src, src_state = {}, {}
    for m in modules:
        rel = m.replace('.', '/') + '.lean'
        if rel in tracked and rel not in dirty:
            src[m] = sh(['git', 'show', f'HEAD:{rel}'], root)
            src_state[m] = 'commit'
        else:
            src[m] = open(os.path.join(root, rel)).read()
            src_state[m] = 'uncommitted' if rel not in tracked else 'modified'

    # --- kinds the extractor cannot see: Prop-valued instances, notations and macros
    NOTA = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:local|scoped|private)\s+)*(?:notation|macro|syntax|infixl?r?|prefix|postfix|macro_rules|elab)\b')
    for d in decls:
        text_lines = src[d['m']].split('\n')
        a_, b_, sel_line, sel_col, sel_end = d['r']
        sel = text_lines[sel_line - 1][sel_col:sel_end] if sel_line - 1 < len(text_lines) else ''
        if sel == 'instance':
            d['k'] = 'instance'
        elif d['k'] == 'def' and NOTA.match(text_lines[sel_line - 1]):
            d['k'] = 'notation'

    # --- statement text: for theorems and instances, the text up to the proof
    for d in decls:
        r = d.get('r')
        if not r:
            continue
        text = src[d['m']]
        offs = line_offsets(text)
        a_, b_, sel_line, sel_col, _ = r
        if d['k'] in ('theorem', 'instance', 'opaque') and sel_line - 1 < len(offs):
            start = offs[sel_line - 1] + sel_col
            bs = body_start(text, start)
            if bs is not None:
                ln = text.count('\n', 0, bs) + 1
                if ln <= b_:
                    d['pf'] = ln                        # the proof starts on this line
                    col = bs - offs[ln - 1]
                    d['pe'] = [ln, len(text[offs[ln - 1]:bs].encode('utf-16-le')) // 2]  # ... at this column
                    del col

    # --- names: short-form references (`Chapter1/ScBanach · ScScale`) to full names
    in_module = collections.defaultdict(dict)
    for d in decls:
        short = d['u'] or d['n']
        parts = short.split('.')
        for k in range(len(parts)):
            in_module[d['m']].setdefault('.'.join(parts[k:]), d['n'])
    prefix = cfg['libs'][0]
    items = load_items(cfg) if cfg.get('comparison') else []
    unresolved = []
    decl_items = collections.defaultdict(list)
    for it in items:
        full = []
        for ref in it['refs']:
            path, _, short = ref.partition(' · ')
            m = prefix + '.' + path.replace('/', '.')
            n = in_module.get(m, {}).get(short)
            if n is None:
                last = short.split('.')[-1]
                cands = [x for x in modules.get(m, []) if (by_name[x]['u'] or x).split('.')[-1] == last]
                n = cands[0] if len(cands) == 1 else None
            if n is None:
                unresolved.append((it['id'], ref))
                full.append(None)
            else:
                full.append(n)
                if it['id'] not in decl_items[n]:
                    decl_items[n].append(it['id'])
        it['decls'] = full
    roots = load_roots(cfg)
    for r in roots:
        if r['name'] not in by_name:
            unresolved.append(('root', r['name']))

    # --- used by, in-degree
    used_s, used_p = collections.defaultdict(list), collections.defaultdict(list)
    for d in decls:
        for c in d['sd']:
            if c in by_name:
                used_s[c].append(d['n'])
        for c in d['pd']:
            if c in by_name:
                used_p[c].append(d['n'])
    for d in decls:
        d['ub'] = sorted(used_s.get(d['n'], []))
        d['up'] = sorted(set(used_p.get(d['n'], [])) - set(d['ub']))
        d['deg'] = len(d['ub']) + len(d['up'])

    std = set(cfg.get('standardAxioms', ['propext', 'Classical.choice', 'Quot.sound']))

    # --- cones of the roots: library notions the statement rests on, to the Mathlib boundary
    inst = set()
    for d in decls:
        inst.update(d.get('si', []))

    def cone(n):
        seen, mathlib_b = set(), set()
        todo = [n]
        while todo:
            x = todo.pop()
            d = by_name[x]
            # a theorem's statement is its type; a definition's meaning is also its body
            nxt = list(d['sd']) + (d['pd'] if d['k'] != 'theorem' else [])
            for c in nxt:
                if c in by_name:
                    if c not in seen and c != n:
                        seen.add(c)
                        todo.append(c)
                elif c not in inst:
                    mathlib_b.add(c)
        return seen, mathlib_b

    # --- human layer
    hdir = os.path.join(HERE, 'human')
    per_decl, item_h = load_human(hdir)
    seeded = 0
    if not a.no_seed:
        seeded = seed_human(hdir, modules, decl_items, items, per_decl, item_h)

    # --- write the site data
    out = os.path.join(HERE, 'site', 'data')
    for sub in ('mod', 'item', 'cone'):
        os.makedirs(os.path.join(out, sub), exist_ok=True)
    mod_index = {m: i for i, m in enumerate(modules)}
    KINDS = ['theorem', 'def', 'abbrev', 'structure', 'class', 'inductive', 'instance', 'field',
             'constructor', 'axiom', 'opaque', 'quot', 'recursor', 'notation']
    root_set = {r['name'] for r in roots}

    def flags(d):
        f = 0
        if d['n'] in decl_items: f |= 1
        if d['n'] in root_set: f |= 2
        if set(d['ax']) - std: f |= 4
        if d['n'] in per_decl and per_decl[d['n']].get('reading'): f |= 8
        return f

    index_decls = []
    for d in sorted(decls, key=lambda d: (mod_index[d['m']], d['r'][0] if d.get('r') else 0)):
        index_decls.append([d['n'], KINDS.index(d['k']) if d['k'] in KINDS else 0, mod_index[d['m']],
                            d['deg'], flags(d)] + ([d['u']] if d['u'] else []))

    stdset = sorted(std)
    row_of = {r[0]: k for k, r in enumerate(index_decls)}   # library names are written as their index row
    for m, names in modules.items():
        nt, ix = [], {}

        def ids(xs):
            out = []
            for x in xs:
                if x not in ix:
                    ix[x] = len(nt)
                    nt.append(x)
                out.append(ix[x])
            return out
        ds = []
        for n in names:
            d = by_name[n]
            h = per_decl.get(n)
            si = set(d.get('si') or [])
            sd = [c for c in d['sd'] if c not in si or c in by_name]          # Mathlib instances left out
            pd = [c for c in d['pd'] if c not in inst or c in by_name]
            ax = None if sorted(d['ax']) == stdset else d['ax']               # None: exactly the standard three
            ds.append({k: v for k, v in {
                'n': n, 'u': d['u'], 'k': d['k'], 'r': d.get('r'), 'pf': d.get('pf'), 'pe': d.get('pe'),
                'doc': d['doc'], 'ty': d['ty'], 'sd': ids(sd), 'pd': ids(pd), 'ub': ids(d['ub']), 'up': ids(d['up']),
                'nsi': len(si - set(by_name)) or None, 'ax': ax, 'deg': d['deg'],
                'items': decl_items.get(n), 'h': h}.items() if v not in (None, [], '')})
        ds.sort(key=lambda x: x['r'][0] if x.get('r') else 0)
        json.dump({'m': m, 'file': m.replace('.', '/') + '.lean', 'state': src_state[m],
                   'src': src[m], 'nt': [row_of.get(x, x) for x in nt], 'decls': ds},
                  open(os.path.join(out, 'mod', m + '.json'), 'w'), ensure_ascii=False, separators=(',', ':'))

    # items, by chapter; book order and the item list in the index
    by_ch = collections.defaultdict(list)
    for it in items:
        by_ch[it['chapter']].append(it)
    # faithfulness: a value set by hand in human/_items.json wins; otherwise it follows the verdict
    fmap = cfg.get('faithfulnessFromVerdict') or {}
    for it in items:
        hv = (item_h.get(it['id']) or {}).get('faithfulness')
        it['faith'], it['faithBy'] = (hv, 'hand') if hv else (fmap.get(it['verdict']), 'verdict' if fmap.get(it['verdict']) else None)
    item_rows = []
    for it in sorted(items, key=lambda it: it['key']):
        h = item_h.get(it['id'], {})
        item_rows.append([it['id'], it['chapter'], it['label'], it['title'], it['verdict'],
                          h.get('status') or 'unread', it['faith'],
                          [x for x in it['decls'] if x]])
    for ch, its in by_ch.items():
        json.dump({it['id']: {'id': it['id'], 'title': it['title'], 'verdict': it['verdict'], 'label': it['label'],
                              'book': it['book'], 'bookNote': it['bookNote'], 'reading': it['reading'],
                              'chips': it['chips'], 'diff': it['diff'], 'decls': it['decls'], 'refs': it['refs'],
                              'faith': it['faith'], 'faithBy': it['faithBy'],
                              'h': item_h.get(it['id'])} for it in its},
                  open(os.path.join(out, 'item', f'ch{ch:02d}.json'), 'w'), ensure_ascii=False, separators=(',', ':'))

    # cones
    root_rows = []
    for i, r in enumerate(roots):
        if r['name'] not in by_name:
            continue
        seen, mb = cone(r['name'])
        groups = collections.defaultdict(list)
        for c in seen:
            groups[by_name[c]['m']].append([c, by_name[c]['k']])
        json.dump({'root': r['name'], 'label': r['label'],
                   'lib': {m: sorted(v) for m, v in sorted(groups.items(), key=lambda kv: mod_index[kv[0]])},
                   'mathlib': sorted(mb)},
                  open(os.path.join(out, 'cone', f'{i}.json'), 'w'), ensure_ascii=False, separators=(',', ':'))
        defs = sum(1 for c in seen if by_name[c]['k'] != 'theorem')
        root_rows.append([r['name'], r['label'], r['tier'], i, defs, len(mb)])
    tiers = []
    for r in roots:
        if not tiers or tiers[-1][0] != r['tier']:
            tiers.append([r['tier'], r['tierTitle']])

    kinds = collections.Counter(d['k'] for d in decls)
    nonstd = [d['n'] for d in decls if set(d['ax']) - std]
    counts = {'declarations': len(decls), 'modules': len(modules), 'kinds': dict(kinds.most_common()),
              'numberedItems': sum(1 for it in items if it['id'].startswith('V')),
              'gItems': sum(1 for it in items if it['id'].startswith('G')),
              'roots': len(root_rows), 'nonStandardAxioms': len(nonstd),
              'withDocstring': sum(1 for d in decls if d['doc']),
              'readings': sum(1 for h in per_decl.values() if h.get('reading')),
              'checked': sum(1 for h in list(per_decl.values()) + list(item_h.values())
                             if str(h.get('status') or '').startswith('checked'))}
    meta = {'library': cfg['title'], 'id': cfg['id'], 'repo': cfg['repo'], 'commit': commit,
            'lean': lean_v, 'mathlib': mathlib.get('inputRev') or mathlib.get('rev'),
            'mathlibRev': mathlib.get('rev'), 'generated': datetime.datetime.now().strftime('%Y-%m-%d %H:%M'),
            'counts': counts, 'kinds': KINDS, 'standardAxioms': sorted(std),
            'dirtyModules': [m for m in modules if src_state[m] != 'commit'],
            'libPrefix': cfg['libs'][0], 'rootsSource': cfg.get('roots'),
            'mathlibDocs': cfg.get('mathlibDocs', 'https://leanprover-community.github.io/mathlib4_docs/find/?pattern=')}
    json.dump({'meta': meta, 'modules': list(modules), 'decls': index_decls, 'items': item_rows,
               'roots': root_rows, 'tiers': tiers},
              open(os.path.join(out, 'index.json'), 'w'), ensure_ascii=False, separators=(',', ':'))

    # search index: names are in index.json; here the words of the readings
    def words(*xs):
        t = ' '.join(x or '' for x in xs).lower()
        t = re.sub(r'\$[^$]*\$', ' ', t)
        return ' '.join(sorted(set(re.findall(r"[a-z][a-z'-]{2,}", t))))
    json.dump({'items': [[it['id'], words(it['id'], it['label'], it['title'], it['reading'], it['book'])] for it in sorted(items, key=lambda it: it['key'])],
               'readings': [[n, words(h.get('reading'), h.get('notes'))] for n, h in per_decl.items() if h.get('reading')]},
              open(os.path.join(out, 'search.json'), 'w'), ensure_ascii=False, separators=(',', ':'))

    # remove data files of modules, chapters or roots that no longer exist
    written = {'mod': {m + '.json' for m in modules}, 'item': {f'ch{ch:02d}.json' for ch in by_ch},
               'cone': {f'{r[3]}.json' for r in root_rows}}
    for sub, keep in written.items():
        for fn in os.listdir(os.path.join(out, sub)):
            if fn.endswith('.json') and fn not in keep:
                os.remove(os.path.join(out, sub, fn))

    # report
    size = sum(os.path.getsize(os.path.join(dp, f)) for dp, _, fs in os.walk(out) for f in fs)
    rep = {'declarations': len(decls), 'generatedLeftOut': len(generated), 'modules': len(modules), 'unresolved': unresolved[:50],
           'unresolvedCount': len(unresolved), 'nonStandardAxioms': nonstd[:50], 'seeded': seeded,
           'dataBytes': size, 'indexBytes': os.path.getsize(os.path.join(out, 'index.json')),
           'dirtyModules': meta['dirtyModules'], 'postprocessSeconds': round(time.time() - t0, 1)}
    json.dump(rep, open(os.path.join(HERE, 'build', 'report.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in rep.items() if k not in ('unresolved',)}, indent=1))
    if unresolved:
        print('unresolved (first 10):', unresolved[:10])


if __name__ == '__main__':
    main()
