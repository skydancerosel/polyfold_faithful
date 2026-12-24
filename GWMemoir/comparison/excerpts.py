"""Cut the Lean statement of a declaration out of its file.

A definition, structure or instance is given whole. A theorem is given up to its proof. The variables, included
hypotheses and local notations the statement uses, which stand earlier in the file, are collected in front.
"""
import functools, re

OPEN, CLOSE = '([{⟨⦃', ')]}⟩⦄'
IDENT = re.compile(r"[^\W\d][\w'₀-₉ᵢⱼₙₖ⁺⁻]*", re.U)
COMMENT = re.compile(r'/-.*?-/|--[^\n]*', re.S)
KIND = re.compile(r'(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|local|scoped|irreducible_def)\s+)*'
                  r'(theorem|lemma|def|abbrev|structure|class|inductive|instance|irreducible_def)\b')


def blank(m):
    return re.sub(r'[^\n]', ' ', m[0])


@functools.lru_cache(None)
def commands(path):
    """The commands of a file as (first line, text), split at the lines that start in column 0."""
    lines = path.read_text().split('\n')
    bare = COMMENT.sub(blank, '\n'.join(lines)).split('\n')
    out = []
    for n, (raw, b) in enumerate(zip(lines, bare), 1):
        starts = bool(b[:1].strip()) and not re.match(r'[)\]}|⟩]|(where|by|deriving|termination_by|decreasing_by)\b', b)
        if starts or not out:
            out.append([n, [], []])
        out[-1][1].append(raw)
        out[-1][2].append(b)
    return [(n, '\n'.join(r), '\n'.join(b)) for n, r, b in out]


def groups(text):
    """The binder groups `(x : T)`, `{x : T}`, `[C x]` of a `variable` command."""
    out, depth, start = [], 0, 0
    for i, c in enumerate(text):
        if c in OPEN:
            if depth == 0:
                start = i
            depth += 1
        elif c in CLOSE:
            depth -= 1
            if depth == 0:
                out.append(' '.join(text[start:i + 1].split()))
    return out


def split_group(g):
    """Names bound by a group and the identifiers of its type; no names for an anonymous instance."""
    inner, depth = g.strip('⦃⦄')[0 if g[0] == '⦃' else 1:None if g[0] == '⦃' else -1], 0
    for i, c in enumerate(inner):
        depth += (c in OPEN) - (c in CLOSE)
        if c == ':' and depth == 0 and inner[i + 1:i + 2] != '=':
            return IDENT.findall(inner[:i]), set(IDENT.findall(inner[i + 1:])), True
    return [], set(IDENT.findall(inner)), g[0] == '['


def statement_end(bare):
    """Where the proof of a theorem starts: the first `:=` outside brackets that belongs to no `let`; or `|`."""
    depth = lets = 0
    for m in re.finditer(r':=|\b(?:let|have|letI|haveI)\b|[(\[{⟨⦃)\]}⟩⦄]|\n\s*\|(?=[^|]*=>)', bare):
        t = m[0]
        if t in OPEN:
            depth += 1
        elif t in CLOSE:
            depth -= 1
        elif depth == 0 and t == ':=':
            if lets == 0:
                return m.start()
            lets -= 1
        elif depth == 0 and t.lstrip().startswith('|') and lets == 0:
            return m.start()
        elif depth == 0 and t[0] in 'lh':
            lets += 1
    return len(bare)


def signature_names(text, kind_end):
    """The names bound in the signature, before the colon of the statement."""
    sig, depth, end = text[kind_end:], 0, None
    for i, c in enumerate(sig):
        depth += (c in OPEN) - (c in CLOSE)
        if depth == 0 and (c == ':' or re.match(r'\s(where|extends)\b', sig[i:])):
            end = i
            break
    return [x for g in groups(sig[:end]) for h in [split_group(g)] if h[2] for x in h[0]]


def excerpt(path, line, lean=None):
    """(context, text, kind) of the declaration standing at `line` of the file.

    `lean` lists the names of the binders Lean recorded for it, `[]` for an instance; it decides which
    variables are shown. Without it they are found from the names occurring in the text.
    """
    scopes, once, dropped = [[]], [], []
    cmds = commands(path)
    for k, (n, raw, bare) in enumerate(cmds):
        size = raw.count('\n') + 1
        head = bare.strip()
        here = n <= line < n + size
        word = re.match(r'[\w#]+', head)
        word = word[0] if word else ''
        if here:
            break
        if word in ('namespace', 'section') or re.match(r'(noncomputable|public)\s+section', head):
            scopes.append([])
        elif word == 'end' and len(scopes) > 1:
            scopes.pop()
        elif word in ('variable', 'include') or re.match(r'(local |scoped )?notation', head):
            entry = ('variable' if word == 'variable' else 'include' if word == 'include' else 'notation',
                     re.sub(r'\s+in$', '', head))
            if re.search(r'\sin$', head):
                once.append(entry)
                continue
            scopes[-1].append(entry)
        elif word == 'omit' and re.search(r'\sin$', head):
            dropped += groups(head)
        if word not in ('variable', 'include', 'omit', 'open', 'set_option', ''):
            once, dropped = [], []
    else:
        raise LookupError(f'{path}:{line}')
    m = KIND.search(bare)
    if not m:
        raise LookupError(f'{path}:{line}: no declaration')
    kind = m[1]
    if kind in ('theorem', 'lemma'):
        cut = statement_end(bare)
        text = raw[:cut].rstrip() + ' := …'
        code = bare[:cut]
    else:
        text, code = raw[:len(bare.rstrip())], bare
    entries = [e for s in scopes for e in s] + once
    used = set(IDENT.findall(code))
    for t, body in entries:
        if t == 'include':
            used |= set(IDENT.findall(body)) - {'include'}
    notes = []
    for t, body in entries:
        if t == 'notation':
            tok = [x.strip() for x in re.findall(r'"([^"]+)"', body)]
            if tok and all(x in code for x in tok):
                notes.append(body)
                used |= set(IDENT.findall(body.split('=>')[-1]))
    binders = [(g, *split_group(g)) for t, body in entries if t == 'variable' for g in groups(body[len('variable'):]) if g not in dropped]
    bound = {x for _, names, _, typed in binders if typed for x in names}
    keep, changed = {}, True
    if lean is not None:
        sig = signature_names(code, m.end())
        named = [x for x in lean if x != '[]']
        at = next((i for i in range(len(named) + 1) if len(named) >= i + len(sig) and all(s in ('_', x) for s, x in zip(sig, named[i:]))), None)
        if not sig:  # then the variables are the longest run of names that are variables
            at = next((i for i, x in enumerate(named) if x not in bound), len(named))
        if at is None:
            raise LookupError(f'{path}:{line}: binders {named} do not contain {sig}')
        want = set(named[:at])
        for i in reversed(range(len(binders))):
            g, names, deps, typed = binders[i]
            if typed and names and g[0] != '[' and set(names) & want:
                mine = [x for x in names if x in want]
                keep[i] = g if mine == names else g[0] + ' '.join(mine) + ' :' + g.split(' :', 1)[1]
                want -= set(mine)
        if want:
            raise LookupError(f'{path}:{line}: no variable binds {want}')
        have = set(named[:at])
        for i, (g, names, deps, typed) in enumerate(binders):
            if g[0] == '[' and deps & bound and deps & bound <= have and g not in keep.values():
                keep[i] = g
        changed = False
    while changed:
        changed = False
        for i, (g, names, deps, typed) in enumerate(binders):
            if i in keep or not typed:
                continue
            local = deps & bound
            if (set(names) & used) if names and g[0] != '[' else (local and local <= used):
                keep[i] = g
                used |= deps
                changed = True
    context, row = notes, ''
    for i in sorted(keep):
        g = keep[i]
        if row and len(row) + len(g) > 96:
            context.append(row)
            row = ''
        row = f'{row} {g}' if row else f'variable {g}'
    return '\n'.join(context + ([row] if row else [])).replace('\n(', '\n  (').replace('\n[', '\n  [').replace('\n{', '\n  {'), text, kind
