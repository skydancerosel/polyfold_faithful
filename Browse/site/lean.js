// A small Lean 4 highlighter: comments, strings, keywords, identifiers, numbers.
// highlightLines(text) returns an array of HTML strings, one per source line; tokens that span
// several lines (block comments, strings) are closed and reopened at each line break.
(function () {
  const KW = new Set(('theorem lemma def abbrev structure class instance inductive where fun λ let have show from by at with ' +
    'match if then else do return namespace end section variable variables open import noncomputable private protected ' +
    'universe deriving extends calc mutual set_option attribute local scoped example axiom opaque macro syntax notation ' +
    'infix infixl infixr prefix postfix termination_by decreasing_by in this suffices obtain rcases intro intros exact ' +
    'apply refine simp rw rwa omega linarith nlinarith positivity ring field_simp norm_num constructor use exists ' +
    'unfold induction cases rintro filter_upwards gcongr aesop tauto decide exfalso contradiction congr ext funext ' +
    'specialize classical push_neg by_contra by_cases split_ifs subst simpa convert continuity measurability fun_prop ' +
    'irreducible_def export include omit public meta').split(' '));
  const DECL = new Set('theorem lemma def abbrev structure class instance inductive axiom opaque example'.split(' '));
  const esc = s => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  const isIdStart = c => /[\p{L}_]/u.test(c) && c !== 'λ' && c !== 'Π' && c !== 'Σ';
  const isId = c => /[\p{L}\p{N}_'!?₀-₉ₐ-ₜᵢ-ᵪ]/u.test(c) && c !== 'λ';

  function tokens(t) {
    const out = []; let i = 0; const n = t.length;
    const push = (cls, s) => out.push([cls, s]);
    while (i < n) {
      const c = t[i];
      if (c === '-' && t[i + 1] === '-') {
        let j = t.indexOf('\n', i); if (j < 0) j = n; push('c', t.slice(i, j)); i = j; continue;
      }
      if (c === '/' && t[i + 1] === '-') {
        let d = 1, j = i + 2; const doc = t[j] === '-' || t[j] === '!';
        while (j < n && d) {
          if (t[j] === '/' && t[j + 1] === '-') { d++; j += 2; }
          else if (t[j] === '-' && t[j + 1] === '/') { d--; j += 2; }
          else j++;
        }
        push(doc ? 'dc' : 'c', t.slice(i, j)); i = j; continue;
      }
      if (c === '"') {
        let j = i + 1; while (j < n && t[j] !== '"') j += t[j] === '\\' ? 2 : 1;
        push('s', t.slice(i, j + 1)); i = j + 1; continue;
      }
      if (/[0-9]/.test(c) && !(i > 0 && isId(t[i - 1]))) {
        let j = i; while (j < n && /[0-9.]/.test(t[j])) j++;
        push('n', t.slice(i, j)); i = j; continue;
      }
      if (c === '«') { let j = t.indexOf('»', i); if (j < 0) j = n - 1; push('i', t.slice(i, j + 1)); i = j + 1; continue; }
      if (isIdStart(c)) {
        let j = i;
        while (j < n && (isId(t[j]) || (t[j] === '.' && j + 1 < n && (isIdStart(t[j + 1]) || t[j + 1] === '«')))) j++;
        const w = t.slice(i, j);
        if (KW.has(w)) push(DECL.has(w) ? 'kd' : 'k', w);
        else if (w === 'sorry' || w === 'admit') push('err', w);
        else if (w === 'Type' || w === 'Prop' || w === 'Sort') push('ty', w);
        else push('i', w);
        i = j; continue;
      }
      if (c === '@' && t[i + 1] === '[') { let j = t.indexOf(']', i); if (j < 0) j = n - 1; push('a', t.slice(i, j + 1)); i = j + 1; continue; }
      let j = i + 1;
      while (j < n && !/[\s\p{L}_0-9"\-\/«@]/u.test(t[j])) j++;
      push('p', t.slice(i, j)); i = j;
    }
    return out;
  }

  function highlightLines(text) {
    const lines = [''];
    for (const [cls, s] of tokens(text)) {
      const parts = s.split('\n');
      parts.forEach((p, k) => {
        if (k > 0) lines.push('');
        if (!p) return;
        if (cls === 'p') lines[lines.length - 1] += esc(p);
        else if (cls === 'i') lines[lines.length - 1] += `<span class="t-i" data-id="${esc(p)}">${esc(p)}</span>`;
        else lines[lines.length - 1] += `<span class="t-${cls}">${esc(p)}</span>`;
      });
    }
    return lines;
  }
  window.LeanHL = { highlightLines, esc };
})();
