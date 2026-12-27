import SFT.Hamiltonian.RigidCount

/-!
# The trivial cylinders of a joined building give no sign

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8.

Two curves `v` (below) and `u` (above) are joined along some of the positive ends of `v` and some of the negative ends of `u`. On the ends which are not matched there are trivial cylinders, so that the building has two floors `v⁺`, `u⁺` and at its interface all ends are matched. The orientations of the floors are written as words in the ends:
for `u⁺` the word is `P_u P̂ N_u N̂`, with the ends `p̂` (top), `n̂` (bottom) of the cylinders over the free ends of `v`; for `v⁺` it is `P_v P̌ N_v Ň`, with the ends `p̌`, `ň` of the cylinders below the free ends of `u`. The two ends of a cylinder have the same parity.

* `koszulExp_flatMap`: letters may be replaced by blocks of the same parity;
* `koszulExp_blocks`: even blocks can be moved without a sign;
* **`koszulExp_cylinders`**: the sign which brings the word of `u⁺` and `v⁺` into the order (pairs at the interface) `P_u P̂ Ň N_v`, together with the signs which split off the cylinders from `u⁺` and `v⁺`, is the sign for `u` and `v` alone, where the free end of a cylinder takes the place of the end to which the cylinder is attached;
* **`Building.faceSign_eq_cylinders`**: so this sign is `faceSign`;
* `Building.faceSign_one`: for one matched pair and no other ends at the interface the sign is `1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace SFT.Weyl

open List

variable {S L : Type*} (π : S → ZMod 2) (ϖ : L → ZMod 2)

/-- **Letters can be replaced by blocks of the same parity.** -/
theorem koszulExp_flatMap {g : S → List L} (hg : ∀ x, wpar ϖ (g x) = π x) {s t : List S} (h : s.Perm t) (hs : (s.flatMap g).Nodup) (hs' : s.Nodup) : koszulExp ϖ (s.flatMap g) (t.flatMap g) = koszulExp π s t := by
  have key : ∀ {l : List S}, wpar ϖ (l.flatMap g) = wpar π l := fun {l} => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [flatMap_cons, wpar_append, ih, hg, wpar_cons]
  induction h with
  | nil => simp
  | @cons x s t h ih =>
    rw [flatMap_cons, flatMap_cons]
    rw [flatMap_cons] at hs
    have h1 := koszulExp_append ϖ (g x) [] (h.flatMap_right g) (by simpa using hs)
    have h2 := koszulExp_append π [x] [] h (by simpa using hs')
    simp only [append_nil, singleton_append] at h1 h2
    rw [h1, h2]
    exact ih (nodup_append.1 hs).2.1 (nodup_cons.1 hs').2
  | swap x y s =>
    simp only [flatMap_cons] at hs ⊢
    have h1 := koszulExp_append ϖ [] (s.flatMap g) (a := g y ++ g x) (b := g x ++ g y) perm_append_comm (by simpa using hs)
    have h2 := koszulExp_append π [] s (a := [y] ++ [x]) (b := [x] ++ [y]) perm_append_comm (by simpa using hs')
    rw [koszulExp_swap ϖ (by rw [← append_assoc] at hs; exact (nodup_append.1 hs).1)] at h1
    rw [koszulExp_swap π (by have : ([y] ++ [x] ++ s).Nodup := hs'; exact (nodup_append.1 this).1)] at h2
    simp only [nil_append, append_assoc, singleton_append, cons_append] at h1 h2
    rw [h1, h2, hg, hg]
    simp
  | @trans s t r h h' ih ih' =>
    rw [koszulExp_trans ϖ (h.flatMap_right g) (h'.flatMap_right g) hs, koszulExp_trans π h h' hs', ih hs hs', ih' ((h.flatMap_right g).nodup_iff.1 hs) (h.nodup_iff.1 hs')]

/-- An even block can be moved over a word. -/
theorem koszulExp_even {A e B C : List L} (he : wpar ϖ e = 0) (h : (A ++ e ++ B ++ C).Nodup) : koszulExp ϖ (A ++ e ++ B ++ C) (A ++ B ++ e ++ C) = 0 := by
  have h0 : (A ++ (e ++ B) ++ C).Nodup := by simpa [append_assoc] using h
  have h1 := koszulExp_append ϖ A C (a := e ++ B) (b := B ++ e) perm_append_comm h0
  rw [koszulExp_swap ϖ (nodup_append.1 (nodup_append.1 h0).1).2.1, he, zero_mul] at h1
  simpa [append_assoc] using h1

/-- **Even blocks can be collected.** Let `g x` be `m x` together with an even block `e x`, in the order `m x, e x` or `e x, m x`. Then the word of the blocks `g x` can be brought into the order (letters `m x`) (blocks `e x`) without a sign. -/
theorem koszulExp_blocks {g e : S → List L} {m : S → L} (he : ∀ x, wpar ϖ (e x) = 0) (hg : ∀ x, g x = m x :: e x ∨ g x = e x ++ [m x]) (s : List S) (hs : (s.flatMap g).Nodup) :
    (s.flatMap g).Perm (s.map m ++ s.flatMap e) ∧ koszulExp ϖ (s.flatMap g) (s.map m ++ s.flatMap e) = 0 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [flatMap_cons] at hs
    obtain ⟨h1, h2⟩ := ih (nodup_append.1 hs).2.1
    have h3 : (g x).Perm ([m x] ++ e x) := by
      rcases hg x with h | h
      · rw [h]; exact Perm.refl _
      · rw [h]; exact perm_append_comm
    have h4 : koszulExp ϖ (g x) ([m x] ++ e x) = 0 := by
      have hn := (nodup_append.1 hs).1
      rcases hg x with h | h
      · rw [h] at hn ⊢; exact koszulExp_self ϖ hn
      · rw [h] at hn ⊢; rw [koszulExp_swap ϖ hn, he, zero_mul]
    have p1 : (g x ++ s.flatMap g).Perm (g x ++ (s.map m ++ s.flatMap e)) := h1.append_left _
    have p2 : (g x ++ (s.map m ++ s.flatMap e)).Perm ([m x] ++ e x ++ (s.map m ++ s.flatMap e)) := h3.append_right _
    have p3 : ([m x] ++ e x ++ (s.map m ++ s.flatMap e)).Perm ([m x] ++ s.map m ++ e x ++ s.flatMap e) := by
      rw [← append_assoc]
      exact Perm.append_right _ (by rw [append_assoc, append_assoc]; exact perm_append_comm.append_left _)
    have n1 := p1.nodup_iff.1 hs
    have n2 := p2.nodup_iff.1 n1
    have e1 := koszulExp_append ϖ (g x) [] h1 (by simpa using hs)
    have e2 := koszulExp_append ϖ [] (s.map m ++ s.flatMap e) h3 (by simpa using n1)
    have e3 := koszulExp_even ϖ (A := [m x]) (e := e x) (B := s.map m) (C := s.flatMap e) (he x) (by simpa [append_assoc] using n2)
    simp only [append_nil, nil_append] at e1 e2
    have hgoal : (x :: s).map m ++ (x :: s).flatMap e = [m x] ++ s.map m ++ e x ++ s.flatMap e := by simp
    rw [hgoal, flatMap_cons]
    refine ⟨(p1.trans p2).trans p3, ?_⟩
    rw [koszulExp_trans ϖ (p1.trans p2) p3 hs, koszulExp_trans ϖ p1 p2 hs, e1, e2, h2, h4, zero_add, zero_add, ← append_assoc]
    exact e3

/-- Even blocks can be rearranged among each other without a sign. -/
theorem koszulExp_flatMap_even {e : S → List L} (he : ∀ x, wpar ϖ (e x) = 0) {s t : List S} (h : s.Perm t) (hs : (s.flatMap e).Nodup) (hs' : s.Nodup) : koszulExp ϖ (s.flatMap e) (t.flatMap e) = 0 := by
  rw [koszulExp_flatMap (fun _ => 0) ϖ he h hs hs']
  have : ∀ (ρ : S → ℕ) (l : List S), invs (fun _ => (0 : ZMod 2)) ρ l = 0 := fun ρ l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [invs_cons, ih, cr]; simp
  exact this _ _

/-! ## The ends of the trivial cylinders -/

/-- The letters: `z` itself, and the two ends of a trivial cylinder at `z`, `(z, false)` at the interface and `(z, true)` the free end. -/
abbrev CylLetter (S : Type*) : Type _ := S ⊕ (S × Bool)

/-- The ends of a cylinder at `z` have the parity of `z`. -/
def cylPar : CylLetter S → ZMod 2 := Sum.elim π fun z => π z.1

/-- An end of one of the curves. -/
abbrev own (z : S) : CylLetter S := Sum.inl z
/-- The end at the interface of the cylinder at `z`. -/
abbrev ifc (z : S) : CylLetter S := Sum.inr (z, false)
/-- The free end of the cylinder at `z`. -/
abbrev fre (z : S) : CylLetter S := Sum.inr (z, true)

/-- **The trivial cylinders give no sign.** `P_u, N_u, P_v, N_v` are the ends of `u` and `v`, `pr` the word of the matched pairs, `fP` the ends of `P_v` and `fN` the ends of `N_u` which are not matched. The upper floor has the word `P_u P̂ N_u N̂`, the lower floor `P_v P̌ N_v Ň`; at the interface the pairs are those of `pr`,
the pairs `(n̂_x, x)` for `x ∈ fP` and `(y, p̌_y)` for `y ∈ fN`. The sign of the two floors, times the signs which split off the cylinders `(p̂_x, n̂_x)` and `(p̌_y, ň_y)`, is the sign for `u` and `v` alone. -/
theorem koszulExp_cylinders {Pu Nu Pv Nv pr fP fN : List S} (hs : (Pu ++ Nu ++ Pv ++ Nv).Nodup) (hp : (Pu ++ Nu ++ Pv ++ Nv).Perm (pr ++ Pu ++ fP ++ fN ++ Nv)) :
    koszulExp (cylPar π) ((Pu.map own ++ fP.map fre ++ Nu.map own ++ fP.map ifc) ++ (Pv.map own ++ fN.map ifc ++ Nv.map own ++ fN.map fre))
        (pr.map own ++ (fP.flatMap (fun x => [ifc x, own x]) ++ fN.flatMap (fun y => [own y, ifc y])) ++ (Pu.map own ++ fP.map fre ++ fN.map fre ++ Nv.map own)) +
      koszulExp (cylPar π) (Pu.map own ++ fP.map fre ++ Nu.map own ++ fP.map ifc) (Pu.map own ++ Nu.map own ++ fP.flatMap fun x => [fre x, ifc x]) +
      koszulExp (cylPar π) (Pv.map own ++ fN.map ifc ++ Nv.map own ++ fN.map fre) (Pv.map own ++ Nv.map own ++ fN.flatMap fun y => [ifc y, fre y]) =
    koszulExp π (Pu ++ Nu ++ Pv ++ Nv) (pr ++ Pu ++ fP ++ fN ++ Nv) := by
  classical
  have ht := hp.nodup_iff.1 hs
  have d0 : ∀ z, z ∈ fP → z ∉ fN ∧ z ∉ pr ∧ z ∉ Pu ∧ z ∉ Nv := fun z hz => by
    simp only [nodup_append, mem_append] at ht
    exact ⟨fun h => ht.1.2.2 z (Or.inr hz) z h rfl, fun h => ht.1.1.2.2 z (Or.inl h) z hz rfl, fun h => ht.1.1.2.2 z (Or.inr h) z hz rfl, fun h => ht.2.2 z (Or.inl (Or.inr hz)) z h rfl⟩
  have d1 : ∀ z, z ∈ fN → z ∉ pr ∧ z ∉ Pu ∧ z ∉ Nv := fun z hz => by
    simp only [nodup_append, mem_append] at ht
    exact ⟨fun h => ht.1.2.2 z (Or.inl (Or.inl h)) z hz rfl, fun h => ht.1.2.2 z (Or.inl (Or.inr h)) z hz rfl, fun h => ht.2.2 z (Or.inr hz) z h rfl⟩
  let g : S → List (CylLetter S) := fun z => if z ∈ fP then [fre z, ifc z, own z] else if z ∈ fN then [own z, ifc z, fre z] else [own z]
  let e : S → List (CylLetter S) := fun z => if z ∈ fP then [fre z, ifc z] else if z ∈ fN then [ifc z, fre z] else []
  let e' : S → List (CylLetter S) := fun z => if z ∈ fP then [ifc z, own z] else if z ∈ fN then [own z, ifc z] else []
  let m' : S → CylLetter S := fun z => if z ∈ fP ∨ z ∈ fN then fre z else own z
  have two : ∀ a : ZMod 2, a + a = 0 := zmod_two_self
  have hgπ : ∀ z, wpar (cylPar π) (g z) = π z := fun z => by
    simp only [g]; split_ifs <;> simp [cylPar] <;> linear_combination two (π z)
  have heπ : ∀ z, wpar (cylPar π) (e z) = 0 := fun z => by
    simp only [e]; split_ifs <;> simp [cylPar] <;> exact two _
  have heπ' : ∀ z, wpar (cylPar π) (e' z) = 0 := fun z => by
    simp only [e']; split_ifs <;> simp [cylPar] <;> exact two _
  have hge : ∀ z, g z = own z :: e z ∨ g z = e z ++ [own z] := fun z => by
    simp only [g, e]; split_ifs <;> simp
  have hge' : ∀ z, g z = m' z :: e' z ∨ g z = e' z ++ [m' z] := fun z => by
    simp only [g, e', m']; split_ifs <;> simp_all
  set s := Pu ++ Nu ++ Pv ++ Nv with hsdef
  set t := pr ++ Pu ++ fP ++ fN ++ Nv with htdef
  have hG : (s.flatMap g).Nodup := by
    refine nodup_flatMap.2 ⟨fun z _ => ?_, hs.imp fun {a b} hab => ?_⟩
    · simp only [g]; split_ifs <;> simp
    · intro w hw hw'
      have hf : ∀ z, w ∈ g z → Sum.elim id (fun q : S × Bool => q.1) w = z := fun z hz => by
        simp only [g] at hz
        split_ifs at hz <;> simp only [mem_cons, not_mem_nil, or_false] at hz
        · rcases hz with h | h | h <;> rw [h] <;> rfl
        · rcases hz with h | h | h <;> rw [h] <;> rfl
        · rw [hz]; rfl
      exact hab ((hf a hw).symm.trans (hf b hw'))
  have hG' : (t.flatMap g).Nodup := (hp.flatMap_right g).nodup_iff.1 hG
  -- the blocks over `t`
  have nil_of : ∀ {l : List S} {k : S → List (CylLetter S)}, (∀ z ∈ l, k z = []) → l.flatMap k = [] := fun h => flatMap_eq_nil_iff.2 h
  have te : t.flatMap e = fP.flatMap (fun x => [fre x, ifc x]) ++ fN.flatMap fun y => [ifc y, fre y] := by
    have h1 : pr.flatMap e = [] := nil_of fun z hz => by simp only [e]; rw [if_neg fun h => (d0 z h).2.1 hz, if_neg fun h => (d1 z h).1 hz]
    have h2 : Pu.flatMap e = [] := nil_of fun z hz => by simp only [e]; rw [if_neg fun h => (d0 z h).2.2.1 hz, if_neg fun h => (d1 z h).2.1 hz]
    have h3 : Nv.flatMap e = [] := nil_of fun z hz => by simp only [e]; rw [if_neg fun h => (d0 z h).2.2.2 hz, if_neg fun h => (d1 z h).2.2 hz]
    have h4 : fP.flatMap e = fP.flatMap (fun x => [fre x, ifc x]) := flatMap_congr fun z hz => if_pos hz
    have h5 : fN.flatMap e = fN.flatMap (fun y => [ifc y, fre y]) := flatMap_congr fun z hz => by simp only [e]; rw [if_neg fun h => (d0 z h).1 hz, if_pos hz]
    simp only [htdef, flatMap_append, h1, h2, h3, h4, h5, nil_append, append_nil]
  have te' : t.flatMap e' = fP.flatMap (fun x => [ifc x, own x]) ++ fN.flatMap fun y => [own y, ifc y] := by
    have h1 : pr.flatMap e' = [] := nil_of fun z hz => by simp only [e']; rw [if_neg fun h => (d0 z h).2.1 hz, if_neg fun h => (d1 z h).1 hz]
    have h2 : Pu.flatMap e' = [] := nil_of fun z hz => by simp only [e']; rw [if_neg fun h => (d0 z h).2.2.1 hz, if_neg fun h => (d1 z h).2.1 hz]
    have h3 : Nv.flatMap e' = [] := nil_of fun z hz => by simp only [e']; rw [if_neg fun h => (d0 z h).2.2.2 hz, if_neg fun h => (d1 z h).2.2 hz]
    have h4 : fP.flatMap e' = fP.flatMap (fun x => [ifc x, own x]) := flatMap_congr fun z hz => if_pos hz
    have h5 : fN.flatMap e' = fN.flatMap (fun y => [own y, ifc y]) := flatMap_congr fun z hz => by simp only [e']; rw [if_neg fun h => (d0 z h).1 hz, if_pos hz]
    simp only [htdef, flatMap_append, h1, h2, h3, h4, h5, nil_append, append_nil]
  have tm' : t.map m' = pr.map own ++ (Pu.map own ++ fP.map fre ++ fN.map fre ++ Nv.map own) := by
    have h1 : pr.map m' = pr.map own := map_congr_left fun z hz => if_neg fun h => h.elim (fun h => (d0 z h).2.1 hz) fun h => (d1 z h).1 hz
    have h2 : Pu.map m' = Pu.map own := map_congr_left fun z hz => if_neg fun h => h.elim (fun h => (d0 z h).2.2.1 hz) fun h => (d1 z h).2.1 hz
    have h3 : Nv.map m' = Nv.map own := map_congr_left fun z hz => if_neg fun h => h.elim (fun h => (d0 z h).2.2.2 hz) fun h => (d1 z h).2.2 hz
    have h4 : fP.map m' = fP.map fre := map_congr_left fun z hz => if_pos (Or.inl hz)
    have h5 : fN.map m' = fN.map fre := map_congr_left fun z hz => if_pos (Or.inr hz)
    simp only [htdef, map_append, h1, h2, h3, h4, h5, append_assoc]
  set EP := fP.flatMap (fun x => [fre x, ifc x]) with hEP
  set EN := fN.flatMap (fun y => [ifc y, fre y]) with hEN
  set FF := fP.flatMap (fun x => [ifc x, own x]) ++ fN.flatMap fun y => [own y, ifc y] with hFF
  have wEP : wpar (cylPar π) EP = 0 := by
    have : ∀ l : List S, wpar (cylPar π) (l.flatMap fun x => [fre x, ifc x]) = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih => rw [flatMap_cons, wpar_append, ih]; simpa [cylPar] using two _
    exact this _
  have wFF : wpar (cylPar π) FF = 0 := by
    have : ∀ l : List S, wpar (cylPar π) (l.flatMap e') = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih => rw [flatMap_cons, wpar_append, ih, heπ', add_zero]
    rw [← te']; exact this _
  clear_value FF EP EN
  -- the words
  obtain ⟨a1, a2⟩ := koszulExp_blocks (cylPar π) heπ hge s hG
  obtain ⟨b1, b2⟩ := koszulExp_blocks (cylPar π) heπ' hge' t hG'
  have a3 : (s.map own ++ s.flatMap e).Perm (s.map own ++ t.flatMap e) := (hp.flatMap_right e).append_left _
  have na3 := a1.nodup_iff.1 hG
  have a4 : koszulExp (cylPar π) (s.map own ++ s.flatMap e) (s.map own ++ t.flatMap e) = 0 := by
    have h1 := koszulExp_append (cylPar π) (s.map own) [] (hp.flatMap_right e) (by simpa using na3)
    simp only [append_nil] at h1
    rw [h1]
    exact koszulExp_flatMap_even (cylPar π) heπ hp (nodup_append.1 na3).2.1 hs
  have na4 := a3.nodup_iff.1 na3
  rw [te] at a3 a4 na4
  set mid := (Pu.map own ++ Nu.map own ++ EP) ++ (Pv.map own ++ Nv.map own ++ EN) with hmid
  have eA : s.map own ++ (EP ++ EN) = (Pu.map own ++ Nu.map own) ++ (Pv.map own ++ Nv.map own) ++ EP ++ EN := by simp [hsdef, append_assoc]
  have eM : mid = (Pu.map own ++ Nu.map own) ++ EP ++ (Pv.map own ++ Nv.map own) ++ EN := by simp [hmid, append_assoc]
  have c1 : mid.Perm (s.map own ++ (EP ++ EN)) := by
    rw [eA, eM]
    refine Perm.append_right _ ?_
    rw [append_assoc, append_assoc _ _ EP]
    exact perm_append_comm.append_left _
  have nmid := c1.nodup_iff.2 na4
  have c2 : koszulExp (cylPar π) mid (s.map own ++ (EP ++ EN)) = 0 := by
    rw [eM] at nmid
    rw [eA, eM]
    exact koszulExp_even (cylPar π) wEP nmid
  have e1 : t.map m' ++ t.flatMap e' = pr.map own ++ (Pu.map own ++ fP.map fre ++ fN.map fre ++ Nv.map own) ++ FF := by rw [tm', te']
  set dst := pr.map own ++ FF ++ (Pu.map own ++ fP.map fre ++ fN.map fre ++ Nv.map own) with hdst
  have c3 : dst.Perm (t.map m' ++ t.flatMap e') := by
    rw [e1, hdst, append_assoc (pr.map own) FF, append_assoc (pr.map own) _ FF]
    exact perm_append_comm.append_left _
  have ndst := c3.nodup_iff.2 (b1.nodup_iff.1 hG')
  rw [hdst] at ndst
  have c4 : koszulExp (cylPar π) dst (t.map m' ++ t.flatMap e') = 0 := by
    have h1 := koszulExp_even (cylPar π) (A := pr.map own) (e := FF) (B := Pu.map own ++ fP.map fre ++ fN.map fre ++ Nv.map own) (C := []) wFF (by simpa using ndst)
    rw [e1, hdst]
    simpa using h1
  -- the two floors
  have q1 : (Pu.map own ++ fP.map fre ++ Nu.map own ++ fP.map ifc).Perm (Pu.map own ++ Nu.map own ++ EP) := by
    have h1 : (fP.map fre ++ fP.map ifc).Perm EP := by
      have := map_append_flatMap_perm fP (fre : S → CylLetter S) fun x => [ifc x]
      simpa [hEP, ← map_eq_flatMap] using this
    refine Perm.trans ?_ (h1.append_left _)
    simp only [append_assoc]
    refine Perm.append_left _ ?_
    rw [← append_assoc, ← append_assoc]
    exact perm_append_comm.append_right _
  have q2 : (Pv.map own ++ fN.map ifc ++ Nv.map own ++ fN.map fre).Perm (Pv.map own ++ Nv.map own ++ EN) := by
    have h1 : (fN.map ifc ++ fN.map fre).Perm EN := by
      have := map_append_flatMap_perm fN (ifc : S → CylLetter S) fun x => [fre x]
      simpa [hEN, ← map_eq_flatMap] using this
    refine Perm.trans ?_ (h1.append_left _)
    simp only [append_assoc]
    refine Perm.append_left _ ?_
    rw [← append_assoc, ← append_assoc]
    exact perm_append_comm.append_right _
  set U := Pu.map own ++ fP.map fre ++ Nu.map own ++ fP.map ifc
  set W := Pv.map own ++ fN.map ifc ++ Nv.map own ++ fN.map fre
  have r1 : (U ++ W).Perm (Pu.map own ++ Nu.map own ++ EP ++ W) := q1.append_right _
  have r2 : (Pu.map own ++ Nu.map own ++ EP ++ W).Perm mid := q2.append_left _
  have nr2 := r2.nodup_iff.2 nmid
  have nr1 := r1.nodup_iff.2 nr2
  have r3 : koszulExp (cylPar π) (U ++ W) (Pu.map own ++ Nu.map own ++ EP ++ W) = koszulExp (cylPar π) U (Pu.map own ++ Nu.map own ++ EP) := by
    have := koszulExp_append (cylPar π) [] W q1 (by simpa using nr1)
    simpa using this
  have r4 : koszulExp (cylPar π) (Pu.map own ++ Nu.map own ++ EP ++ W) mid = koszulExp (cylPar π) W (Pv.map own ++ Nv.map own ++ EN) := by
    have := koszulExp_append (cylPar π) (Pu.map own ++ Nu.map own ++ EP) [] q2 (by simpa using nr2)
    simpa [hmid] using this
  -- the comparison
  have v1 := koszulExp_flatMap π (cylPar π) hgπ hp hG hs
  have k1 : koszulExp (cylPar π) mid (s.flatMap g) = 0 := by
    rw [koszulExp_trans (cylPar π) c1 (a1.trans a3).symm nmid, c2, zero_add, koszulExp_comm (cylPar π) (a1.trans a3).symm na4, koszulExp_trans (cylPar π) a1 a3 hG, a2, a4, zero_add]
  have k2 : koszulExp (cylPar π) (t.flatMap g) dst = 0 := by
    rw [koszulExp_trans (cylPar π) b1 c3.symm hG', b2, zero_add, koszulExp_comm (cylPar π) c3.symm (b1.nodup_iff.1 hG'), c4]
  have p5 : mid.Perm (s.flatMap g) := c1.trans (a1.trans a3).symm
  have p6 : (s.flatMap g).Perm (t.flatMap g) := hp.flatMap_right g
  have p7 : (t.flatMap g).Perm dst := b1.trans c3.symm
  have k3 : koszulExp (cylPar π) (U ++ W) dst = koszulExp (cylPar π) U (Pu.map own ++ Nu.map own ++ EP) + koszulExp (cylPar π) W (Pv.map own ++ Nv.map own ++ EN) + koszulExp π s t := by
    rw [koszulExp_trans (cylPar π) (r1.trans r2) ((p5.trans p6).trans p7) nr1, koszulExp_trans (cylPar π) r1 r2 nr1, r3, r4, koszulExp_trans (cylPar π) (p5.trans p6) p7 nmid, k2, koszulExp_trans (cylPar π) p5 p6 nmid, k1, v1]
    ring
  rw [k3]
  linear_combination two (koszulExp (cylPar π) U (Pu.map own ++ Nu.map own ++ EP)) + two (koszulExp (cylPar π) W (Pv.map own ++ Nv.map own ++ EN))

end SFT.Weyl

/-! ## The joined building -/

namespace SFT.Building

open List Weyl

open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {k : ℕ} {δ : OrbitsStar H → ℝ} {v u : Building H k δ} {bp : orbits H → Q}

/-- The parities of the ends of two buildings. -/
abbrev endPar (par : orbits H → ZMod 2) (v u : Building H k δ) : v.dom.S ⊕ u.dom.S → ZMod 2 := Sum.elim (ptPar par v) (ptPar par u)

theorem mem_pairList (M : PMatching v u) (d : Deco bp v) (w : v.dom.S ⊕ u.dom.S) : w ∈ pairList M d ↔ ∃ z : M.dom, w = Sum.inr (M.e z).1 ∨ w = Sum.inl z.1.1 := by
  classical
  unfold pairList
  rw [mem_flatMap]
  constructor
  · rintro ⟨x, -, hw⟩
    split_ifs at hw with h
    · refine ⟨h.choose, ?_⟩
      rw [h.choose_spec]
      simpa using hw
    · simp at hw
  · rintro ⟨z, hz⟩
    refine ⟨z.1.1, (d.memP _).2 z.1.2, ?_⟩
    have h : ∃ z' : M.dom, z'.1.1 = z.1.1 := ⟨z, rfl⟩
    rw [dif_pos h, show h.choose = z from Subtype.ext (Subtype.ext h.choose_spec)]
    simpa using hz

theorem nodup_pairList (M : PMatching v u) (d : Deco bp v) : (pairList M d).Nodup := by
  classical
  unfold pairList
  refine nodup_flatMap.2 ⟨fun x _ => by split_ifs <;> simp, d.nodupP.imp fun {a b} hab w hw hw' => ?_⟩
  beta_reduce at hw hw'
  split_ifs at hw hw' with h h' h'
  · simp only [mem_cons, not_mem_nil, or_false] at hw hw'
    rcases hw with rfl | rfl <;> rcases hw' with h1 | h1
    · have h2 : h.choose = h'.choose := M.e.injective (Subtype.ext (Sum.inr_injective h1))
      exact hab (h.choose_spec.symm.trans ((congrArg (fun z : M.dom => z.1.1) h2).trans h'.choose_spec))
    · cases h1
    · cases h1
    · exact hab (Sum.inl_injective h1)
  all_goals simp at hw hw'

/-- The ends of the two floors are the matched pairs and the free ends. -/
theorem perm_ends (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) : (d'.P.map Sum.inr ++ d'.N.map Sum.inr ++ d.P.map Sum.inl ++ d.N.map Sum.inl : List (v.dom.S ⊕ u.dom.S)).Nodup ∧
    (d'.P.map Sum.inr ++ d'.N.map Sum.inr ++ d.P.map Sum.inl ++ d.N.map Sum.inl : List (v.dom.S ⊕ u.dom.S)).Perm (pairList M d ++ d'.P.map Sum.inr ++ (freePos M d).map Sum.inl ++ (freeNeg M d').map Sum.inr ++ d.N.map Sum.inl) := by
  classical
  have dv : ∀ x, x ∈ d.P → x ∉ d.N := fun x h h' => Set.disjoint_left.1 v.isBuilding.isShape.neg_pos ((d.memN x).1 h') ((d.memP x).1 h)
  have du : ∀ x, x ∈ d'.P → x ∉ d'.N := fun x h h' => Set.disjoint_left.1 u.isBuilding.isShape.neg_pos ((d'.memN x).1 h') ((d'.memP x).1 h)
  have i1 : Function.Injective (Sum.inl : v.dom.S → v.dom.S ⊕ u.dom.S) := Sum.inl_injective
  have i2 : Function.Injective (Sum.inr : u.dom.S → v.dom.S ⊕ u.dom.S) := Sum.inr_injective
  have hP : ∀ z : M.dom, z.1.1 ∈ d.P := fun z => (d.memP _).2 z.1.2
  have hN : ∀ z : M.dom, (M.e z).1 ∈ d'.N := fun z => (d'.memN _).2 (M.e z).2
  have n1 : (d'.P.map Sum.inr ++ d'.N.map Sum.inr ++ d.P.map Sum.inl ++ d.N.map Sum.inl : List (v.dom.S ⊕ u.dom.S)).Nodup := by
    simp only [nodup_append, mem_append, mem_map]
    refine ⟨⟨⟨d'.nodupP.map i2, d'.nodupN.map i2, ?_⟩, d.nodupP.map i1, ?_⟩, d.nodupN.map i1, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      exact du a ha (i2 h ▸ hb)
    · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ ⟨b, hb, rfl⟩ h <;> cases h
    · rintro _ ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) _ ⟨b, hb, rfl⟩ h
      · cases h
      · cases h
      · exact dv a ha (i1 h ▸ hb)
  refine ⟨n1, (perm_ext_iff_of_nodup n1 ?_).2 fun w => ?_⟩
  · simp only [nodup_append, mem_append, mem_map]
    refine ⟨⟨⟨⟨nodup_pairList M d, d'.nodupP.map i2, ?_⟩, (d.nodupP.filter _).map i1, ?_⟩, (d'.nodupN.filter _).map i2, ?_⟩, d.nodupN.map i1, ?_⟩
    · rintro w hw _ ⟨b, hb, rfl⟩ rfl
      obtain ⟨z, h | h⟩ := (mem_pairList M d _).1 hw
      · exact du b hb (i2 h ▸ hN z)
      · cases h
    · rintro w hw _ ⟨b, hb, rfl⟩ rfl
      rcases hw with hw | ⟨a, -, h⟩
      · obtain ⟨z, h | h⟩ := (mem_pairList M d _).1 hw
        · cases h
        · have h1 := (mem_filter.1 hb).2
          exact (of_decide_eq_true h1) z (i1 h).symm
      · cases h
    · rintro w hw _ ⟨b, hb, rfl⟩ rfl
      rcases hw with (hw | ⟨a, ha, h⟩) | ⟨a, -, h⟩
      · obtain ⟨z, h | h⟩ := (mem_pairList M d _).1 hw
        · have h1 := (mem_filter.1 hb).2
          exact (of_decide_eq_true h1) z (i2 h).symm
        · cases h
      · exact du a ha (i2 h ▸ (mem_filter.1 hb).1)
      · cases h
    · rintro w hw _ ⟨b, hb, rfl⟩ rfl
      rcases hw with ((hw | ⟨a, -, h⟩) | ⟨a, ha, h⟩) | ⟨a, -, h⟩
      · obtain ⟨z, h | h⟩ := (mem_pairList M d _).1 hw
        · cases h
        · exact dv _ (hP z) (i1 h ▸ hb)
      · cases h
      · exact dv a (mem_filter.1 ha).1 (i1 h ▸ hb)
      · cases h
  · rcases w with x | y
    · simp only [mem_append, mem_map, reduceCtorEq, and_false, exists_false, false_or, or_false, Sum.inl.injEq, exists_eq_right, mem_pairList]
      constructor
      · rintro (h | h)
        · by_cases h1 : ∃ z : M.dom, z.1.1 = x
          · exact Or.inl (Or.inl (h1.imp fun z hz => hz.symm))
          · exact Or.inl (Or.inr (mem_filter.2 ⟨h, decide_eq_true fun z hz => h1 ⟨z, hz⟩⟩))
        · exact Or.inr h
      · rintro ((⟨z, rfl⟩ | h) | h)
        · exact Or.inl (hP z)
        · exact Or.inl (mem_filter.1 h).1
        · exact Or.inr h
    · simp only [mem_append, mem_map, reduceCtorEq, and_false, exists_false, false_or, or_false, Sum.inr.injEq, exists_eq_right, mem_pairList]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · by_cases h1 : ∃ z : M.dom, (M.e z).1 = y
          · exact Or.inl (Or.inl (h1.imp fun z hz => hz.symm))
          · exact Or.inr (mem_filter.2 ⟨h, decide_eq_true fun z hz => h1 ⟨z, hz⟩⟩)
      · rintro ((⟨z, rfl⟩ | h) | h)
        · exact Or.inr (hN z)
        · exact Or.inl h
        · exact Or.inr (mem_filter.1 h).1

open Classical in
theorem faceSign_eq_χ (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) (par : orbits H → ZMod 2) :
    faceSign M d d' par = χ (koszulExp (endPar par v u) (d'.P.map Sum.inr ++ d'.N.map Sum.inr ++ d.P.map Sum.inl ++ d.N.map Sum.inl) (pairList M d ++ d'.P.map Sum.inr ++ (freePos M d).map Sum.inl ++ (freeNeg M d').map Sum.inr ++ d.N.map Sum.inl)) := by
  have h1 : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  have h : (fun x => if Sum.elim (fun x => ptPar par v x = 1) (fun y => ptPar par u y = 1) x then (1 : ZMod 2) else 0) = endPar par v u := by
    funext x
    rcases x with x | x
    · by_cases hx : ptPar par v x = 1
      · exact (if_pos hx).trans hx.symm
      · exact (if_neg hx).trans (h1 _ hx).symm
    · by_cases hx : ptPar par u x = 1
      · exact (if_pos hx).trans hx.symm
      · exact (if_neg hx).trans (h1 _ hx).symm
  rw [faceSign, koszul_eq, h]

section Cylinders

variable (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) (par : orbits H → ZMod 2)

/-- The word of the upper floor: `u` together with the trivial cylinders over the free ends of `v`, in the order `P_u P̂ N_u N̂`. -/
def uppWord : List (CylLetter (v.dom.S ⊕ u.dom.S)) := (d'.P.map Sum.inr).map own ++ ((freePos M d).map Sum.inl).map fre ++ (d'.N.map Sum.inr).map own ++ ((freePos M d).map Sum.inl).map ifc

/-- The word of the lower floor: `v` together with the trivial cylinders below the free ends of `u`, in the order `P_v P̌ N_v Ň`. -/
def lowWord : List (CylLetter (v.dom.S ⊕ u.dom.S)) := (d.P.map Sum.inl).map own ++ ((freeNeg M d').map Sum.inr).map ifc ++ (d.N.map Sum.inl).map own ++ ((freeNeg M d').map Sum.inr).map fre

/-- The word of the upper floor with the cylinders split off: `P_u N_u (p̂ n̂) …`. -/
def uppSplit : List (CylLetter (v.dom.S ⊕ u.dom.S)) := (d'.P.map Sum.inr).map own ++ (d'.N.map Sum.inr).map own ++ ((freePos M d).map Sum.inl).flatMap fun x => [fre x, ifc x]

/-- The word of the lower floor with the cylinders split off: `P_v N_v (p̌ ň) …`. -/
def lowSplit : List (CylLetter (v.dom.S ⊕ u.dom.S)) := (d.P.map Sum.inl).map own ++ (d.N.map Sum.inl).map own ++ ((freeNeg M d').map Sum.inr).flatMap fun y => [ifc y, fre y]

/-- The word of the glued surface: all pairs at the interface, each with the end of the upper floor first, then the free ends `P_u P̂ Ň N_v`. -/
def faceWord : List (CylLetter (v.dom.S ⊕ u.dom.S)) :=
  (pairList M d).map own ++ (((freePos M d).map Sum.inl).flatMap (fun x => [ifc x, own x]) ++ ((freeNeg M d').map Sum.inr).flatMap (fun y => [own y, ifc y])) ++
    ((d'.P.map Sum.inr).map own ++ ((freePos M d).map Sum.inl).map fre ++ ((freeNeg M d').map Sum.inr).map fre ++ (d.N.map Sum.inl).map own)

/-- **The sign of a joined building computed with the trivial cylinders.** The Koszul sign which brings the words of the two floors, the upper floor first, into the order of the glued surface, times the signs which split off the cylinders, is `faceSign`. So the trivial cylinders give no sign, and the free end of a cylinder takes the
place of the end to which the cylinder is attached. -/
theorem faceSign_eq_cylinders : faceSign M d d' par =
    χ (koszulExp (cylPar (endPar par v u)) (uppWord M d d' ++ lowWord M d d') (faceWord M d d')) * χ (koszulExp (cylPar (endPar par v u)) (uppWord M d d') (uppSplit M d d')) * χ (koszulExp (cylPar (endPar par v u)) (lowWord M d d') (lowSplit M d d')) := by
  obtain ⟨h1, h2⟩ := perm_ends M d d'
  rw [faceSign_eq_χ, ← koszulExp_cylinders (endPar par v u) h1 h2, χ_add, χ_add]
  rfl

/-- **One interface puncture**: if `u` has exactly one negative end, `v` exactly one positive end, and these are matched, the sign is `1`, for every parity. So the boundary orientation at the joined building is `- o(u) o(v)`. -/
theorem faceSign_one (z : M.dom) (hN : d'.N = [(M.e z).1]) (hP : d.P = [z.1.1]) : faceSign M d d' par = 1 := by
  have h1 : pairList M d = [Sum.inr (M.e z).1, Sum.inl z.1.1] := by
    classical
    have h : ∃ z' : M.dom, z'.1.1 = z.1.1 := ⟨z, rfl⟩
    unfold pairList
    rw [hP, flatMap_cons, flatMap_nil, append_nil, dif_pos h, show h.choose = z from Subtype.ext (Subtype.ext h.choose_spec)]
  have h2 : freePos M d = [] := by
    unfold freePos
    rw [hP, filter_eq_nil_iff]
    simpa using ⟨z.1.1, ⟨z.1.2, z.2⟩, rfl⟩
  have h3 : freeNeg M d' = [] := by
    unfold freeNeg
    rw [hN, filter_eq_nil_iff]
    simpa using ⟨z.1.1, z.1.2, z.2, rfl⟩
  obtain ⟨n1, -⟩ := perm_ends M d d'
  have hw : wpar (endPar par v u) [Sum.inr (M.e z).1, Sum.inl z.1.1] = 0 := by
    have : ptPar par v z.1.1 = ptPar par u (M.e z).1 := congrArg (opar par) (M.orbit z)
    simpa [this] using zmod_two_self _
  rw [faceSign_eq_χ, h1, h2, h3, hN, hP]
  rw [hN, hP] at n1
  have p : ([Sum.inr (M.e z).1, Sum.inl z.1.1] ++ d'.P.map Sum.inr ++ d.N.map Sum.inl).Perm (d'.P.map Sum.inr ++ [Sum.inr (M.e z).1, Sum.inl z.1.1] ++ d.N.map Sum.inl) := perm_append_comm.append_right _
  have n2 : (d'.P.map Sum.inr ++ [Sum.inr (M.e z).1, Sum.inl z.1.1] ++ d.N.map Sum.inl).Nodup := by simpa using n1
  have h4 := koszulExp_even (endPar par v u) (A := []) (e := [Sum.inr (M.e z).1, Sum.inl z.1.1]) (B := d'.P.map Sum.inr) (C := d.N.map Sum.inl) hw (by simpa using p.nodup_iff.2 n2)
  have h5 := koszulExp_comm (endPar par v u) p.symm n2
  have h6 : koszulExp (endPar par v u) (d'.P.map Sum.inr ++ [Sum.inr (M.e z).1, Sum.inl z.1.1] ++ d.N.map Sum.inl) ([Sum.inr (M.e z).1, Sum.inl z.1.1] ++ d'.P.map Sum.inr ++ d.N.map Sum.inl) = 0 := h5.trans (by simpa using h4)
  simpa using congrArg χ h6

end Cylinders

end SFT.Building
