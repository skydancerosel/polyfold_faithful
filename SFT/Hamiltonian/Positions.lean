import SFT.Hamiltonian.Angles

/-!
# Matchings of punctures and matchings of letters

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. For decorated buildings `v`, `u` with good orbits at all ends the positive ends of `v` and the negative ends of `u` are the letters of two words. The matchings of the ends
over the same orbits are the partial matchings of the positions of the letters, as they occur in Wick's theorem.

* `Building.exists_enum`: the positions of the letters of `goodWord α L` are the elements of `L`.
* `Building.IsPos gP gN p M`: the partial matching `M` of the punctures is the partial matching `p` of the positions.
* `Building.IsPos.joinWord_eq`: the word of the free ends; **`Building.IsPos.faceSign_eq`**: the sign of the joined building is the sign `ksign` of Wick's theorem.
* **`Building.posEquiv`**: the matchings without angles are the partial matchings of the positions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-- `flatMap` after `filterMap`. -/
theorem flatMap_filterMap {α β γ : Type*} (l : List α) (h : α → Option β) (g : β → List γ) : (l.filterMap h).flatMap g = l.flatMap fun x => (h x).elim [] g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ← ih, List.filterMap_cons]
    cases h a with
    | none => rfl
    | some b => simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {v u : Building H k δ} {bp : orbits H → Q}

/-! ## 1. Positions -/

/-- `g` lists the punctures of `L` by the positions of the letters of `w`. -/
structure IsEnum (α : Building H k δ) (L : List α.dom.S) (w : List (Good H)) (g : Fin w.length → α.dom.S) : Prop where
  map : (List.finRange w.length).map g = L
  orbit : ∀ i, α.data.orbit (g i) = some (w.get i).1

theorem exists_enum (α : Building H k δ) (L : List α.dom.S) (h : ∀ x ∈ L, ∃ g : Good H, α.data.orbit x = some g.1) : ∃ g, IsEnum α L (goodWord α L) g := by
  have h1 : List.Forall₂ (fun x (g : Good H) => α.data.orbit x = some g.1) L (goodWord α L) := by
    induction L with
    | nil => exact List.Forall₂.nil
    | cons x L ih =>
      obtain ⟨g, hg⟩ := h x List.mem_cons_self
      rw [goodWord, List.filterMap_cons_some (f := fun x => toGood (α.data.orbit x)) (toGood_eq_some.2 hg)]
      exact List.Forall₂.cons hg (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  obtain ⟨h2, h3⟩ := List.forall₂_iff_get.1 h1
  refine ⟨fun i => L.get (i.cast h2.symm), ?_, fun i => h3 i.1 (i.2.trans_eq h2.symm) i.2⟩
  refine List.ext_getElem (by simp [h2]) fun i h4 h5 => ?_
  simp

theorem goodWord_map {α : Building H k δ} {w : List (Good H)} {g : Fin w.length → α.dom.S} (h : ∀ i, α.data.orbit (g i) = some (w.get i).1) (l : List (Fin w.length)) : goodWord α (l.map g) = l.map w.get := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, goodWord, List.filterMap_cons_some (f := fun x => toGood (α.data.orbit x)) (toGood_eq_some.2 (h i)), List.map_cons]
    exact congrArg _ ih

theorem goodWord_append (α : Building H k δ) (L L' : List α.dom.S) : goodWord α (L ++ L') = goodWord α L ++ goodWord α L' := List.filterMap_append

namespace IsEnum

variable {α : Building H k δ} {L : List α.dom.S} {w : List (Good H)} {g : Fin w.length → α.dom.S} (h : IsEnum α L w g)

include h

theorem injective (hL : L.Nodup) : Injective g := fun i j hij => List.inj_on_of_nodup_map (h.map ▸ hL) (List.mem_finRange i) (List.mem_finRange j) hij

theorem mem {x : α.dom.S} : x ∈ L ↔ ∃ i, g i = x := by rw [← h.map, List.mem_map]; simp

end IsEnum

/-! ## 2. The words and the signs -/

variable {Pv Nu Nv Pu : List (Good H)} {gP : Fin Pv.length → v.dom.S} {gN : Fin Nu.length → u.dom.S} {gN' : Fin Nv.length → v.dom.S} {gP' : Fin Pu.length → u.dom.S}

/-- **The partial matching `M` of the punctures is the partial matching `p` of the positions.** -/
structure IsPos (gP : Fin Pv.length → v.dom.S) (gN : Fin Nu.length → u.dom.S) (p : Weyl.PMatch Pv Nu) (M : PMatching v u) : Prop where
  mem : ∀ i, (∃ z : M.dom, z.1.1 = gP i) ↔ i ∈ p.dom
  e : ∀ i (h : i ∈ p.dom) (z : M.dom), z.1.1 = gP i → (M.e z).1 = gN (p.f ⟨i, h⟩)

variable {p : Weyl.PMatch Pv Nu} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u}

section

variable (hM : IsPos gP gN p M) (hP : IsEnum v d.P Pv gP) (hN : IsEnum u d'.N Nu gN)
include hM hP

theorem IsPos.freePos_eq : freePos M d = p.freeP.map gP := by
  classical
  rw [freePos, ← hP.map, List.filter_map, Weyl.PMatch.freeP]
  refine congrArg _ (List.filter_congr fun i _ => ?_)
  simp only [comp_apply, decide_eq_decide]
  rw [← hM.mem i]; push Not; rfl

include hN

theorem IsPos.freeNeg_eq : freeNeg M d' = p.freeN.map gN := by
  classical
  rw [freeNeg, ← hN.map, List.filter_map, Weyl.PMatch.freeN]
  refine congrArg _ (List.filter_congr fun j _ => ?_)
  simp only [comp_apply, decide_eq_decide]
  rw [← not_exists, not_iff_not]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨i, hi⟩ := hP.mem.1 ((d.memP _).2 z.1.2)
    have h1 := (hM.mem i).1 ⟨z, hi.symm⟩
    exact ⟨⟨i, h1⟩, hN.injective d'.nodupN ((hM.e i h1 z hi.symm).symm.trans hz)⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨z, hz⟩ := (hM.mem i).2 hi
    exact ⟨z, hM.e i hi z hz⟩

/-- **The word of the free ends.** -/
theorem IsPos.joinWord_eq (hN' : goodWord v d.N = Nv) (hP' : goodWord u d'.P = Pu) (V : Weyl.Vars (Good H)) : joinWord M d d' V = Weyl.word V (p.restN ++ Nv) (Pu ++ p.restP) := by
  rw [joinWord, hM.freeNeg_eq hP hN, hM.freePos_eq hP, goodWord_map hN.orbit, goodWord_map hP.orbit, hN', hP']; rfl

theorem IsPos.pairList_eq : pairList M d = (p.pairs.flatMap fun z => [Sum.inr (gN z.2), Sum.inl (gP z.1)] : List (v.dom.S ⊕ u.dom.S)) := by
  classical
  rw [pairList, ← hP.map, List.flatMap_map, Weyl.PMatch.pairs, flatMap_filterMap]
  refine congrArg (fun f => List.flatMap f _) (funext fun i => ?_)
  by_cases hi : i ∈ p.dom
  · have h := (hM.mem i).2 hi
    rw [dif_pos h, dif_pos hi, hM.e i hi _ h.choose_spec]; rfl
  · rw [dif_neg fun h => hi ((hM.mem i).1 h), dif_neg hi]; rfl

/-- **The sign of the joined building is the sign of the partial matching in Wick's theorem.** -/
theorem IsPos.faceSign_eq [T2Space Q] [CompactSpace Q] (hnd : H.IsNondegenerate) (par : orbits H → ZMod 2) (hN' : IsEnum v d.N Nv gN') (hP' : IsEnum u d'.P Pu gP') : faceSign M d d' par = p.ksign Nv Pu (vars hnd par) := by
  classical
  let V := vars hnd par
  let φ : Weyl.Pos Nv Pv Nu Pu → v.dom.S ⊕ u.dom.S := Sum.elim (Sum.elim (fun i => Sum.inl (gN' i)) fun i => Sum.inl (gP i)) (Sum.elim (fun i => Sum.inr (gN i)) fun i => Sum.inr (gP' i))
  have m1 : (Weyl.lPu Nv Pv Nu Pu).map φ = d'.P.map Sum.inr := by rw [Weyl.lPu, List.map_map, ← hP'.map, List.map_map]; rfl
  have m2 : (Weyl.lNu Nv Pv Nu Pu).map φ = d'.N.map Sum.inr := by rw [Weyl.lNu, List.map_map, ← hN.map, List.map_map]; rfl
  have m3 : (Weyl.lPv Nv Pv Nu Pu).map φ = d.P.map Sum.inl := by rw [Weyl.lPv, List.map_map, ← hP.map, List.map_map]; rfl
  have m4 : (Weyl.lNv Nv Pv Nu Pu).map φ = d.N.map Sum.inl := by rw [Weyl.lNv, List.map_map, ← hN'.map, List.map_map]; rfl
  have m5 : (p.freeP.map fun i => (Sum.inl (Sum.inr i) : Weyl.Pos Nv Pv Nu Pu)).map φ = (freePos M d).map Sum.inl := by rw [hM.freePos_eq hP, List.map_map, List.map_map]; rfl
  have m6 : (p.freeN.map fun j => (Sum.inr (Sum.inl j) : Weyl.Pos Nv Pv Nu Pu)).map φ = (freeNeg M d').map Sum.inr := by rw [hM.freeNeg_eq hP hN, List.map_map, List.map_map]; rfl
  have m7 : (p.pairs.flatMap fun z => [(Sum.inr (Sum.inl z.2) : Weyl.Pos Nv Pv Nu Pu), Sum.inl (Sum.inr z.1)]).map φ = pairList M d := by rw [hM.pairList_eq hP hN, List.map_flatMap]; rfl
  have hodd : (fun x => if (Sum.elim (fun x => ptPar par v x = 1) (fun y => ptPar par u y = 1) (φ x) : Prop) then (1 : ZMod 2) else 0) = Weyl.lpar V (Weyl.posL Nv Pv Nu Pu) := by
    funext x
    have h1 : ∀ {α : Building H k δ} {w : List (Good H)} {g : Fin w.length → α.dom.S} (_ : ∀ i, α.data.orbit (g i) = some (w.get i).1) i, (ptPar par α (g i) = 1) ↔ V.odd (w.get i) := fun h i => by rw [ptPar, h]; rfl
    rcases x with (i | i) | (i | i)
    · exact if_congr (h1 hN'.orbit i) rfl rfl
    · exact if_congr (h1 hP.orbit i) rfl rfl
    · exact if_congr (h1 hN.orbit i) rfl rfl
    · exact if_congr (h1 hP'.orbit i) rfl rfl
  -- the two orders contain the same letters
  have hn := Weyl.nodup_labels Nv Pv Nu Pu
  have hsub : (Weyl.lPv Nv Pv Nu Pu ++ Weyl.lNu Nv Pv Nu Pu).Nodup := by
    rw [List.append_assoc, List.append_assoc] at hn
    have h1 := (List.nodup_append.1 hn).2.1
    rw [← List.append_assoc] at h1
    exact (List.nodup_append.1 h1).1
  have hp1 := (p.isMatching (Nv := Nv) (Pu := Pu)).perm hsub
  rw [p.freeOf_lNu, p.freeOf_lPv] at hp1
  have hp2 := Weyl.pairWord_swap_perm (p.lpairs (Nv := Nv) (Pu := Pu))
  rw [Weyl.pairWord_lpairs_swap] at hp2
  have hperm : (Weyl.lPu Nv Pv Nu Pu ++ Weyl.lNu Nv Pv Nu Pu ++ Weyl.lPv Nv Pv Nu Pu ++ Weyl.lNv Nv Pv Nu Pu).Perm
      ((p.pairs.flatMap fun z => [Sum.inr (Sum.inl z.2), Sum.inl (Sum.inr z.1)]) ++ Weyl.lPu Nv Pv Nu Pu ++ p.freeP.map (fun i => Sum.inl (Sum.inr i)) ++ p.freeN.map (fun j => Sum.inr (Sum.inl j)) ++ Weyl.lNv Nv Pv Nu Pu) := by
    rw [← Multiset.coe_eq_coe] at hp1 hp2 ⊢
    simp only [← Multiset.coe_add] at hp1 ⊢
    rw [hp2, show ∀ a b c d : Multiset (Weyl.Pos Nv Pv Nu Pu), a + b + c + d = a + (c + b) + d from fun a b c d => by abel, ← hp1]
    abel
  have hnd' : ((Weyl.lPu Nv Pv Nu Pu ++ Weyl.lNu Nv Pv Nu Pu ++ Weyl.lPv Nv Pv Nu Pu ++ Weyl.lNv Nv Pv Nu Pu).map φ).Nodup := by
    have dis : ∀ {α : Building H k δ} (x : α.dom.S), x ∈ α.data.pos → x ∈ α.data.neg → False := fun x h1 h2 => Set.disjoint_left.1 (Building.isBuilding _).isShape.neg_pos h2 h1
    rw [List.map_append, List.map_append, List.map_append, m1, m2, m3, m4, List.append_assoc, ← List.map_append, ← List.map_append]
    refine List.nodup_append.2 ⟨(List.nodup_append.2 ⟨d'.nodupP, d'.nodupN, ?_⟩).map Sum.inr_injective, (List.nodup_append.2 ⟨d.nodupP, d.nodupN, ?_⟩).map Sum.inl_injective, ?_⟩
    · rintro x hx _ hy rfl; exact dis x ((d'.memP x).1 hx) ((d'.memN x).1 hy)
    · rintro x hx _ hy rfl; exact dis x ((d.memP x).1 hx) ((d.memN x).1 hy)
    · intro x hx y hy hxy
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      exact absurd hxy (by simp)
  have h := Weyl.koszulExp_map (fun x => if (Sum.elim (fun x => ptPar par v x = 1) (fun y => ptPar par u y = 1) x : Prop) then (1 : ZMod 2) else 0) φ hperm hnd'
  rw [hodd] at h
  rw [faceSign, Weyl.koszul_eq, Weyl.PMatch.ksign, Weyl.koszul_lpar, ← h]
  simp only [List.map_append]
  rw [m1, m2, m3, m4, m5, m6, m7]

end

/-! ## 3. The bijection -/

/-- The pairs of the positions are the matched pairs of punctures. -/
theorem IsPos.exists_domEquiv (hM : IsPos gP gN p M) (hP : IsEnum v d.P Pv gP) : ∃ e : p.dom ≃ M.dom, ∀ i, (e i).1.1 = gP i.1 := by
  choose f hf using fun i : p.dom => (hM.mem i.1).2 i.2
  refine ⟨Equiv.ofBijective f ⟨fun i j hij => ?_, fun z => ?_⟩, hf⟩
  · exact Subtype.ext (hP.injective d.nodupP ((hf i).symm.trans ((congrArg (fun z : M.dom => z.1.1) hij).trans (hf j))))
  · obtain ⟨i, hi⟩ := hP.mem.1 ((d.memP _).2 z.1.2)
    have h1 := (hM.mem i).1 ⟨z, hi.symm⟩
    exact ⟨⟨i, h1⟩, Subtype.ext (Subtype.ext ((hf ⟨i, h1⟩).trans hi))⟩

/-- The matching of positions which belongs to a matching of the punctures without angles. -/
theorem exists_posEquiv (hP : IsEnum v d.P Pv gP) (hN : IsEnum u d'.N Nu gN) :
    ∃ Ψ : Weyl.PMatch Pv Nu ≃ PBij v u, ∀ p, (∀ i, (∃ z : (Ψ p).dom, z.1.1 = gP i) ↔ i ∈ p.dom) ∧ ∀ i (h : i ∈ p.dom) (z : (Ψ p).dom), z.1.1 = gP i → ((Ψ p).e z).1 = gN (p.f ⟨i, h⟩) := by
  classical
  let eP : Fin Pv.length ≃ v.data.pos := Equiv.ofBijective (fun i => ⟨gP i, (d.memP _).1 (hP.mem.2 ⟨i, rfl⟩)⟩) ⟨fun i j h => hP.injective d.nodupP (congrArg Subtype.val h), fun z => by
    obtain ⟨i, hi⟩ := hP.mem.1 ((d.memP _).2 z.2); exact ⟨i, Subtype.ext hi⟩⟩
  let eN : Fin Nu.length ≃ u.data.neg := Equiv.ofBijective (fun i => ⟨gN i, (d'.memN _).1 (hN.mem.2 ⟨i, rfl⟩)⟩) ⟨fun i j h => hN.injective d'.nodupN (congrArg Subtype.val h), fun z => by
    obtain ⟨i, hi⟩ := hN.mem.1 ((d'.memN _).2 z.2); exact ⟨i, Subtype.ext hi⟩⟩
  have oP : ∀ z, v.data.orbit z.1 = some (Pv.get (eP.symm z)).1 := fun z => by
    obtain ⟨i, rfl⟩ := eP.surjective z; rw [Equiv.symm_apply_apply]; exact hP.orbit i
  have oN : ∀ z, u.data.orbit z.1 = some (Nu.get (eN.symm z)).1 := fun z => by
    obtain ⟨i, rfl⟩ := eN.surjective z; rw [Equiv.symm_apply_apply]; exact hN.orbit i
  let F : Weyl.PMatch Pv Nu → PBij v u := fun p =>
    { dom := {z | eP.symm z ∈ p.dom}
      e := ⟨fun z => eN (p.f ⟨eP.symm z.1, z.2⟩), fun z z' h => Subtype.ext (eP.symm.injective (congrArg Subtype.val (p.f.injective (eN.injective h))))⟩
      orbit := fun z => by
        have h1 : u.data.orbit (eN (p.f ⟨eP.symm z.1, z.2⟩)).1 = some (Nu.get (p.f ⟨eP.symm z.1, z.2⟩)).1 := hN.orbit _
        exact (oP z.1).trans ((congrArg (fun g : Good H => some g.1) (p.eq ⟨eP.symm z.1, z.2⟩)).trans h1.symm) }
  let G : PBij v u → Weyl.PMatch Pv Nu := fun b =>
    { dom := Finset.univ.filter fun i => eP i ∈ b.dom
      f := ⟨fun i => eN.symm (b.e ⟨eP i.1, (Finset.mem_filter.1 i.2).2⟩), fun i j h => Subtype.ext (eP.injective (congrArg Subtype.val (b.e.injective (eN.symm.injective h))))⟩
      eq := fun i => by
        have h1 := b.orbit ⟨eP i.1, (Finset.mem_filter.1 i.2).2⟩
        rw [oN] at h1
        exact Subtype.ext (Option.some.inj ((hP.orbit i.1).symm.trans h1)) }
  have hG : ∀ b i, i ∈ (G b).dom ↔ eP i ∈ b.dom := fun b i => by simp [G]
  have hFG : ∀ b, F (G b) = b := fun b => PBij.ext' (fun z => by
    change eP.symm z ∈ Finset.univ.filter (fun i => eP i ∈ b.dom) ↔ _
    rw [Finset.mem_filter, Equiv.apply_symm_apply]; simp) fun z h h' => by
      change eN (eN.symm (b.e ⟨eP (eP.symm z), _⟩)) = _
      rw [Equiv.apply_symm_apply]
      exact congrArg b.e (Subtype.ext (eP.apply_symm_apply z))
  have hGF : ∀ p, G (F p) = p := fun p => Weyl.PMatch.ext' fun i j => by
    have h1 : i ∈ (G (F p)).dom ↔ i ∈ p.dom := by
      refine (hG (F p) i).trans ?_
      change eP.symm (eP i) ∈ p.dom ↔ _
      rw [Equiv.symm_apply_apply]
    have h2 : ∀ h h', (G (F p)).f ⟨i, h⟩ = p.f ⟨i, h'⟩ := fun h h' => by
      change eN.symm (eN (p.f ⟨eP.symm (eP i), _⟩)) = _
      rw [Equiv.symm_apply_apply]
      exact congrArg p.f (Subtype.ext (eP.symm_apply_apply i))
    exact ⟨fun ⟨h, h'⟩ => ⟨h1.1 h, (h2 h _).symm.trans h'⟩, fun ⟨h, h'⟩ => ⟨h1.2 h, (h2 _ h).trans h'⟩⟩
  refine ⟨⟨F, G, hGF, hFG⟩, fun p => ⟨fun i => ⟨?_, fun h => ⟨⟨eP i, ?_⟩, rfl⟩⟩, fun i h z hz => ?_⟩⟩
  · rintro ⟨z, hz⟩
    have h1 : z.1 = eP i := Subtype.ext hz
    have h2 : eP.symm z.1 ∈ p.dom := z.2
    rwa [h1, Equiv.symm_apply_apply] at h2
  · change eP.symm (eP i) ∈ p.dom
    rwa [Equiv.symm_apply_apply]
  · have h1 : z.1 = eP i := Subtype.ext hz
    change (eN (p.f ⟨eP.symm z.1, z.2⟩)).1 = (eN (p.f ⟨i, h⟩)).1
    have h2 : (⟨eP.symm z.1, z.2⟩ : p.dom) = ⟨i, h⟩ := Subtype.ext (by simp only [h1, Equiv.symm_apply_apply])
    rw [h2]

end Building

end SFT
