import SFT.Orientation.JoinWords
import SFT.Orientation.PairExchange
import SFT.Orientation.EndExchange

/-!
# The words at the necks of a joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15 and §18.3.

`NeckSurf.glue_stack` glues two floors at pairs of punctures `(x⁻_i, x⁺_i)`. Its sign is the Koszul sign from the order of the ends of the two floors to the pairs, followed by the free ends; there the last end stands first in the lists, and the pairs are numbered in any way. For a joined building this sign is the first factor of `Building.IsLetters.faceSign_eq`.

* `Orientation.reverse_pairList`: the pairs in the usual order.
* **`Building.IsLetters.koszulExp_necks`**: the two signs are equal, for every numbering of the interface pairs.
* **`Building.IsLetters.neg_one_pow_necks`**: `(-1)^{m + k_u + k_v} = faceSign`, with `m` the exponent of `NeckSurf.glue_stack`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-- The pairs with the first one in front, in each pair the end `false` first. -/
theorem Orientation.reverse_pairList {ι : Type*} : ∀ {n : ℕ} (x : Bool → Fin n → ι), (Orientation.pairList x).reverse = (List.finRange n).flatMap fun i => [x false i, x true i]
  | 0, _ => rfl
  | n + 1, x => by
    rw [Orientation.pairList, List.reverse_cons, List.reverse_cons, Orientation.reverse_pairList, List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.append_assoc]
    rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace Building

open Weyl

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {bp : orbits H → Q}
  {v u β : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u}
  {f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β} {d : Deco bp v} {d' : Deco bp u} {e : Deco bp β} {φ : CylLetter (v.dom.S ⊕ u.dom.S) → β.dom.S}

/-- A puncture at an interface is not a free end. -/
theorem notMem_ends_of_iface (e : Deco bp β) {z z' : β.dom.S} (h : β.data.IsIface z z') : z ∉ e.ends ∧ z' ∉ e.ends := by
  have key : ∀ x ∈ e.ends, x ∉ β.dom.nodalPts := fun x hx hx' => by
    refine disjoint_left.1 β.isBuilding.free_nodal ?_ hx'
    exact (List.mem_append.1 hx).elim (fun h1 => Or.inr ((e.memP x).1 h1)) fun h1 => Or.inl (Or.inl ((e.memN x).1 h1))
  exact ⟨fun h1 => key _ h1 h.mem_nodalPts.1, fun h1 => key _ h1 h.mem_nodalPts.2⟩

/-- **The sign at the necks.** `x` numbers the interface pairs, `x true i` is the positive puncture of the lower floor and `x false i` the negative one of the upper floor. `w` is the order of the ends of the two floors, `l` the one of the free ends, both with the last end first. -/
theorem IsLetters.koszulExp_necks (h : IsLetters f d d' φ) (he : (freeWord M d d').map φ = e.ends) (par : orbits H → ZMod 2) {Γ : Type*} {pt : Γ → β.dom.S} (hi : Injective pt) {ϖ : Γ → ZMod 2} (hϖ : ∀ x, ϖ x = ptPar par β (pt x))
    {N : ℕ} {x : Bool → Fin N → Γ} (hx : ∀ i, β.data.IsIface (pt (x true i)) (pt (x false i))) (hinj : Injective (x true)) (hall : ∀ z z', β.data.IsIface z z' → ∃ i, pt (x true i) = z)
    {w l : List Γ} (hw : w.map pt = ((uppWord M d d' ++ lowWord M d d').map φ).reverse) (hl : l.map pt = e.ends.reverse) :
    w.Perm (l ++ Orientation.pairList x) ∧ koszulExp ϖ w (l ++ Orientation.pairList x) = koszulExp (cylPar (endPar par v u)) (uppWord M d d' ++ lowWord M d d') (faceWord M d d') := by
  classical
  obtain ⟨s, hs, hsi⟩ := h.exists_ifaceList
  have hp := (words_perm M d d').map φ
  have hF : (faceWord M d d').map φ = s.flatMap (fun z => [z.2, z.1]) ++ e.ends := by rw [faceWord_eq, List.map_append, hs, he]
  have hnF : (s.flatMap (fun z => [z.2, z.1]) ++ e.ends).Nodup := hF ▸ hp.nodup_iff.1 h.nodup
  have hns : (s.flatMap (fun z => [z.2, z.1])).Nodup := (List.nodup_append.1 hnF).1
  have hs' : s.Nodup := by
    refine List.Nodup.of_map Prod.snd (hns.sublist ?_)
    rw [List.map_eq_flatMap]
    clear hs hsi hF hnF hns
    induction s with
    | nil => exact List.Sublist.refl _
    | cons z s ih => rw [List.flatMap_cons, List.flatMap_cons]; exact List.Sublist.append (by simp) ih
  let q : Fin N → β.dom.S × β.dom.S := fun i => (pt (x true i), pt (x false i))
  have hqi : Injective q := fun i j hij => hinj (hi (congrArg Prod.fst hij))
  have hmem : ∀ z z', β.data.IsIface z z' → (z, z') ∈ s := fun z z' hz => by
    have h1 : z ∈ (faceWord M d d').map φ := by
      refine hp.mem_iff.1 ?_
      rw [List.map_append, List.mem_append, h.mem_upp, h.mem_low]
      have h2 : z ∈ β.data.punct := Or.inl (Or.inr ⟨z', hz⟩)
      have h3 : β.data.floor z = 0 ∨ β.data.floor z = 1 := by
        rcases pt_cases f z with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
        exacts [Or.inl (floor_joinLow f y), Or.inr (floor_joinUpp f y), Or.inl (floor_lowCylPt f s y), Or.inr (floor_uppCylPt f s y)]
      exact h3.elim (fun h3 => Or.inr ⟨h2, h3⟩) fun h3 => Or.inl ⟨h2, h3⟩
    rw [hF, List.mem_append] at h1
    obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.1 (h1.resolve_right (notMem_ends_of_iface e hz).1)
    have h4 := hsi y hy
    rcases List.mem_cons.1 hzy with rfl | hzy
    · -- `z` would be on both sides of an interface
      have f1 := h4.2
      have f2 := hz.2
      have f3 : β.data.floor z' ≤ 1 := by
        rcases pt_cases f z' with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
        exacts [(floor_joinLow f y).le.trans zero_le_one, (floor_joinUpp f y).le, (floor_lowCylPt f s y).le.trans zero_le_one, (floor_uppCylPt f s y).le]
      omega
    · obtain rfl := List.mem_singleton.1 hzy
      rwa [hz.eq_right h4]
  have hsq : s.Perm ((List.finRange N).map q) := (List.perm_ext_iff_of_nodup hs' ((List.nodup_finRange N).map hqi)).2 fun z => by
    rw [List.mem_map]
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨i, hi'⟩ := hall _ _ (hsi z hz)
      refine ⟨i, List.mem_finRange i, Prod.ext hi' ?_⟩
      exact (hx i).eq_right (hi' ▸ hsi z hz)
    · rintro ⟨i, -, rfl⟩
      exact hmem _ _ (hx i)
  have hr : ((l ++ Orientation.pairList x).reverse).map pt = ((List.finRange N).map q).flatMap (fun z => [z.2, z.1]) ++ e.ends := by
    rw [List.reverse_append, Orientation.reverse_pairList, List.map_append, List.map_reverse, hl, List.reverse_reverse, List.map_flatMap, List.flatMap_map]
    rfl
  have hw' : (w.reverse).map pt = (uppWord M d d' ++ lowWord M d d').map φ := by rw [List.map_reverse, hw, List.reverse_reverse]
  have p1 : (s.flatMap (fun z => [z.2, z.1]) ++ e.ends).Perm (((List.finRange N).map q).flatMap (fun z => [z.2, z.1]) ++ e.ends) := (hsq.flatMap_right _).append_right _
  have p2 := (hF ▸ hp).trans p1
  have p3 : w.reverse.Perm (l ++ Orientation.pairList x).reverse := (List.map_perm_map_iff hi).1 (hw' ▸ hr ▸ p2)
  have p4 : w.Perm (l ++ Orientation.pairList x) := (List.reverse_perm w).symm.trans (p3.trans (List.reverse_perm _))
  have nw : w.Nodup := by
    have := h.nodup
    rw [← List.nodup_reverse, ← hw] at this
    exact List.Nodup.of_map _ this
  refine ⟨p4, ?_⟩
  have k1 : koszulExp (ptPar par β) (s.flatMap (fun z => [z.2, z.1]) ++ e.ends) (((List.finRange N).map q).flatMap (fun z => [z.2, z.1]) ++ e.ends) = 0 := by
    have k2 := koszulExp_append (ptPar par β) [] e.ends (hsq.flatMap_right fun z => [z.2, z.1]) (by simpa using hnF)
    rw [List.nil_append, List.nil_append] at k2
    refine k2.trans ?_
    have hq' : ((List.finRange N).map q).Nodup := (List.nodup_finRange N).map hqi
    -- both words contain the same pairs, each of even parity
    let g : {z : β.dom.S × β.dom.S // β.data.IsIface z.1 z.2} → List β.dom.S := fun z => [z.1.2, z.1.1]
    have a1 : ∀ t : List (β.dom.S × β.dom.S), (ht : ∀ z ∈ t, β.data.IsIface z.1 z.2) → (t.attachWith _ ht).flatMap g = t.flatMap fun z => [z.2, z.1] := fun t ht => by
      induction t with
      | nil => rfl
      | cons z t ih => rw [List.attachWith_cons, List.flatMap_cons, List.flatMap_cons, ih]
    have b1 := hsi
    have b2 : ∀ z ∈ (List.finRange N).map q, β.data.IsIface z.1 z.2 := fun z hz => hsi z (hsq.mem_iff.2 hz)
    have a2 : ∀ t : List (β.dom.S × β.dom.S), (ht : ∀ z ∈ t, β.data.IsIface z.1 z.2) → t.Nodup → (t.attachWith _ ht).Nodup := fun t ht hn => List.Nodup.of_map Subtype.val (by rwa [List.attachWith_map_subtype_val])
    have a3 : (s.attachWith _ b1).Perm (((List.finRange N).map q).attachWith _ b2) := (List.map_perm_map_iff Subtype.val_injective).1 (by rwa [List.attachWith_map_subtype_val, List.attachWith_map_subtype_val])
    have k3 := koszulExp_flatMap_even (ϖ := ptPar par β) (e := g) (fun z => ?_) a3 (by rw [a1]; exact hns) (a2 _ _ hs')
    · rwa [a1, a1] at k3
    · have : ptPar par β z.1.2 = ptPar par β z.1.1 := congrArg (opar par) (β.isBuilding.orbit_iface _ _ z.2).symm
      simp only [g, wpar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, this, add_zero]
      exact CharTwo.add_self_eq_zero _
  rw [← Orientation.koszulExp_reverse ϖ p4 nw, koszulExp_lift (ptPar par β) hi hϖ hw' hr p2 h.nodup, koszulExp_trans _ (hF ▸ hp) p1 h.nodup, k1, add_zero, ← hF]
  exact h.koszulExp_eq par injective_id (fun _ => rfl) (words_perm M d d') (List.Sublist.refl _) (List.map_id _) (List.map_id _)

/-- **The exponents, with the one of the necks.** `m` is the exponent of `NeckSurf.glue_stack`, `k_u` and `k_v` those which split off the trivial cylinders of the floors. -/
theorem IsLetters.neg_one_pow_necks (h : IsLetters f d d' φ) (he : (freeWord M d d').map φ = e.ends) (par : orbits H → ZMod 2) {Γ Γ₂ Γ₁ : Type*} {pt : Γ → β.dom.S} {pt₂ : Γ₂ → β.dom.S} {pt₁ : Γ₁ → β.dom.S} (hi : Injective pt) (hi₂ : Injective pt₂) (hi₁ : Injective pt₁)
    {ϖ : Γ → ZMod 2} {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (hϖ : ∀ x, ϖ x = ptPar par β (pt x)) (hϖ₂ : ∀ x, ϖ₂ x = ptPar par β (pt₂ x)) (hϖ₁ : ∀ x, ϖ₁ x = ptPar par β (pt₁ x))
    {N : ℕ} {x : Bool → Fin N → Γ} (hx : ∀ i, β.data.IsIface (pt (x true i)) (pt (x false i))) (hinj : Injective (x true)) (hall : ∀ z z', β.data.IsIface z z' → ∃ i, pt (x true i) = z)
    {w l : List Γ} (hw : w.map pt = ((uppWord M d d' ++ lowWord M d d').map φ).reverse) (hl : l.map pt = e.ends.reverse)
    {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (hl₂ : l₂.map pt₂ = (uppWord M d d').map φ) (hl₂' : l₂'.map pt₂ = (uppSplit M d d').map φ) (hl₁ : l₁.map pt₁ = (lowWord M d d').map φ) (hl₁' : l₁'.map pt₁ = (lowSplit M d d').map φ)
    {m ku kv : ℕ} (hm : (m : ZMod 2) = koszulExp ϖ w (l ++ Orientation.pairList x)) (hku : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (hkv : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁') :
    (-1 : ℚ) ^ (m + (ku + kv)) = faceSign M d d' par := by
  rw [(h.koszulExp_necks he par hi hϖ hx hinj hall hw hl).2] at hm
  rw [h.koszulExp_eq par hi₂ hϖ₂ (uppWord_perm M d d') (List.sublist_append_left _ _) hl₂ hl₂'] at hku
  rw [h.koszulExp_eq par hi₁ hϖ₁ (lowWord_perm M d d') (List.sublist_append_right _ _) hl₁ hl₁'] at hkv
  rw [pow_add, pow_add, ← χ_natCast, ← χ_natCast, ← χ_natCast, hm, hku, hkv, ← mul_assoc]
  exact (faceSign_eq_cylinders M d d' par).symm

end Building

end SFT
