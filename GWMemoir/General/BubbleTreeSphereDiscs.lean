import GWMemoir.General.BubbleTreeAttach

/-!
# The discs and the stability of a surface with an attached sphere

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  A sphere `S²` is attached to a noded surface `S` at a point `x`
(`attach X x`), with the small disk structure `attachDisks` and the gluing parameters `attachPar`.

* `parAt_base`, `parAt_infty`, `parAt_inl`, `norm_parAt_partner`, `norm_parAt_zero`, `parAt_inr`: the
  gluing parameters at the points of the new surface.
* **`attachDisk_inl`**, `attachDisk_zero`, **`attachDisk_aff`**: discs in the new surface.
* `not_unstableWith_of_three`, **`UnstableWith.of_inl`**: stability of the components.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ}

/-! ## 1. The parameters at the points of the new surface -/

section Par

variable {X : NodalSurface m} {x : X.S} {l : SphereScale} {c : PlumbingPar X} {r : ℝ}
  (hr : 0 < r) (hr2 : r < 1 / 2) (hc : l.1 * ‖parAt x c‖ < r)

lemma nodeOld_of_ne {y : nodalPts X} (h : y.1 ≠ x) : (nodeOld x y).1 = Sum.inl y.1 := attachPt_of_ne h

lemma nodeOld_of_eq {y : nodalPts X} (h : y.1 = x) : (nodeOld x y).1 = Sum.inr zeroS := by
  change attachPt X x y.1 = _; rw [h, attachPt_self]

lemma inl_mem_nodalPts_iff {q : X.S} :
    (Sum.inl q : X.S ⊕ S2) ∈ nodalPts (attach X x) ↔ q = x ∨ q ∈ nodalPts X := by
  constructor
  · intro h
    rcases nodal_cases x ⟨_, h⟩ with h1 | h1 | ⟨y, h1⟩
    · exact Or.inl (Sum.inl_injective (congrArg Subtype.val h1))
    · exact absurd (congrArg Subtype.val h1) Sum.inl_ne_inr
    · by_cases hy : y.1 = x
      · exact absurd ((congrArg Subtype.val h1).trans (nodeOld_of_eq hy)) Sum.inl_ne_inr
      · exact Or.inr (Sum.inl_injective ((congrArg Subtype.val h1).trans (nodeOld_of_ne hy)) ▸ y.2)
  · intro h
    by_cases hq : q = x
    · rw [hq]; exact (nodeBase X x).2
    · have h1 := nodeOld_of_ne (y := ⟨q, h.resolve_left hq⟩) hq
      rw [← h1]; exact (nodeOld x _).2

lemma inr_mem_nodalPts_iff {s : S2} :
    (Sum.inr s : X.S ⊕ S2) ∈ nodalPts (attach X x) ↔ s = inftyS ∨ (s = zeroS ∧ x ∈ nodalPts X) := by
  constructor
  · intro h
    rcases nodal_cases x ⟨_, h⟩ with h1 | h1 | ⟨y, h1⟩
    · exact absurd (congrArg Subtype.val h1) Sum.inr_ne_inl
    · exact Or.inl (Sum.inr_injective (congrArg Subtype.val h1))
    · by_cases hy : y.1 = x
      · exact Or.inr ⟨Sum.inr_injective ((congrArg Subtype.val h1).trans (nodeOld_of_eq hy)), hy ▸ y.2⟩
      · exact absurd ((congrArg Subtype.val h1).trans (nodeOld_of_ne hy)) Sum.inr_ne_inl
  · rintro (rfl | ⟨rfl, hx⟩)
    · exact (nodeInfty X x).2
    · have h1 := nodeOld_of_eq (x := x) (y := ⟨x, hx⟩) rfl
      rw [← h1]; exact (nodeOld x _).2

lemma parAt_base : parAt (X := attach X x) (Sum.inl x) (attachPar x l c r hr hr2 hc) = 2 * r := by
  rw [parAt_of_eq (X := attach X x) (Sum.inl x) _ (y := nodeBase X x) rfl, attachPar_base]

lemma parAt_infty : parAt (X := attach X x) (Sum.inr inftyS) (attachPar x l c r hr hr2 hc) = 2 * r := by
  rw [parAt_of_eq (X := attach X x) (Sum.inr inftyS) _ (y := nodeInfty X x) rfl, attachPar_infty]

lemma parAt_of_notMem {X : NodalSurface m} {x : X.S} (h : x ∉ nodalPts X) (c : PlumbingPar X) :
    parAt x c = 0 := dif_neg h

/-- The parameter at a point of `S` is unchanged, unless its partner is `x`. -/
lemma parAt_inl {q : X.S} (hq : q ≠ x) (hq' : ∀ y : nodalPts X, y.1 = q → (partner y).1 ≠ x) :
    parAt (X := attach X x) (Sum.inl q) (attachPar x l c r hr hr2 hc) = parAt q c := by
  by_cases h : q ∈ nodalPts X
  · rw [parAt_of_eq (X := attach X x) (Sum.inl q) _ (y := nodeOld x ⟨q, h⟩) (nodeOld_of_ne hq),
      parAt_of_eq q c (y := ⟨q, h⟩) rfl]
    exact attachPar_old_of_not x _ fun h1 => h1.elim hq (hq' _ rfl)
  · exact (parAt_of_notMem (X := attach X x) (fun h1 => (inl_mem_nodalPts_iff.1 h1).elim hq h) _).trans
      (parAt_of_notMem h c).symm

lemma norm_parAt_partner {y : nodalPts X} (hy : (partner y).1 = x) :
    ‖parAt (X := attach X x) (Sum.inl y.1) (attachPar x l c r hr hr2 hc)‖ = l.1 * ‖parAt x c‖ / r := by
  have h1 : y.1 ≠ x := by have := partner_ne_of_eq hy; rwa [partner_partner] at this
  rw [parAt_of_eq (X := attach X x) (Sum.inl y.1) _ (y := nodeOld x y) (nodeOld_of_ne h1),
    attachPar_old_of x y (Or.inr hy), norm_scale_div hr, parAt_of_eq x c hy, PlumbingPar.at_partner]

lemma norm_parAt_zero :
    ‖parAt (X := attach X x) (Sum.inr zeroS) (attachPar x l c r hr hr2 hc)‖ = l.1 * ‖parAt x c‖ / r := by
  by_cases h : x ∈ nodalPts X
  · rw [parAt_of_eq (X := attach X x) (Sum.inr zeroS) _ (y := nodeOld x ⟨x, h⟩) (nodeOld_of_eq rfl),
      attachPar_old_of x _ (Or.inl rfl), norm_scale_div hr, parAt_of_eq x c (y := ⟨x, h⟩) rfl]
  · have h3 := parAt_of_notMem (X := attach X x) (x := Sum.inr zeroS) (fun h1 =>
      (inr_mem_nodalPts_iff.1 h1).elim zeroS_ne_inftyS fun h2 => h h2.2) (attachPar x l c r hr hr2 hc)
    refine (congrArg norm h3).trans ?_
    rw [parAt_of_notMem h, norm_zero, mul_zero, zero_div]

lemma parAt_inr {s : S2} (h1 : s ≠ inftyS) (h0 : s ≠ zeroS) :
    parAt (X := attach X x) (Sum.inr s) (attachPar x l c r hr hr2 hc) = 0 :=
  dif_neg fun h => (inr_mem_nodalPts_iff.1 h).elim h1 fun h2 => h0 h2.1

end Par

/-! ## 2. The discs on the new surface -/

section Discs

variable {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {x : X.S} {ψ : OpenPartialHomeomorph X.S ℂ}
  {l : SphereScale} (hd : AttachDisk 𝒟 x ψ)

/-- The four kinds of discs at the nodal points. -/
lemma attachDisks_cdisk {ξ : nodalPts (attach X x)} {a : X.S ⊕ S2} (ha : a ∈ (attachDisks 𝒟 l hd).cdisk ξ 1) :
    (ξ = nodeBase X x ∧ ∃ q ∈ ψ.symm '' closedBall 0 1, a = Sum.inl q) ∨
    (ξ = nodeInfty X x ∧ ∃ s ∈ etaS.source, 2 * ‖etaS s‖ ≤ 1 ∧ a = Sum.inr s) ∨
    (∃ y : nodalPts X, y.1 = x ∧ ξ = nodeOld x y ∧ ∃ s ∈ zetaS.source, l.1 * ‖zetaS s‖ ≤ 1 ∧
      a = Sum.inr s) ∨
    ∃ y : nodalPts X, y.1 ≠ x ∧ ξ = nodeOld x y ∧ ∃ q ∈ 𝒟.cdisk y 1, a = Sum.inl q := by
  have ha' : a ∈ (attachChart 𝒟 x ψ l ξ.1).source ∧ ‖attachChart 𝒟 x ψ l ξ.1 a‖ ≤ 1 := ha
  rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
  · rw [attachChart_base] at ha'
    obtain ⟨⟨q, h1, rfl⟩, h2⟩ := ha'
    rw [chartInl_apply] at h2
    exact Or.inl ⟨rfl, q, hd.norm_image.2 ⟨h1, h2⟩, rfl⟩
  · rw [attachChart_infty] at ha'
    obtain ⟨⟨s, h1, rfl⟩, h2⟩ := ha'
    rw [chartInr_apply, scl_two_apply, norm_mul, Complex.norm_ofNat] at h2
    exact Or.inr (Or.inl ⟨rfl, s, by simpa using h1, h2, rfl⟩)
  · by_cases hy : y.1 = x
    · rw [attachChart_old_eq _ _ _ _ hy] at ha'
      obtain ⟨⟨s, h1, rfl⟩, h2⟩ := ha'
      rw [chartInr_apply, scl_apply, l.norm_mul] at h2
      exact Or.inr (Or.inr (Or.inl ⟨y, hy, rfl, s, by simpa using h1, h2, rfl⟩))
    · rw [attachChart_old_ne _ _ _ _ hy] at ha'
      obtain ⟨⟨q, h1, rfl⟩, h2⟩ := ha'
      rw [chartInl_apply] at h2
      exact Or.inr (Or.inr (Or.inr ⟨y, hy, rfl, q, ⟨h1, h2⟩, rfl⟩))

/-- A disc on `S` away from the disc at `x`. -/
lemma attachDisk_inl {q : X.S} (hq : q ≠ x) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : AttachDisk 𝒟 q φ)
    (hdis : Disjoint (φ.symm '' closedBall 0 1) (ψ.symm '' closedBall 0 1)) :
    AttachDisk (attachDisks 𝒟 l hd) (Sum.inl q : X.S ⊕ S2) (chartInl φ) where
  hol := by
    have h1 := holChart_chartInl (k := X.j) (k' := jStd) ⟨hφ.hol.smooth, hφ.hol.smooth_symm, hφ.hol.holo⟩
    exact ⟨h1.smooth, h1.smooth_symm, h1.holo⟩
  mem := ⟨q, hφ.mem, rfl⟩
  zero := (chartInl_apply q).trans hφ.zero
  target := hφ.target
  nodal ξ hξ := by
    change attachChart 𝒟 x ψ l ξ.1 = _
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · exact absurd (Sum.inl_injective hξ).symm hq
    · exact absurd hξ Sum.inr_ne_inl
    · by_cases hy : y.1 = x
      · exact absurd ((nodeOld_of_eq hy).symm.trans hξ) Sum.inr_ne_inl
      · rw [attachChart_old_ne _ _ _ _ hy, hφ.nodal y (Sum.inl_injective ((nodeOld_of_ne hy).symm.trans hξ))]
  disjoint ξ hξ := disjoint_left.2 fun a ha ha' => by
    obtain ⟨z, hz, rfl⟩ := ha'
    change Sum.inl (φ.symm z) ∈ _ at ha
    rcases attachDisks_cdisk hd ha with ⟨-, q', h1, h2⟩ | ⟨-, s, -, -, h2⟩ | ⟨-, -, -, s, -, -, h2⟩ |
      ⟨y, hy, rfl, q', h1, h2⟩
    · exact disjoint_left.1 hdis ⟨z, hz, rfl⟩ (Sum.inl_injective h2 ▸ h1)
    · exact absurd h2 Sum.inl_ne_inr
    · exact absurd h2 Sum.inl_ne_inr
    · refine disjoint_left.1 (hφ.disjoint y fun h3 => hξ ?_) (Sum.inl_injective h2 ▸ h1) ⟨z, hz, rfl⟩
      rw [nodeOld_of_ne hy, h3]
  marked i hi hmem := by
    obtain ⟨z, hz, h1⟩ := hmem
    change Sum.inl (φ.symm z) = attachPt X x (X.marked i) at h1
    change attachPt X x (X.marked i) ≠ _ at hi
    by_cases h2 : X.marked i = x
    · rw [h2, attachPt_self] at h1; exact absurd h1 Sum.inl_ne_inr
    · rw [attachPt_of_ne h2] at h1 hi
      exact hφ.marked i (fun h3 => hi (congrArg _ h3)) ⟨z, hz, Sum.inl_injective h1⟩

/-- The disc at `x`, as the disc at a nodal point of the new surface. -/
lemma attachDisk_base : AttachDisk (attachDisks 𝒟 l hd) (Sum.inl x : X.S ⊕ S2) (chartInl ψ) := by
  have h1 := attachDisk_nodal (𝒟 := attachDisks 𝒟 l hd) (nodeBase X x)
  have h2 : (attachDisks 𝒟 l hd).chart (nodeBase X x) = chartInl ψ := attachChart_base 𝒟 x ψ l
  rw [h2] at h1; exact h1

lemma attachDisk_infty :
    AttachDisk (attachDisks 𝒟 l hd) (Sum.inr inftyS : X.S ⊕ S2) (chartInr (scl twoScale etaS)) := by
  have h1 := attachDisk_nodal (𝒟 := attachDisks 𝒟 l hd) (nodeInfty X x)
  have h2 : (attachDisks 𝒟 l hd).chart (nodeInfty X x) = chartInr (scl twoScale etaS) :=
    attachChart_infty 𝒟 x ψ l
  rw [h2] at h1; exact h1

lemma mem_image_inr_iff {φ : OpenPartialHomeomorph S2 ℂ} (hφ : φ.target = univ) {a : X.S ⊕ S2} :
    a ∈ (chartInr φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ).symm '' closedBall 0 1 ↔
      ∃ s, a = Sum.inr s ∧ s ∈ φ.source ∧ ‖φ s‖ ≤ 1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 : z ∈ φ.target := by rw [hφ]; trivial
    exact ⟨φ.symm z, chartInr_symm z, φ.map_target h1, by rw [φ.right_inv h1]; simpa using hz⟩
  · rintro ⟨s, rfl, h1, h2⟩
    exact ⟨φ s, by simpa using h2, by rw [chartInr_symm, φ.left_inv h1]⟩

/-- A disc on the sphere away from the discs at `0` and at `∞`. -/
lemma attachDisk_inr {φ : OpenPartialHomeomorph S2 ℂ} (hφ : HolChart jStd φ) (hφt : φ.target = univ)
    {s : S2} (hs : s ∈ φ.source) (h0 : φ s = 0)
    (h1 : ∀ s' ∈ φ.source, ‖φ s'‖ ≤ 1 → s' ≠ inftyS ∧ ‖zetaS s'‖ < 2)
    (h2 : (s = zeroS ∧ φ = scl l zetaS) ∨ ∀ s' ∈ φ.source, ‖φ s'‖ ≤ 1 → 1 < l.1 * ‖zetaS s'‖) :
    AttachDisk (attachDisks 𝒟 l hd) (Sum.inr s : X.S ⊕ S2) (chartInr φ) where
  hol := by
    have h1 := holChart_chartInr (k := X.j) (k' := jStd) hφ
    exact ⟨h1.smooth, h1.smooth_symm, h1.holo⟩
  mem := ⟨s, hs, rfl⟩
  zero := (chartInr_apply s).trans h0
  target := by rw [chartInr_target, hφt]; exact subset_univ _
  nodal ξ hξ := by
    change attachChart 𝒟 x ψ l ξ.1 = _
    have h3 := h1 s hs (by rw [h0, norm_zero]; exact zero_le_one)
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · exact absurd hξ Sum.inl_ne_inr
    · exact absurd (Sum.inr_injective hξ).symm h3.1
    · by_cases hy : y.1 = x
      · have h4 : zeroS = s := Sum.inr_injective ((nodeOld_of_eq hy).symm.trans hξ)
        rw [attachChart_old_eq _ _ _ _ hy]
        rcases h2 with ⟨-, h2⟩ | h2
        · rw [h2]
        · have h5 := h2 s hs (by rw [h0, norm_zero]; exact zero_le_one)
          rw [← h4, zetaS_zeroS, norm_zero, mul_zero] at h5
          exact absurd h5 (by norm_num)
      · exact absurd ((nodeOld_of_ne hy).symm.trans hξ) Sum.inl_ne_inr
  disjoint ξ hξ := disjoint_left.2 fun a ha ha' => by
    obtain ⟨s', rfl, h3, h4⟩ := (mem_image_inr_iff hφt).1 ha'
    rcases attachDisks_cdisk hd ha with ⟨-, q', -, h5⟩ | ⟨-, s'', h6, h7, h5⟩ | ⟨y, hy, rfl, s'', h6, h7, h5⟩ |
      ⟨y, hy, rfl, q', -, h5⟩
    · exact absurd h5 Sum.inr_ne_inl
    · cases Sum.inr_injective h5
      obtain ⟨h8, h9⟩ := h1 s' h3 h4
      have h10 := norm_zeta_mul_eta (mem_zetaS_source.2 h8) h6
      nlinarith [norm_nonneg (etaS s'), norm_nonneg (zetaS s')]
    · cases Sum.inr_injective h5
      rcases h2 with ⟨h2, -⟩ | h2
      · exact hξ (by rw [nodeOld_of_eq hy, h2])
      · exact absurd h7 (not_le.2 (h2 s' h3 h4))
    · exact absurd h5 Sum.inr_ne_inl
  marked i hi hmem := by
    obtain ⟨s', h3, h4, h5⟩ := (mem_image_inr_iff hφt).1 hmem
    change attachPt X x (X.marked i) = _ at h3
    change attachPt X x (X.marked i) ≠ _ at hi
    by_cases h6 : X.marked i = x
    · rw [h6, attachPt_self] at h3 hi
      cases Sum.inr_injective h3
      rcases h2 with ⟨h2, -⟩ | h2
      · exact hi (by rw [h2])
      · have := h2 _ h4 h5
        rw [zetaS_zeroS, norm_zero, mul_zero] at this
        exact absurd this (by norm_num)
    · rw [attachPt_of_ne h6] at h3; exact absurd h3 Sum.inl_ne_inr

lemma attachDisk_zero : AttachDisk (attachDisks 𝒟 l hd) (Sum.inr zeroS : X.S ⊕ S2) (chartInr (scl l zetaS)) := by
  refine attachDisk_inr hd (holChart_scl holChart_zetaS l) (scl_target zetaS_target) (s := zeroS)
    (by rw [scl_source]; exact zeroS_mem_zetaS) (by rw [scl_apply, zetaS_zeroS, mul_zero])
    (fun s' h1 h2 => ?_) (Or.inl ⟨rfl, rfl⟩)
  rw [scl_source] at h1
  rw [scl_apply, l.norm_mul] at h2
  exact ⟨mem_zetaS_source.1 h1, by nlinarith [l.2, norm_nonneg (zetaS s')]⟩

/-- The disc of radius `δ` about a point `p` of the sphere. -/
lemma attachDisk_aff {p : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδc : (δ : ℂ) ≠ 0) (h1 : ‖p‖ + δ < 2)
    (h2 : 1 < l.1 * (‖p‖ - δ)) :
    AttachDisk (attachDisks 𝒟 l hd) (Sum.inr (zetaS.symm p) : X.S ⊕ S2)
      (chartInr (affChart zetaS p hδc)) := by
  have h3 : ∀ s ∈ (affChart zetaS p hδc).source, ‖affChart zetaS p hδc s‖ ≤ 1 →
      s ≠ inftyS ∧ ‖zetaS s - p‖ ≤ δ := fun s h1 h2 => by
    rw [affChart_source] at h1
    rw [affChart_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
      inv_mul_le_iff₀ hδ, mul_one] at h2
    exact ⟨mem_zetaS_source.1 h1, h2⟩
  refine attachDisk_inr hd (holChart_affChart (X := sphere3) hδc holChart_zetaS) ?_
    ((congrArg (zetaS.symm p ∈ ·) (affChart_source (M := S2) (φ := zetaS) (p := p) hδc)).mpr
      (zetaS.map_target (mem_univ _)))
    (show (δ : ℂ)⁻¹ * (zetaS (zetaS.symm p) - p) = 0 by rw [zetaS_symm_apply, sub_self, mul_zero]) (fun s hs hs1 => ?_)
    (Or.inr fun s hs hs1 => ?_)
  · exact eq_univ_of_forall fun z => (mem_affChart_target (M := S2) (φ := zetaS) (p := p) hδc).2
      (by rw [zetaS_target]; trivial)
  · obtain ⟨h4, h5⟩ := h3 s hs hs1
    have := norm_sub_norm_le (zetaS s) p
    exact ⟨h4, by linarith⟩
  · obtain ⟨h4, h5⟩ := h3 s hs hs1
    have := norm_sub_norm_le p (zetaS s)
    rw [norm_sub_rev] at this
    exact h2.trans_le (mul_le_mul_of_nonneg_left (by linarith) l.pos.le)

end Discs


/-! ## 3. Stability of the components of the new surface -/

section Stability

lemma comm_loops_of_homeo {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B'] (h : B ≃ₜ B')
    (hB : ∀ (x : B) (a b : FundamentalGroup B x), a * b = b * a) (y : B')
    (a b : FundamentalGroup B' y) : a * b = b * a := by
  obtain ⟨x, rfl⟩ := h.surjective y
  have key : ∀ a : FundamentalGroup B' (h x), ∃ a', FundamentalGroup.map (h : C(B, B')) x a' = a := by
    intro a
    induction a using Quotient.inductionOn with
    | h p =>
      let q : Path x x := ⟨⟨fun t => h.symm (p t), h.symm.continuous.comp p.continuous⟩, by simp, by simp⟩
      refine ⟨FundamentalGroup.fromPath ⟦q⟧, congrArg (Quotient.mk _) ?_⟩
      ext t
      exact h.apply_symm_apply (p t)
  obtain ⟨a', rfl⟩ := key a
  obtain ⟨b', rfl⟩ := key b
  rw [← map_mul, ← map_mul, hB]

lemma finite_special (X : NodalSurface m) : X.special.Finite :=
  (finite_range X.marked).union (finite_nodalPts X)

variable {X : NodalSurface m}

lemma not_unstableWith_of_three {P : Set X.S} (hP : P.Finite) {x a b c : X.S} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : a ∈ (X.special ∪ P) ∩ connectedComponent x)
    (hb : b ∈ (X.special ∪ P) ∩ connectedComponent x) (hc : c ∈ (X.special ∪ P) ∩ connectedComponent x) :
    ¬ UnstableWith X P x := by
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · have h1 : ({a, b, c} : Set X.S) ⊆ (X.special ∪ P) ∩ connectedComponent x := by
      rintro _ (rfl | rfl | rfl) <;> assumption
    have h2 := ncard_le_ncard h1 (((finite_special X).union hP).inter_of_left _)
    rw [ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h2
    omega
  · rw [h] at ha; exact ha

/-- A component of `S` is not less stable in the new surface. -/
lemma UnstableWith.of_inl {x : X.S} {P : Set X.S} {P' : Set (X.S ⊕ S2)} (hP' : P'.Finite)
    (hP : ∀ q ∈ X.special ∪ P, (Sum.inl q : X.S ⊕ S2) ∈ (attach X x).special ∪ P') {q : X.S}
    (h : UnstableWith (attach X x) P' (Sum.inl q : X.S ⊕ S2)) : UnstableWith X P q := by
  have hi : Injective (Sum.inl : X.S → X.S ⊕ S2) := Sum.inl_injective
  have e : (Sum.inl '' connectedComponent q : Set (X.S ⊕ S2)) = connectedComponent (Sum.inl q) :=
    (sum_connectedComponent_inl q).symm
  let H : connectedComponent q ≃ₜ connectedComponent (Sum.inl q : X.S ⊕ S2) :=
    (Topology.IsEmbedding.inl.homeomorphImage (connectedComponent q)).trans (Homeomorph.setCongr e)
  have h1 : (Sum.inl '' ((X.special ∪ P) ∩ connectedComponent q) : Set (X.S ⊕ S2)) ⊆
      ((attach X x).special ∪ P') ∩ connectedComponent (Sum.inl q : X.S ⊕ S2) := by
    rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
    exact ⟨hP s hs, e ▸ mem_image_of_mem _ hs'⟩
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · have a' : SimplyConnectedSpace (connectedComponent (Sum.inl q : X.S ⊕ S2)) := a
    refine Or.inl ⟨H.toHomotopyEquiv.simplyConnectedSpace, ?_⟩
    rw [← ncard_image_of_injective _ hi]
    exact (ncard_le_ncard h1 (((finite_special (attach X x)).union hP').inter_of_left _)).trans b
  · refine Or.inr ⟨comm_loops_of_homeo H.symm a, ?_⟩
    rw [← image_eq_empty (f := (Sum.inl : X.S → X.S ⊕ S2))]
    exact subset_eq_empty h1 b

end Stability

end GWMemoir.General
