import GWMemoir.General.BubbleTreeSphere

/-!
# Attaching a sphere does not change the glued surface

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Section 2.1 (gluing of noded surfaces) and Remark 4.10 (p. 104).  Let `ψ` be the coordinate at `x`,
`l ≥ 2`, `c` the gluing parameters of `S`, and `l |c_x| < r < 1/2`.  The surface glued from `S ⊔ S²` with the
parameters `2 r` at the pair `{x, ∞}` and `l c_x / r` at the pair of `x` is isomorphic to the surface glued
from `S`; the isomorphism is `[q] ↦ [q]` on `S` and `[p] ↦ [ψ⁻¹ (r ζ (p))]` on the sphere.

* `inl_mem_dom_iff`, `inr_mem_dom_iff`: the points which survive the gluing.
* `attachMap`, `attachMap_relAt`, `attachMap_injOn`, `attachMap_surjOn`: the comparison map.
* `holMapAt_of_mul`: a homeomorphism which is a multiplication in holomorphic charts.
* **`attachIso`**, `attachIso_proj`: the isomorphism.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

/-! ## The glued surfaces agree -/

section Glue

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {x : X.S}
  {ψ : OpenPartialHomeomorph X.S ℂ} {l : SphereScale} {c : PlumbingPar X} {r : ℝ}
  (h : AttachDisk 𝒟 x ψ) (hr : 0 < r) (hr2 : r < 1 / 2) (hc : l.1 * ‖parAt x c‖ < r)

lemma partner_ne_of_eq {y : nodalPts X} (hy : y.1 = x) : (partner y).1 ≠ x := fun h1 =>
  partner_ne y (Subtype.ext (h1.trans hy.symm))

include hr hc in
lemma norm_par_lt {y : nodalPts X} (hy : y.1 = x ∨ (partner y).1 = x) : l.1 * ‖c.at' y‖ < r := by
  rcases hy with hy | hy
  · rwa [parAt_of_eq x c hy] at hc
  · rwa [parAt_of_eq x c hy, PlumbingPar.at_partner] at hc

include hr in
lemma norm_scale_div (z : ℂ) : ‖l.1 * z / r‖ = l.1 * ‖z‖ / r := by
  rw [norm_div, l.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

include hr in
lemma norm_two_mul_real : ‖(2 * r : ℂ)‖ = 2 * r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_ofNat]

/-- The new parameters are at least as large as the old ones. -/
lemma norm_le_attachPar (y : nodalPts X) :
    ‖c.at' y‖ ≤ ‖(attachPar x l c r hr hr2 hc).at' (nodeOld x y)‖ := by
  by_cases hy : y.1 = x ∨ (partner y).1 = x
  · rw [attachPar_old_of x y hy, norm_scale_div hr, le_div_iff₀ hr]
    have := l.2
    nlinarith [norm_nonneg (c.at' y)]
  · rw [attachPar_old_of_not x y hy]

lemma attachPar_ne_zero_iff (y : nodalPts X) :
    (attachPar x l c r hr hr2 hc).at' (nodeOld x y) ≠ 0 ↔ c.at' y ≠ 0 := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hy : y.1 = x ∨ (partner y).1 = x
  · rw [attachPar_old_of x y hy]
    simp [hrc, l.pos.ne']
  · rw [attachPar_old_of_not x y hy]

/-- The points of `S` which survive the gluing. -/
lemma inl_mem_dom_iff {q : X.S} :
    (Sum.inl q : X.S ⊕ S2) ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc) ↔
      (q ∈ ψ.source → 2 * r < ‖ψ q‖) ∧ ∀ y : nodalPts X, y.1 ≠ x → c.at' y ≠ 0 →
        q ∈ (𝒟.chart y).source →
          ‖(attachPar x l c r hr hr2 hc).at' (nodeOld x y)‖ < ‖𝒟.chart y q‖ := by
  constructor
  · intro hq
    refine ⟨fun h1 => ?_, fun y hy h0 h1 => ?_⟩
    · have h2 := hq (nodeBase X x) (by
        rw [attachPar_base]; exact mul_ne_zero two_ne_zero (by exact_mod_cast hr.ne'))
      rw [attachPar_base, norm_two_mul_real hr] at h2
      refine not_le.1 fun h3 => h2 ⟨?_, ?_⟩
      · change _ ∈ (attachChart 𝒟 x ψ l (nodeBase X x).1).source
        rw [attachChart_base]; exact ⟨q, h1, rfl⟩
      · change ‖attachChart 𝒟 x ψ l (nodeBase X x).1 _‖ ≤ _
        rw [attachChart_base, chartInl_apply]; exact h3
    · have h2 := hq (nodeOld x y) ((attachPar_ne_zero_iff hr hr2 hc y).2 h0)
      refine not_le.1 fun h3 => h2 ⟨?_, ?_⟩
      · change _ ∈ (attachChart 𝒟 x ψ l (nodeOld x y).1).source
        rw [attachChart_old_ne _ _ _ _ hy]; exact ⟨q, h1, rfl⟩
      · change ‖attachChart 𝒟 x ψ l (nodeOld x y).1 _‖ ≤ _
        rw [attachChart_old_ne _ _ _ _ hy, chartInl_apply]; exact h3
  · rintro ⟨h1, h2⟩ ξ h0 ⟨h3, h4⟩
    change _ ∈ (attachChart 𝒟 x ψ l ξ.1).source at h3
    change ‖attachChart 𝒟 x ψ l ξ.1 _‖ ≤ _ at h4
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · rw [attachChart_base] at h3 h4
      obtain ⟨q', h5, h6⟩ := h3
      cases Sum.inl_injective h6
      rw [chartInl_apply, attachPar_base, norm_two_mul_real hr] at h4
      exact absurd (h1 h5) (not_lt.2 h4)
    · rw [attachChart_infty] at h3
      obtain ⟨p, -, h6⟩ := h3
      exact Sum.inr_ne_inl h6
    · by_cases hy : y.1 = x
      · rw [attachChart_old_eq _ _ _ _ hy] at h3
        obtain ⟨p, -, h6⟩ := h3
        exact Sum.inr_ne_inl h6
      · rw [attachChart_old_ne _ _ _ _ hy] at h3 h4
        obtain ⟨q', h5, h6⟩ := h3
        cases Sum.inl_injective h6
        rw [chartInl_apply] at h4
        exact absurd (h2 y hy ((attachPar_ne_zero_iff hr hr2 hc y).1 h0) h5) (not_lt.2 h4)

/-- The points of the sphere which survive the gluing. -/
lemma inr_mem_dom_iff {p : S2} :
    (Sum.inr p : X.S ⊕ S2) ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc) ↔
      p ≠ inftyS ∧ r * ‖zetaS p‖ < 1 ∧
        ∀ y : nodalPts X, y.1 = x → c.at' y ≠ 0 → ‖c.at' y‖ < r * ‖zetaS p‖ := by
  have hrne : (attachPar x l c r hr hr2 hc).at' (nodeInfty X x) ≠ 0 := by
    rw [attachPar_infty]; exact mul_ne_zero two_ne_zero (by exact_mod_cast hr.ne')
  constructor
  · intro hp
    have h1 : p ∈ etaS.source → r < ‖etaS p‖ := fun h1 => by
      have h2 := hp (nodeInfty X x) hrne
      rw [attachPar_infty, norm_two_mul_real hr] at h2
      refine not_le.1 fun h3 => h2 ⟨?_, ?_⟩
      · change _ ∈ (attachChart 𝒟 x ψ l (nodeInfty X x).1).source
        rw [attachChart_infty]; exact ⟨p, by rwa [scl_source], rfl⟩
      · change ‖attachChart 𝒟 x ψ l (nodeInfty X x).1 _‖ ≤ _
        rw [attachChart_infty, chartInr_apply, scl_two_apply, norm_mul, Complex.norm_ofNat]; linarith
    have h2 : p ≠ inftyS := by
      rintro rfl
      have := h1 inftyS_mem_etaS
      rw [etaS_inftyS, norm_zero] at this
      linarith
    refine ⟨h2, ?_, fun y hy h0 => ?_⟩
    · by_cases h3 : p = zeroS
      · rw [h3, zetaS_zeroS, norm_zero, mul_zero]; exact one_pos
      · have h4 := h1 (mem_etaS_source.2 h3)
        have h5 := norm_zeta_mul_eta (mem_zetaS_source.2 h2) (mem_etaS_source.2 h3)
        have h6 : 0 < ‖zetaS p‖ := norm_pos_iff.2 (zetaS_ne_zero (mem_zetaS_source.2 h2) h3)
        nlinarith
    · have h3 := hp (nodeOld x y) ((attachPar_ne_zero_iff hr hr2 hc y).2 h0)
      rw [attachPar_old_of x y (Or.inl hy), norm_scale_div hr] at h3
      refine not_le.1 fun h4 => h3 ⟨?_, ?_⟩
      · change _ ∈ (attachChart 𝒟 x ψ l (nodeOld x y).1).source
        rw [attachChart_old_eq _ _ _ _ hy]
        exact ⟨p, by rw [scl_source]; exact mem_zetaS_source.2 h2, rfl⟩
      · change ‖attachChart 𝒟 x ψ l (nodeOld x y).1 _‖ ≤ _
        rw [attachChart_old_eq _ _ _ _ hy, chartInr_apply, scl_apply, l.norm_mul,
          le_div_iff₀ hr]
        nlinarith [l.pos]
  · rintro ⟨h1, h2, h3⟩ ξ h0 ⟨h4, h5⟩
    change _ ∈ (attachChart 𝒟 x ψ l ξ.1).source at h4
    change ‖attachChart 𝒟 x ψ l ξ.1 _‖ ≤ _ at h5
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · rw [attachChart_base] at h4
      obtain ⟨q, -, h6⟩ := h4
      exact Sum.inl_ne_inr h6
    · rw [attachChart_infty] at h4 h5
      obtain ⟨p', h6, h7⟩ := h4
      cases Sum.inr_injective h7
      rw [scl_source] at h6
      rw [chartInr_apply, scl_two_apply, attachPar_infty, norm_two_mul_real hr, norm_mul,
        Complex.norm_ofNat] at h5
      have h8 := norm_zeta_mul_eta (mem_zetaS_source.2 h1) h6
      nlinarith [norm_nonneg (zetaS p)]
    · by_cases hy : y.1 = x
      · rw [attachChart_old_eq _ _ _ _ hy] at h4 h5
        rw [chartInr_apply, scl_apply, attachPar_old_of x y (Or.inl hy), norm_scale_div hr, l.norm_mul,
          le_div_iff₀ hr] at h5
        have := h3 y hy ((attachPar_ne_zero_iff hr hr2 hc y).1 h0)
        nlinarith [l.pos]
      · rw [attachChart_old_ne _ _ _ _ hy] at h4
        obtain ⟨q, -, h6⟩ := h4
        exact Sum.inl_ne_inr h6

/-! ### The identifications -/

lemma relAt_attach_iff {ξ : nodalPts (attach X x)} {a b : X.S ⊕ S2} :
    (attachDisks 𝒟 l h).RelAt (attachPar x l c r hr hr2 hc) ξ a b ↔
      (attachPar x l c r hr hr2 hc).at' ξ ≠ 0 ∧
      (a ∈ (attachChart 𝒟 x ψ l ξ.1).source ∧ ‖attachChart 𝒟 x ψ l ξ.1 a‖ < 1) ∧
      (b ∈ (attachChart 𝒟 x ψ l (partner ξ).1).source ∧ ‖attachChart 𝒟 x ψ l (partner ξ).1 b‖ < 1) ∧
      attachChart 𝒟 x ψ l ξ.1 a * attachChart 𝒟 x ψ l (partner ξ).1 b =
        (attachPar x l c r hr hr2 hc).at' ξ := Iff.rfl

lemma relAt_base_iff {a b : X.S ⊕ S2} :
    (attachDisks 𝒟 l h).RelAt (attachPar x l c r hr hr2 hc) (nodeBase X x) a b ↔
      ∃ q p, a = Sum.inl q ∧ b = Sum.inr p ∧ q ∈ ψ.source ∧ ‖ψ q‖ < 1 ∧ p ∈ etaS.source ∧
        2 * ‖etaS p‖ < 1 ∧ ψ q * etaS p = r := by
  rw [relAt_attach_iff, partner_nodeBase, attachChart_base, attachChart_infty, attachPar_base]
  constructor
  · rintro ⟨-, ⟨⟨q, h1, rfl⟩, h2⟩, ⟨⟨p, h3, rfl⟩, h4⟩, h5⟩
    rw [chartInl_apply] at h2 h5
    rw [chartInr_apply, scl_two_apply] at h4 h5
    refine ⟨q, p, rfl, rfl, h1, h2, by simpa using h3, by simpa using h4, ?_⟩
    linear_combination h5 / 2
  · rintro ⟨q, p, rfl, rfl, h1, h2, h3, h4, h5⟩
    refine ⟨mul_ne_zero two_ne_zero (by exact_mod_cast hr.ne'), ⟨⟨q, h1, rfl⟩, ?_⟩,
      ⟨⟨p, by simpa using h3, rfl⟩, ?_⟩, ?_⟩
    · rw [chartInl_apply]; exact h2
    · rw [chartInr_apply, scl_two_apply]; simpa using h4
    · rw [chartInl_apply, chartInr_apply, scl_two_apply]; linear_combination 2 * h5

lemma relAt_old_ne_iff {y : nodalPts X} (hy : ¬ (y.1 = x ∨ (partner y).1 = x)) {a b : X.S ⊕ S2} :
    (attachDisks 𝒟 l h).RelAt (attachPar x l c r hr hr2 hc) (nodeOld x y) a b ↔
      ∃ q q', a = Sum.inl q ∧ b = Sum.inl q' ∧ 𝒟.RelAt c y q q' := by
  rw [relAt_attach_iff, partner_nodeOld, attachChart_old_ne _ _ _ _ fun h1 => hy (Or.inl h1),
    attachChart_old_ne _ _ _ _ fun h1 => hy (Or.inr h1), attachPar_old_of_not x y hy]
  constructor
  · rintro ⟨h0, ⟨⟨q, h1, rfl⟩, h2⟩, ⟨⟨q', h3, rfl⟩, h4⟩, h5⟩
    rw [chartInl_apply] at h2 h4
    rw [chartInl_apply, chartInl_apply] at h5
    exact ⟨q, q', rfl, rfl, h0, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
  · rintro ⟨q, q', rfl, rfl, h0, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    refine ⟨h0, ⟨⟨q, h1, rfl⟩, ?_⟩, ⟨⟨q', h3, rfl⟩, ?_⟩, ?_⟩
    · rw [chartInl_apply]; exact h2
    · rw [chartInl_apply]; exact h4
    · rw [chartInl_apply, chartInl_apply]; exact h5

lemma relAt_old_eq_iff {y : nodalPts X} (hy : y.1 = x) {a b : X.S ⊕ S2} :
    (attachDisks 𝒟 l h).RelAt (attachPar x l c r hr hr2 hc) (nodeOld x y) a b ↔
      ∃ p q, a = Sum.inr p ∧ b = Sum.inl q ∧ c.at' y ≠ 0 ∧ p ∈ zetaS.source ∧ l.1 * ‖zetaS p‖ < 1 ∧
        q ∈ 𝒟.disk (partner y) 1 ∧ r * zetaS p * 𝒟.chart (partner y) q = c.at' y := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e3 := attachPar_ne_zero_iff (x := x) hr hr2 hc y
  rw [relAt_attach_iff, e3, partner_nodeOld, attachChart_old_eq _ _ _ _ hy,
    attachChart_old_ne _ _ _ _ (partner_ne_of_eq hy), attachPar_old_of x y (Or.inl hy)]
  constructor
  · rintro ⟨h0, ⟨⟨p, h1, rfl⟩, h2⟩, ⟨⟨q, h3, rfl⟩, h4⟩, h5⟩
    rw [chartInr_apply, scl_apply] at h2 h5
    rw [chartInl_apply] at h4 h5
    refine ⟨p, q, rfl, rfl, h0, by simpa using h1, by rwa [l.norm_mul] at h2, ⟨h3, h4⟩, ?_⟩
    rw [eq_div_iff hrc] at h5
    refine mul_left_cancel₀ l.ne_zero ?_
    linear_combination h5
  · rintro ⟨p, q, rfl, rfl, h0, h1, h2, ⟨h3, h4⟩, h5⟩
    refine ⟨h0, ⟨⟨p, by simpa using h1, rfl⟩, ?_⟩, ⟨⟨q, h3, rfl⟩, ?_⟩, ?_⟩
    · rw [chartInr_apply, scl_apply]; rw [l.norm_mul]; exact h2
    · rw [chartInl_apply]; exact h4
    · rw [chartInr_apply, scl_apply, chartInl_apply, eq_div_iff hrc]; linear_combination (l.1 : ℂ) * h5

/-! ### The comparison map -/

variable (𝒟 x ψ c r) in
/-- The map to the glued surface of `X`: the class of `q` on `S`, the class of the point with coordinate
`r ζ` on the sphere. -/
def attachMap : X.S ⊕ S2 → 𝒟.Glued c :=
  Sum.elim (𝒟.proj c) fun p => 𝒟.proj c (ψ.symm (r * zetaS p))

include h in
lemma psi_symm_mem_dom {z : ℂ} (hz : ‖z‖ < 1)
    (hz' : ∀ y : nodalPts X, y.1 = x → c.at' y ≠ 0 → ‖c.at' y‖ < ‖z‖) : ψ.symm z ∈ 𝒟.dom c := by
  have hzt : z ∈ ψ.target := h.target (by simpa using hz.le)
  intro y h0 h1
  by_cases hy : y.1 = x
  · have h2 := h1.2
    rw [h.nodal y hy, ψ.right_inv hzt] at h2
    exact absurd (hz' y hy h0) (not_lt.2 h2)
  · exact disjoint_left.1 (h.disjoint y hy) (SmallDiskStructure.cdisk_mono (c.norm_lt y).le h1)
      ⟨z, by simpa using hz.le, rfl⟩

lemma mem_dom_of_inl {q : X.S}
    (hq : (Sum.inl q : X.S ⊕ S2) ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc)) :
    q ∈ 𝒟.dom c := by
  obtain ⟨h1, h2⟩ := (inl_mem_dom_iff h hr hr2 hc).1 hq
  intro y h0 h3
  by_cases hy : y.1 = x
  · have h4 := h3.1
    have h5 := h3.2
    rw [h.nodal y hy] at h4 h5
    have := h1 h4
    have := norm_par_lt (x := x) hr hc (Or.inl hy)
    have := l.2
    nlinarith [norm_nonneg (c.at' y)]
  · have := h2 y hy h0 h3.1
    have := norm_le_attachPar (x := x) hr hr2 hc y
    linarith [h3.2]

include hr in
lemma norm_real_mul (z : ℂ) : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

lemma mem_dom_of_inr {p : S2}
    (hp : (Sum.inr p : X.S ⊕ S2) ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc)) :
    ψ.symm (r * zetaS p) ∈ 𝒟.dom c := by
  obtain ⟨-, h1, h2⟩ := (inr_mem_dom_iff h hr hr2 hc).1 hp
  exact psi_symm_mem_dom h (by rwa [norm_real_mul hr]) fun y hy h0 => by
    rw [norm_real_mul hr]; exact h2 y hy h0

/-- Identified points have the same image. -/
lemma attachMap_relAt {ξ : nodalPts (attach X x)} {a b : X.S ⊕ S2}
    (hab : (attachDisks 𝒟 l h).RelAt (attachPar x l c r hr hr2 hc) ξ a b) :
    attachMap 𝒟 ψ c r a = attachMap 𝒟 ψ c r b := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have key : ∀ (ξ : nodalPts (attach X x)) (a b : X.S ⊕ S2),
      (ξ = nodeBase X x ∨ ∃ y, ξ = nodeOld x y ∧ (partner y).1 ≠ x) →
      (attachDisks 𝒟 l h).RelAt (attachPar x l c r hr hr2 hc) ξ a b →
        attachMap 𝒟 ψ c r a = attachMap 𝒟 ψ c r b := by
    rintro ξ a b (rfl | ⟨y, rfl, hy'⟩) hab
    · obtain ⟨q, p, rfl, rfl, h1, h2, h3, h4, h5⟩ := (relAt_base_iff h hr hr2 hc).1 hab
      have h6 : p ≠ inftyS := by
        rintro rfl
        rw [etaS_inftyS, mul_zero] at h5
        exact hrc h5.symm
      have h7 := stereo_mul (mem_zetaS_source.2 h6) h3
      have h8 : r * zetaS p = ψ q := by
        have : etaS p ≠ 0 := right_ne_zero_of_mul_eq_one h7
        apply mul_right_cancel₀ this
        rw [mul_assoc, h7, h5, mul_one]
      change 𝒟.proj c q = 𝒟.proj c (ψ.symm (r * zetaS p))
      rw [h8, ψ.left_inv h1]
    · by_cases hy : y.1 = x
      · obtain ⟨p, q, rfl, rfl, h0, h1, h2, h3, h4⟩ := (relAt_old_eq_iff h hr hr2 hc hy).1 hab
        have h5 : ‖(r : ℂ) * zetaS p‖ < 1 := by
          have h2' : 2 * ‖zetaS p‖ < 1 := by nlinarith [norm_nonneg (zetaS p), l.2]
          rw [norm_real_mul hr]; nlinarith [norm_nonneg (zetaS p)]
        have h6 : (r : ℂ) * zetaS p ∈ ψ.target := h.target (by simpa using h5.le)
        have h7 : 𝒟.RelAt c y (ψ.symm (r * zetaS p)) q := by
          refine ⟨h0, ?_, h3, ?_⟩
          · refine ⟨?_, ?_⟩
            · rw [h.nodal y hy]; exact ψ.map_target h6
            · rw [h.nodal y hy, ψ.right_inv h6]; exact h5
          · rw [h.nodal y hy, ψ.right_inv h6]; exact h4
        exact (SmallDiskStructure.proj_eq_iff h7.mem_dom h7.symm.mem_dom).2 (Or.inr ⟨y, h7⟩)
      · obtain ⟨q, q', rfl, rfl, h1⟩ :=
          (relAt_old_ne_iff h hr hr2 hc fun h => h.elim hy hy').1 hab
        exact (SmallDiskStructure.proj_eq_iff h1.mem_dom h1.symm.mem_dom).2 (Or.inr ⟨y, h1⟩)
  rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
  · exact key _ _ _ (Or.inl rfl) hab
  · have := hab.symm
    rw [partner_nodeInfty] at this
    exact (key _ _ _ (Or.inl rfl) this).symm
  · by_cases hy : (partner y).1 = x
    · have := hab.symm
      rw [partner_nodeOld] at this
      refine (key _ _ _ (Or.inr ⟨_, rfl, ?_⟩) this).symm
      exact partner_ne_of_eq hy
    · exact key _ _ _ (Or.inr ⟨y, rfl, hy⟩) hab

/-- Points with the same image are identified. -/
lemma attachMap_injOn {a b : X.S ⊕ S2}
    (ha : a ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc))
    (hb : b ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc))
    (hab : attachMap 𝒟 ψ c r a = attachMap 𝒟 ψ c r b) :
    a = b ∨ ∃ ξ, (attachDisks 𝒟 l h).RelAt (attachPar x l c r hr hr2 hc) ξ a b := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  -- a point of `S` and a point of the sphere
  have key : ∀ (q : X.S) (p : S2),
      (Sum.inl q : X.S ⊕ S2) ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc) →
      (Sum.inr p : X.S ⊕ S2) ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc) →
      𝒟.proj c q = 𝒟.proj c (ψ.symm (r * zetaS p)) →
      ∃ ξ, (attachDisks 𝒟 l h).RelAt (attachPar x l c r hr hr2 hc) ξ (Sum.inl q) (Sum.inr p) := by
    intro q p hq hp hqp
    obtain ⟨h1, h2⟩ := (inl_mem_dom_iff h hr hr2 hc).1 hq
    obtain ⟨h3, h4, h5⟩ := (inr_mem_dom_iff h hr hr2 hc).1 hp
    have h6 : (r : ℂ) * zetaS p ∈ ψ.target := h.target (by
      rw [mem_closedBall_zero_iff, norm_real_mul hr]; exact h4.le)
    rcases (SmallDiskStructure.proj_eq_iff (mem_dom_of_inl h hr hr2 hc hq)
      (mem_dom_of_inr h hr hr2 hc hp)).1 hqp with h7 | ⟨y, h7⟩
    · have h8 : q ∈ ψ.source := h7 ▸ ψ.map_target h6
      have h9 : ψ q = r * zetaS p := by rw [h7, ψ.right_inv h6]
      have h10 := h1 h8
      rw [h9, norm_real_mul hr] at h10
      have h11 : 2 < ‖zetaS p‖ := by nlinarith
      have h12 : p ≠ zeroS := by
        rintro rfl; rw [zetaS_zeroS, norm_zero] at h11; linarith
      have h13 := mem_etaS_source.2 h12
      have h14 := stereo_mul (mem_zetaS_source.2 h3) h13
      have h15 := norm_zeta_mul_eta (mem_zetaS_source.2 h3) h13
      refine ⟨nodeBase X x, (relAt_base_iff h hr hr2 hc).2 ⟨q, p, rfl, rfl, h8, ?_, h13, ?_, ?_⟩⟩
      · rw [h9, norm_real_mul hr]; exact h4
      · nlinarith [norm_nonneg (etaS p)]
      · rw [h9, mul_assoc, h14, mul_one]
    · have h8 : (partner y).1 = x := by
        by_contra h9
        exact disjoint_left.1 (h.disjoint _ h9) (SmallDiskStructure.disk_subset_cdisk _ _ h7.2.2.1)
          ⟨_, by rw [mem_closedBall_zero_iff, norm_real_mul hr]; exact h4.le, rfl⟩
      have h9 : y.1 ≠ x := by
        have := partner_ne_of_eq h8; rwa [partner_partner] at this
      have h10 := h7.2.2.2
      rw [h.nodal _ h8, ψ.right_inv h6] at h10
      have h11 := h2 y h9 h7.1 h7.2.1.1
      rw [attachPar_old_of x y (Or.inr h8), norm_scale_div hr] at h11
      have h12 := congrArg norm h10
      rw [norm_mul, norm_real_mul hr] at h12
      have h13 : 0 < ‖c.at' y‖ := norm_pos_iff.2 h7.1
      have h14 : l.1 * ‖zetaS p‖ < 1 := by
        rw [div_lt_iff₀ hr] at h11
        by_contra h15
        rw [not_lt] at h15
        have : ‖𝒟.chart y q‖ * r ≤ l.1 * ‖c.at' y‖ := by
          rw [← h12]
          nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (𝒟.chart y q)) hr.le) (sub_nonneg.2 h15)]
        linarith
      refine ⟨nodeOld x y, ?_⟩
      have h16 : (attachDisks 𝒟 l h).RelAt (attachPar x l c r hr hr2 hc) (nodeOld x (partner y))
          (Sum.inr p) (Sum.inl q) := (relAt_old_eq_iff h hr hr2 hc h8).2
        ⟨p, q, rfl, rfl, by rw [PlumbingPar.at_partner]; exact h7.1, mem_zetaS_source.2 h3, h14,
          by rw [partner_partner]; exact h7.2.1, by
            rw [partner_partner, PlumbingPar.at_partner, ← h10]; ring⟩
      have h17 := h16.symm
      rwa [partner_nodeOld, partner_partner] at h17
  rcases a with q | p <;> rcases b with q' | p'
  · obtain ⟨h1, h2⟩ := (inl_mem_dom_iff h hr hr2 hc).1 ha
    obtain ⟨h1', h2'⟩ := (inl_mem_dom_iff h hr hr2 hc).1 hb
    rcases (SmallDiskStructure.proj_eq_iff (mem_dom_of_inl h hr hr2 hc ha)
      (mem_dom_of_inl h hr hr2 hc hb)).1 hab with h7 | ⟨y, h7⟩
    · exact Or.inl (congrArg Sum.inl h7)
    · have aux : ∀ (y : nodalPts X) (q q' : X.S), y.1 = x → 𝒟.RelAt c y q q' →
          (q ∈ ψ.source → 2 * r < ‖ψ q‖) →
          (∀ y : nodalPts X, y.1 ≠ x → c.at' y ≠ 0 → q' ∈ (𝒟.chart y).source →
          ‖(attachPar x l c r hr hr2 hc).at' (nodeOld x y)‖ < ‖𝒟.chart y q'‖) → False := by
        intro y q q' hy h7 h1 h2'
        have a1 := h7.2.1.1
        have a2 := h7.2.2.2
        rw [h.nodal y hy] at a1 a2
        have a3 := h1 a1
        have a4 := h2' (partner y) (partner_ne_of_eq hy)
          (by rw [PlumbingPar.at_partner]; exact h7.1) h7.2.2.1.1
        rw [attachPar_old_of x (partner y) (Or.inr (by rw [partner_partner]; exact hy)),
          norm_scale_div hr, div_lt_iff₀ hr, PlumbingPar.at_partner] at a4
        have a5 := congrArg norm a2
        rw [norm_mul] at a5
        have a6 : 0 < ‖c.at' y‖ := norm_pos_iff.2 h7.1
        have a7 : 2 * r * ‖𝒟.chart (partner y) q'‖ ≤ ‖c.at' y‖ := by
          rw [← a5]; exact mul_le_mul_of_nonneg_right a3.le (norm_nonneg _)
        have a8 : 2 * ‖c.at' y‖ ≤ l.1 * ‖c.at' y‖ := mul_le_mul_of_nonneg_right l.2 a6.le
        nlinarith [mul_nonneg hr.le (norm_nonneg (𝒟.chart (partner y) q'))]
      by_cases hy : y.1 = x
      · exact (aux y q q' hy h7 h1 h2').elim
      · by_cases hy' : (partner y).1 = x
        · exact (aux (partner y) q' q hy' h7.symm h1' h2).elim
        · exact Or.inr ⟨nodeOld x y, (relAt_old_ne_iff h hr hr2 hc fun h => h.elim hy hy').2
            ⟨q, q', rfl, rfl, h7⟩⟩
  · exact Or.inr (key q p' ha hb hab)
  · obtain ⟨ξ, hξ⟩ := key q' p hb ha hab.symm
    exact Or.inr ⟨partner ξ, hξ.symm⟩
  · obtain ⟨h3, h4, h5⟩ := (inr_mem_dom_iff h hr hr2 hc).1 ha
    obtain ⟨h3', h4', h5'⟩ := (inr_mem_dom_iff h hr hr2 hc).1 hb
    have h6 : (r : ℂ) * zetaS p ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_real_mul hr]; exact h4.le
    have h6' : (r : ℂ) * zetaS p' ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_real_mul hr]; exact h4'.le
    rcases (SmallDiskStructure.proj_eq_iff (mem_dom_of_inr h hr hr2 hc ha)
      (mem_dom_of_inr h hr hr2 hc hb)).1 hab with h7 | ⟨y, h7⟩
    · have h8 := ψ.symm.injOn (h.target h6) (h.target h6') h7
      have h9 := mul_left_cancel₀ hrc h8
      exact Or.inl (congrArg Sum.inr
        (zetaS.injOn (mem_zetaS_source.2 h3) (mem_zetaS_source.2 h3') h9))
    · have b1 : y.1 = x := by
        by_contra h9
        exact disjoint_left.1 (h.disjoint _ h9) (SmallDiskStructure.disk_subset_cdisk _ _ h7.2.1)
          ⟨_, h6, rfl⟩
      have b2 : (partner y).1 = x := by
        by_contra h9
        exact disjoint_left.1 (h.disjoint _ h9) (SmallDiskStructure.disk_subset_cdisk _ _ h7.2.2.1)
          ⟨_, h6', rfl⟩
      exact absurd b2 (partner_ne_of_eq b1)

/-- Every point of the glued surface is reached. -/
lemma attachMap_surjOn (w : 𝒟.Glued c) :
    ∃ a ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc), attachMap 𝒟 ψ c r a = w := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  -- points of the open disc at `x`
  have key : ∀ z : ℂ, ‖z‖ < 1 → (∀ y : nodalPts X, y.1 = x → c.at' y ≠ 0 → ‖c.at' y‖ < ‖z‖) →
      ∃ a ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc),
        attachMap 𝒟 ψ c r a = 𝒟.proj c (ψ.symm z) := by
    intro z hz hz'
    have e : (r : ℂ) * (z / r) = z := mul_div_cancel₀ _ hrc
    refine ⟨Sum.inr (zetaS.symm (z / r)), (inr_mem_dom_iff h hr hr2 hc).2
      ⟨mem_zetaS_source.1 (zetaS.map_target (mem_univ _)), ?_, fun y hy h0 => ?_⟩, ?_⟩
    · rw [zetaS_symm_apply, ← norm_real_mul hr, e]; exact hz
    · rw [zetaS_symm_apply, ← norm_real_mul hr, e]; exact hz' y hy h0
    · change 𝒟.proj c (ψ.symm (r * zetaS (zetaS.symm (z / r)))) = _
      rw [zetaS_symm_apply, e]
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ 𝒟.dom c, 𝒟.proj c q = w := GluingRel.exists_rep (G := 𝒟.plumb c) w
  by_cases h1 : q ∈ ψ.source ∧ ‖ψ q‖ < 1
  · obtain ⟨a, ha, h2⟩ := key (ψ q) h1.2 fun y hy h0 => by
      have h3 : ‖c.at' y‖ < ‖𝒟.chart y q‖ := not_le.1 fun h4 => hq y h0
        ⟨by rw [h.nodal y hy]; exact h1.1, h4⟩
      rwa [h.nodal y hy] at h3
    rw [ψ.left_inv h1.1] at h2
    exact ⟨a, ha, h2⟩
  · by_cases h2 : ∃ y : nodalPts X, (partner y).1 = x ∧ c.at' y ≠ 0 ∧ q ∈ 𝒟.disk y 1
    · obtain ⟨y, hy, h0, h3⟩ := h2
      have h4 : ‖c.at' y‖ < ‖𝒟.chart y q‖ := not_le.1 fun h4 => hq y h0 ⟨h3.1, h4⟩
      have h5 := SmallDiskStructure.relAt_trans h0 h3 h4
      set q' := 𝒟.trans c y q with hq'
      have h6 : q' ∈ ψ.source ∧ ‖ψ q'‖ < 1 := by
        have := h5.2.2.1
        rwa [SmallDiskStructure.disk, h.nodal _ hy] at this
      obtain ⟨a, ha, h7⟩ := key (ψ q') h6.2 fun y' hy' h0' => by
        have h8 := h5.symm.lt_norm
        have : y' = partner y := Subtype.ext (hy'.trans hy.symm)
        subst this
        rwa [h.nodal _ hy] at h8
      rw [ψ.left_inv h6.1] at h7
      exact ⟨a, ha, h7.trans ((SmallDiskStructure.proj_eq_iff h5.mem_dom h5.symm.mem_dom).2
        (Or.inr ⟨y, h5⟩)).symm⟩
    · refine ⟨Sum.inl q, (inl_mem_dom_iff h hr hr2 hc).2 ⟨fun h3 => ?_, fun y hy h0 h3 => ?_⟩, rfl⟩
      · have h4 : 1 ≤ ‖ψ q‖ := not_lt.1 fun h4 => h1 ⟨h3, h4⟩
        linarith
      · by_cases hy' : (partner y).1 = x
        · have h4 : 1 ≤ ‖𝒟.chart y q‖ := not_lt.1 fun h4 => h2 ⟨y, hy', h0, h3, h4⟩
          exact (PlumbingPar.norm_lt _ _).trans_le h4
        · rw [attachPar_old_of_not x y fun h => h.elim hy hy']
          exact not_le.1 fun h4 => hq y h0 ⟨h3, h4⟩

/-! ### The isomorphism -/

lemma attachMap_rel (a b : X.S ⊕ S2)
    (hab : ((attachDisks 𝒟 l h).plumb (attachPar x l c r hr hr2 hc)).rel a b) :
    attachMap 𝒟 ψ c r a = attachMap 𝒟 ψ c r b := by
  obtain ⟨ξ, hξ⟩ := hab
  exact attachMap_relAt h hr hr2 hc hξ

lemma attachMap_continuousAt {a : X.S ⊕ S2}
    (ha : a ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc)) :
    ContinuousAt (attachMap 𝒟 ψ c r) a := by
  rcases a with q | p
  · rw [continuousAt_inl_iff]
    exact GluingRel.continuousAt_proj (G := 𝒟.plumb c) (mem_dom_of_inl h hr hr2 hc ha)
  · rw [continuousAt_inr_iff]
    obtain ⟨h1, h2, -⟩ := (inr_mem_dom_iff h hr hr2 hc).1 ha
    have h3 : (r : ℂ) * zetaS p ∈ ψ.target := h.target (by
      rw [mem_closedBall_zero_iff, norm_real_mul hr]; exact h2.le)
    have h4 : ContinuousAt (fun p => ψ.symm (r * zetaS p)) p :=
      (ψ.continuousAt_symm h3).comp (f := fun p => (r : ℂ) * zetaS p)
        (continuousAt_const.mul (zetaS.continuousAt (mem_zetaS_source.2 h1)))
    exact ContinuousAt.comp (f := fun p => ψ.symm (r * zetaS p))
      (GluingRel.continuousAt_proj (G := 𝒟.plumb c) (mem_dom_of_inr h hr hr2 hc ha)) h4

/-- The comparison map on the glued surface. -/
def attachGlued : (attachDisks 𝒟 l h).Glued (attachPar x l c r hr hr2 hc) → 𝒟.Glued c :=
  ((attachDisks 𝒟 l h).plumb (attachPar x l c r hr hr2 hc)).lift (attachMap 𝒟 ψ c r)

lemma attachGlued_proj {a : X.S ⊕ S2}
    (ha : a ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc)) :
    attachGlued h hr hr2 hc ((attachDisks 𝒟 l h).proj (attachPar x l c r hr hr2 hc) a) =
      attachMap 𝒟 ψ c r a :=
  GluingRel.lift_proj (G := (attachDisks 𝒟 l h).plumb (attachPar x l c r hr hr2 hc))
    (attachMap_rel h hr hr2 hc) ha

lemma attachGlued_continuous : Continuous (attachGlued h hr hr2 hc) :=
  continuous_iff_continuousAt.2 fun w => by
    obtain ⟨a, ha, rfl⟩ := GluingRel.exists_rep
      (G := (attachDisks 𝒟 l h).plumb (attachPar x l c r hr hr2 hc)) w
    exact GluingRel.continuousAt_lift (G := (attachDisks 𝒟 l h).plumb (attachPar x l c r hr hr2 hc))
      (attachMap_rel h hr hr2 hc) ha
      (attachMap_continuousAt h hr hr2 hc ha)

lemma attachGlued_bijective : Bijective (attachGlued h hr hr2 hc) := by
  constructor
  · intro w w' hw
    obtain ⟨a, ha, rfl⟩ := GluingRel.exists_rep
      (G := (attachDisks 𝒟 l h).plumb (attachPar x l c r hr hr2 hc)) w
    obtain ⟨b, hb, rfl⟩ := GluingRel.exists_rep
      (G := (attachDisks 𝒟 l h).plumb (attachPar x l c r hr hr2 hc)) w'
    have h1 : attachMap 𝒟 ψ c r a = attachMap 𝒟 ψ c r b :=
      (attachGlued_proj h hr hr2 hc ha).symm.trans (hw.trans (attachGlued_proj h hr hr2 hc hb))
    exact (GluingRel.proj_eq_iff (G := (attachDisks 𝒟 l h).plumb (attachPar x l c r hr hr2 hc)) ha hb).2
      (attachMap_injOn h hr hr2 hc ha hb h1)
  · intro w
    obtain ⟨a, ha, h1⟩ := attachMap_surjOn h hr hr2 hc w
    exact ⟨_, (attachGlued_proj h hr hr2 hc ha).trans h1⟩

/-- The comparison map as a homeomorphism. -/
def attachHomeo : (attachDisks 𝒟 l h).Glued (attachPar x l c r hr hr2 hc) ≃ₜ 𝒟.Glued c :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (attachGlued_bijective h hr hr2 hc)) (attachGlued_continuous h hr hr2 hc)

lemma attachHomeo_proj {a : X.S ⊕ S2}
    (ha : a ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc)) :
    attachHomeo h hr hr2 hc ((attachDisks 𝒟 l h).proj (attachPar x l c r hr hr2 hc) a) =
      attachMap 𝒟 ψ c r a := attachGlued_proj h hr hr2 hc ha

/-- A homeomorphism which is a multiplication in holomorphic charts is holomorphic, and so is its
inverse. -/
lemma holMapAt_of_mul {m : ℕ} {Y : NodalSurface m} {Y' : NodalSurface m} (F : Y.S ≃ₜ Y'.S)
    {φ : OpenPartialHomeomorph Y.S ℂ} {φ' : OpenPartialHomeomorph Y'.S ℂ} (hφ : P1soHolChart Y φ)
    (hφ' : P1soHolChart Y' φ') {y : Y.S} (hy : y ∈ φ.source) (hy' : F y ∈ φ'.source) {a : ℂ}
    (ha : a ≠ 0) (h : ∀ᶠ z in 𝓝 (φ y), φ' (F (φ.symm z)) = a * z) :
    HolMapAt Y Y' F y ∧ HolMapAt Y' Y F.symm (F y) := by
  have h0 : φ.symm (φ y) = y := φ.left_inv hy
  have h0' : φ'.symm (φ' (F y)) = F y := φ'.left_inv hy'
  have hc : ContinuousAt (fun z => F (φ.symm z)) (φ y) :=
    F.continuous.continuousAt.comp (φ.continuousAt_symm (φ.map_source hy))
  have hc' : ContinuousAt (fun z => F.symm (φ'.symm z)) (φ' (F y)) :=
    F.symm.continuous.continuousAt.comp (φ'.continuousAt_symm (φ'.map_source hy'))
  have e' : F.symm (φ'.symm (φ' (F y))) = y := by rw [h0', F.symm_apply_apply]
  refine ⟨⟨φ, hφ, hy, hc, φ', hφ', by change F (φ.symm (φ y)) ∈ _; rwa [h0], ?_⟩,
    ⟨φ', hφ', hy', hc', φ, hφ, by change F.symm (φ'.symm (φ' (F y))) ∈ _; rwa [e'], ?_⟩⟩
  · exact (analyticAt_const.mul analyticAt_id).congr (h.mono fun z hz => hz.symm)
  · have h1 : Tendsto (fun w => φ (F.symm (φ'.symm w))) (𝓝 (φ' (F y))) (𝓝 (φ y)) := by
      have h2 : ContinuousAt φ (F.symm (φ'.symm (φ' (F y)))) := by
        rw [e']; exact φ.continuousAt hy
      have h3 := h2.comp (f := fun w => F.symm (φ'.symm w)) hc'
      rw [ContinuousAt, comp_apply, e'] at h3
      exact h3
    have h4 : ∀ᶠ w in 𝓝 (φ' (F y)), F.symm (φ'.symm w) ∈ φ.source :=
      hc'.eventually (φ.open_source.mem_nhds (by
        change F.symm (φ'.symm (φ' (F y))) ∈ _; rw [e']; exact hy))
    refine ((analyticAt_const (v := a⁻¹)).mul analyticAt_id).congr ?_
    filter_upwards [h1.eventually h, h4, φ'.open_target.mem_nhds (φ'.map_source hy')] with w b1 b2 b3
    rw [φ.left_inv b2, F.apply_symm_apply, φ'.right_inv b3] at b1
    change a⁻¹ * w = _
    exact (congrArg (a⁻¹ * ·) b1).trans (inv_mul_cancel_left₀ ha _)

variable {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k)
  (hkψ : ∀ q ∈ ψ.symm '' closedBall 0 1, k.J q = X.j.J q)

include hk hkψ in
/-- The structure `k ⊔ j` agrees with the structure of `S ⊔ S²` on the discs. -/
lemma attach_agreesOn : (attachDisks 𝒟 l h).AgreesOn (k.sum jStd) := by
  intro ξ a ha
  have ha' : a ∈ (attachChart 𝒟 x ψ l ξ.1).source ∧ ‖attachChart 𝒟 x ψ l ξ.1 a‖ ≤ 1 := ha
  have : (k.sum jStd).J a = (X.j.sum jStd).J a := by
    rcases a with q | p
    · rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [attachChart_base] at ha'
        obtain ⟨⟨q', h1, h2⟩, h3⟩ := ha'
        cases Sum.inl_injective h2
        rw [chartInl_apply] at h3
        exact hkψ q (h.norm_image.2 ⟨h1, h3⟩)
      · rw [attachChart_infty] at ha'
        obtain ⟨⟨p, h1, h2⟩, -⟩ := ha'
        exact absurd h2 Sum.inr_ne_inl
      · by_cases hy : y.1 = x
        · rw [attachChart_old_eq _ _ _ _ hy] at ha'
          obtain ⟨⟨p, h1, h2⟩, -⟩ := ha'
          exact absurd h2 Sum.inr_ne_inl
        · rw [attachChart_old_ne _ _ _ _ hy] at ha'
          obtain ⟨⟨q', h1, h2⟩, h3⟩ := ha'
          cases Sum.inl_injective h2
          rw [chartInl_apply] at h3
          exact hk y q ⟨h1, h3⟩
    · rfl
  exact this

/-- The comparison map in charts at corresponding points. -/
lemma attachHomeo_holMapAt {k' : AlmostComplexStructure E2 (attach X x).S}
    (hk' : (attachDisks 𝒟 l h).AgreesOn k') {a : X.S ⊕ S2} {b : X.S}
    (ha : a ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc)) (hb : b ∈ 𝒟.dom c)
    (hab : attachMap 𝒟 ψ c r a = 𝒟.proj c b)
    {φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ} {φ' : OpenPartialHomeomorph X.S ℂ}
    (hφ : P1soHolChart (withJ (attach X x) k') φ) (hφ' : P1soHolChart (withJ X k) φ')
    (haφ : a ∈ φ.source) (hbφ : b ∈ φ'.source) {s : ℂ} (hs : s ≠ 0) (hbs : φ' b = s * φ a)
    (hz : ∀ᶠ z in 𝓝 (φ a), attachMap 𝒟 ψ c r (φ.symm z) = 𝒟.proj c (φ'.symm (s * z))) :
    HolMapAt ((attachDisks 𝒟 l h).glueC (attachPar x l c r hr hr2 hc) k' hk') (𝒟.glueC c k hk)
        (attachHomeo h hr hr2 hc) ((attachDisks 𝒟 l h).proj (attachPar x l c r hr hr2 hc) a) ∧
      HolMapAt (𝒟.glueC c k hk) ((attachDisks 𝒟 l h).glueC (attachPar x l c r hr hr2 hc) k' hk')
        (attachHomeo h hr hr2 hc).symm (𝒟.proj c b) := by
  obtain ⟨U, hU, haU, hUd, hUi⟩ := GluingRel.exists_injOn
    (G := (attachDisks 𝒟 l h).plumb (attachPar x l c r hr hr2 hc)) ha
  obtain ⟨V, hV, hbV, hVd, hVi⟩ := GluingRel.exists_injOn (G := 𝒟.plumb c) hb
  set φ₁ : OpenPartialHomeomorph (attach X x).S ℂ := φ.restrOpen U hU with hφ₁
  set φ₂ := φ'.restrOpen V hV with hφ₂
  have s1 : φ₁.source ⊆ U := fun _ hp => hp.2
  have s2 : φ₂.source ⊆ V := fun _ hp => hp.2
  have c1 : P1soHolChart (withJ (attach X x) k') φ₁ :=
    SmallDiskStructure.P1soHolChart_restrOpen hφ hU
  have c2 : P1soHolChart (withJ X k) φ₂ := SmallDiskStructure.P1soHolChart_restrOpen hφ' hV
  have d1 := SmallDiskStructure.pushChart_hol (𝒟 := attachDisks 𝒟 l h)
    (c := attachPar x l c r hr hr2 hc) (s1.trans hUd) (hUi.mono s1) hk' c1
  have d2 := SmallDiskStructure.pushChart_hol (𝒟 := 𝒟) (c := c) (s2.trans hVd) (hVi.mono s2) hk c2
  have a1 : a ∈ φ₁.source := ⟨haφ, haU⟩
  have b1 : b ∈ φ₂.source := ⟨hbφ, hbV⟩
  have e1 : attachHomeo h hr hr2 hc ((attachDisks 𝒟 l h).proj (attachPar x l c r hr hr2 hc) a) =
      𝒟.proj c b := (attachHomeo_proj h hr hr2 hc ha).trans hab
  have e2 : SmallDiskStructure.pushChart φ₁ (s1.trans hUd) (hUi.mono s1)
      ((attachDisks 𝒟 l h).proj (attachPar x l c r hr hr2 hc) a) = φ a :=
    SmallDiskStructure.pushChart_proj (𝒟 := attachDisks 𝒟 l h) _ _ a1
  have key := holMapAt_of_mul (Y := (attachDisks 𝒟 l h).glueC (attachPar x l c r hr hr2 hc) k' hk') (Y' := 𝒟.glueC c k hk)
    (attachHomeo h hr hr2 hc) d1 d2 (y := (attachDisks 𝒟 l h).proj (attachPar x l c r hr hr2 hc) a) (by
      rw [SmallDiskStructure.pushChart_source]; exact ⟨a, a1, rfl⟩) (by
      rw [SmallDiskStructure.pushChart_source]; exact ⟨b, b1, e1.symm⟩) hs (by
      have f1 : ∀ᶠ z in 𝓝 (φ a), z ∈ φ₁.target := φ₁.open_target.mem_nhds (φ₁.map_source a1)
      have f2 : ∀ᶠ z in 𝓝 (φ a), s * z ∈ φ₂.target :=
        (continuous_const.mul continuous_id).continuousAt.eventually_mem
          (φ₂.open_target.mem_nhds (by
            change s * φ a ∈ _; rw [← hbs]; exact φ₂.map_source b1))
      rw [e2]
      filter_upwards [f1, f2, hz] with z g1 g2 g3
      have g4 : φ₁.symm z ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc) :=
        hUd (s1 (φ₁.map_target g1))
      have g5 : attachHomeo h hr hr2 hc ((SmallDiskStructure.pushChart φ₁ (s1.trans hUd)
          (hUi.mono s1)).symm z) = 𝒟.proj c (φ₂.symm (s * z)) :=
        (attachHomeo_proj h hr hr2 hc g4).trans g3
      rw [g5, SmallDiskStructure.pushChart_proj _ _ (φ₂.map_target g2), φ₂.right_inv g2])
  rw [e1] at key
  exact key

/-- **Attaching a sphere does not change the glued surface**: for a factor `l ≥ 2` and a scale `r` with `l |c_x| < r < 1/2`, the
surface glued from `S ⊔ S²` with the parameters `2 r` at the new pair and `l c_x / r` at the pair of `x`
is isomorphic to the surface glued from `S`. -/
def attachIso : ((attachDisks 𝒟 l h).glueC (attachPar x l c r hr hr2 hc) (k.sum jStd)
    (attach_agreesOn h hk hkψ)).Iso (𝒟.glueC c k hk) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have key : ∀ a ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc), ∃ b ∈ 𝒟.dom c,
      attachMap 𝒟 ψ c r a = 𝒟.proj c b ∧
      HolMapAt ((attachDisks 𝒟 l h).glueC (attachPar x l c r hr hr2 hc) (k.sum jStd)
          (attach_agreesOn h hk hkψ)) (𝒟.glueC c k hk)
        (attachHomeo h hr hr2 hc) ((attachDisks 𝒟 l h).proj (attachPar x l c r hr hr2 hc) a) ∧
      HolMapAt (𝒟.glueC c k hk) ((attachDisks 𝒟 l h).glueC (attachPar x l c r hr hr2 hc) (k.sum jStd)
          (attach_agreesOn h hk hkψ))
        (attachHomeo h hr hr2 hc).symm (𝒟.proj c b) := by
    rintro (q | p) ha
    · have hq := mem_dom_of_inl h hr hr2 hc ha
      obtain ⟨φ, hφ, hqφ, -⟩ := p1so_exists_holChart (withJ X k) q
      have h1 := holChart_chartInl (k' := jStd) (k := k) ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
      exact ⟨q, hq, rfl, attachHomeo_holMapAt h hr hr2 hc hk (attach_agreesOn h hk hkψ) ha hq rfl
        ⟨h1.smooth, h1.smooth_symm, h1.holo⟩ hφ ⟨q, hqφ, rfl⟩ hqφ one_ne_zero
        (by rw [one_mul]; exact (chartInl_apply q).symm)
        (Eventually.of_forall fun z => by rw [one_mul]; rfl)⟩
    · have hp := mem_dom_of_inr h hr hr2 hc ha
      obtain ⟨h2, h3, -⟩ := (inr_mem_dom_iff h hr hr2 hc).1 ha
      have h1 := holChart_chartInr (k := k) (k' := jStd) holChart_zetaS
      have hO := ψ.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := 1))
      have h4 : (r : ℂ) * zetaS p ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_real_mul hr]; exact h3
      have h5 := h.target (ball_subset_closedBall h4)
      refine ⟨_, hp, rfl, attachHomeo_holMapAt h hr hr2 hc hk (attach_agreesOn h hk hkψ) ha hp rfl
        ⟨h1.smooth, h1.smooth_symm, h1.holo⟩ (holChart_withJ
          (SmallDiskStructure.P1soHolChart_restrOpen h.hol hO) fun q hq => hkψ q
            (h.norm_image.2 ⟨hq.1, by simpa using (mem_ball_zero_iff.1 hq.2.2).le⟩))
        ⟨p, mem_zetaS_source.2 h2, rfl⟩ ⟨ψ.map_target h5, ψ.map_target h5, ?_⟩ hrc ?_ ?_⟩
      · rw [mem_preimage, ψ.right_inv h5]; exact h4
      · exact (ψ.right_inv h5).trans (congrArg ((r : ℂ) * ·) (chartInr_apply p).symm)
      · refine Eventually.of_forall fun z => ?_
        change 𝒟.proj c (ψ.symm (r * zetaS (zetaS.symm z))) = 𝒟.proj c (ψ.symm (r * z))
        rw [zetaS_symm_apply]
  have hpt : ∀ y : X.S, y ∈ 𝒟.dom c → (∀ q : X.S, q ≠ x → y = q → (Sum.inl q : X.S ⊕ S2) ∈
      (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc)) → (y = x → (Sum.inr zeroS : X.S ⊕ S2) ∈
      (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc)) →
      attachHomeo h hr hr2 hc ((attachDisks 𝒟 l h).proj (attachPar x l c r hr hr2 hc) (attachPt X x y)) =
        𝒟.proj c y := fun y hy h1 h2 => by
    by_cases hyx : y = x
    · have h3 : attachPt X x y = Sum.inr zeroS := by rw [hyx, attachPt_self]
      rw [h3]
      refine (attachHomeo_proj h hr hr2 hc (h2 hyx)).trans ?_
      change 𝒟.proj c (ψ.symm (r * zetaS zeroS)) = _
      rw [zetaS_zeroS, mul_zero, ← h.zero, ψ.left_inv h.mem, hyx]
    · rw [attachPt_of_ne hyx]
      exact attachHomeo_proj h hr hr2 hc (h1 y hyx rfl)
  refine isoOfHol (attachHomeo h hr hr2 hc) (fun w => ?_) (fun w => ?_) (fun i => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := GluingRel.exists_rep
      (G := (attachDisks 𝒟 l h).plumb (attachPar x l c r hr hr2 hc)) w
    obtain ⟨b, -, -, h1, -⟩ := key a ha
    exact h1
  · obtain ⟨a, ha, h1⟩ := attachMap_surjOn h hr hr2 hc w
    obtain ⟨b, -, h2, -, h3⟩ := key a ha
    rw [← h1, h2]; exact h3
  · have h1 : attachPt X x (X.marked i) ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc) :=
      SmallDiskStructure.marked_mem_dom (𝒟 := attachDisks 𝒟 l h) i
    exact hpt _ (SmallDiskStructure.marked_mem_dom i) (fun q hq h2 => by
      rw [h2, attachPt_of_ne hq] at h1; exact h1) (fun h2 => by
      rw [h2, attachPt_self] at h1; exact h1)
  · have hn : ∀ y : nodalPts X, c.at' y = 0 → attachHomeo h hr hr2 hc
        ((attachDisks 𝒟 l h).proj (attachPar x l c r hr hr2 hc) (nodeOld x y).1) = 𝒟.proj c y.1 :=
      fun y h0 => by
        have h1 : (nodeOld x y).1 ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc) :=
          (SmallDiskStructure.nodal_mem_dom_iff _).2
            (not_not.1 (mt (attachPar_ne_zero_iff hr hr2 hc y).1 (not_not.2 h0)))
        have h1' : attachPt X x y.1 ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc) := h1
        exact hpt _ ((SmallDiskStructure.nodal_mem_dom_iff y).2 h0) (fun q hq h2 => by
          rw [h2, attachPt_of_ne hq] at h1'; exact h1') (fun h2 => by
          rw [h2, attachPt_self] at h1'; exact h1')
    ext e
    constructor
    · rintro ⟨_, ⟨ξ, h0, rfl⟩, rfl⟩
      have hξ : ∃ y, ξ = nodeOld x y := by
        rcases nodal_cases x ξ with rfl | rfl | h1
        · rw [attachPar_base] at h0
          exact absurd h0 (mul_ne_zero two_ne_zero hrc)
        · rw [attachPar_infty] at h0
          exact absurd h0 (mul_ne_zero two_ne_zero hrc)
        · exact h1
      obtain ⟨y, rfl⟩ := hξ
      have h1 : c.at' y = 0 :=
        not_not.1 (mt (attachPar_ne_zero_iff (x := x) hr hr2 hc y).2 (not_not.2 h0))
      refine ⟨y, h1, ?_⟩
      rw [partner_nodeOld]
      exact (Sym2.map_mk _ _ _).trans (congrArg₂ (fun a b => s(a, b)) (hn y h1)
        (hn (partner y) (by rw [PlumbingPar.at_partner]; exact h1)))
    · rintro ⟨y, h0, rfl⟩
      refine ⟨_, ⟨nodeOld x y, not_not.1 (mt (attachPar_ne_zero_iff hr hr2 hc y).1 (not_not.2 h0)),
        rfl⟩, ?_⟩
      rw [partner_nodeOld]
      exact (Sym2.map_mk _ _ _).trans (congrArg₂ (fun a b => s(a, b)) (hn y h0)
        (hn (partner y) (by rw [PlumbingPar.at_partner]; exact h0)))

/-- The isomorphism on the classes of points. -/
lemma attachIso_proj {a : X.S ⊕ S2}
    (ha : a ∈ (attachDisks 𝒟 l h).dom (attachPar x l c r hr hr2 hc)) :
    (attachIso h hr hr2 hc hk hkψ).φ ((attachDisks 𝒟 l h).proj (attachPar x l c r hr hr2 hc) a) =
      attachMap 𝒟 ψ c r a := attachHomeo_proj h hr hr2 hc ha

end Glue

end GWMemoir.General
