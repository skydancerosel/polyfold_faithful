import GWMemoir.P1NSmTo7
import GWMemoir.P1NGluReg
import GWMemoir.LocAddBlkChart

/-!
# The ghost-bubble chart and the smooth chart: the normalized map, pointwise

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50) and
Lemma 3.17 (p. 72), for the chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

Over `a ≠ 0` the section part of the chart map at `x = (a, η)` is
`ξ(y) = ex_y⁻¹(M_p⁻¹ M_c G(Θ_a y))` (`p1nst_tau_xi_apply`), with `G = ⊕_a exp_{u₀}(η)` the glued
map `p1NGl β a (p1NPre p1NLoc η)` and `Θ_a = M_{c(a)}⁻¹ ∘ M_{W(a)}` (`p1nsTh`).  This file writes
`G` by one formula in `ℝ³` from two pieces of data which the families of `GWMemoir.P1NSmTo7`
produce as sc-smooth functions of `(a, η)`:

* away from the neck (height `⟪y, e₂⟫ ≤ 4/5`) the cut-off of the gluing is `1` and
  `G(y) = ex(y, η(y))`, which in `ℝ³` is `p1lG (c(y)) y (ι η(y))` (`p1ns_gl_far`,
  `p1ns_gl_far_coe`);
* near the neck (height `≥ 1/2`) the local addition `p1NLoc` is the addition of the chart `φ`
  of `S²` at `e₂`, so `G(y) = φ⁻¹(b(χ y) φ(y) + nodeSec_G β a ζ y)` for any `ζ` equal to
  `Γ_{y → e₂} η` on the first sphere at height `≥ 1/2` and to `η` on the second sphere
  (`p1ns_gl_neck`);
* with `θ = cut(1/2, 4/5)` of the height, **`p1ns_gl_coe_eq`**:
  `ι G(y) = (1 - θ(y)) p1lG (c(y)) y A + θ(y) ι φ⁻¹(b φ(y) + Z)` (`p1nsKE`) for every `A` equal
  to `ι η(y)` at height `≤ 4/5` and `Z = nodeSec_G β a ζ y`; so `G(y) = N(p1nsKE …)`
  (`p1ns_gl_eq_retr`).

For the points of the overlap this gives the normalized map of `GWMemoir.P1NSmTo1` in closed
form (**`p1nstNorm_eq_KE`**) and the section `ξ = τ(q).2` (**`p1nst_tau_xi_eq_KE`**).

Read in the chart `ψ` of `S²` at a centre `z`, at `y = ψ⁻¹(x)`, the value `Γ_{y → z} ξ(y)` is
`lbM z x (⟪ι y, Y⟫⁻¹ Y - ι y)` with `Y = ι(M_p⁻¹ M_c N(p1nsKE …))` (`p1ns_tcc_exInv`), a smooth
function of `(a, p, x, A, Z)` near every point where `Y` lies in the hemisphere of `y`
(**`contMDiffAt_p1nsXiF`**).  On the overlap, `Γ_{y → z} ξ(y)` is `p1nsXiF` at the actual data
(**`p1nst_tcc_xi_eq`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The two regions -/

section Reg

lemma p1ns_ne_neg_of_ht {y : S2} (h : -1 < p1nsHt y) : y ≠ -pt 2 := fun hy => by
  rw [hy, p1nsHt_neg_two] at h; exact lt_irrefl _ h

/-- At height `≥ 1/2` the centre of `p1NLoc` is `e₂`. -/
lemma p1ns_cen_eq {y : S2} (h : 1 / 2 ≤ p1nsHt y) : p1lCen (y : E3) = ((pt 2 : S2) : E3) :=
  p1lCen_eq_pt h

/-- At height `≥ 1/2` on the first sphere, `φ ∘ exp_{u₀}(η) = φ + Γ η`. -/
lemma p1ns_pre_inl (η : Section E2 twoSpheres) {y : S2} (h : 1 / 2 ≤ p1nsHt y) :
    p1NPre p1NLoc η (Sum.inl y) = (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y +
        tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y))) :=
  p1NLoc_chart (p1ng_mem_source (p1ns_ne_neg_of_ht (by linarith))) (p1ns_cen_eq h) _

/-- On the second sphere, `φ ∘ exp_{u₀}(η) = η`. -/
lemma p1ns_pre_inr (η : Section E2 twoSpheres) (z : S2) :
    extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NPre p1NLoc η (Sum.inr z)) = η (Sum.inr z) := by
  have h2 : (1 / 2 : ℝ) ≤ p1nsHt (pt 2) := by rw [p1nsHt_pt2]; norm_num
  change extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NLoc.ex ⟨pt 2, η (Sum.inr z)⟩) = _
  rw [p1NLoc_chart (mem_extChartAt_source _) (p1ns_cen_eq h2),
    tangentCoordChange_self (mem_extChartAt_source _), p1ng_phi_pt2, zero_add, p1ng_phi_symm]

/-- **The glued map near the neck**: at height `≥ 1/2`,
`G(y) = φ⁻¹(b(χ y) φ(y) + nodeSec_G β a ζ y)`, for `ζ = Γ η` on the first sphere at height
`≥ 1/2` and `ζ = η` on the second sphere. -/
theorem p1ns_gl_neck (β : ℝ → ℝ) (a : ℂ) (η : Section E2 twoSpheres) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y →
      ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = η (Sum.inr z)) {y : S2} (hy : 1 / 2 ≤ p1nsHt y) :
    p1NGl β a (p1NPre p1NLoc η) y = (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm
      (nodeSec_b β (glLength a) (nodeU_chart y) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y +
        nodeSec_G β a ζ y) := by
  have hy2 : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
  have hl2 : extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NPre p1NLoc η (Sum.inl y)) =
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y + ζ (Sum.inl y) := by
    rw [p1ns_pre_inl η hy, p1ng_phi_symm, hζ1 y hy]
  have hr : ∀ z : S2, extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NPre p1NLoc η (Sum.inr z)) =
      ζ (Sum.inr z) := fun z => by rw [p1ns_pre_inr, hζ2]
  by_cases hb : nodeSec_b β (glLength a) (nodeU_chart y) = 1
  · have h0 : nodeU_chart y ≠ 0 := by
      intro h
      rw [h, nodeSec_b, if_pos rfl] at hb
      exact zero_ne_one hb
    rw [p1NGl_of_one _ hb]
    simp only [nodeSec_G, if_neg hy2, if_neg h0, hb, one_smul, sub_self, zero_smul, add_zero]
    rw [← hl2, p1ns_pre_inl η hy, p1ng_phi_symm]
  · rw [p1NGl, if_neg (not_or.2 ⟨hy2, hb⟩)]
    congr 1
    simp only [nodeSec_G, if_neg hy2]
    split_ifs with h0
    · rw [hr, h0, nodeSec_b, if_pos rfl, zero_smul, zero_add]
    · rw [hl2, hr, smul_add, add_assoc]

/-- At height `≤ 4/5` the chart value `χ(y)` has `|χ(y)| ≥ 1/3`. -/
lemma p1ns_chi_ge {y : S2} (hy : y ≠ -pt 2) (h : p1nsHt y ≤ 4 / 5) :
    1 / 3 ≤ ‖nodeU_chart y‖ := by
  have hs : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
  have e := p1nsHt_symm (nodeU_chart y)
  rw [nodeU_chart.left_inv hs] at e
  rw [e, div_le_iff₀ (by positivity)] at h
  nlinarith [norm_nonneg (nodeU_chart y)]

/-- **The glued map away from the neck**: at height `≤ 4/5`, `G(y) = W(y)` on the first
sphere, for `0 < |a| < 1/2`. -/
theorem p1ns_gl_far {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : a ∈ t4kΛ)
    (W : twoSpheres.S → S2) {y : S2} (hy : p1nsHt y ≤ 4 / 5) :
    p1NGl β a W y = W (Sum.inl y) := by
  refine p1NGl_of_far hβ a W ?_
  by_cases h2 : y = -pt 2
  · exact Or.inl h2
  refine Or.inr ?_
  rw [p1ng_norm_phi h2]
  have hR := Neck.four_lt_glLength ha.1 ha.2
  have he : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have := p1ns_chi_ge h2 hy
  linarith [p1ns_exp_lt]

/-- Away from the neck, in `ℝ³`: `ι G(y) = p1lG (c(y)) y (ι η(y))`. -/
theorem p1ns_gl_far_coe {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : a ∈ t4kΛ)
    (η : Section E2 twoSpheres) {y : S2} (hy : p1nsHt y ≤ 4 / 5) :
    ((p1NGl β a (p1NPre p1NLoc η) y : S2) : E3) =
      p1lG (p1lCen (y : E3)) y (incD y (η (Sum.inl y))) := by
  rw [p1ns_gl_far hβ ha _ hy]
  exact p1NLoc_ex_coe y _

end Reg

/-! ## 2. One formula in `ℝ³` -/

section Blend

/-- The point `φ⁻¹(b(χ y) φ(y) + Z)` of the neck formula. -/
def p1nsNk (β : ℝ → ℝ) (a : ℂ) (y : S2) (Z : E2) : S2 :=
  (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm
    (nodeSec_b β (glLength a) (nodeU_chart y) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y + Z)

/-- The cut-off `θ = cut(1/2, 4/5)` of the height blending the two regions. -/
abbrev p1nsTht (y : S2) : ℝ := p1nsCut (1 / 2) (4 / 5) y

/-- **The glued map by one formula in `ℝ³`**:
`(1 - θ(y)) p1lG (c(y)) y A + θ(y) ι φ⁻¹(b(χ y) φ(y) + Z)`. -/
def p1nsKE (β : ℝ → ℝ) (a : ℂ) (y : S2) (A : E3) (Z : E2) : E3 :=
  (1 - p1nsTht y) • p1lG (p1lCen (y : E3)) y A + p1nsTht y • ((p1nsNk β a y Z : S2) : E3)

/-- **The glued map in `ℝ³`**: for `0 < |a| < 1/2`, `ι G(y) = p1nsKE β a y A Z` with `A` equal
to `ι η(y)` at height `≤ 4/5` and `Z = nodeSec_G β a ζ y`, `ζ` as in `p1ns_gl_neck`. -/
theorem p1ns_gl_coe_eq {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : a ∈ t4kΛ)
    (η : Section E2 twoSpheres) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y →
      ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = η (Sum.inr z)) (y : S2) {A : E3}
    (hA : p1nsHt y ≤ 4 / 5 → A = incD y (η (Sum.inl y))) :
    ((p1NGl β a (p1NPre p1NLoc η) y : S2) : E3) = p1nsKE β a y A (nodeSec_G β a ζ y) := by
  set G : E3 := ((p1NGl β a (p1NPre p1NLoc η) y : S2) : E3) with hG
  have h1 : p1nsHt y ≤ 4 / 5 → p1lG (p1lCen (y : E3)) y A = G := fun h => by
    rw [hA h, hG, p1ns_gl_far_coe hβ ha η h]
  have h2 : 1 / 2 ≤ p1nsHt y → ((p1nsNk β a y (nodeSec_G β a ζ y) : S2) : E3) = G := fun h => by
    rw [hG, p1ns_gl_neck β a η hζ1 hζ2 h]; rfl
  unfold p1nsKE
  by_cases hlo : p1nsHt y ≤ 4 / 5
  · by_cases hhi : 1 / 2 ≤ p1nsHt y
    · rw [h1 hlo, h2 hhi, ← add_smul, sub_add_cancel, one_smul]
    · rw [p1nsTht, p1nsCut_eq_zero (by norm_num) (not_le.1 hhi).le, h1 hlo]; simp
  · rw [p1nsTht, p1nsCut_eq_one (by norm_num) (not_le.1 hlo).le, h2 (by linarith [not_le.1 hlo])]
    simp

/-- **The glued map is the normalization of `p1nsKE`.** -/
theorem p1ns_gl_eq_retr {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : a ∈ t4kΛ)
    (η : Section E2 twoSpheres) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y →
      ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = η (Sum.inr z)) (y : S2) {A : E3}
    (hA : p1nsHt y ≤ 4 / 5 → A = incD y (η (Sum.inl y))) :
    p1NGl β a (p1NPre p1NLoc η) y = retr (p1nsKE β a y A (nodeSec_G β a ζ y)) := by
  rw [← p1ns_gl_coe_eq hβ ha η hζ1 hζ2 y hA, retr_coe]

/-- The blended point has norm `1` at the values of `p1ns_gl_coe_eq`. -/
lemma norm_p1nsKE {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : a ∈ t4kΛ)
    (η : Section E2 twoSpheres) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y →
      ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = η (Sum.inr z)) (y : S2) {A : E3}
    (hA : p1nsHt y ≤ 4 / 5 → A = incD y (η (Sum.inl y))) :
    ‖p1nsKE β a y A (nodeSec_G β a ζ y)‖ = 1 := by
  rw [← p1ns_gl_coe_eq hβ ha η hζ1 hζ2 y hA]
  exact norm_eq_of_mem_sphere _

end Blend

/-! ## 3. The normalized map and the section part of the chart map -/

section Norm

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- `0 < |a| < 1/2` at a point of `O` over `a ≠ 0`. -/
lemma p1ns_mem_t4kΛ (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) :
    x.1.1 ∈ t4kΛ :=
  ⟨ha0, p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ x⟩

include hβ in
/-- **The normalized map in closed form**: at `x = (a, η)`, `a ≠ 0`,
`M_p⁻¹ u_x M_{W(a)}(y) = M_p⁻¹ M_c N(p1nsKE β a (Θ_a y) A(Θ_a y) Z(Θ_a y))` for every `A` equal to
`ι η` at height `≤ 4/5` and `Z = nodeSec_G β a ζ`, `ζ` as in `p1ns_gl_neck`. -/
theorem p1nstNorm_eq_KE (s : Fin 3) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (ha0 : x.1.1 ≠ 0) (p : p1Conf3) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y → ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y
      (pt 2 : S2) y (p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = p1NEta hA δ h0 hmono hD x.1.2 (Sum.inr z))
    {Af : S2 → E3}
    (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 → Af y = incD y (p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl y)))
    (y : S2) :
    p1nstNorm c β s x ha0 p y = p1MobInv p (p1Mob c (retr (p1nsKE β x.1.1 (p1nsTh s x.1.1 y)
      (Af (p1nsTh s x.1.1 y)) (nodeSec_G β x.1.1 ζ (p1nsTh s x.1.1 y))))) := by
  have hΛ := p1ns_mem_t4kΛ x ha0
  have e : nodeSa_mobInv (nodeSa_c x.1.1) (p1Mob (p1nstWx s x ha0) y) = p1nsTh s x.1.1 y :=
    (p1nsTh_eq s hΛ y).symm
  change p1MobInv p (p1Mob c (p1NGl β x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
    (nodeSa_mobInv (nodeSa_c x.1.1) (p1Mob (p1nstWx s x ha0) y)))) = _
  rw [e, p1ns_gl_eq_retr hβ hΛ _ hζ1 hζ2 _ (hAf _)]

end Norm

section Tau

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The section part of the chart map in closed form**: on the overlap, with
`p = τ(q).1`, `ξ(y) = ex_y⁻¹(M_p⁻¹ M_c N(p1nsKE β a (Θ_a y) A(Θ_a y) Z(Θ_a y)))`. -/
theorem p1nst_tau_xi_eq_KE {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y → ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y
      (pt 2 : S2) y (p1NEta hA δ h0 hmono hD q.down.1.2 (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = p1NEta hA δ h0 hmono hD q.down.1.2 (Sum.inr z))
    {Af : S2 → E3} (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 →
      Af y = incD y (p1NEta hA δ h0 hmono hD q.down.1.2 (Sum.inl y))) :
    q.down.1.1 ≠ 0 ∧ ∀ y : S2,
      p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q)).1 y =
        ncM_exInv y (p1MobInv (p1nstTau (ΦN) (Φs) q).1 (p1Mob c (retr (p1nsKE β q.down.1.1
          (p1nsTh s q.down.1.1 y) (Af (p1nsTh s q.down.1.1 y))
          (nodeSec_G β q.down.1.1 ζ (p1nsTh s q.down.1.1 y)))))) := by
  obtain ⟨ha0, hxi⟩ := p1nst_tau_xi_apply s h hS h1 hN hr' hrR' h₂ hq
  refine ⟨ha0, fun y => ?_⟩
  rw [hxi y, p1nstNorm_eq_KE (hβ := hβ) s q.down ha0 _ hζ1 hζ2 hAf y]

/-- **On the overlap the blended point lies in the hemisphere**: the normalized point
`M_p⁻¹ M_c N(p1nsKE …)` lies in the open hemisphere at `y`. -/
theorem p1nst_KE_hemi {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y → ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y
      (pt 2 : S2) y (p1NEta hA δ h0 hmono hD q.down.1.2 (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = p1NEta hA δ h0 hmono hD q.down.1.2 (Sum.inr z))
    {Af : S2 → E3} (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 →
      Af y = incD y (p1NEta hA δ h0 hmono hD q.down.1.2 (Sum.inl y))) (y : S2) :
    p1MobInv (p1nstTau (ΦN) (Φs) q).1 (p1Mob c (retr (p1nsKE β q.down.1.1
      (p1nsTh s q.down.1.1 y) (Af (p1nsTh s q.down.1.1 y))
      (nodeSec_G β q.down.1.1 ζ (p1nsTh s q.down.1.1 y))))) ∈ ncM_hemi y := by
  obtain ⟨ha0, hh⟩ := p1nst_norm_hemi s h hS h1 hN hr' hrR' h₂ hq
  have e := p1nstNorm_eq_KE (c := c) (hβ := hβ) s q.down ha0 (p1nstTau (ΦN) (Φs) q).1 hζ1 hζ2 hAf y
  rw [← e]
  exact hh y

end Tau

/-! ## 4. The section read in a chart of `S²` -/

section Chart

/-- **`Γ_{y → z} ex_y⁻¹(Y)` in the chart at `z`**: for `y = ψ_z⁻¹(x)` and `Y` in the hemisphere
of `y`, it is `lbM z x (⟪ι y, ι Y⟫⁻¹ ι Y - ι y)`. -/
theorem p1ns_tcc_exInv (z : S2) (x : E2) {Y : S2}
    (hY : Y ∈ ncM_hemi ((extChartAt 𝓘(ℝ, E2) z).symm x)) :
    tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
        ((extChartAt 𝓘(ℝ, E2) z).symm x) (ncM_exInv ((extChartAt 𝓘(ℝ, E2) z).symm x) Y) =
      lbM z x ((inner ℝ (s2Inc z x) (Y : E3))⁻¹ • (Y : E3) - s2Inc z x) := by
  rw [← lbM_incD z x, incD_exInv _ _ hY]
  rfl

end Chart

/-! ## 5. Smoothness of the pointwise map -/

section Smooth

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `b(w) = β(-log|w|/(2π) - 1 - R/2)` for `w ≠ 0`. -/
lemma p1ns_b_eq {R : ℝ} {w : ℂ} (hw : w ≠ 0) :
    nodeSec_b β R w = β (-Real.log ‖w‖ / (2 * Real.pi) - 1 - R / 2) := by
  rw [nodeSec_b, if_neg hw]; rfl

include hβ in
/-- **`(a, y) ↦ b(χ y) φ(y)` is jointly `C^∞`** at `a ≠ 0`, `y ≠ -e₂`. -/
theorem contMDiffAt_p1ns_bphi {a : ℂ} (ha : a ≠ 0) {y : S2} (hy : y ≠ -pt 2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : ℂ × S2 =>
      nodeSec_b β (glLength q.1) (nodeU_chart q.2) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) q.2)
      (a, y) := by
  have hs : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart y :=
    contMDiffAt_holChart (-1) (by norm_num) hs
  have hχq : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℂ × S2 => nodeU_chart q.2)
      (a, y) := hχ.comp (a, y) contMDiffAt_snd
  have hφ : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) q.2) (a, y) :=
    (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact p1ng_mem_source hy)).comp
      (a, y) contMDiffAt_snd
  have hR : ContinuousAt (fun q : ℂ × S2 => glLength q.1) (a, y) :=
    ContinuousAt.comp (g := glLength) (f := Prod.fst) (t4k_glLength_contDiffAt ha).continuousAt
      continuousAt_fst
  by_cases h0 : nodeU_chart y = 0
  · -- `b = 0` near `(a, y)`
    have hlt : ‖nodeU_chart y‖ < Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
      rw [h0, norm_zero]; exact Real.exp_pos _
    have hev : ∀ᶠ q : ℂ × S2 in 𝓝 (a, y),
        ‖nodeU_chart q.2‖ < Real.exp (-2 * Real.pi * (glLength q.1 / 2 + 2)) := by
      have h1 : ContinuousAt (fun q : ℂ × S2 => ‖nodeU_chart q.2‖) (a, y) :=
        hχq.continuousAt.norm
      have h2 : ContinuousAt (fun q : ℂ × S2 => Real.exp (-2 * Real.pi * (glLength q.1 / 2 + 2)))
          (a, y) :=
        Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul
          ((hR.div_const 2).add continuousAt_const)))
      exact h1.eventually_lt h2 hlt
    refine (contMDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    rw [nodeSec_b_eq_zero hβ hq.le, zero_smul]
  · have hev : ∀ᶠ q : ℂ × S2 in 𝓝 (a, y), nodeU_chart q.2 ≠ 0 :=
      hχq.continuousAt.eventually_ne h0
    have hb : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ) ∞ (fun q : ℂ × S2 =>
        β (-Real.log ‖nodeU_chart q.2‖ / (2 * Real.pi) - 1 - glLength q.1 / 2)) (a, y) := by
      have hl : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ) ∞
          (fun q : ℂ × S2 => Real.log ‖nodeU_chart q.2‖) (a, y) := by
        have hn : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) (nodeU_chart y) :=
          (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 h0)).comp _ (contDiffAt_norm ℝ h0)
        exact hn.contMDiffAt.comp (a, y) hχq
      have hg : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ) ∞
          (fun q : ℂ × S2 => glLength q.1) (a, y) :=
        ContMDiffAt.comp (g := glLength) (f := Prod.fst) (a, y)
          (t4k_glLength_contDiffAt ha).contMDiffAt contMDiffAt_fst
      have harg : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ) ∞ (fun q : ℂ × S2 =>
          -Real.log ‖nodeU_chart q.2‖ / (2 * Real.pi) - 1 - glLength q.1 / 2) (a, y) :=
        ((hl.neg.div_const _).sub contMDiffAt_const).sub (hg.div_const _)
      exact hβ.smooth.contMDiff.contMDiffAt.comp (a, y) harg
    refine (hb.smul hφ).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    rw [p1ns_b_eq hq]
    rfl

include hβ in
/-- **The neck term of `p1nsKE` is jointly `C^∞`** in `(a, y, Z)` at `a ≠ 0`. -/
theorem contMDiffAt_p1ns_neckTerm {a : ℂ} (ha : a ≠ 0) (y : S2) (Z : E2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E3) ∞
      (fun q : ℂ × S2 × E2 => p1nsTht q.2.1 • ((p1nsNk β q.1 q.2.1 q.2.2 : S2) : E3))
      (a, y, Z) := by
  by_cases hy : y = -pt 2
  · have hlt : p1nsHt y < 1 / 2 := by rw [hy, p1nsHt_neg_two]; norm_num
    have hev : ∀ᶠ q : ℂ × S2 × E2 in 𝓝 (a, y, Z), p1nsHt q.2.1 < 1 / 2 :=
      ((contMDiff_p1nsHt.continuous.comp (continuous_fst.comp continuous_snd)).continuousAt
        (x := (a, y, Z))).eventually_lt continuousAt_const hlt
    refine (contMDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    rw [p1nsTht, p1nsCut_eq_zero (by norm_num) hq.le, zero_smul]
  · have hsnd : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
        (fun q : ℂ × S2 × E2 => (q.1, q.2.1)) (a, y, Z) :=
      contMDiffAt_fst.prodMk (contMDiffAt_fst.comp _ contMDiffAt_snd)
    have hbφ := (contMDiffAt_p1ns_bphi hβ ha hy).comp (a, y, Z) hsnd
    have hZ : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
        (fun q : ℂ × S2 × E2 => q.2.2) (a, y, Z) :=
      contMDiffAt_snd.comp _ contMDiffAt_snd
    have hin := hbφ.add hZ
    have hk : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E3) ∞
        (fun q : ℂ × S2 × E2 => ((p1nsNk β q.1 q.2.1 q.2.2 : S2) : E3)) (a, y, Z) :=
      (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp _
        ((contMDiff_s2_symm (pt 2 : S2)).contMDiffAt.comp _ hin)
    have hθ : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ) ∞
        (fun q : ℂ × S2 × E2 => p1nsTht q.2.1) (a, y, Z) :=
      (contMDiff_p1nsCut _ _).contMDiffAt.comp _ (contMDiffAt_fst.comp _ contMDiffAt_snd)
    exact hθ.smul hk

/-- **The far term of `p1nsKE` is `C^∞`** in `(y, A)`. -/
theorem contMDiffAt_p1ns_farTerm (y : S2) (A : E3) :
    ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞
      (fun q : S2 × E3 => (1 - p1nsTht q.1) • p1lG (p1lCen (q.1 : E3)) q.1 q.2) (y, A) := by
  have hc : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞
      (fun q : S2 × E3 => ((q.1 : S2) : E3)) (y, A) :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp _ contMDiffAt_fst
  have hcen : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞
      (fun q : S2 × E3 => p1lCen ((q.1 : S2) : E3)) (y, A) :=
    ContMDiffAt.comp (g := p1lCen) (f := fun q : S2 × E3 => ((q.1 : S2) : E3)) (y, A)
      (contDiffAt_p1lCen y).contMDiffAt hc
  have ht : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3 × E3 × E3) ∞
      (fun q : S2 × E3 => (p1lCen ((q.1 : S2) : E3), ((q.1 : S2) : E3), q.2)) (y, A) :=
    hcen.prodMk_space (hc.prodMk_space contMDiffAt_snd)
  have hG : ContMDiffAt 𝓘(ℝ, E3 × E3 × E3) 𝓘(ℝ, E3) ∞
      (fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2) (p1lCen (y : E3), (y : E3), A) :=
    (contDiffAt_p1lG (q := (p1lCen (y : E3), (y : E3), A)) (p1lCen_ne y)).contMDiffAt
  have hθ : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)) 𝓘(ℝ) ∞
      (fun q : S2 × E3 => 1 - p1nsTht q.1) (y, A) :=
    contMDiffAt_const.sub ((contMDiff_p1nsCut _ _).contMDiffAt.comp _ contMDiffAt_fst)
  exact hθ.smul (ContMDiffAt.comp (g := fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2)
    (f := fun q : S2 × E3 => (p1lCen ((q.1 : S2) : E3), ((q.1 : S2) : E3), q.2)) (y, A) hG ht)

include hβ in
/-- **`p1nsKE` is jointly `C^∞`** in `(a, y, A, Z)` at `a ≠ 0`. -/
theorem contMDiffAt_p1nsKE {a : ℂ} (ha : a ≠ 0) (y : S2) (A : E3) (Z : E2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))) 𝓘(ℝ, E3) ∞
      (fun q : ℂ × S2 × E3 × E2 => p1nsKE β q.1 q.2.1 q.2.2.1 q.2.2.2) (a, y, A, Z) := by
  have hp1 : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))
      (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)) ∞ (fun q : ℂ × S2 × E3 × E2 => (q.2.1, q.2.2.1)) (a, y, A, Z) :=
    (contMDiffAt_fst.comp _ contMDiffAt_snd).prodMk
      (contMDiffAt_fst.comp _ (contMDiffAt_snd.comp _ contMDiffAt_snd))
  have hp2 : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))
      (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) ∞
      (fun q : ℂ × S2 × E3 × E2 => (q.1, q.2.1, q.2.2.2)) (a, y, A, Z) :=
    contMDiffAt_fst.prodMk ((contMDiffAt_fst.comp _ contMDiffAt_snd).prodMk
      (contMDiffAt_snd.comp _ (contMDiffAt_snd.comp _ contMDiffAt_snd)))
  have h1 := ContMDiffAt.comp (I' := 𝓘(ℝ, E2).prod 𝓘(ℝ, E3))
    (g := fun q : S2 × E3 => (1 - p1nsTht q.1) • p1lG (p1lCen (q.1 : E3)) q.1 q.2)
    (f := fun q : ℂ × S2 × E3 × E2 => (q.2.1, q.2.2.1)) (a, y, A, Z)
    (contMDiffAt_p1ns_farTerm y A) hp1
  have h2 := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
    (g := fun q : ℂ × S2 × E2 => p1nsTht q.2.1 • ((p1nsNk β q.1 q.2.1 q.2.2 : S2) : E3))
    (f := fun q : ℂ × S2 × E3 × E2 => (q.1, q.2.1, q.2.2.2)) (a, y, A, Z)
    (contMDiffAt_p1ns_neckTerm hβ ha y Z) hp2
  exact h1.add h2

/-- **The normalized point** `M_p⁻¹ M_c N(p1nsKE β a Θ_a(y) A Z)` at `y = ψ_z⁻¹(x)`, as a
function of `(a, p, x, A, Z)`. -/
def p1nsYf (β : ℝ → ℝ) (s : Fin 3) (c : p1Conf3) (z : S2) (q : ℂ × p1Conf3 × E2 × E3 × E2) :
    S2 :=
  p1MobInv q.2.1 (p1Mob c (retr (p1nsKE β q.1
    (p1nsThf s (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1)) q.2.2.2.1 q.2.2.2.2)))

/-- **The section read in the chart at `z`**: `lbM z x (⟪ι y, Y⟫⁻¹ Y - ι y)` with
`Y = p1nsYf …`, `y = ψ_z⁻¹(x)` (`p1ns_tcc_exInv`). -/
def p1nsXiF (β : ℝ → ℝ) (s : Fin 3) (c : p1Conf3) (z : S2) (q : ℂ × p1Conf3 × E2 × E3 × E2) :
    E2 :=
  lbM z q.2.2.1 ((inner ℝ (s2Inc z q.2.2.1) ((p1nsYf β s c z q : S2) : E3))⁻¹ •
    ((p1nsYf β s c z q : S2) : E3) - s2Inc z q.2.2.1)

/-- The model of the domain `ℂ × Conf₃ × ℝ² × ℝ³ × ℝ²` of `p1nsXiF`. -/
abbrev p1nsIM : ModelWithCorners ℝ (ℂ × (E2 × E2 × E2) × E2 × E3 × E2)
    (ModelProd ℂ (ModelProd (ModelProd E2 (ModelProd E2 E2)) (ModelProd E2 (ModelProd E3 E2)))) :=
  𝓘(ℝ, ℂ).prod (p1I3.prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))

include hβ in
/-- **The normalized point is jointly `C^∞`** at `0 < |a| < 1/2` where `p1nsKE ≠ 0`. -/
theorem contMDiffAt_p1nsYf (s : Fin 3) (c : p1Conf3) (z : S2) {q : ℂ × p1Conf3 × E2 × E3 × E2}
    (ha : q.1 ∈ t4kΛ)
    (hK : p1nsKE β q.1 (p1nsThf s (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1)) q.2.2.2.1
      q.2.2.2.2 ≠ 0) :
    ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞ (p1nsYf β s c z) q := by
  have hx : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞ (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => q.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q contMDiffAt_snd)
  have hy : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1) q :=
    (contMDiff_s2_symm z).contMDiffAt.comp q hx
  have hpair : ContMDiffAt p1nsIM (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1)) q :=
    contMDiffAt_fst.prodMk hy
  have hth : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 =>
        p1nsThf s (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (g := p1nsThf s) q
      (contMDiffAt_p1nsThf s ha _) hpair
  have hA : ContMDiffAt p1nsIM 𝓘(ℝ, E3) ∞ (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => q.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))
  have hZ : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞ (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => q.2.2.2.2) q :=
    contMDiffAt_snd.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))
  have hin : ContMDiffAt p1nsIM (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 =>
        (q.1, p1nsThf s (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1), q.2.2.2.1, q.2.2.2.2)) q :=
    contMDiffAt_fst.prodMk (hth.prodMk (hA.prodMk hZ))
  have hKE := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))
    (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE β q.1 q.2.1 q.2.2.1 q.2.2.2) q
    (contMDiffAt_p1nsKE hβ ha.1 _ _ _) hin
  have hr := ContMDiffAt.comp q (ncM_contMDiffAt_retr hK) hKE
  have hm := ContMDiffAt.comp q ((contMDiff_p1Mob_left c).contMDiffAt) hr
  have hp : ContMDiffAt p1nsIM (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => (q.2.1, p1Mob c (retr (p1nsKE β q.1
        (p1nsThf s (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1)) q.2.2.2.1 q.2.2.2.2)))) q :=
    (contMDiffAt_fst.comp q contMDiffAt_snd).prodMk hm
  have hfin : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞ ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => (q.2.1, p1Mob c (retr (p1nsKE β q.1
        (p1nsThf s (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1)) q.2.2.2.1 q.2.2.2.2))))) q :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) q contMDiff_p1MobInv.contMDiffAt hp
  exact hfin

/-- The final reading `(x, Y) ↦ lbM z x (⟪ι ψ_z⁻¹ x, Y⟫⁻¹ Y - ι ψ_z⁻¹ x)` is `C^∞` where the
inner product is not `0`. -/
lemma contDiffAt_p1ns_read (z : S2) {x : E2} {Y : E3} (hY : inner ℝ (s2Inc z x) Y ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : E2 × E3 =>
      lbM z w.1 ((inner ℝ (s2Inc z w.1) w.2)⁻¹ • w.2 - s2Inc z w.1)) (x, Y) := by
  have hi : ContDiffAt ℝ ∞ (fun w : E2 × E3 => inner ℝ (s2Inc z w.1) w.2) (x, Y) :=
    (((contDiff_s2Inc z).comp contDiff_fst).inner ℝ contDiff_snd).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun w : E2 × E3 =>
      (inner ℝ (s2Inc z w.1) w.2)⁻¹ • w.2 - s2Inc z w.1) (x, Y) :=
    ((hi.inv hY).smul contDiffAt_snd).sub ((contDiff_s2Inc z).comp contDiff_fst).contDiffAt
  exact (((contDiff_lbM z).comp contDiff_fst).contDiffAt).clm_apply hv

include hβ in
/-- **The section read in a chart is jointly `C^∞`** in `(a, p, x, A, Z)` at `0 < |a| < 1/2`
where `p1nsKE ≠ 0` and `Y` is not orthogonal to `ψ_z⁻¹(x)`. -/
theorem contMDiffAt_p1nsXiF (s : Fin 3) (c : p1Conf3) (z : S2) {q : ℂ × p1Conf3 × E2 × E3 × E2}
    (ha : q.1 ∈ t4kΛ)
    (hK : p1nsKE β q.1 (p1nsThf s (q.1, (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1)) q.2.2.2.1
      q.2.2.2.2 ≠ 0)
    (hY : inner ℝ (s2Inc z q.2.2.1) ((p1nsYf β s c z q : S2) : E3) ≠ 0) :
    ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞ (p1nsXiF β s c z) q := by
  have hx : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞ (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => q.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q contMDiffAt_snd)
  have hYc : ContMDiffAt p1nsIM 𝓘(ℝ, E3) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => ((p1nsYf β s c z q : S2) : E3)) q :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1nsYf hβ s c z ha hK)
  have hw : ContMDiffAt p1nsIM 𝓘(ℝ, E2 × E3) ∞
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => (q.2.2.1, ((p1nsYf β s c z q : S2) : E3))) q :=
    hx.prodMk_space hYc
  have hfin : ContMDiffAt p1nsIM 𝓘(ℝ, E2) ∞ ((fun w : E2 × E3 =>
      lbM z w.1 ((inner ℝ (s2Inc z w.1) w.2)⁻¹ • w.2 - s2Inc z w.1)) ∘
      (fun q : ℂ × p1Conf3 × E2 × E3 × E2 => (q.2.2.1, ((p1nsYf β s c z q : S2) : E3)))) q :=
    ContMDiffAt.comp q (contDiffAt_p1ns_read z hY).contMDiffAt hw
  exact hfin

end Smooth

/-! ## 6. The section of the chart map read in a chart -/

section Read

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The section of the chart map read in the chart at `z`**: on the overlap, at
`y = ψ_z⁻¹(x)`, `Γ_{y → z} ξ(y) = p1nsXiF β s c z (a, p, x, A(Θ_a y), Z(Θ_a y))`, `p = τ(q).1`. -/
theorem p1nst_tcc_xi_eq {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y → ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y
      (pt 2 : S2) y (p1NEta hA δ h0 hmono hD q.down.1.2 (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = p1NEta hA δ h0 hmono hD q.down.1.2 (Sum.inr z))
    {Af : S2 → E3} (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 →
      Af y = incD y (p1NEta hA δ h0 hmono hD q.down.1.2 (Sum.inl y))) (z : S2) (x : E2) :
    tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
        ((extChartAt 𝓘(ℝ, E2) z).symm x)
        (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q)).1
          ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      p1nsXiF β s c z (q.down.1.1, (p1nstTau (ΦN) (Φs) q).1, x,
        Af (p1nsTh s q.down.1.1 ((extChartAt 𝓘(ℝ, E2) z).symm x)),
        nodeSec_G β q.down.1.1 ζ (p1nsTh s q.down.1.1 ((extChartAt 𝓘(ℝ, E2) z).symm x))) := by
  obtain ⟨ha0, hxi⟩ := p1nst_tau_xi_eq_KE (hβ := hβ) s h hS h1 hN hr' hrR' h₂ hq hζ1 hζ2 hAf
  have hΛ : q.down.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ q.down ha0
  have hhemi := p1nst_KE_hemi (hβ := hβ) s h hS h1 hN hr' hrR' h₂ hq hζ1 hζ2 hAf
    ((extChartAt 𝓘(ℝ, E2) z).symm x)
  rw [hxi, p1ns_tcc_exInv z x hhemi]
  unfold p1nsXiF p1nsYf
  simp only
  rw [← p1nsTh_eq_f s hΛ]

end Read

end GWMemoir
