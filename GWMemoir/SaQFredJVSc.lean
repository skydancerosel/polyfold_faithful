import GWMemoir.SaQFredJVEnd
import GWMemoir.SaQSup

/-!
# The perturbation `P(⊕_a η)` in weighted `L²`, uniformly in `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (1) (p. 107)
for the matrix function `A(v) = ¼ Γ(v)⁻¹ (J^q(v) - J^q(0))(· + J₀ ·)` of `GWMemoir.SaQFredJV`,
`A(0) = 0`, at `u₀ = 0`: the Sobolev order `0` part of the estimate
`‖Â(a, u, ξ) - Â(a, 0, ξ)‖ ≤ ε |ξ|`.

## Reading

`P(G) = A(G)(∂_s G, ∂_t G)` (`saQJV_corr`).  Multiplication by a matrix function bounded by `ε`
is bounded by `ε` on every weighted `L²` space, for any weight and any set
(`saQJV_mul_L2`); here `ε = C ρ` with `ρ` a bound for `‖G‖` (`saQJV_corr_bound`), so

    ‖w P(G)‖_{L²(S)} ≤ C ρ ‖w (|∂_s G| + |∂_t G|)‖_{L²(S)}        (`saQJV_corr_L2`)

for every measure, weight `w` and set `S`.  For the glued function `G = ⊕_a η` of a continuous
section represented by blocks `v`, `‖⊕_a η‖ ≤ sup ‖η‖ ≤ K ‖v‖` (`saQ_sup_bound`) for every `a`,
so the constant is `C K ‖v‖`, independent of `a`, hence of the neck length `R`
(`saQJV_corr_L2_neck`).  This is the estimate of Prop 4.12 (1) at `u₀ = 0` in Sobolev order `0`,
with `ε = C K ‖v‖ → 0` as `v → 0`, uniformly in `a`.

## What this file leaves open

The space `F_0` of the memoir is `H^{2,δ₀}`: the estimate there needs the first two derivatives
of `A(⊕_a η)`, that is the composition `v ↦ A ∘ v` on `H^{3,δ}(ℝ × S¹, E)` for a smooth
`A : E → L(E × E, E)` of several variables.  The repository has this composition for smooth
`G : ℝ → ℝ` of one variable (`GWMemoir.SobolevAlgebraCompH`, `compH`, `lipschitz_compH`), and
the product estimate `memoir_theorem_5_7_one` of `GWMemoir.SobolevAlgebraH`; the
several-variable composition is not formalized.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The multiplier lemma in weighted `L²` -/

section Mult

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Multiplication by a bounded matrix function in weighted `L²`**: if `‖M(x)‖ ≤ ε` on `S`,
then `‖w M g‖_{L²(S)} ≤ ε ‖w g‖_{L²(S)}`, for every measure, weight `w` and set `S`; nothing
depends on the length of a neck. -/
theorem saQJV_mul_L2 {X : Type} [MeasurableSpace X] (μ : Measure X) (M : X → E →L[ℝ] E)
    (g : X → E) (w : X → ℝ) (S : Set X) {ε : ℝ} (hM : ∀ x ∈ S, ‖M x‖ ≤ ε) :
    eLpNorm (S.indicator fun x => w x • M x (g x)) 2 μ ≤
      ENNReal.ofReal ε * eLpNorm (S.indicator fun x => w x • g x) 2 μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) 2
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, norm_smul]
    have := (M x).le_opNorm (g x)
    have h2 : ‖M x (g x)‖ ≤ ε * ‖g x‖ :=
      this.trans (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))
    nlinarith [norm_nonneg (w x)]
  · simp [indicator_of_notMem hx]

end Mult

/-! ## 2. The perturbation `P` -/

section Corr

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **`P(G)` in weighted `L²`**: there are `r > 0` and `C ≥ 0` such that, for every measure,
weight `w`, set `S` and `ρ < r` with `‖G‖ ≤ ρ` on `S`,
`‖w P(G)‖_{L²(S)} ≤ C ρ ‖w (‖∂_s G‖ + ‖∂_t G‖)‖_{L²(S)}`. -/
theorem saQJV_corr_L2 (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ r > 0, ∃ C ≥ 0, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (φ : X → ℝ × ℝ)
      (G : ℝ × ℝ → E) (w : X → ℝ) (S : Set X) (ρ : ℝ), ρ < r → (∀ x ∈ S, ‖G (φ x)‖ ≤ ρ) →
      eLpNorm (S.indicator fun x => w x • saQJV_corr (qJMat J q q) (saQJq J q) G (φ x)) 2 μ ≤
        ENNReal.ofReal (C * ρ) * eLpNorm (S.indicator fun x =>
          w x * (‖fderiv ℝ G (φ x) (1, 0)‖ + ‖fderiv ℝ G (φ x) (0, 1)‖)) 2 μ := by
  obtain ⟨r, hr, C, hC, hb⟩ := saQJV_corr_bound J q
  refine ⟨r, hr, C, hC, fun μ φ G w S ρ hρ hS => ?_⟩
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) 2
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, norm_smul, norm_mul]
    have h1 := hb G (φ x) ((hS x hx).trans_lt hρ)
    set D := ‖fderiv ℝ G (φ x) (1, 0)‖ + ‖fderiv ℝ G (φ x) (0, 1)‖
    have hD : 0 ≤ D := by positivity
    have h2 : ‖saQJV_corr (qJMat J q q) (saQJq J q) G (φ x)‖ ≤ C * ρ * D :=
      h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hS x hx) hC) hD)
    rw [Real.norm_of_nonneg hD]
    nlinarith [norm_nonneg (w x)]
  · simp [indicator_of_notMem hx]

end Corr

/-! ## 3. On the neck, uniformly in `a` -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The glued function is bounded by any bound of `η`. -/
lemma saQJV_gv_norm_le {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) {η : twoSpheres.S → E} {ρ : ℝ}
    (hη : ∀ y, ‖η y‖ ≤ ρ) (x : ℝ × ℝ) : ‖saQW_gv β R ϑ η x‖ ≤ ρ := by
  have hm := hβ.mem (x.1 - R / 2)
  have hb0 : 0 ≤ βa β R x.1 := hm.1
  have hb1 : βa β R x.1 ≤ 1 := hm.2
  have h1 := hη (twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (x.1 + 1, x.2))
  have h2 := hη (twoSpheres.polar (nodeChart (Sum.inr (pt 2))) (-(x.1 - R) + 1, -(x.2 - ϑ)))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hb0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hb1)]

/-- **`P(⊕_a η)` in weighted `L²`, uniformly in `a`**: there are `r > 0` and `C ≥ 0`, depending
only on `J` and `q`, such that for every section atlas at the constant map, every continuous
section `η` represented by blocks `v` with `K ‖v‖ < r` (`K = saQK E`), every gluing parameter,
i.e. every `R` and `ϑ`, and every measure, weight `w` and set `S` of the cylinder,
`‖w P(⊕_a η)‖_{L²(S)} ≤ C K ‖v‖ ‖w (‖∂_s ⊕_a η‖ + ‖∂_t ⊕_a η‖)‖_{L²(S)}`. -/
theorem saQJV_corr_L2_neck (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ r > 0, ∃ C ≥ 0, ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
      {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {η : Section E twoSpheres}
      (_ : IsContSection (fun _ => (0 : E)) η) {v : (blocks A δ h0 hmono) 0} (_ : IsRep η v),
      saQK E * ‖v‖ < r → ∀ (R ϑ : ℝ) (μ : Measure (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)),
      eLpNorm (S.indicator fun x => w x •
          saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) x) 2 μ ≤
        ENNReal.ofReal (C * saQK E * ‖v‖) * eLpNorm (S.indicator fun x =>
          w x * (‖fderiv ℝ (saQW_gv stdCutoff R ϑ η) x (1, 0)‖ +
            ‖fderiv ℝ (saQW_gv stdCutoff R ϑ η) x (0, 1)‖)) 2 μ := by
  obtain ⟨r, hr, C, hC, hL⟩ := saQJV_corr_L2 J q
  refine ⟨r, hr, C, hC, ?_⟩
  intro A δ h0 hmono η hc v hrep hv R ϑ μ w S
  have hη : ∀ y, ‖η y‖ ≤ saQK E * ‖v‖ := fun y => saQ_sup_bound hc hrep y
  have h := hL μ id (saQW_gv stdCutoff R ϑ η) w S (saQK E * ‖v‖) hv
    (fun x _ => saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη x)
  simpa only [id, mul_assoc] using h

end Neck

/-! ## 4. The hypotheses are met by a nonzero section -/

/-- **Witness**: for every `r > 0` there are a section atlas with the standard neck charts and a
nonzero smooth continuous section `η` of `ℝ²` represented by blocks `v` with `K ‖v‖ < r`, so
`saQJV_corr_L2_neck` applies to it for every gluing parameter. -/
theorem saQJV_corr_L2_witness {r : ℝ} (hr : 0 < r) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) 0) (η : Section NcJR2 twoSpheres),
      IsContSection (fun _ => (0 : NcJR2)) η ∧ IsRep η v ∧ η ≠ 0 ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ η ∧ saQK NcJR2 * ‖v‖ < r := by
  have hK := saQK_nonneg (E := NcJR2)
  obtain ⟨A, hsm, G, hA, hG, -, N, x, v, c, -, -, -, -, hv, hc, -, hrep⟩ :=
    saQX_exists_point ncAnyWit (r := r / (saQK NcJR2 + 1)) (by positivity)
  obtain ⟨hne, hs, hcs, -, -, -⟩ := saQX_props hc.ne'
  subst hv
  have hx : ‖((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG) :
      (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG))
        0).2.1‖ < r / (saQK NcJR2 + 1) := x.2
  refine ⟨A, _, _, hcs, hrep, hne, hs, ?_⟩
  rw [lt_div_iff₀ (by linarith)] at hx
  nlinarith [norm_nonneg ((x.1 : saO N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp
    hG) : (linFamDom (secScN N.D.acs hsm G nodeWeights saQX_wd saQX_wm hA saQX_wb saQX_wp hG))
      0).2.1]

end GWMemoir
