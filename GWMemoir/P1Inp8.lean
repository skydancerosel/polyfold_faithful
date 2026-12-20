import GWMemoir.P1Inp7
import GWMemoir.P1MobCompMSt
import GWMemoir.P1BunZ1

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the holomorphic objects of a ghost-bubble
chart over `a = 0` near the values of its centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the chart
`(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η))` of a stratum `D_{ij}`, `η ∈ E_{u₀}`), Lemmas 3.14–3.17
(target composition by Möbius maps) and Theorem 1.12 (p. 9), for genus `0`, three marked points,
`Q = ℙ¹ = S²`.

A ghost-bubble chart at the centre `c` reaches, over `a = 0`, the holomorphic stable maps
`(main sphere M_Q, constant ghost with two marked points)` for every `Q` near `c` with `Q₁ = c₁`:
with `g = M_c⁻¹ ∘ M_Q = M_P`, `P = M_c⁻¹ Q = (P₀, e₁, P₂)`, the section
`ζ_g(y) = ex_{u₀(y)}⁻¹(g(u₀(y)))` along `u₀` is the target composition of the section `0` by
`g` (`GWMemoir.mcPhi`, `GWMemoir.P1MobCompMSt`), it vanishes at `e₁` (where `g` is the identity),
and `M_c ∘ exp_{u₀}(ζ_g) = M_c ∘ g ∘ u₀ = M_Q ∘ u₀` is holomorphic.  The norm of `ζ_g` in `E_{u₀}`
is small for `g` near the identity, since the target composition is sc-smooth in the parameter.

The Möbius maps `g = M_{P(w)}` are taken from one smooth family `P : ℝ⁴ → Conf₃`,
`P(w) = (φ₀⁻¹(ρ σ(w₀)), e₁, φ₂⁻¹(ρ σ(w₂)))`, `φᵢ` the chart of `S²` at `eᵢ`, `σ(v) = v/√(1+|v|²)`
(`p1intP`), which reaches every `(P₀, P₂)` with `|φᵢ(Pᵢ)| < ρ` (`p1intP_hit`).

## Main results

* `p1intSq`, `p1intSqInv`: `σ` and its inverse on the unit ball; `p1intRho`; `p1intP`,
  `contMDiff_p1intP`, `p1intP_zero`, `p1intP_hit`, `p1intFam`: the family `g_w = M_{P(w)}`,
  `p1intFam_fix1`;
* `p1intZ = mcPhi (mcMobN C p1intFam) (·, 0)` on a tree chart `C` at `ntCentre2`,
  `continuous_p1intZ`, `p1intZ_zero`; `p1intζ` and **`p1intZ_rep`** (`p1intZ C w` represents
  `ζ_w`), `p1intζ_ex` (`exp_{u₀}(ζ_w) = g_w ∘ u₀`), `p1intζ_cont`, `p1intζ_match`, `p1intζ_one`;
* `p1intQ`, `p1intQ_mob`: `M_{M_c(p)} = M_c ∘ M_p`;
* `p1int_exists_x`, `p1int_eventually_pt`: through `P1GBNFit D` (supplied with the family of
  `p1mob9_exists_cover`), `ζ_w = η_x` for a point `(0, x)` of `N_{s,j}`, `w` near `0`;
* `p1intHit`, `tendsto_p1intHit`, `p1intHit_spec`: the parameter `w` of a pair `(X, Y)` near
  `(c₀, c₂)`;
* `p1int_map0`, `p1int_zero_obj`, **`p1int_N_local`**: every pair `(X, Y)` near `(c₀, c₂)`,
  `c = c_{s,j}`, is the pair of marked values (main label; ghost labels) of a zero
  `(N_{s,j}, (0, x))` of the model, in the order `p1cptNP s`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The squashing map of `ℝ²` -/

/-- `σ(v) = v / √(1 + |v|²)`, a diffeomorphism of `ℝ²` onto the open unit ball. -/
def p1intSq (v : E2) : E2 := (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • v

/-- The inverse of `σ` on the unit ball: `u ↦ u / √(1 - |u|²)`. -/
def p1intSqInv (u : E2) : E2 := (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ • u

lemma p1int_sqrt_pos (v : E2) : 0 < Real.sqrt (1 + ‖v‖ ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

lemma contDiff_p1intSq : ContDiff ℝ ∞ p1intSq := by
  have h : ContDiff ℝ ∞ fun v : E2 => Real.sqrt (1 + ‖v‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => (by positivity : (1 + ‖v‖ ^ 2) ≠ 0)
  exact (h.inv fun v => (p1int_sqrt_pos v).ne').smul contDiff_id

lemma norm_p1intSq_lt (v : E2) : ‖p1intSq v‖ < 1 := by
  rw [p1intSq, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (p1int_sqrt_pos v),
    inv_mul_lt_iff₀ (p1int_sqrt_pos v), mul_one]
  calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

lemma p1intSq_sqInv {u : E2} (hu : ‖u‖ < 1) : p1intSq (p1intSqInv u) = u := by
  have h1 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hs : 0 < Real.sqrt (1 - ‖u‖ ^ 2) := Real.sqrt_pos.2 h1
  have hn : ‖p1intSqInv u‖ ^ 2 = ‖u‖ ^ 2 / (1 - ‖u‖ ^ 2) := by
    rw [p1intSqInv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, mul_pow, inv_pow,
      Real.sq_sqrt h1.le]
    field_simp
  have h2 : 1 + ‖p1intSqInv u‖ ^ 2 = (1 - ‖u‖ ^ 2)⁻¹ := by
    rw [hn]; field_simp; ring
  rw [p1intSq, h2, Real.sqrt_inv, inv_inv, p1intSqInv, smul_smul, mul_inv_cancel₀ hs.ne',
    one_smul]

lemma continuousAt_p1intSqInv : ContinuousAt p1intSqInv 0 := by
  have h : ContinuousAt (fun u : E2 => Real.sqrt (1 - ‖u‖ ^ 2)) 0 :=
    (continuous_const.sub (continuous_norm.pow 2)).sqrt.continuousAt
  exact (h.inv₀ (by simp)).smul continuousAt_id

@[simp] lemma p1intSqInv_zero : p1intSqInv 0 = 0 := by simp [p1intSqInv]

@[simp] lemma p1intSq_zero : p1intSq 0 = 0 := by simp [p1intSq]

/-! ## 2. The family of Möbius maps fixing `e₁` -/

/-- The chart `φᵢ` of `S²` at `eᵢ`. -/
abbrev p1intφ (i : Fin 3) : PartialEquiv S2 E2 := extChartAt 𝓘(ℝ, E2) (pt i : S2)

lemma contMDiff_p1intφ_symm (i : Fin 3) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1intφ i).symm :=
  fun X => (contMDiffOn_extChartAt_symm (n := ∞) (pt i : S2)).contMDiffAt
    ((isOpen_extChartAt_target _).mem_nhds (s2_mem_target _ X))

lemma p1intφ_symm_zero (i : Fin 3) : (p1intφ i).symm 0 = pt i := by
  have h0 := (p1intφ i).left_inv (mem_extChartAt_source (pt i : S2))
  rwa [gwIso_extChartAt_self] at h0

/-- **A radius `ρ` of the charts**: `|u| < ρ` gives `d(φᵢ⁻¹ u, eᵢ) < 1/3` for `i = 0, 2`. -/
lemma p1int_exists_rho : ∃ ρ > 0, ∀ u : E2, ‖u‖ < ρ →
    dist ((p1intφ 0).symm u) (pt 0) < 1 / 3 ∧ dist ((p1intφ 2).symm u) (pt 2) < 1 / 3 := by
  have h : ∀ i : Fin 3, ∀ᶠ u in 𝓝 (0 : E2), dist ((p1intφ i).symm u) (pt i) < 1 / 3 := by
    intro i
    have hc : ContinuousAt (p1intφ i).symm 0 := (contMDiff_p1intφ_symm i).continuous.continuousAt
    have := hc.tendsto
    rw [p1intφ_symm_zero] at this
    exact this (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((h 0).and (h 2))
  exact ⟨ρ, hρ, fun u hu => hb u (by rwa [mem_ball_zero_iff])⟩

/-- The radius `ρ` of `p1int_exists_rho`. -/
def p1intRho : ℝ := p1int_exists_rho.choose

lemma p1intRho_pos : 0 < p1intRho := p1int_exists_rho.choose_spec.1

lemma p1intRho_spec {u : E2} (hu : ‖u‖ < p1intRho) :
    dist ((p1intφ 0).symm u) (pt 0) < 1 / 3 ∧ dist ((p1intφ 2).symm u) (pt 2) < 1 / 3 :=
  p1int_exists_rho.choose_spec.2 u hu

lemma p1int_ne_of_close {a b : S2} {i j : Fin 3} (hij : i ≠ j) (ha : dist a (pt i) < 1 / 3)
    (hb : dist b (pt j) < 1 / 3) : a ≠ b := by
  rintro rfl
  have h1 := p1cls_dist_pt hij
  have h2 := dist_triangle_left (pt i) (pt j) a
  linarith

/-- The coordinates `w₀ = (w 0, w 1)` of `w ∈ ℝ⁴`. -/
def p1intL0 (w : Fin 4 → ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![w 0, w 1]

/-- The coordinates `w₂ = (w 2, w 3)` of `w ∈ ℝ⁴`. -/
def p1intL2 (w : Fin 4 → ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![w 2, w 3]

lemma contDiff_p1intL0 : ContDiff ℝ ∞ p1intL0 := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun k => ?_)
  fin_cases k
  · exact contDiff_apply ℝ ℝ (0 : Fin 4)
  · exact contDiff_apply ℝ ℝ (1 : Fin 4)

lemma contDiff_p1intL2 : ContDiff ℝ ∞ p1intL2 := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.2 fun k => ?_)
  fin_cases k
  · exact contDiff_apply ℝ ℝ (2 : Fin 4)
  · exact contDiff_apply ℝ ℝ (3 : Fin 4)

/-- The point `w ∈ ℝ⁴` with coordinates `w₀ = u₀`, `w₂ = u₂`. -/
def p1intW (u : E2 × E2) : Fin 4 → ℝ := ![u.1 0, u.1 1, u.2 0, u.2 1]

lemma p1intL0_W (u : E2 × E2) : p1intL0 (p1intW u) = u.1 := by
  ext k; fin_cases k <;> rfl

lemma p1intL2_W (u : E2 × E2) : p1intL2 (p1intW u) = u.2 := by
  ext k; fin_cases k <;> rfl

lemma continuous_p1intW : Continuous p1intW := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp only [p1intW] <;> fun_prop

lemma p1intW_zero : p1intW 0 = 0 := by
  funext k; fin_cases k <;> rfl

/-- The point `φ₀⁻¹(ρ σ(w₀))` near `e₀`. -/
def p1intP0 (w : Fin 4 → ℝ) : S2 := (p1intφ 0).symm (p1intRho • p1intSq (p1intL0 w))

/-- The point `φ₂⁻¹(ρ σ(w₂))` near `e₂`. -/
def p1intP2 (w : Fin 4 → ℝ) : S2 := (p1intφ 2).symm (p1intRho • p1intSq (p1intL2 w))

lemma norm_rho_sq_lt (v : E2) : ‖p1intRho • p1intSq v‖ < p1intRho := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos p1intRho_pos]
  have := norm_p1intSq_lt v
  nlinarith [p1intRho_pos]

lemma p1intP0_close (w : Fin 4 → ℝ) : dist (p1intP0 w) (pt 0) < 1 / 3 :=
  (p1intRho_spec (norm_rho_sq_lt _)).1

lemma p1intP2_close (w : Fin 4 → ℝ) : dist (p1intP2 w) (pt 2) < 1 / 3 :=
  (p1intRho_spec (norm_rho_sq_lt _)).2

lemma p1int_dist_self_pt (i : Fin 3) : dist (pt i : S2) (pt i) < 1 / 3 := by
  rw [dist_self]; norm_num

/-- **The path** `P(w) = (φ₀⁻¹(ρ σ(w₀)), e₁, φ₂⁻¹(ρ σ(w₂)))` in `Conf₃`. -/
def p1intP (w : Fin 4 → ℝ) : p1Conf3 :=
  ⟨(p1intP0 w, pt 1, p1intP2 w),
    p1int_ne_of_close (by decide : (0 : Fin 3) ≠ 1) (p1intP0_close w) (p1int_dist_self_pt 1),
    p1int_ne_of_close (by decide : (0 : Fin 3) ≠ 2) (p1intP0_close w) (p1intP2_close w),
    p1int_ne_of_close (by decide : (1 : Fin 3) ≠ 2) (p1int_dist_self_pt 1) (p1intP2_close w)⟩

lemma p1intP_pt0 (w : Fin 4 → ℝ) : p1Pt (p1intP w) 0 = p1intP0 w := rfl
lemma p1intP_one (w : Fin 4 → ℝ) : p1Pt (p1intP w) 1 = pt 1 := rfl
lemma p1intP_pt2 (w : Fin 4 → ℝ) : p1Pt (p1intP w) 2 = p1intP2 w := rfl

lemma contMDiff_p1intP : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) p1I3 ∞ p1intP := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  have h0 : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, E2) ∞ p1intP0 :=
    (contMDiff_p1intφ_symm 0).comp (ContDiff.contMDiff (n := ∞)
      (f := fun w => p1intRho • p1intSq (p1intL0 w))
      ((contDiff_const (c := p1intRho)).smul (contDiff_p1intSq.comp contDiff_p1intL0)))
  have h2 : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, E2) ∞ p1intP2 :=
    (contMDiff_p1intφ_symm 2).comp (ContDiff.contMDiff (n := ∞)
      (f := fun w => p1intRho • p1intSq (p1intL2 w))
      ((contDiff_const (c := p1intRho)).smul (contDiff_p1intSq.comp contDiff_p1intL2)))
  exact h0.prodMk (contMDiff_const.prodMk h2)

lemma p1intP_zero : p1intP 0 = p1Std := by
  apply Subtype.ext
  change (p1intP0 0, pt 1, p1intP2 0) = (pt 0, pt 1, pt 2)
  have e0 : p1intL0 0 = 0 := by ext k; fin_cases k <;> rfl
  have e2 : p1intL2 0 = 0 := by ext k; fin_cases k <;> rfl
  simp only [p1intP0, p1intP2, e0, e2, p1intSq_zero, smul_zero, p1intφ_symm_zero]

/-- **The Möbius family** `g_w = M_{P(w)}`, the identity at `w = 0`, fixing `e₁`. -/
def p1intFam : P1McFam 4 := p1mcMob p1intP contMDiff_p1intP p1intP_zero

lemma p1intFam_g (w : Fin 4 → ℝ) (y : S2) : p1intFam.g (w, y) = p1Mob (p1intP w) y := rfl

lemma p1intFam_fix1 (w : Fin 4 → ℝ) : p1intFam.g (w, pt 1) = pt 1 := p1Mob_eval (p1intP w) 1

/-- **`P` reaches every pair near `(e₀, e₂)`**: for `|φ₀(a)|, |φ₂(b)| < ρ` (`a`, `b` in the chart
domains), `P(w) = (a, e₁, b)` at `w = W(σ⁻¹(φ₀(a)/ρ), σ⁻¹(φ₂(b)/ρ))`. -/
lemma p1intP_hit {a b : S2} (ha : a ∈ (p1intφ 0).source) (hb : b ∈ (p1intφ 2).source)
    (ha' : ‖p1intφ 0 a‖ < p1intRho) (hb' : ‖p1intφ 2 b‖ < p1intRho) :
    p1intP0 (p1intW (p1intSqInv (p1intRho⁻¹ • p1intφ 0 a),
        p1intSqInv (p1intRho⁻¹ • p1intφ 2 b))) = a ∧
      p1intP2 (p1intW (p1intSqInv (p1intRho⁻¹ • p1intφ 0 a),
        p1intSqInv (p1intRho⁻¹ • p1intφ 2 b))) = b := by
  have hρ := p1intRho_pos
  have hn : ∀ u : E2, ‖u‖ < p1intRho → ‖p1intRho⁻¹ • u‖ < 1 := fun u hu => by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ, inv_mul_lt_iff₀ hρ, mul_one]
    exact hu
  have hk : ∀ u : E2, ‖u‖ < p1intRho → p1intRho • p1intSq (p1intSqInv (p1intRho⁻¹ • u)) = u :=
    fun u hu => by rw [p1intSq_sqInv (hn u hu), smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  refine ⟨?_, ?_⟩
  · rw [p1intP0, p1intL0_W, hk _ ha']
    exact (p1intφ 0).left_inv ha
  · rw [p1intP2, p1intL2_W, hk _ hb']
    exact (p1intφ 2).left_inv hb

/-! ## 3. The target composition on a tree chart at `ntCentre2` -/

section Tree

variable (C : NTChart sphTree2 ntCentre2)

/-- **The target composition** `ζ_w = Φ(w, 0)` of the section `0` by `g_w`, in the blocks of the
tree chart `C`. -/
def p1intZ (w : Fin 4 → ℝ) : (mcB C) 0 := mcPhi (mcMobN C p1intFam) (w, 0)

/-- **The section** `ζ_w(y) = ex_{u₀(y)}⁻¹(g_w(u₀(y)))` along `u₀ = p1NFold`. -/
def p1intζ (w : Fin 4 → ℝ) : Section E2 twoSpheres := fun y => mmTh p1intFam w (p1NFold y) 0

lemma continuous_p1intZ : Continuous (p1intZ C) :=
  (contDiff_mcPhiL (mcMobN C p1intFam) 0).continuous.comp (continuous_id.prodMk continuous_const)

lemma p1intZ_zero : p1intZ C 0 = 0 :=
  mcPhi_zero (mcMobN C p1intFam) (zero_mem (ntFu C))

lemma p1int_zero_small : ‖(0 : (mcB C) 0)‖ < mmRad C p1intFam / mmKs C := by
  rw [norm_zero]; exact div_pos (mmRad_pos C p1intFam) (mmKs_pos C)

lemma p1int_fold_eq (y : twoSpheres.S) : ntCentre2.fold y = p1NFold y := by
  rw [ntCentre2_fold]

/-- **`ζ_w` is represented by `Φ(w, 0)`** for `‖w‖ < mmRad`. -/
theorem p1intZ_rep {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1intFam) :
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1intζ w) (p1intZ C w) := by
  have h := mcMob_target_norm C p1intFam (mobNeckIn_std C) hw (η := 0) (x := 0)
    isContSection_zero isRep_zero (p1int_zero_small C)
  have e : (fun y => mmTh p1intFam w (ntCentre2.fold y) ((0 : Section E2 sphTree2.X) y)) =
      p1intζ w := by
    funext y
    exact congrArg (fun z => mmTh p1intFam w z 0) (congrFun ntCentre2_fold y)
  rw [e] at h
  exact h

/-- **`exp_{u₀}(ζ_w) = g_w ∘ u₀`** for `‖w‖ < mmRad`. -/
theorem p1intζ_ex {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1intFam) (y : twoSpheres.S) :
    p1NLoc.ex ⟨p1NFold y, p1intζ w y⟩ = p1Mob (p1intP w) (p1NFold y) := by
  have hs := mobSmallS_of_norm (C := C) (η := 0) (x := 0) isContSection_zero isRep_zero
    (mm_norm_small (p1int_zero_small C))
  have himg := mm_img C p1intFam (mobNeckIn_std C) hw hs y
  rw [p1int_fold_eq] at himg
  have himg' : p1intFam.g (w, p1NLoc.ex ⟨p1NFold y, (0 : E2)⟩) ∈ p1NLocImg (p1NFold y) := himg
  exact (mmTh_ex p1intFam himg').trans
    (congrArg (fun z => p1intFam.g (w, z)) (p1NLocEx_zero (p1NFold y)))

lemma p1intζ_cont {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1intFam) :
    IsContSection p1NFold (p1intζ w) := by
  have hs := mobSmallS_of_norm (C := C) (η := 0) (x := 0) isContSection_zero isRep_zero
    (mm_norm_small (p1int_zero_small C))
  have h := mm_cont (c := ntCentre2) p1intFam (η := (0 : Section E2 sphTree2.X))
    isContSection_zero (mm_img C p1intFam (mobNeckIn_std C) hw hs)
  rw [ntCentre2_fold] at h
  exact h

lemma p1intζ_match (w : Fin 4 → ℝ) : IsMatchingSection twoSpheres (p1intζ w) := by
  have h := mm_match (c := ntCentre2) p1intFam (w := w) (η := (0 : Section E2 sphTree2.X))
    (fun _ _ _ => rfl)
  rw [ntCentre2_fold] at h
  exact p1nb_isMatching_iff.1 h

lemma p1intζ_one (w : Fin 4 → ℝ) : p1intζ w (Sum.inl (pt 1)) = 0 :=
  mmTh_fix p1intFam (p1intFam_fix1 w)

end Tree

/-! ## 4. The composition `M_c ∘ M_p` -/

/-- The image `M_c(p) = (M_c p₀, M_c p₁, M_c p₂)` of a configuration. -/
def p1intQ (c p : p1Conf3) : p1Conf3 :=
  ⟨(p1Mob c p.1.1, p1Mob c p.1.2.1, p1Mob c p.1.2.2), (p1Mob_injective c).ne p.2.1,
    (p1Mob_injective c).ne p.2.2.1, (p1Mob_injective c).ne p.2.2.2⟩

lemma p1intQ_pt (c p : p1Conf3) (i : Fin 3) : p1Pt (p1intQ c p) i = p1Mob c (p1Pt p i) := by
  fin_cases i <;> rfl

/-- **`M_{M_c(p)} = M_c ∘ M_p`** (uniqueness of the Möbius map through three points). -/
theorem p1intQ_mob (c p : p1Conf3) : p1Mob (p1intQ c p) = p1Mob c ∘ p1Mob p :=
  (p1Mob_unique _ (p1MAutComp (p1MobAut p) (p1MobAut c)) fun i => by
    change p1Mob c (p1Mob p (pt i)) = _
    rw [p1Mob_eval, p1intQ_pt]).symm

/-! ## 5. The points of `N_{s,j}` over `a = 0` -/

section DPt

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D)

set_option hygiene false in
local notation "EU" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN

/-- **`ζ_w` is the section of a point of `E_{u₀}`** of the atlas of `D`, of norm `‖Φ(w, 0)‖`. -/
theorem p1int_exists_x {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad NF.C p1intFam) :
    ∃ x : EU 0, p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x = p1intζ w ∧
      ‖x‖ = ‖p1intZ NF.C w‖ := by
  have hrep := p1intZ_rep NF.C hw
  have hmem : p1intZ NF.C w ∈ ntEu NF.C := by
    rw [NF.hE]
    exact (mem_p1NEu_iff (p1nb_isStdNeck NF.C) NF.C.δ NF.C.h0 NF.C.hmono).2
      ⟨p1intζ w, p1intζ_cont NF.C hw, p1intζ_match w, (p1nb_isRep_iff NF.C).1 hrep, p1intζ_one w⟩
  let z : (ntEuSc NF.C) 0 := ⟨p1intZ NF.C w, hmem⟩
  refine ⟨(p1gb10ι NF 0).symm z, ?_, ?_⟩
  · have hk := p1bz_kEta NF ((p1gb10ι NF 0).symm z)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hk
    rw [hk]
    exact ntKEta_eq NF.C (p1nb_isContSection_iff.2 (p1intζ_cont NF.C hw)) hrep
  · rw [← p1bz_norm NF, ContinuousLinearEquiv.apply_symm_apply]
    rfl

/-- **For `w` near `0` the section `ζ_w` is that of a point `(0, x)` of `N_{s,j}`.** -/
theorem p1int_eventually_pt (s : Fin 3) (j : Fin nN) :
    ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖w‖ < mmRad NF.C p1intFam ∧
      ∃ y : (p1g2Psi D (.N s j)).O, y.down.1.1 = 0 ∧
        p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN y.down.1.2 = p1intζ w := by
  have hR : 0 < D.rN s j := (D.hRN s j).pos
  have h1 : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖w‖ < mmRad NF.C p1intFam :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by rw [norm_zero]; exact mmRad_pos NF.C p1intFam)
  have h2 : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖p1intZ NF.C w‖ < D.rN s j :=
    (continuous_norm.comp (continuous_p1intZ NF.C)).continuousAt.eventually_lt continuousAt_const
      (by simp only [Function.comp_apply, p1intZ_zero, norm_zero]; exact hR)
  filter_upwards [h1, h2] with w hw hz
  obtain ⟨x, hx, hn⟩ := p1int_exists_x NF hw
  have hmem : ((0 : ℂ), x) ∈ p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff (D.rN s j) :=
    (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff).2
      ⟨by simpa using saA1_pos D.hG, p1NProj_zero _ _ _ _ _ _ _ _ x, by rw [hn]; exact hz⟩
  exact ⟨hw, ULift.up ⟨((0 : ℂ), x), hmem⟩, rfl, hx⟩

end DPt

/-! ## 6. The parameter `w` of a pair of values near `(c₀, c₂)` -/

section Hit

/-- **The parameter of a pair `(X, Y)`**: `w = W(σ⁻¹(φ₀(M_c⁻¹ X)/ρ), σ⁻¹(φ₂(M_c⁻¹ Y)/ρ))`, so that
`M_c(P₀(w)) = X`, `M_c(P₂(w)) = Y` for `(X, Y)` near `(c₀, c₂)` (`p1intHit_spec`). -/
def p1intHit (c : p1Conf3) (XY : S2 × S2) : Fin 4 → ℝ :=
  p1intW (p1intSqInv (p1intRho⁻¹ • p1intφ 0 (p1MobInv c XY.1)),
    p1intSqInv (p1intRho⁻¹ • p1intφ 2 (p1MobInv c XY.2)))

lemma p1int_chart_inv (c : p1Conf3) (i : Fin 3) : p1intφ i (p1MobInv c (p1Pt c i)) = 0 := by
  rw [p1MobInv_eval]; exact gwIso_extChartAt_self _

lemma continuousAt_p1int_chart_inv (c : p1Conf3) (i : Fin 3) :
    ContinuousAt (fun X => p1intφ i (p1MobInv c X)) (p1Pt c i) :=
  ContinuousAt.comp_of_eq (continuousAt_extChartAt (pt i : S2))
    (contMDiff_p1MobInv_left c).continuous.continuousAt (p1MobInv_eval c i)

lemma continuousAt_p1int_coord (c : p1Conf3) (i : Fin 3) :
    ContinuousAt (fun X => p1intSqInv (p1intRho⁻¹ • p1intφ i (p1MobInv c X))) (p1Pt c i) :=
  ContinuousAt.comp_of_eq (g := p1intSqInv)
    (f := fun X => p1intRho⁻¹ • p1intφ i (p1MobInv c X)) continuousAt_p1intSqInv
    ((continuousAt_const (y := p1intRho⁻¹)).smul (continuousAt_p1int_chart_inv c i))
    (by rw [p1int_chart_inv, smul_zero])

lemma p1intHit_centre (c : p1Conf3) : p1intHit c (p1Pt c 0, p1Pt c 2) = 0 := by
  rw [p1intHit]
  simp only [p1int_chart_inv, smul_zero, p1intSqInv_zero]
  exact p1intW_zero

lemma tendsto_p1intHit (c : p1Conf3) :
    Tendsto (p1intHit c) (𝓝 (p1Pt c 0, p1Pt c 2)) (𝓝 0) := by
  have h : ContinuousAt (p1intHit c) (p1Pt c 0, p1Pt c 2) :=
    continuous_p1intW.continuousAt.comp
      (ContinuousAt.prodMk
        (ContinuousAt.comp (x := (p1Pt c 0, p1Pt c 2)) (f := Prod.fst)
          (g := fun X => p1intSqInv (p1intRho⁻¹ • p1intφ 0 (p1MobInv c X)))
          (continuousAt_p1int_coord c 0) continuous_fst.continuousAt)
        (ContinuousAt.comp (x := (p1Pt c 0, p1Pt c 2)) (f := Prod.snd)
          (g := fun X => p1intSqInv (p1intRho⁻¹ • p1intφ 2 (p1MobInv c X)))
          (continuousAt_p1int_coord c 2) continuous_snd.continuousAt))
  have h' := h.tendsto
  rwa [p1intHit_centre] at h'

lemma p1int_eventually_chart (c : p1Conf3) (i : Fin 3) :
    ∀ᶠ X in 𝓝 (p1Pt c i), p1MobInv c X ∈ (p1intφ i).source ∧
      ‖p1intφ i (p1MobInv c X)‖ < p1intRho := by
  have h1 : ∀ᶠ X in 𝓝 (p1Pt c i), p1MobInv c X ∈ (p1intφ i).source := by
    have hc := (contMDiff_p1MobInv_left c).continuous.continuousAt (x := p1Pt c i)
    have hs : (p1intφ i).source ∈ 𝓝 (p1MobInv c (p1Pt c i)) := by
      rw [p1MobInv_eval]; exact extChartAt_source_mem_nhds _
    exact hc.preimage_mem_nhds hs
  have h2 : ∀ᶠ X in 𝓝 (p1Pt c i), ‖p1intφ i (p1MobInv c X)‖ < p1intRho :=
    (continuous_norm.continuousAt.comp (continuousAt_p1int_chart_inv c i)).eventually_lt
      continuousAt_const (by
        simp only [Function.comp_apply, p1int_chart_inv, norm_zero]; exact p1intRho_pos)
  exact h1.and h2

/-- **`M_c(P₀(w)) = X` and `M_c(P₂(w)) = Y`** at `w = p1intHit c (X, Y)`, for `(X, Y)` near
`(c₀, c₂)`. -/
theorem p1intHit_spec (c : p1Conf3) :
    ∀ᶠ XY in 𝓝 (p1Pt c 0, p1Pt c 2), p1Mob c (p1intP0 (p1intHit c XY)) = XY.1 ∧
      p1Mob c (p1intP2 (p1intHit c XY)) = XY.2 := by
  have h0 := (continuous_fst.continuousAt (x := (p1Pt c 0, p1Pt c 2))).eventually
    (p1int_eventually_chart c 0)
  have h2 := (continuous_snd.continuousAt (x := (p1Pt c 0, p1Pt c 2))).eventually
    (p1int_eventually_chart c 2)
  filter_upwards [h0, h2] with XY ⟨ha, ha'⟩ ⟨hb, hb'⟩
  obtain ⟨e0, e2⟩ := p1intP_hit ha hb ha' hb'
  exact ⟨by rw [p1intHit, e0, p1Mob_p1MobInv], by rw [p1intHit, e2, p1Mob_p1MobInv]⟩

end Hit

/-! ## 7. The holomorphic objects over `a = 0` -/

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- **The map of the object at `(0, ζ_w)`**: `M_c ∘ exp_{u₀}(ζ_w) = M_{M_c(P(w))} ∘ u₀`. -/
theorem p1int_map0 (C : NTChart sphTree2 ntCentre2) (c : p1Conf3) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad C p1intFam) :
    p1NMap0 p1NLoc c (p1intζ w) = p1NCentreU (p1intQ c (p1intP w)) := by
  funext y
  change p1Mob c (p1NLoc.ex ⟨p1NFold y, p1intζ w y⟩) = p1Mob (p1intQ c (p1intP w)) (p1NFold y)
  rw [p1intζ_ex C hw, p1intQ_mob]
  rfl

/-- **The object at a point `(0, x)` of `N_{s,j}` with `η_x = ζ_w` is a holomorphic zero**, with
marked values `M_c(P₀(w))` at the main label and `M_c(P₂(w))` at the two ghost labels. -/
theorem p1int_zero_obj (NF : P1GBNFit D) (s : Fin 3) (j : Fin nN) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad NF.C p1intFam) (y : (p1g2Psi D (.N s j)).O) (ha : y.down.1.1 = 0)
    (hη : p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN y.down.1.2 = p1intζ w) :
    (⟨ULift.up (.N s j), y⟩ : (SA).Obj) ∈ ZS ∧
      p1cptNP s (EVc ⟨ULift.up (.N s j), y⟩) =
        (p1Mob (D.cN s j) (p1intP0 w), p1Mob (D.cN s j) (p1intP2 w),
          p1Mob (D.cN s j) (p1intP2 w)) := by
  have hU : p1NMap0 p1NLoc (D.cN s j) (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN y.down.1.2) =
      p1NCentreU (p1intQ (D.cN s j) (p1intP w)) := by
    rw [hη]; exact p1int_map0 NF.C (D.cN s j) hw
  have hdb : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj y)).dbar jStd = 0 := by
    rw [p1bz_obj_zero In h322 s j y ha]
    funext z
    have h := (p1cls_two_nf_hyps (p1intQ (D.cN s j) (p1intP w))).2.2.1 z
    rw [← hU] at h
    exact h
  refine ⟨(p1inp_zero_iff D In h322 N hT k' δ' _).2 (N.hz0 (.N s j) (by simp) _ hdb), ?_⟩
  have hv : ∀ i, (LB ⟨ULift.up (.N s j), y⟩).u ((LB ⟨ULift.up (.N s j), y⟩).dom.marked i) =
      p1NCentreU (p1intQ (D.cN s j) (p1intP w)) ((p1NDom0 s).marked i) := fun i =>
    (p1nfObj_ev s (D.hRN s j) y.down i).trans
      (congrFun hU _)
  have e : EVc ⟨ULift.up (.N s j), y⟩ =
      ((fun i => p1NCentreU (p1intQ (D.cN s j) (p1intP w)) ((p1NDom0 s).marked i)) 0,
        (fun i => p1NCentreU (p1intQ (D.cN s j) (p1intP w)) ((p1NDom0 s).marked i)) 1,
        (fun i => p1NCentreU (p1intQ (D.cN s j) (p1intP w)) ((p1NDom0 s).marked i)) 2) := by
    exact Prod.ext (hv 0) (Prod.ext (hv 1) (hv 2))
  rw [e]
  refine (p1cm_NP_triple s
    (fun i => p1NCentreU (p1intQ (D.cN s j) (p1intP w)) ((p1NDom0 s).marked i))).trans ?_
  rw [p1NDom0_marked_main, p1NDom0_marked_ghost0, p1NDom0_marked_ghost1, p1NCentreU_inl,
    p1NCentreU_inr, p1NCentreU_inr, p1Mob_eval, p1intQ_pt, p1intQ_pt]
  rfl

/-- **The values near `(c₀, c₂)` are reached by holomorphic zeros of `N_{s,j}` over `a = 0`**: for
every pair `(X, Y)` near `(c₀, c₂)`, `c = c_{s,j}`, there is a zero `(N_{s,j}, (0, x))` of the
model whose marked values are `X` at the main label and `Y` at the two ghost labels. -/
theorem p1int_N_local (NF : P1GBNFit D) (s : Fin 3) (j : Fin nN) :
    ∀ᶠ XY in 𝓝 (p1Pt (D.cN s j) 0, p1Pt (D.cN s j) 2),
      ∃ y : (p1g2Psi D (.N s j)).O, (⟨ULift.up (.N s j), y⟩ : (SA).Obj) ∈ ZS ∧
        y.down.1.1 = 0 ∧ p1cptNP s (EVc ⟨ULift.up (.N s j), y⟩) = (XY.1, XY.2, XY.2) := by
  filter_upwards [(tendsto_p1intHit (D.cN s j)).eventually (p1int_eventually_pt NF s j),
    p1intHit_spec (D.cN s j)] with XY ⟨hw, y, ha, hη⟩ ⟨e1, e2⟩
  obtain ⟨hz, hev⟩ := p1int_zero_obj D In h322 N hT k' δ' NF s j hw y ha hη
  exact ⟨y, hz, ha, by rw [hev, e1, e2]⟩

end Zero

end GWMemoir
