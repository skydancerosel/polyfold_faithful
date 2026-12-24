import SFT.Filler.OrbitFilledChart

/-!
# The contraction estimate for the filled Cauchy–Riemann operator at a neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions
3.1.7 and 3.1.11 (basic germs); *Applications of Polyfold Theory I*, §4.4–4.5, for a node.

Let `𝐟(v, k) = π̂_{a(v)} 𝐋(a(v), v, π_v(h₀ + k)) + G_v(h₀ + k)` be the filled operator (`SpliceFiller.fill`) at a smooth point `(0, h₀)`, `a(0) = 0`.

* `crPair m`: the pair of the Cauchy–Riemann operators on the two half-cylinders, on level `m`; `linPair` = `A₀`: its linearization at the broken curve `h₀`, an sc-operator with
  coefficients which do not depend on the parameter `v`.
* **`linFill`**: the family of sc-operators `𝓛_v = π̂_{a(v)} A₀ 𝒞_{a(v)} π_v + G_v`; `isScFam_linFill`: it is sc-smooth in `v`, `a = 0` included.
* **`fill_contraction`**: on every level `m`, for every `ε > 0`, near `(0, 0)`: `𝐟(v, k) - 𝐟(v, k') = 𝓛_v(k - k') + e` with `‖e‖_m ≤ ε ‖k - k'‖_m`.
* **`fill_contraction_orbit`**: the case of a periodic orbit, for the operator of `exists_orbitFilledChart` and `exists_dbarQChart`.

This is the part of the basic germ property which is local at the neck.  A disk pair has a boundary, so `𝓛_0` is not a Fredholm operator on the maps of the disk pair, and the statement contains
no parametrix: the parametrix of `𝓛_v` which is uniform in `v` is constructed for the necks in `SFT.Fredholm.LoopNeck`, and on a closed surface it is joined with a parametrix on the core.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Manifold
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev SFT.Fredholm GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

/-! ## 1. The estimate for operators between normed spaces -/

section Aux

variable {P E X Y Y' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- A family of operators `T_v` for which `(v, x) ↦ T_v x` is continuous is bounded near `v = 0`. -/
lemma exists_uniform_bound {B : Set P} (hB : B ∈ 𝓝 (0 : P)) {T : P → E →L[ℝ] X} (hT : ContinuousOn (fun q : P × E => T q.1 q.2) (B ×ˢ univ)) :
    ∃ C > 0, ∃ r > 0, ∀ v, ‖v‖ < r → ∀ x, ‖T v x‖ ≤ C * ‖x‖ := by
  have h1 : ContinuousAt (fun q : P × E => T q.1 q.2) (0, 0) := hT.continuousAt (prod_mem_nhds hB univ_mem)
  have h2 : ∀ᶠ q : P × E in 𝓝 (0, 0), ‖T q.1 q.2‖ < 1 := by
    refine h1.norm.eventually (gt_mem_nhds ?_)
    simp
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨1 / (r / 2), by positivity, r, hr, fun v hv x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h4 := h3 (y := (v, (r / 2 / ‖x‖) • x)) (by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx'.ne']
    exact max_lt hv (half_lt_self hr))
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_one hx'] at h4
  rw [one_div_mul_eq_div, le_div_iff₀ (half_pos hr), mul_comm]
  exact h4.le

/-- **The contraction estimate**: `ρ_v F(v, T_v(h + k)) - ρ_v F(v, T_v(h + k')) = ρ_v DF(0, T_0 h)(0, T_v(k - k')) + O(ε ‖k - k'‖)`, near `(0, 0)`. -/
theorem contraction_aux {F : P × X → Y} (hF : ContDiff ℝ ∞ F) {B : Set P} (hB : B ∈ 𝓝 (0 : P)) {T : P → E →L[ℝ] X}
    (hT : ContinuousOn (fun q : P × E => T q.1 q.2) (B ×ˢ univ)) {ρ : P → Y →L[ℝ] Y'} (hρ : ContinuousOn (fun q : P × Y => ρ q.1 q.2) (B ×ˢ univ)) (h : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ v, ‖v‖ < r → ∀ k k' : E, ‖k‖ < r → ‖k'‖ < r →
      ‖ρ v (F (v, T v (h + k))) - ρ v (F (v, T v (h + k'))) - ρ v (fderiv ℝ F (0, T 0 h) (0, T v (k - k')))‖ ≤ ε * ‖k - k'‖ := by
  obtain ⟨C, hC, r₁, hr₁, h1⟩ := exists_uniform_bound hB hT
  obtain ⟨C', hC', r₂, hr₂, h2⟩ := exists_uniform_bound hB hρ
  set η := ε / (C' * C)
  have hη : 0 < η := by positivity
  have h3 : ContinuousAt (fun q : P × E => fderiv ℝ F (q.1, T q.1 (h + q.2))) (0, 0) := by
    have g1 : ContinuousAt (fun q : P × E => T q.1 q.2) (0, h + 0) := hT.continuousAt (prod_mem_nhds hB univ_mem)
    have g2 : ContinuousAt (fun q : P × E => (q.1, h + q.2)) (0, 0) := by fun_prop
    have g3 : ContinuousAt (fun q : P × E => T q.1 (h + q.2)) (0, 0) := ContinuousAt.comp (f := fun q : P × E => (q.1, h + q.2)) (x := (0, 0)) g1 g2
    exact ((hF.continuous_fderiv (by simp)).continuousAt).comp (continuousAt_fst.prodMk g3)
  have h4 : ∀ᶠ q : P × E in 𝓝 (0, 0), ‖fderiv ℝ F (q.1, T q.1 (h + q.2)) - fderiv ℝ F (0, T 0 h)‖ < η := by
    have g := (h3.sub_const (fderiv ℝ F (0, T 0 h))).norm.eventually (gt_mem_nhds (a := η) (by simpa using hη))
    exact g
  obtain ⟨r₃, hr₃, h5⟩ := Metric.eventually_nhds_iff.1 h4
  refine ⟨min (min r₁ r₂) r₃, lt_min (lt_min hr₁ hr₂) hr₃, fun v hv k k' hk hk' => ?_⟩
  have hv1 := hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv2 := hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hv3 := hv.trans_le (min_le_right _ _)
  set A := fderiv ℝ F (0, T 0 h)
  let ι : E →L[ℝ] P × X := (ContinuousLinearMap.inr ℝ P X).comp (T v)
  have hι : ‖ι‖ ≤ C := ι.opNorm_le_bound hC.le fun x => by
    change ‖((0 : P), T v x)‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact h1 v hv1 x
  have hd : ∀ y : E, HasFDerivAt (fun y => F (v, T v (h + y)) - A (ι y)) ((fderiv ℝ F (v, T v (h + y)) - A).comp ι) y := fun y => by
    have g1 : HasFDerivAt (fun y : E => ((v, T v (h + y)) : P × X)) ι y :=
      (hasFDerivAt_const v y).prodMk ((T v).hasFDerivAt.comp y ((hasFDerivAt_id y).const_add h))
    exact ((hF.differentiable (by simp) _).hasFDerivAt.comp y g1).sub ((A.comp ι).hasFDerivAt)
  have hc := (convex_ball (0 : E) r₃).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := η * C) (fun y _ => (hd y).hasFDerivWithinAt) (fun y hy => ?_)
    (mem_ball_zero_iff.2 (hk'.trans_le (min_le_right _ _))) (mem_ball_zero_iff.2 (hk.trans_le (min_le_right _ _)))
  · have e : ρ v (F (v, T v (h + k))) - ρ v (F (v, T v (h + k'))) - ρ v (A (0, T v (k - k'))) =
        ρ v (F (v, T v (h + k)) - A (ι k) - (F (v, T v (h + k')) - A (ι k'))) := by
      have g : A ((0 : P), T v (k - k')) = A (ι k) - A (ι k') := by rw [← map_sub, ← map_sub]; rfl
      rw [g]; simp only [map_sub]; abel
    rw [e]
    refine (h2 v hv2 _).trans ((mul_le_mul_of_nonneg_left hc hC'.le).trans (le_of_eq ?_))
    simp only [η]; field_simp
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ hι (norm_nonneg _) hη.le)
    refine (h5 (y := (v, y)) ?_).le
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt hv3 (mem_ball_zero_iff.1 hy)

end Aux

/-! ## 2. The filled Cauchy–Riemann operator -/

section Neck

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The pair of the Cauchy–Riemann operators on the two half-cylinders**, on level `m`. -/
def crPair (m : ℕ) (x : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  (Dx.crLvl (dpP hℓ δ h0.le hmono) m (x.1, x.2.1), Dy.crLvl (dpN hℓ δ h0.le hmono) m (x.1, x.2.2))

/-- `𝐋(a, p, h) = crPair(p, 𝒞_a h)`. -/
lemma crGlue_eq_crPair (a : ℂ) (m : ℕ) (p : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    crGlue hℓ δ h0.le hmono hβ Dx Dy a m (p, h) = crPair Dx Dy hℓ δ h0 hmono m (p, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) a m h) := rfl

lemma contDiff_crPair (m : ℕ) : ContDiff ℝ ∞ (crPair Dx Dy hℓ δ h0 hmono m) := by
  have e : crPair Dx Dy hℓ δ h0 hmono m = crGlue hℓ δ h0.le hmono isCutoff_stdCutoff Dx Dy 0 m := funext fun x =>
    (crGlue_zero hℓ δ h0.le hmono isCutoff_stdCutoff Dx Dy m x.1 x.2).symm
  rw [e]; exact contDiff_crGlue hℓ δ h0.le hmono isCutoff_stdCutoff Dx Dy 0 m

lemma toBase_crPair (m : ℕ) (p : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    (pairSc ℓ δ h0.le hmono (Option ι)).toBase m (crPair Dx Dy hℓ δ h0 hmono m (p, h)) =
      crPair Dx Dy hℓ δ h0 hmono 0 (p, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m h) := by
  refine (ScBanach.prod_toBase _ _ m _).trans (Eq.trans ?_ (congrArg (fun k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0 => crPair Dx Dy hℓ δ h0 hmono 0 (p, k))
    (ScBanach.prod_toBase _ _ m h).symm))
  exact Prod.ext (Dx.toBase_crLvl' (dpP hℓ δ h0.le hmono) m p h.1) (Dy.toBase_crLvl' (dpN hℓ δ h0.le hmono) m p h.2)

lemma incl_crPair (m : ℕ) (p : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (m + 1)) :
    (pairSc ℓ δ h0.le hmono (Option ι)).incl m (crPair Dx Dy hℓ δ h0 hmono (m + 1) (p, h)) =
      crPair Dx Dy hℓ δ h0 hmono m (p, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).incl m h) := by
  refine (pairSc ℓ δ h0.le hmono (Option ι)).toBase_injective m ?_
  rw [toBase_crPair, ← ScScale.toBase_succ, ← ScScale.toBase_succ, toBase_crPair]

variable {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

/-- **The linearization `A₀` of the pair of operators at the broken curve `h₀`**, for `v = 0`, as an sc-operator. -/
def linPair : ScOperator (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι)) where
  lvl m := (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (0, (hh m).choose)).comp (ContinuousLinearMap.inr ℝ P _)
  incl_comm m x := by
    have e : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).incl m (hh (m + 1)).choose = (hh m).choose := (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase_injective m (by
      rw [← ScScale.toBase_succ, (hh (m + 1)).choose_spec, (hh m).choose_spec])
    have g1 := ((pairSc ℓ δ h0.le hmono (Option ι)).incl m).hasFDerivAt.comp ((0 : P), (hh (m + 1)).choose)
      ((contDiff_crPair Dx Dy hℓ δ h0 hmono (m + 1)).differentiable (by simp) _).hasFDerivAt
    have g2 := ((contDiff_crPair Dx Dy hℓ δ h0 hmono m).differentiable (by simp) ((0 : P), (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).incl m (hh (m + 1)).choose)).hasFDerivAt.comp ((0 : P), (hh (m + 1)).choose)
      (hasFDerivAt_fst.prodMk (((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).incl m).hasFDerivAt.comp ((0 : P), (hh (m + 1)).choose) hasFDerivAt_snd))
    have g3 : (pairSc ℓ δ h0.le hmono (Option ι)).incl m ∘ crPair Dx Dy hℓ δ h0 hmono (m + 1) =
        crPair Dx Dy hℓ δ h0 hmono m ∘ fun x : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (m + 1) => (x.1, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).incl m x.2) := funext fun x => incl_crPair Dx Dy hℓ δ h0 hmono m x.1 x.2
    rw [g3] at g1
    have g4 := congrArg (fun L : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (m + 1) →L[ℝ] _ => L (0, x)) (g1.unique g2)
    rw [e] at g4
    exact g4

/-- **The family of the linear filled operators** `𝓛_v = π̂_{a(v)} A₀ 𝒞_{a(v)} π_v + G_v`. -/
def linFill (v : P) : ScOperator (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι)) :=
  (rhoOp ℓ δ h0.le hmono hβ (N.a v)).comp ((linPair Dx Dy hℓ δ h0 hmono hh).comp
    ((gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v)).comp (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v))) + N.fillOp hℓ δ h0.le hmono hβ v

lemma isScFam_cutProj (n : ℕ) : IsScFam n P (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) N.D
    fun v => (gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v)).comp (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v) :=
  IsScFam.comp N.isOpen_D (N.isScFam_a (quarter_le_stepRad (by norm_num)) (isScFam_gluCut hβ n)) (N.isScFam_projOp _ hβ h0 n)

/-- **`v ↦ 𝓛_v` is sc-smooth**, `a = 0` included. -/
theorem isScFam_linFill (n : ℕ) : IsScFam n P (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι)) N.D (linFill N Dx Dy hℓ δ h0 hmono hβ hh) :=
  (IsScFam.comp N.isOpen_D (N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono hβ n))
    (IsScFam.comp N.isOpen_D (isScFam_const n _ _) (isScFam_cutProj N hℓ δ h0 hmono hβ n))).add (N.isScFam_fillOp hℓ hβ h0 n)

/-- At `v = 0`: `𝓛_0 = A₀ + G_0`. -/
lemma linFill_zero (ha : N.a 0 = 0) (m : ℕ) (k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 m k = linPair Dx Dy hℓ δ h0 hmono hh m k + N.fillOp hℓ δ h0.le hmono hβ 0 m k := by
  change rhoOp ℓ δ h0.le hmono hβ (N.a 0) m (linPair Dx Dy hℓ δ h0 hmono hh m (gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a 0) m
    (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ 0 m k))) + _ = _
  rw [N.projOp_of_zero _ hβ ha, ha, gluCut_zero, rhoOp_zero]; rfl

/-- **The contraction estimate for the filled Cauchy–Riemann operator.**  Let `h₀` be smooth, `a(0) = 0`, `0 ∈ D`.  On every level `m` and for every `ε > 0` there is an `r > 0` such that for
`‖v‖ < r` and `k, k' ∈ H^{ℓ+1+m,δ_m}` with norms less than `r`: `𝐟(v, k) - 𝐟(v, k') = 𝓛_v(k - k') + e`, `‖e‖_m ≤ ε ‖k - k'‖_m`.  `𝓛` does not depend on `m`, `ε` and `r`. -/
theorem fill_contraction (hF : ∀ p ∈ N.D ∩ N.C, N.a p ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ p) (h1 : (0 : P) ∈ N.D) (ha : N.a 0 = 0) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ v, ‖v‖ < r → ∀ k k' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m, ‖k‖ < r → ‖k'‖ < r → ∃ e : (pairSc ℓ δ h0.le hmono (Option ι)) m, ‖e‖ ≤ ε * ‖k - k'‖ ∧
      (N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀ (v, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k) -
        (N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀ (v, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k') =
      linFill N Dx Dy hℓ δ h0 hmono hβ hh v 0 ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m (k - k')) + (pairSc ℓ δ h0.le hmono (Option ι)).toBase m e := by
  let X := pairSc (ℓ + 1) δ h0.le hmono (Option ι)
  let Y := pairSc ℓ δ h0.le hmono (Option ι)
  let T : P → ScOperator X X := fun v => (gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v)).comp (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v)
  let ρ : P → ScOperator Y Y := fun v => rhoOp ℓ δ h0.le hmono hβ (N.a v)
  have hT := (isScFam_cutProj N hℓ δ h0 hmono hβ 0).famC m
  have hρ := (N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ 0)).famC m
  obtain ⟨r, hr, h2⟩ := contraction_aux (contDiff_crPair Dx Dy hℓ δ h0 hmono m) (N.isOpen_D.mem_nhds h1) (T := fun v => T v m) hT (ρ := fun v => ρ v m) hρ (hh m).choose hε
  refine ⟨r, hr, fun v hv k k' hk hk' => ⟨_, h2 v hv k k' hk hk', ?_⟩⟩
  have hT0 : T 0 m (hh m).choose = (hh m).choose := by
    change gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a 0) m (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ 0 m _) = _
    rw [N.projOp_of_zero _ hβ ha, ha, gluCut_zero]
  have key : ∀ j : X m, (N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀ (v, X.toBase m j) =
      Y.toBase m (ρ v m (crPair Dx Dy hℓ δ h0 hmono m (v, T v m ((hh m).choose + j))) + N.fillOp hℓ δ h0.le hmono hβ v m ((hh m).choose + j)) := fun j => by
    have g1 : h₀ + X.toBase m j = X.toBase m ((hh m).choose + j) := by rw [map_add, (hh m).choose_spec]
    rw [map_add, (ρ v).toBase_comm, toBase_crPair, (T v).toBase_comm, (N.fillOp hℓ δ h0.le hmono hβ v).toBase_comm, ← g1]
    rfl
  have hL : linFill N Dx Dy hℓ δ h0 hmono hβ hh v m (k - k') = ρ v m (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (0, T 0 m (hh m).choose) (0, T v m (k - k'))) +
      N.fillOp hℓ δ h0.le hmono hβ v m (k - k') := by rw [hT0]; rfl
  rw [key, key, ← (linFill N Dx Dy hℓ δ h0 hmono hβ hh v).toBase_comm, hL, ← map_sub, ← map_add]
  refine congrArg _ ?_
  simp only [map_add, map_sub]
  abel

end Neck

/-! ## 3. The case of a periodic orbit -/

section Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q}

variable (P) in
/-- **The linear filled operators `𝓛_v` at a periodic orbit**, `v = (r, p)`, in the coordinates of `exists_orbitFilledChart`. -/
def orbLinFill (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) {δ : ℕ → ℝ}
    (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) (p₀ : Par4) {h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0}
    (hh : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m)) (v : ℝ × Par4) :
    ScOperator (pairSc 3 δ h0.le hmono (Option (Fin n))) (pairSc 2 δ h0.le hmono (Option (Fin n))) :=
  linFill (ℓ := 2) (c.neck γ.2 hA (k_ne_zero P) P.T p₀) (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) le_rfl δ h0 hmono hβ hh v

-- The comparison of the two forms of the statement takes about 8 seconds.
set_option maxHeartbeats 800000 in
/-- **The contraction estimate at a periodic orbit**, for the filled operator `S.fill (orbCR …) h₀` of `exists_orbitFilledChart` and `exists_dbarQChart`, at every smooth `h₀`, for every orbit,
every covering number and all weights. -/
theorem fill_contraction_orbit (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) {δ : ℕ → ℝ}
    (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) (p₀ : Par4)
    (hF : ∀ v ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D ∩ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).C, (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a v ≠ 0 →
      (c.neck γ.2 hA (k_ne_zero P) P.T p₀).IsoAt (ℓ := 2) le_rfl δ h0.le hmono hβ v)
    {h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0} (hh : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m)) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ v : ℝ × Par4, ‖v‖ < r → ∀ k k' : (pairSc 3 δ h0.le hmono (Option (Fin n))) m, ‖k‖ < r → ‖k'‖ < r →
      ∃ e : (pairSc 2 δ h0.le hmono (Option (Fin n))) m, ‖e‖ ≤ ε * ‖k - k'‖ ∧
        ((c.neck γ.2 hA (k_ne_zero P) P.T p₀).spliceFiller (ℓ := 2) le_rfl δ h0 hmono hβ hF).fill (orbCR P c h0 hmono hA p₀ hβ) h₀
            (v, (pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m k) -
          ((c.neck γ.2 hA (k_ne_zero P) P.T p₀).spliceFiller (ℓ := 2) le_rfl δ h0 hmono hβ hF).fill (orbCR P c h0 hmono hA p₀ hβ) h₀
            (v, (pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m k') =
        orbLinFill P c hA h0 hmono hβ p₀ hh v 0 ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m (k - k')) + (pairSc 2 δ h0.le hmono (Option (Fin n))).toBase m e := by
  have h1 : (0 : ℝ × Par4) ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D := (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1
  have h2 : (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a 0 = 0 := coreGl_zero P.T (p₀ + 0)
  have h3 := fill_contraction (ℓ := 2) (c.neck γ.2 hA (k_ne_zero P) P.T p₀) (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) le_rfl δ h0 hmono hβ hh hF
    h1 h2 m hε
  obtain ⟨r, hr, h4⟩ := h3
  refine ⟨r, hr, fun v hv k k' hk hk' => ?_⟩
  obtain ⟨e, he, h5⟩ := h4 v hv k k' hk hk'
  refine ⟨e, he, ?_⟩
  exact h5

end Orbit

end SFT.Filler
