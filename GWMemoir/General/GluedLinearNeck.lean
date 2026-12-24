import GWMemoir.General.GluedLinearStrip
import GWMemoir.General.TotalGluing

/-!
# The filled operator on the necks and its parametrix

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–§4.5: the equations (4.4)
on the neck of a nodal pair, linearized.  A section near the pair is given by two functions `h_x`,
`h_y` of the cylinder coordinates at the two points; with `β_a = β(s - R/2)`,
```
  ⊕ h = β_a h_x(s, t) + (1 - β_a) h_y(R - s, ϑ - t),
  ⊖ h = β_a (h_y(R - s, ϑ - t) - M) - (1 - β_a) (h_x(s, t) - M),   M the mean of ⊕ h at s = R/2,
```
and the filled operator `ξ = 𝒯 h` is given by `⊕̂ ξ = L (⊕ h)`, `⊖̂ ξ = (∂_s + J ∂_t) ⊖ h`, where
`L = Φ ∘ ½ (∂_s + J ∂_t) ∘ Φ⁻¹ + B Φ⁻¹` with matrices `Φ` which converge and `B` which decays
exponentially along the neck.  This file contains the algebra; the bounds, which do not depend on `R`, are
in `GWMemoir.General.GluedLinearNeckBound`.

The two ends are treated together: the index set `ι` of the families carries an involution `inv`
which exchanges the two points of a pair.

* `dbarSol J G`: the solution of `½ (∂_s h + J ∂_t h) = G` with `h → 0` for `s → ∞`, with its
  constant; `UniCyl.dbarSol`: uniform bounds.
* `NeckData E ι`: the data `J, β, R, ϑ, Φ, Ψ = Φ⁻¹, B`.
* `NeckData.op`: the filled operator; `NeckData.par`: its parametrix, given by the solutions
  `W` of `½ (∂_s + J ∂_t) W = β_a Φ⁻¹ ⊕̂ ξ` at the two ends and the solution of
  `(∂_s + J ∂_t) P = ⊖̂ ξ` with antipodal constants, centred in the middle of the neck.
* `NeckData.glu_ant`, `NeckData.gluF_antF`, `NeckData.glu_of`, `NeckData.gluF_of`: the total
  gluing and its inverse, on the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real NNReal ENNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (stdCutoff isCutoff_stdCutoff IsCutoff βa F3 F4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {k : ℕ} {δ δ' : ℝ}

/-! ## 1. The solution operator -/

/-- `x = (c, h)` solves `½ (∂_s h + J ∂_t h) = G` in one of the classes of Proposition 4.15. -/
def IsDbarSol (J : E →L[ℝ] E) (G : ℝ × ℝ → E) (x : E × (ℝ × ℝ → E)) : Prop :=
  ∃ δ, 0 < δ ∧ δ < 2 * π ∧ AsymClass 3 δ x.1 x.2 ∧ ∀ p, dbarC J x.2 p = G p

lemma IsDbarSol.unique {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) {G : ℝ × ℝ → E}
    {x y : E × (ℝ × ℝ → E)} (hx : IsDbarSol J G x) (hy : IsDbarSol J G y) : x = y := by
  obtain ⟨δ, h0, h1, h2, h3⟩ := hx
  obtain ⟨δ', h0', h1', h2', h3'⟩ := hy
  have h := solution_unique hJ (lt_min h0 h0') ((min_le_left _ _).trans_lt h1)
    (h2.mono le_rfl (lt_min h0 h0').le (min_le_left _ _))
    (h2'.mono le_rfl (lt_min h0 h0').le (min_le_right _ _)) fun p => (h3 p).trans (h3' p).symm
  exact Prod.ext h.2 h.1

open Classical in
/-- **The solution** `(c, h)` of `½ (∂_s h + J ∂_t h) = G` with `h → 0` for `s → ∞` and
`h → -2c` for `s → -∞`; `0` if there is none. -/
def dbarSol (J : E →L[ℝ] E) (G : ℝ × ℝ → E) : E × (ℝ × ℝ → E) :=
  if h : ∃ x, IsDbarSol J G x then h.choose else 0

lemma IsDbarSol.eq {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) {G : ℝ × ℝ → E}
    {x : E × (ℝ × ℝ → E)} (hx : IsDbarSol J G x) : dbarSol J G = x := by
  have h : ∃ x, IsDbarSol J G x := ⟨x, hx⟩
  rw [dbarSol, dif_pos h]
  exact h.choose_spec.unique hJ hx

lemma dbarSol_spec {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) (h0 : 0 < δ) (h1 : δ < 2 * π)
    (hk : 2 ≤ k) {G : ℝ × ℝ → E} (hG : CylClass k δ G) :
    AsymClass (k + 1) δ (dbarSol J G).1 (dbarSol J G).2 ∧ IsDbarSol J G (dbarSol J G) := by
  obtain ⟨c, h, hh, he⟩ := exists_solution hJ h0 h1 hk hG
  have hs : IsDbarSol J G (c, h) := ⟨δ, h0, h1, hh.mono (by omega) h0.le le_rfl, he⟩
  rw [hs.eq hJ]
  exact ⟨hh, hs⟩

/-- **Uniform bounds of the solutions.** -/
theorem UniCyl.dbarSol {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) (h0 : 0 < δ) (h1 : δ < 2 * π)
    (hk : 2 ≤ k) {G : ι → ℝ × ℝ → E} (hG : UniCyl k δ G) :
    (∃ C, ∀ i, ‖(dbarSol J (G i)).1‖ ≤ C) ∧
      UniCyl (k + 1) δ fun i p => (General.dbarSol J (G i)).2 p +
        (2 * stdCutoff p.1) • (General.dbarSol J (G i)).1 :=
  hG.of_dbar hJ h0 h1 hk (fun i => (dbarSol_spec hJ h0 h1 hk (hG.member i)).1) fun i p =>
    (dbarSol_spec hJ h0 h1 hk (hG.member i)).2.choose_spec.2.2.2 p

lemma dbarSol_zero {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) :
    dbarSol J (fun _ => (0 : E)) = 0 :=
  IsDbarSol.eq hJ ⟨1, one_pos, by linarith [Real.pi_gt_three], by
    simpa [AsymClass] using CylClass.zero (V := E) (k := 3) zero_le_one, fun p => by
      simp [dbarC]⟩

lemma IsDbarSol.add {J : E →L[ℝ] E} {G G' : ℝ × ℝ → E} {x y : E × (ℝ × ℝ → E)}
    (hx : IsDbarSol J G x) (hy : IsDbarSol J G' y) :
    IsDbarSol J (fun p => G p + G' p) (x + y) := by
  obtain ⟨δ, h0, h1, h2, h3⟩ := hx
  obtain ⟨δ', h0', h1', h2', h3'⟩ := hy
  have a := h2.mono le_rfl (lt_min h0 h0').le (min_le_left δ δ')
  have b := h2'.mono le_rfl (lt_min h0 h0').le (min_le_right δ δ')
  refine ⟨min δ δ', lt_min h0 h0', (min_le_left _ _).trans_lt h1, ?_, fun p => ?_⟩
  · have := CylClass.add a b
    have e : (fun p => x.2 p + (2 * stdCutoff p.1) • x.1 + (y.2 p + (2 * stdCutoff p.1) • y.1)) =
        fun p => (x + y).2 p + (2 * stdCutoff p.1) • (x + y).1 := by
      funext p; simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, smul_add]; abel
    rw [e] at this
    exact this
  · have d1 := (a.contDiff_one le_rfl).differentiable (by simp) p
    have d2 := (b.contDiff_one le_rfl).differentiable (by simp) p
    change _ = G p + G' p
    rw [← h3, ← h3']
    simp only [dbarC, Prod.snd_add]
    rw [show (x.2 + y.2) = fun q => x.2 q + y.2 q from rfl, fderiv_fun_add d1 d2]
    simp only [add_apply, map_add]
    module

lemma IsDbarSol.smul {J : E →L[ℝ] E} {G : ℝ × ℝ → E} {x : E × (ℝ × ℝ → E)} (c : ℝ)
    (hx : IsDbarSol J G x) : IsDbarSol J (fun p => c • G p) (c • x) := by
  obtain ⟨δ, h0, h1, h2, h3⟩ := hx
  refine ⟨δ, h0, h1, ?_, fun p => ?_⟩
  · have := CylClass.const_smul c h2
    have e : (fun p => c • (x.2 p + (2 * stdCutoff p.1) • x.1)) =
        fun p => (c • x).2 p + (2 * stdCutoff p.1) • (c • x).1 := by
      funext p; simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply]; module
    rw [e] at this
    exact this
  · have d1 := (h2.contDiff_one le_rfl).differentiable (by simp) p
    change _ = c • G p
    rw [← h3]
    simp only [dbarC, Prod.smul_snd]
    rw [show (c • x.2) = fun q => c • x.2 q from rfl, fderiv_fun_const_smul d1]
    simp only [smul_apply, map_smul]
    module

/-! ### The operator and the symmetries of the cylinder -/

lemma dbarC_reflect (J : E →L[ℝ] E) (h : ℝ × ℝ → E) (c p : ℝ × ℝ) :
    dbarC J (fun q => h (c - q)) p = -dbarC J h (c - p) := by
  have h2 : ∀ v, fderiv ℝ (fun q => h (c - q)) p v = -fderiv ℝ h (c - p) v := fun v => by
    have e : (fun q => h (c - q)) = (fun r => h (c + r)) ∘
        (ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)) := funext fun q => by simp [sub_eq_add_neg]
    rw [e, ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_left]
    simp [sub_eq_add_neg]
  simp only [dbarC, h2, map_neg]
  module

lemma dbarC_shift (J : E →L[ℝ] E) (h : ℝ × ℝ → E) (c p : ℝ × ℝ) :
    dbarC J (fun q => h (q + c)) p = dbarC J h (p + c) := by
  simp only [dbarC, fderiv_comp_add_right]

lemma dbarC_add {J : E →L[ℝ] E} {h h' : ℝ × ℝ → E} {p : ℝ × ℝ} (d : DifferentiableAt ℝ h p)
    (d' : DifferentiableAt ℝ h' p) :
    dbarC J (fun q => h q + h' q) p = dbarC J h p + dbarC J h' p := by
  simp only [dbarC]
  rw [fderiv_fun_add d d']
  simp only [add_apply, map_add]
  module

lemma dbarC_const_smul {J : E →L[ℝ] E} {h : ℝ × ℝ → E} (c : ℝ) (p : ℝ × ℝ) :
    dbarC J (fun q => c • h q) p = c • dbarC J h p := by
  simp only [dbarC]
  rw [show (fun q => c • h q) = c • h from rfl, fderiv_const_smul_field]
  simp only [smul_apply, Pi.smul_apply, map_smul]
  module

lemma dbarC_sub {J : E →L[ℝ] E} {h h' : ℝ × ℝ → E} {p : ℝ × ℝ} (d : DifferentiableAt ℝ h p)
    (d' : DifferentiableAt ℝ h' p) :
    dbarC J (fun q => h q - h' q) p = dbarC J h p - dbarC J h' p := by
  simp only [dbarC]
  rw [fderiv_fun_sub d d']
  simp only [sub_apply, map_sub]
  module

lemma dbarC_add_const {J : E →L[ℝ] E} {h : ℝ × ℝ → E} (c : E) (p : ℝ × ℝ) :
    dbarC J (fun q => h q + c) p = dbarC J h p := by
  simp only [dbarC, fderiv_add_const]

lemma dbarC_congr {J : E →L[ℝ] E} {h h' : ℝ × ℝ → E} {p : ℝ × ℝ} (e : h =ᶠ[𝓝 p] h') :
    dbarC J h p = dbarC J h' p := by simp only [dbarC, e.fderiv_eq]

/-! ## 2. The data -/

variable (ι E) in
/-- **A family of necks**: lengths `R ≥ 8` and twists `ϑ`, a constant complex structure `J`, a
cut-off function `β`, matrices `Φ`, `Ψ = Φ⁻¹` and `B`; the involution `inv` exchanges the two ends,
that is `(s, t)` and `(R - s, ϑ - t)`. -/
structure NeckData where
  /-- The complex structure at the node. -/
  J : E →L[ℝ] E
  J_sq : ∀ v, J (J v) = -v
  /-- The cut-off function (2.1). -/
  β : ℝ → ℝ
  isCutoff : IsCutoff β
  /-- The exchange of the two ends. -/
  inv : ι → ι
  inv_inv : ∀ i, inv (inv i) = i
  /-- The length. -/
  R : ι → ℝ
  /-- The twist. -/
  ϑ : ι → ℝ
  R_le : ∀ i, 8 ≤ R i
  R_inv : ∀ i, R (inv i) = R i
  ϑ_inv : ∀ i, ϑ (inv i) = ϑ i
  /-- The gauge transformation. -/
  Φ : ι → ℝ × ℝ → E →L[ℝ] E
  /-- The inverse of the gauge transformation. -/
  Ψ : ι → ℝ × ℝ → E →L[ℝ] E
  /-- The term of order zero. -/
  B : ι → ℝ × ℝ → E →L[ℝ] E
  Φ_Ψ : ∀ i x v, Φ i x (Ψ i x v) = v
  Ψ_Φ : ∀ i x v, Ψ i x (Φ i x v) = v
  /-- The rate of convergence of the coefficients at the ends. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  /-- The limit of the gauge transformation in the middle of long necks. -/
  A : ι → E →L[ℝ] E
  A_le : ∃ C, ∀ i, ‖A i‖ ≤ C
  smooth_Φ : UniSmooth (neckWt ρ R) fun i x => Φ i x - A i
  smooth_Ψ : UniSmooth (fun _ _ => 1) Ψ
  smooth_B : UniSmooth (neckWt ρ R) B
  Φ_refl : ∀ i x, Φ (inv i) ((R i, ϑ i) - x) = Φ i x
  Ψ_refl : ∀ i x, Ψ (inv i) ((R i, ϑ i) - x) = Ψ i x
  B_refl : ∀ i x, B (inv i) ((R i, ϑ i) - x) = -B i x

namespace NeckData

variable (D : NeckData E ι)

/-- The point `(R, ϑ)`. -/
def c (i : ι) : ℝ × ℝ := (D.R i, D.ϑ i)

/-- The middle `(R/2, ϑ/2)`. -/
def c₂ (i : ι) : ℝ × ℝ := (D.R i / 2, D.ϑ i / 2)

/-- The function `β_a`. -/
def b (i : ι) (x : ℝ × ℝ) : ℝ := βa D.β (D.R i) x.1

/-- The function at the other end, in the coordinates of the first one. -/
def rf (h : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x => h (D.inv i) (D.c i - x)

/-- `⊕ h`. -/
def glu (h : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  D.b i x • h i x + (1 - D.b i x) • D.rf h i x

/-- `⊖ h`, with the mean value `M`. -/
def ant (M : ι → E) (h : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  D.b i x • (D.rf h i x - M i) - (1 - D.b i x) • (h i x - M i)

/-- The mean value in the middle of the neck. -/
def mean (q : ι → ℝ × ℝ → E) (i : ι) : E := ∫ t in Ioc (0 : ℝ) 1, q i (D.R i / 2, t)

/-- `⊕̂ ξ`, for forms given by their values on `∂_s`. -/
def gluF (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  D.b i x • ξ i x - (1 - D.b i x) • D.rf ξ i x

/-- `⊖̂ ξ`. -/
def antF (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  -(D.b i x • D.rf ξ i x) - (1 - D.b i x) • ξ i x

/-- **The operator `L = Φ ∘ ½ (∂_s + J ∂_t) ∘ Ψ + B Ψ`.** -/
def lin (q : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  D.Φ i x (dbarC D.J (fun y => D.Ψ i y (q i y)) x) + D.B i x (D.Ψ i x (q i x))

/-- **The filled operator on the necks**: `⊕̂ (𝒯 h) = L (⊕ h)`, `⊖̂ (𝒯 h) = (∂_s + J ∂_t) ⊖ h`. -/
def op (h : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  F3 (D.b i x) • D.lin (D.glu h) i x -
    F4 (D.b i x) • ((2 : ℝ) • dbarC D.J (D.ant (D.mean (D.glu h)) h i) x)

/-- The solution at one end. -/
def W (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i =>
  (dbarSol D.J fun x => D.b i x • D.Ψ i x (D.gluF ξ i x)).2

/-- The sum of the solutions at the two ends. -/
def w (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x => D.W ξ i x + D.rf (D.W ξ) i x

/-- `⊕` of the parametrix. -/
def q (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x => D.Φ i x (D.w ξ i x)

/-- The solution for the anti-glued part, centred in the middle of the neck. -/
def antSol (ξ : ι → ℝ × ℝ → E) (i : ι) : E × (ℝ × ℝ → E) :=
  dbarSol D.J fun y => (1 / 2 : ℝ) • D.antF ξ i (y + D.c₂ i)

/-- `⊖` of the parametrix. -/
def P (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  (D.antSol ξ i).2 (x - D.c₂ i) + (D.antSol ξ i).1

/-- **The parametrix on the necks.** -/
def par (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  D.mean (D.q ξ) i + F3 (D.b i x) • (D.q ξ i x - D.mean (D.q ξ) i) - F4 (D.b i x) • D.P ξ i x

/-- The value of the parametrix at the node. -/
def parC (ξ : ι → ℝ × ℝ → E) (i : ι) : E := D.mean (D.q ξ) i - (D.antSol ξ i).1

/-! ## 3. Algebra -/

variable {D}

lemma c_inv (i : ι) : D.c (D.inv i) = D.c i := by rw [c, c, D.R_inv, D.ϑ_inv]

lemma c₂_inv (i : ι) : D.c₂ (D.inv i) = D.c₂ i := by rw [c₂, c₂, D.R_inv, D.ϑ_inv]

lemma c₂_add (i : ι) : D.c₂ i + D.c₂ i = D.c i := by
  ext <;> simp [c, c₂]

lemma b_refl (i : ι) (x : ℝ × ℝ) : D.b (D.inv i) (D.c i - x) = 1 - D.b i x := by
  rw [b, b, D.R_inv]; exact βa_refl D.isCutoff _ _

lemma rf_rf (h : ι → ℝ × ℝ → E) : D.rf (D.rf h) = h := by
  funext i x
  simp only [rf, D.inv_inv, c_inv, sub_sub_cancel]

lemma rf_apply_refl (h : ι → ℝ × ℝ → E) (i : ι) (x : ℝ × ℝ) :
    D.rf h (D.inv i) (D.c i - x) = h i x := by
  simp only [rf, D.inv_inv, c_inv, sub_sub_cancel]

lemma rf_glu (h : ι → ℝ × ℝ → E) : D.rf (D.glu h) = D.glu h := by
  funext i x
  change D.glu h (D.inv i) (D.c i - x) = _
  simp only [glu, b_refl, rf_apply_refl, sub_sub_cancel]
  exact add_comm _ _

lemma rf_ant {M : ι → E} (hM : ∀ i, M (D.inv i) = M i) (h : ι → ℝ × ℝ → E) (i : ι) (x : ℝ × ℝ) :
    D.rf (D.ant M h) i x = -D.ant M h i x := by
  change D.ant M h (D.inv i) (D.c i - x) = _
  simp only [ant, b_refl, rf_apply_refl, sub_sub_cancel, hM]
  exact (neg_sub _ _).symm

lemma rf_gluF (ξ : ι → ℝ × ℝ → E) (i : ι) (x : ℝ × ℝ) :
    D.rf (D.gluF ξ) i x = -D.gluF ξ i x := by
  change D.gluF ξ (D.inv i) (D.c i - x) = _
  simp only [gluF, b_refl, rf_apply_refl, sub_sub_cancel]
  exact (neg_sub _ _).symm

lemma rf_antF (ξ : ι → ℝ × ℝ → E) (i : ι) (x : ℝ × ℝ) :
    D.rf (D.antF ξ) i x = D.antF ξ i x := by
  change D.antF ξ (D.inv i) (D.c i - x) = _
  simp only [antF, b_refl, rf_apply_refl, sub_sub_cancel]
  exact neg_sub_comm _ _

/-- The operator changes the sign under the exchange of the ends. -/
lemma rf_lin {q : ι → ℝ × ℝ → E} (hq : D.rf q = q) (i : ι) (x : ℝ × ℝ) :
    D.rf (D.lin q) i x = -D.lin q i x := by
  have hq' : ∀ y, q (D.inv i) (D.c i - y) = q i y := fun y => congrFun (congrFun hq i) y
  have h1 : (fun y => D.Ψ (D.inv i) y (q (D.inv i) y)) = fun y =>
      (fun z => D.Ψ i z (q i z)) (D.c i - y) := funext fun y => by
    have h2 := D.Ψ_refl i (D.c i - y)
    have h3 := hq' (D.c i - y)
    rw [show ((D.R i, D.ϑ i) : ℝ × ℝ) = D.c i from rfl, sub_sub_cancel] at h2
    rw [sub_sub_cancel] at h3
    rw [h2, h3]
  change D.lin q (D.inv i) (D.c i - x) = _
  simp only [lin]
  rw [h1, dbarC_reflect D.J (fun z => D.Ψ i z (q i z)), sub_sub_cancel, hq',
    show D.Φ (D.inv i) (D.c i - x) = D.Φ i x from D.Φ_refl i x,
    show D.Ψ (D.inv i) (D.c i - x) = D.Ψ i x from D.Ψ_refl i x,
    show D.B (D.inv i) (D.c i - x) = -D.B i x from D.B_refl i x, map_neg]
  simp only [neg_apply]
  abel

/-- The inverse of the total gluing. -/
lemma glu_ant (M : ι → E) (h : ι → ℝ × ℝ → E) (i : ι) (x : ℝ × ℝ) :
    h i x = M i + F3 (D.b i x) • (D.glu h i x - M i) - F4 (D.b i x) • D.ant M h i x := by
  have h1 := Neck.e13_24 (D.b i x)
  have h2 := Neck.e23_14 (D.b i x)
  simp only [glu, ant]
  set b := D.b i x
  set y := D.rf h i x
  have e : M i + F3 b • (b • h i x + (1 - b) • y - M i) -
      F4 b • (b • (y - M i) - (1 - b) • (h i x - M i)) =
      M i + (b * F3 b + (1 - b) * F4 b) • h i x + ((1 - b) * F3 b - b * F4 b) • y -
        (F3 b - b * F4 b + (1 - b) * F4 b) • M i := by module
  have e2 : F3 b - b * F4 b + (1 - b) * F4 b = 1 := by linear_combination h1 + h2
  rw [e, h1, h2, e2]; module

lemma gluF_antF (ξ : ι → ℝ × ℝ → E) (i : ι) (x : ℝ × ℝ) :
    ξ i x = F3 (D.b i x) • D.gluF ξ i x - F4 (D.b i x) • D.antF ξ i x := by
  have h1 := Neck.e13_24 (D.b i x)
  have h2 := Neck.e23_14 (D.b i x)
  simp only [gluF, antF]
  set b := D.b i x
  set y := D.rf ξ i x
  have e : F3 b • (b • ξ i x - (1 - b) • y) - F4 b • (-(b • y) - (1 - b) • ξ i x) =
      (b * F3 b + (1 - b) * F4 b) • ξ i x - ((1 - b) * F3 b - b * F4 b) • y := by module
  rw [e, h1, h2]; simp

lemma F3_refl (i : ι) (x : ℝ × ℝ) : F3 (D.b (D.inv i) (D.c i - x)) = F4 (D.b i x) := by
  rw [b_refl, F3, F4, sub_sub_cancel, add_comm ((1 - D.b i x) ^ 2)]

lemma F4_refl (i : ι) (x : ℝ × ℝ) : F4 (D.b (D.inv i) (D.c i - x)) = F3 (D.b i x) := by
  rw [b_refl, F3, F4, sub_sub_cancel, add_comm ((1 - D.b i x) ^ 2)]

/-- `⊕` and `⊖` of the function with given `⊕` and `⊖`. -/
lemma glu_of {q P : ι → ℝ × ℝ → E} {M : ι → E} (hq : D.rf q = q)
    (hP : ∀ i x, D.rf P i x = -P i x) (hM : ∀ i, M (D.inv i) = M i) {h : ι → ℝ × ℝ → E}
    (hh : ∀ i x, h i x = M i + F3 (D.b i x) • (q i x - M i) - F4 (D.b i x) • P i x) :
    D.glu h = q ∧ D.ant M h = P := by
  have hr : ∀ i x, D.rf h i x =
      M i + F4 (D.b i x) • (q i x - M i) + F3 (D.b i x) • P i x := fun i x => by
    change h (D.inv i) (D.c i - x) = _
    rw [hh, F3_refl, F4_refl, hM, show q (D.inv i) (D.c i - x) = q i x from
      congrFun (congrFun hq i) x, show P (D.inv i) (D.c i - x) = -P i x from hP i x]
    module
  constructor
  · funext i x
    have h1 := Neck.e13_24 (D.b i x)
    have h2 := Neck.e23_14 (D.b i x)
    rw [glu, hr, hh]
    set b := D.b i x
    have e : b • (M i + F3 b • (q i x - M i) - F4 b • P i x) +
        (1 - b) • (M i + F4 b • (q i x - M i) + F3 b • P i x) =
        M i + (b * F3 b + (1 - b) * F4 b) • (q i x - M i) +
          ((1 - b) * F3 b - b * F4 b) • P i x := by module
    rw [e, h1, h2]; module
  · funext i x
    have h1 := Neck.e13_24 (D.b i x)
    have h2 := Neck.e23_14 (D.b i x)
    rw [ant, hr, hh]
    set b := D.b i x
    have e : b • (M i + F4 b • (q i x - M i) + F3 b • P i x - M i) -
        (1 - b) • (M i + F3 b • (q i x - M i) - F4 b • P i x - M i) =
        (b * F3 b + (1 - b) * F4 b) • P i x - ((1 - b) * F3 b - b * F4 b) • (q i x - M i) := by
      module
    rw [e, h1, h2]; module

lemma gluF_of {f g : ι → ℝ × ℝ → E} (hf : ∀ i x, D.rf f i x = -f i x)
    (hg : ∀ i x, D.rf g i x = g i x) {ξ : ι → ℝ × ℝ → E}
    (hξ : ∀ i x, ξ i x = F3 (D.b i x) • f i x - F4 (D.b i x) • g i x) :
    D.gluF ξ = f ∧ D.antF ξ = g := by
  have hr : ∀ i x, D.rf ξ i x = -(F4 (D.b i x) • f i x) - F3 (D.b i x) • g i x := fun i x => by
    change ξ (D.inv i) (D.c i - x) = _
    rw [hξ, F3_refl, F4_refl, show f (D.inv i) (D.c i - x) = -f i x from hf i x,
      show g (D.inv i) (D.c i - x) = g i x from hg i x]
    module
  constructor
  · funext i x
    have h1 := Neck.e13_24 (D.b i x)
    have h2 := Neck.e23_14 (D.b i x)
    rw [gluF, hr, hξ]
    set b := D.b i x
    have e : b • (F3 b • f i x - F4 b • g i x) - (1 - b) • (-(F4 b • f i x) - F3 b • g i x) =
        (b * F3 b + (1 - b) * F4 b) • f i x + ((1 - b) * F3 b - b * F4 b) • g i x := by module
    rw [e, h1, h2]; module
  · funext i x
    have h1 := Neck.e13_24 (D.b i x)
    have h2 := Neck.e23_14 (D.b i x)
    rw [antF, hr, hξ]
    set b := D.b i x
    have e : -(b • (-(F4 b • f i x) - F3 b • g i x)) - (1 - b) • (F3 b • f i x - F4 b • g i x) =
        (b * F3 b + (1 - b) * F4 b) • g i x - ((1 - b) * F3 b - b * F4 b) • f i x := by module
    rw [e, h1, h2]; module

/-- The mean value is the same at the two ends. -/
lemma mean_inv {q : ι → ℝ × ℝ → E} (hq : D.rf q = q) (hp : ∀ i s t, q i (s, t + 1) = q i (s, t))
    (i : ι) : D.mean q (D.inv i) = D.mean q i := by
  have h1 : ∀ t, q i (D.R i / 2, t) = q (D.inv i) (D.R i / 2, D.ϑ i - t) := fun t => by
    have := congrFun (congrFun hq i) (D.R i / 2, t)
    rw [← this]
    change q (D.inv i) (D.c i - (D.R i / 2, t)) = _
    congr 1
    ext
    · simp only [c, Prod.fst_sub]; ring
    · simp [c]
  rw [mean, mean, D.R_inv, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [h1]
  rw [intervalIntegral.integral_comp_sub_left (fun t => q (D.inv i) (D.R i / 2, t)) (D.ϑ i), sub_zero]
  have hper : Function.Periodic (fun t => q (D.inv i) (D.R i / 2, t)) 1 := fun t => hp _ _ _
  have := hper.intervalIntegral_add_eq (D.ϑ i - 1) 0
  rw [sub_add_cancel, zero_add] at this
  exact this.symm

lemma mean_add_const {q q' : ι → ℝ × ℝ → E} (hq : ∀ i, Continuous (q i)) (d : ι → E)
    (h : ∀ i t, q' i (D.R i / 2, t) = q i (D.R i / 2, t) + d i) (i : ι) :
    D.mean q' i = D.mean q i + d i := by
  simp only [mean, h]
  have h1 : Continuous fun t : ℝ => q i (D.R i / 2, t) :=
    (hq i).comp (continuous_const.prodMk continuous_id)
  rw [integral_add ((h1.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self)
    (integrable_const _)]
  simp

lemma norm_mean_le {q : ι → ℝ × ℝ → E} {i : ι} {C : ℝ} (h : ∀ t, ‖q i (D.R i / 2, t)‖ ≤ C) :
    ‖D.mean q i‖ ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1)
    (f := fun t => q i (D.R i / 2, t)) (C := C) (by simp) fun t _ => h t
  simpa [mean] using this

lemma F_half (i : ι) (t : ℝ) : F3 (D.b i (D.R i / 2, t)) = 1 ∧ F4 (D.b i (D.R i / 2, t)) = 1 := by
  rw [b, Neck.βa_half D.isCutoff]; exact ⟨Neck.F3_half, Neck.F4_half⟩

end NeckData

end GWMemoir.General
