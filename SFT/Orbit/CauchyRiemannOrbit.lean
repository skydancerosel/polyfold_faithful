import SFT.Orbit.CauchyRiemannLocal
import SFT.Orbit.CauchyRiemannExtension
import SFT.Orbit.CircleManifold

/-!
# The Cauchy–Riemann operator near the cylinder over a periodic orbit

Fish–Hofer, Notes II, 3.8 (the map in Lemma 3.3 of 3.8, used in the proof of its Proposition 3.1); blueprint 14.4, 15.3, 15.4 (2), for one
half-cylinder and without the gluing.

Let `γ : ℝ → ℝ^ι` be smooth and `1`-periodic, `k` a covering number, and `J` smooth.  For the phase `m` and the constant `c` let
`q(s, t) = (Ts + c, γ(kt + m))`.

* `orbitData`: the data `SFT.Orbit.CRData` of a loop `t ↦ γ(kt + m(p))`, where the phase and `J` depend smoothly on
  finitely many parameters `p`; `isHol_orbitData`: `∂_s q + J(q) ∂_t q = 0` if `(T, 0) + J(p, γ) (0, kγ') = 0`.
* **`crOrbit`**: `𝒟₀(c, m, h) = ½ [∂_s h + J(q + h) ∂_t h + (J(q + h) - J(q)) ∂_t q]`, from `(ℝ × ℝ) ⊕ H^{3,δ}(I × S¹, ℝ × ℝ^ι)` to
  `H^{2,δ}(I × S¹, ℝ × ℝ^ι)`; for `I = (0,∞)` and `I = (-∞,0)` these are the spaces `scHalfPosOff`, `scHalfNegOff`.
* **`crOrbit_smooth`**: it is sc-smooth and `C^∞` on every level; **`crOrbit_eq_dbar`**: its value is the Cauchy–Riemann expression of
  `q + h`.
* **`IsReebOrbit.exists_isHol`**: the assumptions hold for the extension of `J̃` along every periodic orbit `([γ], T, k)`.
* Examples: `circleJ`, `circleLoop`, the unit circle in `ℝ²` with every covering number `k` and `T = 2πk`; `circleCylJ`, `circleEmb`: the
  manifold `Q = S¹` with its proper embedding into `ℝ²`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Manifold
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg

noncomputable section

namespace SFT.Orbit

/-! ## 1. The data of a periodic orbit -/

section Data

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι : Type} [Fintype ι]

/-- The loops `t ↦ γ(kt + μ(p))` with the endomorphisms `J(p, ·)`. -/
def orbitData {J : P × (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι} (hJ : ContDiff ℝ ∞ J) {γ : ℝ → ι → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t) (k : ℕ) {μ : P → ℝ} (hμ : ContDiff ℝ ∞ μ) : CRData P ι where
  J := J
  q x := γ (k * x.2 + μ x.1)
  smooth_J := hJ
  smooth_q := hγ.comp ((contDiff_const.mul contDiff_snd).add (hμ.comp contDiff_fst))
  periodic p t := by
    have h1 : Function.Periodic γ 1 := hper
    have h2 := h1.nat_mul k (k * t + μ p)
    simp only
    rw [← h2]; congr 1; ring

variable {J : P × (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι} (hJ : ContDiff ℝ ∞ J) {γ : ℝ → ι → ℝ} (hγ : ContDiff ℝ ∞ γ)
  (hper : ∀ t, γ (t + 1) = γ t) (k : ℕ) {μ : P → ℝ} (hμ : ContDiff ℝ ∞ μ)

lemma orbitData_q (p : P) (t : ℝ) : (orbitData hJ hγ hper k hμ).q (p, t) = γ (k * t + μ p) := rfl

/-- `∂_t q̄ = k γ'(kt + μ)`. -/
lemma orbitData_qt (p : P) (t : ℝ) :
    (orbitData hJ hγ hper k hμ).qt (p, t) = (k : ℝ) • deriv γ (k * t + μ p) := by
  have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t + μ p) k t := by
    simpa using ((hasDerivAt_id t).const_mul (k : ℝ)).add_const (μ p)
  exact ((orbitData hJ hγ hper k hμ).hasDerivAt_q p t).unique
    (((hγ.differentiable (by simp) _).hasDerivAt).scomp t h1)

/-- **The orbit cylinder is a solution**: `∂_s q + J(p, q̄) ∂_t q = 0`. -/
theorem isHol_orbitData {T : ℝ} {p : P}
    (h : ∀ u, ((T, 0) : Tgt ι) + J (p, γ u) (0, (k : ℝ) • deriv γ u) = 0) :
    (orbitData hJ hγ hper k hμ).IsHol T p := fun t => by
  rw [orbitData_qt]; exact h _

end Data

/-! ## 2. The operator for a fixed `J` -/

section Fixed

variable {ι : Type} [Fintype ι] {J : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι} (hJ : ContDiff ℝ ∞ J)
  {γ : ℝ → ι → ℝ} (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t) (k : ℕ)

/-- The data with the parameters `(c, m)`, the constant and the phase. -/
def orbitData₀ : CRData (ℝ × ℝ) ι :=
  orbitData (P := ℝ × ℝ) (J := fun x => J x.2) (hJ.comp contDiff_snd) hγ hper k (μ := Prod.snd) contDiff_snd

variable (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) {I : Set ℝ} (hI : IsOpen I)

/-- `H^{ℓ+m,δ_m}(I × S¹, ℝ × ℝ^ι)`. -/
abbrev orbSc (ι : Type) [Fintype ι] (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) {I : Set ℝ} (hI : IsOpen I) :
    ScBanach := finPiSc fun _ : Option ι => Neck.scRestrOff ℓ δ h0.le hmono I hI.measurableSet

/-- The values of `H^{ℓ+m,δ_m}(I × S¹, ℝ × ℝ^ι)`, functions on `ℝ × ℝ` which are determined almost everywhere on `I × S¹`. -/
abbrev orbVal (ℓ : ℕ) {m : ℕ} (w : Option ι → Neck.scRestrOff ℓ δ h0.le hmono I hI.measurableSet m) (y : ℝ × ℝ) : Tgt ι :=
  (SobModel.restr ℓ δ h0.le hmono I hI.measurableSet).vfn w y

/-- **`𝒟₀(c, m, h) = ½ [∂_s h + J(q + h) ∂_t h + (J(q + h) - J(q)) ∂_t q]`**, `q(s, t) = (Ts + c, γ(kt + m))`. -/
def crOrbit : ((ScBanach.const (ℝ × ℝ)).prod (orbSc ι 3 δ h0 hmono hI)) 0 → orbSc ι 2 δ h0 hmono hI 0 :=
  (orbitData₀ hJ hγ hper k).crSc (derivPair_restr le_rfl δ h0.le hmono hI)

/-- **`𝒟₀` is sc-smooth, and `C^∞` on every level.** -/
theorem crOrbit_smooth : IsScSmooth univ (crOrbit hJ hγ hper k δ h0 hmono hI) ∧
    ∀ m, ContDiff ℝ ∞ (levelMap (crOrbit hJ hγ hper k δ h0 hmono hI) m) :=
  ⟨(orbitData₀ hJ hγ hper k).isScSmooth_crSc _, (orbitData₀ hJ hγ hper k).contDiff_levelMap_crSc _⟩

/-- **`𝒟₀(c, m, h)` is the Cauchy–Riemann expression of `w = q + h`**, on every level: if `G` is continuous on `I × (0,1)` and
represents `h`, then at almost every point of `I × S¹` the function `w = q + G` is differentiable, and
`𝒟₀(c, m, h) = ½ (∂_s w + J(w̄) ∂_t w)`. -/
theorem crOrbit_eq_dbar {T : ℝ} (hsol : ∀ u, ((T, 0) : Tgt ι) + J (γ u) (0, (k : ℝ) • deriv γ u) = 0) {j : ℕ} (c m : ℝ)
    (h : Option ι → Neck.scRestrOff 3 δ h0.le hmono I hI.measurableSet j) {G : ℝ × ℝ → Tgt ι}
    (hG : ContinuousOn G (I ×ˢ Ioo 0 1)) (hh : ∀ᵐ y ∂cyl, y.1 ∈ I → orbVal δ h0 hmono hI 3 h y = G y) :
    let w : ℝ × ℝ → Tgt ι := fun y => (T * y.1 + c, γ (k * y.2 + m)) + G y
    ∀ᵐ y ∂cyl, y.1 ∈ I → DifferentiableAt ℝ w y ∧
      orbVal δ h0 hmono hI 2 (levelMap (crOrbit hJ hγ hper k δ h0 hmono hI) j ((c, m), h)) y =
        (1 / 2 : ℝ) • (fderiv ℝ w y (1, 0) + J (w y).2 (fderiv ℝ w y (0, 1))) := by
  rw [crOrbit, CRData.levelMap_crSc]
  exact (orbitData₀ hJ hγ hper k).crLvl_eq_dbar _ (isHol_orbitData _ hγ hper k contDiff_snd (p := (c, m)) hsol) c h hG hh

/-- The two half-cylinders: `𝒟₀` on `[0,∞) × S¹` and on `(-∞,0] × S¹`. -/
example : IsScSmooth (E := (ScBanach.const (ℝ × ℝ)).prod (finPiSc fun _ : Option ι => Neck.scHalfPosOff 3 δ h0.le hmono))
      (F := finPiSc fun _ : Option ι => Neck.scHalfPosOff 2 δ h0.le hmono) univ (crOrbit hJ hγ hper k δ h0 hmono isOpen_Ioi) ∧
    IsScSmooth (E := (ScBanach.const (ℝ × ℝ)).prod (finPiSc fun _ : Option ι => Neck.scHalfNegOff 3 δ h0.le hmono))
      (F := finPiSc fun _ : Option ι => Neck.scHalfNegOff 2 δ h0.le hmono) univ (crOrbit hJ hγ hper k δ h0 hmono isOpen_Iio) :=
  ⟨(crOrbit_smooth hJ hγ hper k δ h0 hmono isOpen_Ioi).1, (crOrbit_smooth hJ hγ hper k δ h0 hmono isOpen_Iio).1⟩

end Fixed

/-! ## 3. Periodic orbits of the Reeb vector field -/

section Reeb

variable {ι : Type} [Fintype ι] {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- **The assumptions of `crOrbit_eq_dbar` for the extension of `J̃`**: let `φ : Q → ℝ^ι` be a proper embedding.  There is a smooth
`J : ℝ^ι → End(ℝ × ℝ^ι)` which extends `J̃`, such that for every periodic orbit `([γ], T, k)` and every `γ ∈ [γ]` the loop
`γ̂ = φ ∘ γ` is smooth, `1`-periodic, and `(T, 0) + J(γ̂) (0, k γ̂') = 0`. -/
theorem _root_.SFT.IsReebOrbit.exists_isHol (J : H.CompatibleJ) {φ : Q → ι → ℝ} (hφ : IsProperEmbedding E φ) :
    ∃ JV : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι, ContDiff ℝ ∞ JV ∧
      (∀ (q : Q) (a : ℝ) (v : E), JV (φ q) (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) φ q v) =
        ((J.Jtilde q (a, v)).1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) φ q (J.Jtilde q (a, v)).2)) ∧
      ∀ P : PeriodicOrbit E Q, IsReebOrbit H P → ∀ γ ∈ P.reps,
        ContDiff ℝ ∞ (fun u : ℝ => φ (γ.1 u)) ∧ (∀ u : ℝ, φ (γ.1 ((u + 1 : ℝ) : AddCircle (1 : ℝ))) = φ (γ.1 u)) ∧
        ∀ u : ℝ, ((P.T, 0) : Tgt ι) + JV (φ (γ.1 u)) (0, (P.k : ℝ) • deriv (fun u : ℝ => φ (γ.1 u)) u) = 0 := by
  obtain ⟨JV, h1, h2, h3⟩ := IsReebOrbit.exists_extension J hφ
  refine ⟨JV, h1, h2, fun P hP γ hγ => ⟨(hφ.contMDiff.comp γ.2.smooth).contDiff, fun u => ?_, h3 P hP γ hγ⟩⟩
  rw [AddCircle.coe_add_period]

end Reeb

/-! ## 4. Examples -/

section Example

/-- `i z` for `z ∈ ℝ²`. -/
def rot (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![-z 1, z 0]

lemma contDiff_rot : ContDiff ℝ ∞ rot := contDiff_pi.2 fun i => by
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).neg
  · exact contDiff_apply ℝ ℝ (0 : Fin 2)

/-- The linear form `⟨i z, ·⟩`. -/
def rotForm (z : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  rot z 0 • ContinuousLinearMap.proj 0 + rot z 1 • ContinuousLinearMap.proj 1

lemma rotForm_apply (z v : Fin 2 → ℝ) : rotForm z v = -z 1 * v 0 + z 0 * v 1 := by
  simp [rotForm, rot]

/-- **`J(z)(a, v) = (-⟨iz, v⟩, a·iz)`** on `ℝ × ℝ²`.  For `|z| = 1` it is, on `ℝ × T_zS¹`, the almost complex structure with
`J(1, 0) = (0, iz)`; its square is not `-1` on `ℝ × ℝ²`. -/
def circleJ (z : Fin 2 → ℝ) : Tgt (Fin 2) →L[ℝ] Tgt (Fin 2) :=
  (ContinuousLinearMap.inl ℝ ℝ (Fin 2 → ℝ)).comp (-((rotForm z).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)))) +
    (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)).comp ((ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).smulRight (rot z))

lemma circleJ_apply (z : Fin 2 → ℝ) (x : Tgt (Fin 2)) : circleJ z x = (-rotForm z x.2, x.1 • rot z) := by
  simp [circleJ]

lemma contDiff_circleJ : ContDiff ℝ ∞ circleJ := by
  have h1 : ContDiff ℝ ∞ rotForm :=
    ((contDiff_pi.1 contDiff_rot 0).smul contDiff_const).add ((contDiff_pi.1 contDiff_rot 1).smul contDiff_const)
  have h2 : ContDiff ℝ ∞ fun z => (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).smulRight (rot z) :=
    (ContinuousLinearMap.smulRightL ℝ (Tgt (Fin 2)) (Fin 2 → ℝ) (ContinuousLinearMap.fst ℝ ℝ _)).contDiff.comp contDiff_rot
  exact (contDiff_const.clm_comp (h1.clm_comp contDiff_const).neg).add (contDiff_const.clm_comp h2)

/-- The unit circle `γ(t) = e^{2πit}` in `ℝ²`. -/
def circleLoop (t : ℝ) : Fin 2 → ℝ := ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

lemma contDiff_circleLoop : ContDiff ℝ ∞ circleLoop := contDiff_pi.2 fun i => by
  fin_cases i
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

lemma circleLoop_periodic (t : ℝ) : circleLoop (t + 1) = circleLoop t := by
  simp only [circleLoop, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma hasDerivAt_circleLoop (t : ℝ) : HasDerivAt circleLoop ((2 * Real.pi) • rot (circleLoop t)) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine (h.cos).congr_deriv ?_
    simp [rot, circleLoop, mul_comm]
  · refine (h.sin).congr_deriv ?_
    simp [rot, circleLoop, mul_comm]

/-- **The cylinder over the `k`-fold covered circle is a solution**, `T = 2πk`. -/
theorem circle_isHol (k : ℕ) (u : ℝ) :
    ((2 * Real.pi * k, 0) : Tgt (Fin 2)) + circleJ (circleLoop u) (0, (k : ℝ) • deriv circleLoop u) = 0 := by
  rw [(hasDerivAt_circleLoop u).deriv, circleJ_apply, rotForm_apply]
  refine Prod.ext ?_ ?_
  · simp only [rot, circleLoop, Prod.fst_add, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.fst_zero]
    linear_combination (-(2 * Real.pi * k)) * Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  · simp

/-- The assumptions hold for the circle with the covering number `2` and the weights `δ_m = 1 - 1/(m+2)`: `𝒟₀` is sc-smooth on
both half-cylinders. -/
example : ∃ (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ),
    (∀ u, ((2 * Real.pi * (2 : ℕ), 0) : Tgt (Fin 2)) + circleJ (circleLoop u) (0, ((2 : ℕ) : ℝ) • deriv circleLoop u) = 0) ∧
      IsScSmooth univ (crOrbit contDiff_circleJ contDiff_circleLoop circleLoop_periodic 2 δ h0 hmono (isOpen_Ioi (a := (0 : ℝ)))) ∧
      IsScSmooth univ (crOrbit contDiff_circleJ contDiff_circleLoop circleLoop_periodic 2 δ h0 hmono (isOpen_Iio (a := (0 : ℝ)))) := by
  refine ⟨fun m => 1 - 1 / (m + 2), by norm_num, fun a b hab => ?_, circle_isHol 2,
    (crOrbit_smooth _ _ _ _ _ _ _ _).1, (crOrbit_smooth _ _ _ _ _ _ _ _).1⟩
  have h1 : (a : ℝ) < b := by exact_mod_cast hab
  have h2 : 1 / ((b : ℝ) + 2) < 1 / ((a : ℝ) + 2) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  simp only; linarith

/-! ### The manifold `S¹` -/

local notation "S¹" => UnitAddCircle

/-- The derivatives of the charts of `ℝ/ℤ` are the identity. -/
lemma coframeAt_circle {q p : S¹} (hp : p ∈ (chartAt ℝ q).source) : coframeAt (E := ℝ) q p = ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective p
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (extChartAt 𝓘(ℝ, ℝ) q) (u : S¹) (coframeAt (E := ℝ) q (u : S¹)) := by
    rw [← mfderiv_extChartAt_eq hp]
    exact ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, ℝ)) (n := ∞) hp).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun v : ℝ => extChartAt 𝓘(ℝ, ℝ) q (v : S¹)) u
      ((coframeAt (E := ℝ) q (u : S¹)).comp (ContinuousLinearMap.id ℝ ℝ)) := h1.comp u (hasMFDerivAt_coeCircle u)
  have h3 : HasFDerivAt (fun v : ℝ => extChartAt 𝓘(ℝ, ℝ) q (v : S¹))
      ((coframeAt (E := ℝ) q (u : S¹)).comp (ContinuousLinearMap.id ℝ ℝ)) u := h2.hasFDerivAt
  have h4 : ∀ᶠ v : ℝ in 𝓝 u, ((extChartAt 𝓘(ℝ, ℝ) q (v : S¹) : ℝ) : S¹) = (v : S¹) := by
    filter_upwards [continuous_coeCircle.continuousAt.eventually ((chartAt ℝ q).open_source.mem_nhds hp)] with v hv
    have := coe_chart_apply (chart_mem_atlas ℝ q) hv
    simpa using this
  obtain ⟨n, hn⟩ := eventually_eq_add_int h3.continuousAt continuousAt_id h4
  have h5 : HasFDerivAt (fun v : ℝ => v + n) (ContinuousLinearMap.id ℝ ℝ) u := (hasFDerivAt_id (𝕜 := ℝ) u).add_const (n : ℝ)
  have h6 := h3.unique (h5.congr_of_eventuallyEq hn)
  exact h6

lemma frameAt_circle {q p : S¹} (hp : p ∈ (chartAt ℝ q).source) : frameAt (E := ℝ) q p = ContinuousLinearMap.id ℝ ℝ :=
  ContinuousLinearMap.ext fun v => by
    have h := frameAt_coframeAt hp v
    rwa [coframeAt_circle hp] at h

/-- **The almost complex structure `J(a, v) = (-v, a)` on `ℝ × S¹`**, for the vector field `R = 1`. -/
def circleCylJ : CylJ (E := ℝ) (Q := S¹) fun _ => (1 : ℝ) where
  J _ := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (-ContinuousLinearMap.snd ℝ ℝ ℝ) +
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  smooth q := by
    refine contDiffOn_const (c := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (-ContinuousLinearMap.snd ℝ ℝ ℝ) +
      (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) |>.congr fun y hy => ?_
    have hp : (extChartAt 𝓘(ℝ, ℝ) q).symm y ∈ (chartAt ℝ q).source := by
      have := (extChartAt 𝓘(ℝ, ℝ) q).map_target hy
      rwa [extChartAt_source] at this
    rw [cylChart, coframeAt_circle hp, frameAt_circle hp]
    refine ContinuousLinearMap.ext fun x => ?_
    simp
  sq _ x := by ext <;> simp
  one _ := by ext <;> simp

/-- The embedding `S¹ → ℝ²`. -/
def circleEmb : S¹ → Fin 2 → ℝ := Function.Periodic.lift (c := (1 : ℝ)) circleLoop_periodic

lemma circleEmb_coe (t : ℝ) : circleEmb (t : S¹) = circleLoop t := rfl

theorem isProperEmbedding_circleEmb : IsProperEmbedding ℝ circleEmb := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ circleEmb :=
    contMDiff_of_comp_coeCircle (γ := circleEmb) contDiff_circleLoop.contMDiff
  refine .of_compactSpace h1 (fun x y hxy => ?_) fun x => ?_
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h2 : circleLoop u = circleLoop v := hxy
    have h3 : Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * v) := congrFun h2 0
    have h4 : Real.sin (2 * Real.pi * u) = Real.sin (2 * Real.pi * v) := congrFun h2 1
    have h5 := Real.Angle.cos_sin_inj h3 h4
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h5
    refine coeCircle_eq_iff.2 ⟨n, ?_⟩
    have h6 : 2 * Real.pi * (u - (v + n)) = 0 := by linear_combination hn
    have h7 := (mul_eq_zero.1 h6).resolve_left (by positivity)
    linarith
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] Fin 2 → ℝ, D = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) circleEmb (u : S¹) := ⟨_, rfl⟩
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) (fun t : ℝ => circleEmb t) u D := by
      rw [hD]; exact hasMFDerivAt_comp_coeCircle (h1.contMDiffAt.mdifferentiableAt (by simp))
    have h3 : HasFDerivAt circleLoop D u := h2.hasFDerivAt
    have h4 : D 1 = (2 * Real.pi) • rot (circleLoop u) := h3.hasDerivAt.unique (hasDerivAt_circleLoop u)
    have h5 : D 1 ≠ 0 := fun h => by
      rw [h4] at h
      have h6 := (smul_eq_zero.1 h).resolve_left (by positivity)
      have h7 : -Real.sin (2 * Real.pi * u) = 0 := congrFun h6 0
      have h8 : Real.cos (2 * Real.pi * u) = 0 := congrFun h6 1
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
      rw [h8, neg_eq_zero.1 h7] at this
      norm_num at this
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) circleEmb (u : S¹))
    rw [← hD]
    refine (injective_iff_map_eq_zero D).2 fun a ha => ?_
    have h6 : D a = a • D 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h6] at ha
    exact (smul_eq_zero.1 ha).resolve_right h5

/-- `CylJ.exists_extension` for `S¹ ⊂ ℝ²`, the loop `γ(t) = t`, a solution of `dγ/dt = R(γ)`, and the covering number `2`. -/
example : ∃ J : (Fin 2 → ℝ) → Tgt (Fin 2) →L[ℝ] Tgt (Fin 2), ContDiff ℝ ∞ J ∧
    ∀ u : ℝ, ((2, 0) : Tgt (Fin 2)) + J (circleLoop u) (0, (2 : ℝ) • deriv circleLoop u) = 0 := by
  obtain ⟨J, h1, -, h2⟩ := circleCylJ.exists_extension isProperEmbedding_circleEmb
  refine ⟨J, h1, fun u => ?_⟩
  have h3 : IsCurveOn (E := ℝ) (fun _ : S¹ => (1 : ℝ) • (1 : ℝ)) (fun t : ℝ => (t : S¹)) univ := fun t _ => by
    refine ((hasMFDerivAt_coeCircle t).congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    change (1 : ℝ) = (1 : ℝ) • ((1 : ℝ) • (1 : ℝ))
    simp
  have h4 := h2 _ 1 h3 2 u
  rwa [mul_one] at h4

end Example

end SFT.Orbit
