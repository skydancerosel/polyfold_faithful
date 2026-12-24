import SFT.Fredholm.FrozenNeck
import SFT.Orbit.OrbitExample
import SFT.PeriodicOrbitExamples

/-!
# The statement (F) for a hyperbolic orbit in `S¹ × ℝ²`, covered twice

The stable Hamiltonian structure `hypSH j` on `Q = S¹ × ℝ²` and the orbits `([γ], k, k)`, `γ(t) = (t, 0)`, of `SFT.PeriodicOrbitExamples`; they are
non-degenerate for every `k ≥ 1`.

* `cylEmb m : S¹ × ℝ^{2m} → ℂ × ℝ^{2m}`, `(z, w) ↦ (e^{2πiz}, w)`: a proper embedding.
* `ringMap : ℂ × ℝ² → ℝ³`, `(u, w) ↦ ((2 + w₁) u, w₂)`; on the set `w₁ > -1` it has the smooth inverse `ringInv` on the image of `S¹ × ℝ²`.  So
  `(z, w) ↦ ((2 + w₁) cos 2πz, (2 + w₁) sin 2πz, w₂)` is a tube of the orbit in `ℝ³`, and `3 = dim Q`.
* **`exists_isoAt_hyp`**: (F) holds for the orbit with any covering number `k`, for all parameters and on all levels; **`exists_isoAt_hyp_two`**: `k = 2`.
* **`exists_frozen_hyp`**: the tangential statement for the embedding in `ℝ⁴`, where `card ι = dim Q + 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ## 1. The embedding of `S¹ × ℝ^{2m}` -/

section Emb

variable (m : ℕ)

/-- `(z, w) ↦ (e^{2πiz}, w)`. -/
def cylEmb (q : CylQ m) : ℂ × StdE m := Prod.map unitLoop id (LoopData.cylHomeo m q)

/-- The same on `ℝ × ℝ^{2m}`. -/
def cylEmbL (y : CylV m) : ℂ × StdE m := (Complex.exp (2 * Real.pi * Complex.I * (cylZ m y : ℂ)), cylW m y)

variable {m}

theorem cylEmb_pi (y : CylV m) : cylEmb m (cylPi m y) = cylEmbL m y := by
  have h : LoopData.cylHomeo m (cylPi m y) = ((cylZ m y : S¹), cylW m y) := by
    rw [← Homeomorph.eq_symm_apply, LoopData.cylHomeo_symm, cylP_ZW]
  rw [cylEmb, h, cylEmbL]
  refine Prod.ext ?_ rfl
  change unitLoop ((cylZ m y : ℝ) : S¹) = _
  rw [unitLoop_coe]
  change _ = Complex.exp (2 * Real.pi * Complex.I * (cylZ m y : ℂ))
  congr 1; ring

theorem contDiff_cylEmbL : ContDiff ℝ ∞ (cylEmbL m) :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (cylZ m).contDiff)).cexp).prodMk (cylW m).contDiff

theorem contMDiff_cylEmb : ContMDiff 𝓘(ℝ, CylV m) 𝓘(ℝ, ℂ × StdE m) ∞ (cylEmb m) := fun q => by
  have h1 : ContMDiffAt 𝓘(ℝ, CylV m) 𝓘(ℝ, ℂ × StdE m) ∞ (cylEmbL m ∘ extChartAt 𝓘(ℝ, CylV m) q) q :=
    contDiff_cylEmbL.contMDiff.contMDiffAt.comp q contMDiffAt_extChartAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (CylV m) q).open_source.mem_nhds (mem_chart_source (CylV m) q)] with x hx
  change _ = cylEmbL m (extChartAt 𝓘(ℝ, CylV m) q x)
  rw [← cylEmb_pi, ← chart_symm_eq q, symm_extChartAt hx]

theorem mfderiv_cylEmb (y : CylV m) : mfderiv 𝓘(ℝ, CylV m) 𝓘(ℝ, ℂ × StdE m) (cylEmb m) (cylPi m y) = fderiv ℝ (cylEmbL m) y := by
  have h1 := HasMFDerivAt.comp y (contMDiff_cylEmb.contMDiffAt.mdifferentiableAt (x := cylPi m y) (by simp)).hasMFDerivAt (hasMFDerivAt_cylPi y)
  rw [show cylEmb m ∘ cylPi m = cylEmbL m from funext cylEmb_pi] at h1
  have h2 := hasMFDerivAt_unique h1 ((contDiff_cylEmbL.differentiable (by simp) y).hasFDerivAt.hasMFDerivAt)
  exact h2

theorem isProperEmbedding_cylEmb : IsProperEmbedding (CylV m) (cylEmb m) where
  contMDiff := contMDiff_cylEmb
  injective := (isProperEmbedding_tubeEmb (F := StdE m)).injective.comp (LoopData.cylHomeo m).injective
  injective_mfderiv q := by
    obtain ⟨y, rfl⟩ := cylPi_surjective q
    rw [mfderiv_cylEmb]
    have h1 : HasFDerivAt (cylEmbL m) (((Complex.exp (2 * Real.pi * Complex.I * (cylZ m y : ℂ))) • ((2 * Real.pi * Complex.I : ℂ) •
        (Complex.ofRealCLM.comp (cylZ m)))).prod (cylW m)) y :=
      (((Complex.ofRealCLM.comp (cylZ m)).hasFDerivAt.const_mul _).cexp).prodMk (cylW m).hasFDerivAt
    rw [h1.fderiv]
    intro v w hvw
    have h2 : Complex.exp (2 * Real.pi * Complex.I * (cylZ m y : ℂ)) * ((2 * Real.pi * Complex.I) * (cylZ m v : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (cylZ m y : ℂ)) * ((2 * Real.pi * Complex.I) * (cylZ m w : ℂ)) := congrArg Prod.fst hvw
    have h4 : cylW m v = cylW m w := congrArg (fun x : ℂ × StdE m => x.2) hvw
    refine cylV_ext ?_ h4
    have h3 := mul_left_cancel₀ Complex.two_pi_I_ne_zero (mul_left_cancel₀ (Complex.exp_ne_zero _) h2)
    exact_mod_cast h3
  isProperMap := (isProperEmbedding_tubeEmb (F := StdE m)).isProperMap.comp (LoopData.cylHomeo m).isProperMap

end Emb

/-! ## 2. The tube in `ℝ³` -/

/-- A smooth function on `ℝ` with `ρ(s) = 1/√s` for `s ≥ 1`. -/
def invSqrt (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1) * (√s)⁻¹

theorem invSqrt_eq {s : ℝ} (hs : 1 ≤ s) : invSqrt s = (√s)⁻¹ := by
  rw [invSqrt, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem contDiff_invSqrt : ContDiff ℝ ∞ invSqrt := contDiff_iff_contDiffAt.2 fun s => by
  rcases lt_or_ge s (1 / 2) with h | h
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [invSqrt, Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hx]), zero_mul]
  · have h0 : s ≠ 0 := by linarith
    have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (2 * s - 1)) s :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
    exact h1.mul ((Real.contDiffAt_sqrt h0).inv (by rw [Real.sqrt_ne_zero']; linarith))

/-- `(u, w) ↦ ((2 + w₁) u, w₂)`. -/
def ringMap (x : ℂ × StdE 1) : Fin 3 → ℝ := ![(2 + x.2 i0) * x.1.re, (2 + x.2 i0) * x.1.im, x.2 i1]

/-- The inverse, `u = ρ(|x|²) x`, `w₁ = |x|²ρ(|x|²) - 2`, `x = (x₁, x₂)`. -/
def ringInv (x : Fin 3 → ℝ) : ℂ × StdE 1 :=
  (((invSqrt (x 0 ^ 2 + x 1 ^ 2) * x 0 : ℝ) : ℂ) + ((invSqrt (x 0 ^ 2 + x 1 ^ 2) * x 1 : ℝ) : ℂ) * Complex.I,
    ((x 0 ^ 2 + x 1 ^ 2) * invSqrt (x 0 ^ 2 + x 1 ^ 2) - 2) • EuclideanSpace.single i0 (1 : ℝ) + x 2 • EuclideanSpace.single i1 (1 : ℝ))

theorem contDiff_ringMap : ContDiff ℝ ∞ ringMap := by
  have h0 : ∀ i, ContDiff ℝ ∞ fun x : ℂ × StdE 1 => x.2 i := fun i => (EuclideanSpace.proj i : StdE 1 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun x : ℂ × StdE 1 => x.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : ℂ × StdE 1 => x.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.add (h0 i0)).mul h1
  · exact (contDiff_const.add (h0 i0)).mul h2
  · exact h0 i1

theorem contDiff_ringInv : ContDiff ℝ ∞ ringInv := by
  have h0 : ∀ i, ContDiff ℝ ∞ fun x : Fin 3 → ℝ => x i := fun i => contDiff_apply ℝ ℝ i
  have hs : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => x 0 ^ 2 + x 1 ^ 2 := ((h0 0).pow 2).add ((h0 1).pow 2)
  have hr := contDiff_invSqrt.comp hs
  exact ((Complex.ofRealCLM.contDiff.comp (hr.mul (h0 0))).add ((Complex.ofRealCLM.contDiff.comp (hr.mul (h0 1))).mul contDiff_const)).prodMk
    ((((hs.mul hr).sub contDiff_const).smul contDiff_const).add ((h0 2).smul contDiff_const))

theorem ringInv_ringMap {x : ℂ × StdE 1} (h1 : ‖x.1‖ = 1) (h2 : -1 < x.2 i0) : ringInv (ringMap x) = x := by
  obtain ⟨u, w⟩ := x
  simp only at h1 h2
  have hu : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [h1, Complex.normSq_apply] at this; linarith
  have hr : 0 < 2 + w i0 := by linarith
  have hs : ((2 + w i0) * u.re) ^ 2 + ((2 + w i0) * u.im) ^ 2 = (2 + w i0) ^ 2 := by linear_combination (2 + w i0) ^ 2 * hu
  have hρ : invSqrt (((2 + w i0) * u.re) ^ 2 + ((2 + w i0) * u.im) ^ 2) = (2 + w i0)⁻¹ := by
    rw [hs, invSqrt_eq (by nlinarith), Real.sqrt_sq hr.le]
  have e0 : ringMap (u, w) 0 = (2 + w i0) * u.re := rfl
  have e1 : ringMap (u, w) 1 = (2 + w i0) * u.im := rfl
  have e2 : ringMap (u, w) 2 = w i1 := rfl
  rw [ringInv, e0, e1, e2, hρ, hs, inv_mul_cancel_left₀ hr.ne', inv_mul_cancel_left₀ hr.ne', sq, mul_inv_cancel_right₀ hr.ne', add_sub_cancel_left]
  refine Prod.ext (Complex.re_add_im u) (plane_ext ?_ ?_)
  · simp
  · simp

/-! ## 3. The orbits -/

theorem norm_cylEmb_fst (q : CylQ 1) : ‖(cylEmb 1 q).1‖ = 1 := by
  obtain ⟨y, rfl⟩ := cylPi_surjective q
  rw [cylEmb_pi, cylEmbL, show 2 * (Real.pi : ℂ) * Complex.I * (cylZ 1 y : ℂ) = ((2 * Real.pi * cylZ 1 y : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem cylEmb_axis (t : S¹) : (cylEmb 1 (LoopData.axisLoop t)).2 = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [show LoopData.axisLoop (QuotientAddGroup.mk t : S¹) = cylPi 1 (cylP 1 t 0) from rfl, cylEmb_pi]; exact cylW_P _ _

/-- **A tube of the orbit in `ℝ³` and an extension of `J̃`.** -/
theorem exists_tube_hyp (j : ℤ) : ∃ (c : OrbitChart (CylV 1) (LoopData.axisEmb.1 : S¹ → CylQ 1) (Fin 3))
    (A : (Fin 3 → ℝ) → SFT.Orbit.Tgt (Fin 3) →L[ℝ] SFT.Orbit.Tgt (Fin 3)), c.Φ = ringMap ∘ cylEmb 1 ∧ ContDiff ℝ ∞ A ∧ c.Extends (hypCJ j) A := by
  have hU : IsOpen {q : CylQ 1 | -1 < (cylEmb 1 q).2 i0} :=
    isOpen_lt continuous_const ((EuclideanSpace.proj i0 : StdE 1 →L[ℝ] ℝ).continuous.comp (continuous_snd.comp contMDiff_cylEmb.continuous))
  obtain ⟨c, A, h1, -, h2, h3⟩ := exists_orbitChart_comp (hypCJ j) isProperEmbedding_cylEmb contDiff_ringMap contDiff_ringInv
    (γ := LoopData.axisEmb.1) hU (fun t => by
      change (-1 : ℝ) < (cylEmb 1 (LoopData.axisLoop t)).2 i0
      rw [cylEmb_axis]; norm_num) fun q hq => ringInv_ringMap (norm_cylEmb_fst q) hq
  exact ⟨c, A, h1, h2, h3⟩

/-- **(F) for the orbit `([γ], k, k)` of `hypSH j`**, any `j` and `k ≥ 1`: there are weights, a tube in `ℝ³` and an extension of `J̃`; then the operator is
bijective for all parameters and on all levels, for `ℓ = 2` and for every cut-off. -/
theorem exists_isoAt_hyp (j : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (w : WeightSequence (hypCJ j)) (c : OrbitChart (CylV 1) (LoopData.axisEmb.1 : S¹ → CylQ 1) (Fin 3))
      (A : (Fin 3 → ℝ) → SFT.Orbit.Tgt (Fin 3) →L[ℝ] SFT.Orbit.Tgt (Fin 3)) (hA : ContDiff ℝ ∞ A), c.Extends (hypCJ j) A ∧
      ∀ {β : ℝ → ℝ} (hβ : IsCutoff β) (T : ℝ) (p₀ : Par4) (v : ℝ × Par4),
        (orbitNeck (c.loops LoopData.axisEmb.2 hA k) (k := (k : ℤ)) (by exact_mod_cast (by omega : k ≠ 0)) T p₀).IsoAt le_rfl
          (fun m => (w.δ m).δ (some ⟨_, (hypData j).isReebOrbit_orb k hk⟩)) ((w.δ 0).pos _).le (w.strictMono _) hβ v := by
  obtain ⟨w⟩ := (exists_weightSequence_hyp j).1
  obtain ⟨c, A, -, hA, hE⟩ := exists_tube_hyp j
  refine ⟨w, c, A, hA, hE, fun hβ T p₀ v => ?_⟩
  exact isoAt_orbitNeck_weightSequence le_rfl hβ ((hypData j).isReebOrbit_orb k hk) (LoopData.axisEmb_mem k hk) c
    (by rw [LoopData.finrank_cylV]; rfl) hA hE w T p₀ v

/-- **The covering number `2`.** -/
theorem exists_isoAt_hyp_two (j : ℤ) :
    ∃ (w : WeightSequence (hypCJ j)) (c : OrbitChart (CylV 1) (LoopData.axisEmb.1 : S¹ → CylQ 1) (Fin 3))
      (A : (Fin 3 → ℝ) → SFT.Orbit.Tgt (Fin 3) →L[ℝ] SFT.Orbit.Tgt (Fin 3)) (hA : ContDiff ℝ ∞ A), c.Extends (hypCJ j) A ∧
      ∀ {β : ℝ → ℝ} (hβ : IsCutoff β) (T : ℝ) (p₀ : Par4) (v : ℝ × Par4),
        (orbitNeck (c.loops LoopData.axisEmb.2 hA 2) (k := 2) two_ne_zero T p₀).IsoAt le_rfl
          (fun m => (w.δ m).δ (some ⟨_, (hypData j).isReebOrbit_orb 2 one_le_two⟩)) ((w.δ 0).pos _).le (w.strictMono _) hβ v :=
  exists_isoAt_hyp j 2 one_le_two

/-! ## 4. The embedding in `ℝ⁴` -/

/-- `ℂ × ℝ² = ℝ⁴`. -/
def coordMap (x : ℂ × StdE 1) : Fin 4 → ℝ := ![x.1.re, x.1.im, x.2 i0, x.2 i1]

/-- The inverse. -/
def coordInv (x : Fin 4 → ℝ) : ℂ × StdE 1 :=
  ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I, x 2 • EuclideanSpace.single i0 (1 : ℝ) + x 3 • EuclideanSpace.single i1 (1 : ℝ))

theorem contDiff_coordMap : ContDiff ℝ ∞ coordMap := by
  have h0 : ∀ i, ContDiff ℝ ∞ fun x : ℂ × StdE 1 => x.2 i := fun i => (EuclideanSpace.proj i : StdE 1 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact h0 i0
  · exact h0 i1

theorem contDiff_coordInv : ContDiff ℝ ∞ coordInv := by
  have h0 : ∀ i, ContDiff ℝ ∞ fun x : Fin 4 → ℝ => x i := fun i => contDiff_apply ℝ ℝ i
  exact ((Complex.ofRealCLM.contDiff.comp (h0 0)).add ((Complex.ofRealCLM.contDiff.comp (h0 1)).mul contDiff_const)).prodMk
    (((h0 2).smul contDiff_const).add ((h0 3).smul contDiff_const))

theorem coordInv_coordMap (x : ℂ × StdE 1) : coordInv (coordMap x) = x := by
  obtain ⟨u, w⟩ := x
  refine Prod.ext (Complex.re_add_im u) (plane_ext ?_ ?_)
  · change (w i0 • EuclideanSpace.single i0 (1 : ℝ) + w i1 • EuclideanSpace.single i1 (1 : ℝ) : StdE 1) i0 = w i0
    simp
  · change (w i0 • EuclideanSpace.single i0 (1 : ℝ) + w i1 • EuclideanSpace.single i1 (1 : ℝ) : StdE 1) i1 = w i1
    simp

/-- **The tangential statement for an embedding with `card ι = dim Q + 1`**: for the orbit `([γ], k, k)` of `hypSH j` and `Φ(z, w) = (e^{2πiz}, w) ∈ ℝ⁴` the
operator with the phase `μ` maps the tangential maps times `ℝ²` bijectively onto the tangential maps, and the inverse is bounded by a constant independent of `μ`. -/
theorem exists_frozen_hyp (j : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (w : WeightSequence (hypCJ j)) (c : OrbitChart (CylV 1) (LoopData.axisEmb.1 : S¹ → CylQ 1) (Fin 4))
      (A : (Fin 4 → ℝ) → SFT.Orbit.Tgt (Fin 4) →L[ℝ] SFT.Orbit.Tgt (Fin 4)) (hA : ContDiff ℝ ∞ A), c.Φ = coordMap ∘ cylEmb 1 ∧ c.Extends (hypCJ j) A ∧
      ∀ {β : ℝ → ℝ} (hβ : IsCutoff β) (m : ℕ),
        let δ : ℕ → ℝ := fun m => (w.δ m).δ (some ⟨_, (hypData j).isReebOrbit_orb k hk⟩)
        let hd := δ_nonneg δ ((w.δ 0).pos _).le (w.strictMono _) m
        let D : CRData ℝ (Fin 4) := orbitData (J := fun x : ℝ × (Fin 4 → ℝ) => A x.2) (hA.comp contDiff_snd) (c.contDiff_hat LoopData.axisEmb.2)
          c.hat_add_one k (μ := id) contDiff_id
        ∃ C, 0 ≤ C ∧ ∀ μ : ℝ,
          BijOn (frozenOp le_rfl m hd hβ (crMatJ D) (crMatS D) (crMatX D k) μ) (c.tanSec k μ (2 + 1 + m) hd ×ˢ univ) (c.tanSec k μ (2 + m) hd) ∧
          ∀ y ∈ c.tanSec k μ (2 + 1 + m) hd ×ˢ (univ : Set (Fin 2 → ℝ)),
            ‖y‖ ≤ C * ‖frozenOp le_rfl m hd hβ (crMatJ D) (crMatS D) (crMatX D k) μ y‖ := by
  obtain ⟨w⟩ := (exists_weightSequence_hyp j).1
  obtain ⟨c, A, h1, -, hA, hE⟩ := exists_orbitChart_comp (hypCJ j) isProperEmbedding_cylEmb contDiff_coordMap contDiff_coordInv
    (γ := LoopData.axisEmb.1) isOpen_univ (fun _ => mem_univ _) fun q _ => coordInv_coordMap _
  refine ⟨w, c, A, hA, h1, hE, fun {β} hβ m => ?_⟩
  intro δ hd D
  have hP := (hypData j).isReebOrbit_orb k hk
  obtain ⟨C, hC, h⟩ := frozen_orbit ℝ (le_refl 2) ((w.δ 0).pos (some ⟨_, hP⟩)).le (w.strictMono (some ⟨_, hP⟩)) hβ hP (LoopData.axisEmb_mem k hk) c
    (fun m => ⟨(w.δ m).admissible ⟨_, hP⟩, (w.δ m).lt _⟩) m
  exact ⟨C, hC, fun μ => h D μ μ ⟨hE, fun t => rfl⟩ _ _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl⟩

end SFT.Fredholm
