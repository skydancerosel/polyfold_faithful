import SFT.Building.ConstraintsExist
import SFT.Building.MapChange

/-!
# An example with constraints of both kinds

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.4 and Definition 8.6.

The building of height two of `BuildingTower.lean` over the ellipsoid `S³` consists of trivial cylinders and spheres with constant maps. A constraint
of the first kind needs a point at which `Tu` is injective. So the constant maps are replaced by `w = G ∘ f : S² → S³`, where
`G(s, t) = φ_s(sin t, 0, cos t, 0)`, `φ` is the flow of the Reeb vector field, and `f : S² → ℝ²` is a smooth map which is a local diffeomorphism at
one point. Since `∂_s G = R` one has `w*ω = 0`, so the areas are `0` as before.

* `cone`: the map `G`; `pullOm_cone`: `(G ∘ f)*ω = 0`. `exists_planeMap`: the map `f`.
* **`exists_constraints_ellipsoid`**: a building of height two with one interface pair, with a system of constraints which is invariant under the
  automorphisms and has points of the first kind and points of the second kind; the building is a fixed point of `κ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. A map `S² → ℝ²` which is a local diffeomorphism at a given point -/

theorem exists_planeMap (z₀ : S2) : ∃ f : S2 → ℝ × ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ f ∧ f z₀ = 0 ∧
    Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) f z₀) := by
  have hd : Module.finrank ℝ E2 = Module.finrank ℝ (ℝ × ℝ) := by simp
  let T : E2 ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq hd
  let κ : S2 → E2 := extChartAt 𝓘(ℝ, E2) z₀
  let g : S2 → ℝ × ℝ := fun y => T (κ y - κ z₀)
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, E2) z₀) := inferInstance
  have hT : ContDiff ℝ ∞ fun x : E2 => T (x - κ z₀) := T.contDiff.comp (contDiff_id.sub contDiff_const)
  have hg : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ g (chartAt E2 z₀).source :=
    hT.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (x := z₀))
  have he : (fun y => χ y • g y) =ᶠ[𝓝 z₀] g := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy]; exact one_smul _ _
  refine ⟨fun y => χ y • g y, χ.contMDiff_smul hg, ?_, ?_⟩
  · rw [he.self_of_nhds]; simp [g]
  · rw [he.mfderiv_eq]
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) κ z₀ := (contMDiffAt_extChartAt (n := 1)).mdifferentiableAt one_ne_zero
    have h2 : HasFDerivAt (fun x : E2 => T (x - κ z₀)) (T : E2 →L[ℝ] ℝ × ℝ) (κ z₀) :=
      T.hasFDerivAt.comp (κ z₀) ((hasFDerivAt_id (κ z₀)).sub_const (κ z₀))
    have h3 := (HasMFDerivAt.comp z₀ (hasMFDerivAt_iff_hasFDerivAt.2 h2) h1.hasMFDerivAt).mfderiv
    have h4 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) g z₀ = (T : E2 →L[ℝ] ℝ × ℝ).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) κ z₀) := h3
    rw [h4]
    exact T.bijective.comp (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := 𝓘(ℝ, E2)) z₀)).bijective

namespace Ellipsoid

variable {b : ℝ}

/-! ## 2. The map `G` -/

/-- The curve `t ↦ (sin t, 0, cos t, 0)`. -/
def arcV (t : ℝ) : R4 := EuclideanSpace.single 0 (Real.sin t) + EuclideanSpace.single 2 (Real.cos t)

theorem arcV_0 (t : ℝ) : arcV t 0 = Real.sin t := by simp [arcV]
theorem arcV_1 (t : ℝ) : arcV t 1 = 0 := by simp [arcV]
theorem arcV_2 (t : ℝ) : arcV t 2 = Real.cos t := by simp [arcV]
theorem arcV_3 (t : ℝ) : arcV t 3 = 0 := by simp [arcV]

def arc (t : ℝ) : S3 := ⟨arcV t, by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four, arcV_0, arcV_1, arcV_2, arcV_3]
  simp [Real.sin_sq_add_cos_sq]⟩

/-- `G(s, t) = φ_s(sin t, 0, cos t, 0)`. -/
def cone (b : ℝ) (p : ℝ × ℝ) : S3 := fw b p.1 (arc p.2)

theorem incl_cone (p : ℝ × ℝ) : incl (cone b p) = rot b p.1 (arcV p.2) := rfl

theorem contMDiff_cone : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R3) ∞ (cone b) := by
  refine ContMDiff.codRestrict_sphere (E := R4) (n := 3) (f := fun p : ℝ × ℝ => rot b p.1 (arcV p.2)) (ContDiff.contMDiff ?_)
    fun p => rot_mem p.1 (arc p.2)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, rot_0, arcV_0, arcV_1]; fun_prop
  · simp only [Fin.mk_one, rot_1, arcV_0, arcV_1]; fun_prop
  · simp only [Fin.reduceFinMk, rot_2, arcV_2, arcV_3]; fun_prop
  · simp only [Fin.reduceFinMk, rot_3, arcV_2, arcV_3]; fun_prop

/-- `∂_s G = R`. -/
theorem mfderiv_cone (hb : 1 ≤ b) (p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R3) (cone b) p : ℝ × ℝ →L[ℝ] R3) (1, 0) = (ellSH hb).reeb (cone b p) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) (fun s => fw b s (arc p.2)) p.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((ellSH hb).reeb (cone b p)) : ℝ →L[ℝ] R3) :=
    hasMFDerivAt_curve ((contMDiff_curve (arc p.2)).mdifferentiableAt (by simp)) (hasDerivAt_rot p.1 _) (inc_reeb hb _)
  have h2 : HasFDerivAt (fun s : ℝ => (s, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 := hasFDerivAt_prodMk_left p.1 p.2
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) (fun s => fw b s (arc p.2)) p.1
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R3) (cone b) p : ℝ × ℝ →L[ℝ] R3).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) : ℝ →L[ℝ] R3) :=
    HasMFDerivAt.comp (g := cone b) (f := fun s : ℝ => (s, p.2)) p.1 ((contMDiff_cone p).mdifferentiableAt (by simp)).hasMFDerivAt
      (hasMFDerivAt_iff_hasFDerivAt.2 h2)
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h3 h1) (1 : ℝ)
  have h5 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R3) (cone b) p : ℝ × ℝ →L[ℝ] R3) (1, 0) = (1 : ℝ) • (ellSH hb).reeb (cone b p) := h4
  rw [h5, one_smul]

/-- **`(G ∘ f)*ω = 0`.** -/
theorem pullOm_cone (hb : 1 ≤ b) {f : S2 → ℝ × ℝ} {y : S2} (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) f y) :
    pullOm (ellSH hb).om (fun z => cone b (f z)) y = 0 := by
  have key : ∀ (B : R3 →L[ℝ] R3 →L[ℝ] ℝ) (T : E2 →L[ℝ] R3) (S : E2 →L[ℝ] ℝ × ℝ) (R : ℝ × ℝ →L[ℝ] R3), (∀ a, B a a = 0) →
      (∀ v, B v (R (1, 0)) = 0) → T = R.comp S → B.bilinearComp T T = 0 := by
    rintro B T S R hB hR rfl
    have hR' : ∀ v, B (R (1, 0)) v = 0 := fun v => by
      have h1 := hB (R (1, 0) + v)
      simpa [hB, hR] using h1
    have h : ∀ r : ℝ × ℝ, R r = r.1 • R (1, 0) + r.2 • R (0, 1) := fun r => by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
    ext a c
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]
    rw [h (S a), h (S c)]
    simp [hB, hR, hR']
  refine key _ _ _ _ (fun a => twoL_self _ _) (fun v => ?_) (mfderiv_comp y ((contMDiff_cone (f y)).mdifferentiableAt (by simp)) hf)
  refine (congrArg (twoL R3 ((ellSH hb).om (cone b (f y))) v) (mfderiv_cone hb (f y))).trans ?_
  rw [twoL_apply]
  exact (ellSH hb).om_reeb' _ v

/-! ## 3. The two submanifolds -/

/-- `x ↦ (x₃, x₀)`. -/
def lin2 : R4 →L[ℝ] RN 2 := ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] RN 2).comp (ContinuousLinearMap.pi ![co 3, co 0])

/-- `x ↦ x₁`. -/
def lin1 : R4 →L[ℝ] RN 1 := ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] RN 1).comp (ContinuousLinearMap.pi ![co 1])

theorem lin2_0 (x : R4) : lin2 x 0 = x 3 := rfl
theorem lin2_1 (x : R4) : lin2 x 1 = x 0 := rfl
theorem lin1_0 (x : R4) : lin1 x 0 = x 1 := rfl

theorem finrank_plane {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (h : Module.finrank ℝ V = Module.finrank ℝ W) {T : V →L[ℝ] W} (hT : Surjective T) : Bijective T :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (T : V →ₗ[ℝ] W)) h).2 hT, hT⟩

theorem hasFDerivAt_rn {d : ℕ} {f : ℝ × ℝ → RN d} {M : ℝ × ℝ →L[ℝ] RN d} {p : ℝ × ℝ}
    (h : ∀ i, HasFDerivAt (fun x => f x i) ((EuclideanSpace.proj i : RN d →L[ℝ] ℝ).comp M) p) : HasFDerivAt f M p :=
  hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_piLp 2).2 fun i => (h i).hasFDerivWithinAt)

/-- The derivative of `(s, t) ↦ (x₃, x₀)(G(s, t))` at `0`. -/
theorem bijective_lin2 (hb : 1 ≤ b) : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, RN 2) (fun p => lin2 (incl (cone b p))) 0) := by
  let M : ℝ × ℝ →L[ℝ] RN 2 := ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] RN 2).comp
    (ContinuousLinearMap.pi ![b • ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ])
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => lin2 (incl (cone b p))) M 0 := by
    refine hasFDerivAt_rn fun i => ?_
    have hs : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
    have ht : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
    fin_cases i
    · have h2 := ((hs.const_mul b).sin).mul ht.cos
      refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      · ext <;> simp [M]
      · change lin2 (incl (cone b p)) 0 = _
        rw [lin2_0, incl_cone, rot_3, arcV_2, arcV_3, mul_zero, add_zero]; rfl
    · have h2 := hs.cos.mul ht.sin
      refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      · ext <;> simp [M]
      · change lin2 (incl (cone b p)) 1 = _
        rw [lin2_1, incl_cone, rot_0, arcV_0, arcV_1, mul_zero, sub_zero]; rfl
  rw [mfderiv_eq_fderiv, h1.fderiv]
  have hb0 : b ≠ 0 := by linarith
  refine finrank_plane (V := ℝ × ℝ) (W := RN 2) (by simp) fun y => ⟨(b⁻¹ * y 0, y 1), ?_⟩
  ext i
  fin_cases i
  · change b * (b⁻¹ * y 0) = y 0; field_simp
  · rfl

/-- The derivative of `(s, t) ↦ (Ts, x₁(γ(kt)))` at `0`. -/
theorem bijective_lin1 {T : ℝ} (hT : T ≠ 0) {k : ℕ} (hk : 1 ≤ k) : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × RN 1)
    (fun p : ℝ × ℝ => (T * p.1, lin1 (incl (circ b ((k * p.2 : ℝ) : S¹))))) 0) := by
  let M : ℝ × ℝ →L[ℝ] RN 1 := ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] RN 1).comp
    (ContinuousLinearMap.pi ![(2 * Real.pi * k) • ContinuousLinearMap.snd ℝ ℝ ℝ])
  have hs : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have ht : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => lin1 (incl (circ b ((k * p.2 : ℝ) : S¹)))) M 0 := by
    refine hasFDerivAt_rn fun i => ?_
    fin_cases i
    have h2 := (ht.const_mul (2 * Real.pi * k)).sin
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    · ext <;> simp [M]
    · change lin1 (incl (circ b ((k * p.2 : ℝ) : S¹))) 0 = _
      rw [lin1_0, circ_coe, incl_fw, rot_1, pt_0, pt_1, mul_one, mul_zero, add_zero]
      congr 1; ring
  rw [mfderiv_eq_fderiv, ((hs.const_mul T).prodMk h1).fderiv]
  have hk0 : (2 * Real.pi * k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                                             positivity
  refine finrank_plane (V := ℝ × ℝ) (W := ℝ × RN 1) (by simp) fun y => ⟨(T⁻¹ * y.1, (2 * Real.pi * k)⁻¹ * y.2 0), ?_⟩
  refine Prod.ext ?_ ?_
  · change T * (T⁻¹ * y.1) = y.1; field_simp
  · ext i
    fin_cases i
    change (2 * Real.pi * k) * ((2 * Real.pi * k)⁻¹ * y.2 0) = y.2 0; field_simp

theorem contMDiff_lin {d : ℕ} (T : R4 →L[ℝ] RN d) : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, RN d) ∞ fun q => T (incl q) :=
  T.contDiff.contMDiff.comp contMDiff_incl

/-- `{x₃ = x₀ = 0}` near `G(0) = (0, 0, 1, 0)`, of codimension `2`. -/
def tr2 (hb : 1 ≤ b) : Transversal R3 S3 2 where
  q₀ := cone b 0
  dom := univ
  isOpen_dom := isOpen_univ
  mem := mem_univ _
  h q := lin2 (incl q)
  smooth := contMDiff_lin lin2
  h_center := by
    ext i
    fin_cases i
    · change lin2 (incl (cone b 0)) 0 = 0
      rw [lin2_0, incl_cone, rot_3, arcV_2, arcV_3]; simp
    · change lin2 (incl (cone b 0)) 1 = 0
      rw [lin2_1, incl_cone, rot_0, arcV_0, arcV_1]; simp
  surj := by
    have h1 := (bijective_lin2 hb).2
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, RN 2) (fun p => lin2 (incl (cone b p))) 0 = _ :=
      mfderiv_comp (g := fun q => lin2 (incl q)) (f := cone b) (0 : ℝ × ℝ) ((contMDiff_lin lin2 (cone b 0)).mdifferentiableAt (by simp)) ((contMDiff_cone (0 : ℝ × ℝ)).mdifferentiableAt (by simp))
    rw [h2] at h1
    exact Surjective.of_comp h1

/-- `{x₁ = 0}` near `(1, 0, 0, 0)`, of codimension `1`. -/
def tr1 (b : ℝ) : Transversal R3 S3 1 where
  q₀ := circ b ((0 : ℝ) : S¹)
  dom := univ
  isOpen_dom := isOpen_univ
  mem := mem_univ _
  h q := lin1 (incl q)
  smooth := contMDiff_lin lin1
  h_center := by
    ext i
    fin_cases i
    change lin1 (incl (circ b ((0 : ℝ) : S¹))) 0 = 0
    rw [lin1_0, circ_coe, incl_fw, rot_1, pt_0, pt_1]; simp
  surj := by
    have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R3) ∞ fun p : ℝ × ℝ => circ b ((((1 : ℕ) : ℝ) * p.2 : ℝ) : S¹) := by
      have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * (((1 : ℕ) : ℝ) * p.2) := by fun_prop
      exact (contMDiff_curve (b := b) pt).comp h3.contMDiff
    have h1 := (bijective_lin1 (b := b) one_ne_zero (le_refl 1)).2
    have h4 : MDifferentiableAt 𝓘(ℝ, R3) 𝓘(ℝ, RN 1) (fun q => lin1 (incl q)) (circ b ((((1 : ℕ) : ℝ) * (0 : ℝ × ℝ).2 : ℝ) : S¹)) :=
      (contMDiff_lin lin1 _).mdifferentiableAt (by simp)
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, RN 1) (fun p : ℝ × ℝ => lin1 (incl (circ b ((((1 : ℕ) : ℝ) * p.2 : ℝ) : S¹)))) 0 = _ :=
      mfderiv_comp (g := fun q => lin1 (incl q)) (f := fun p : ℝ × ℝ => circ b ((((1 : ℕ) : ℝ) * p.2 : ℝ) : S¹)) (0 : ℝ × ℝ) h4 ((hc 0).mdifferentiableAt (by simp))
    have h5 : DifferentiableAt ℝ (fun p : ℝ × ℝ => lin1 (incl (circ b ((((1 : ℕ) : ℝ) * p.2 : ℝ) : S¹)))) 0 :=
      mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (g := fun q => lin1 (incl q)) (f := fun p : ℝ × ℝ => circ b ((((1 : ℕ) : ℝ) * p.2 : ℝ) : S¹)) (0 : ℝ × ℝ) h4 ((hc 0).mdifferentiableAt (by simp)))
    have h6 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (1 : ℝ) * p.1) 0 := by fun_prop
    rw [mfderiv_eq_fderiv, h6.fderiv_prodMk h5] at h1
    intro y
    obtain ⟨v, hv⟩ := h1 (0, y)
    have h7 := congrArg Prod.snd hv
    rw [mfderiv_eq_fderiv] at h2
    have h8 := (DFunLike.congr_fun h2 v).symm.trans h7
    have h9 : circ b ((((1 : ℕ) : ℝ) * (0 : ℝ × ℝ).2 : ℝ) : S¹) = circ b ((0 : ℝ) : S¹) := by simp
    rw [← h9]
    exact ⟨_, h8⟩

/-! ## 4. The building -/

/-- The map of the tower with `w` in place of the constant. -/
def towerU (b : ℝ) (f : S2 → ℝ × ℝ) (x : (towerSurface 1).S) : S3 :=
  if x.1.2 then cone b (f x.2) else circ b ((((2 : ℕ) : ℝ) * (cyl (zetaS x.2)).2 : ℝ) : S¹)

theorem component_dp {i : Fin 2} {p : S2} : connectedComponent (α := (towerSurface 1).S) (dp i p) = range (dp i) :=
  component_sp (I := TowerIndex 1) (i, true) p

/-- **A building of height two over the ellipsoid** with one interface pair, a point `z₁` on a trivial cylinder at which
`(a, u)` is transversal to `{x₁ = 0}`, and a point `z₂` in another component at which `u` is transversal to `{x₃ = x₀ = 0}`. -/
theorem exists_building_transversal (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (δ.δ 0).δ) (z z' z₁ z₂ : α.dom.S), α.data.top = 1 ∧ α.data.IsIface z z' ∧
      z₁ ∉ α.data.special ∧ z₂ ∉ α.data.special ∧ α.data.IsTrivialCyl z₁ ∧ ¬ α.data.IsTrivialCyl z₂ ∧ α.data.u z₁ = (tr1 b).q₀ ∧
      α.data.u z₂ = (tr2 hb).q₀ ∧ Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN 1) (fun x => (α.data.a x, (tr1 b).h (α.data.u x))) z₁) ∧
      Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN 2) (fun x => (tr2 hb).h (α.data.u x)) z₂) := by
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  let q₀ : S3 := γ.1 0
  let p₂ : S2 := zetaS.symm 2
  obtain ⟨f, hf, hf0, hf1⟩ := exists_planeMap p₂
  let W : Set (towerSurface 1).S := {x | x.1.2 = true}
  have hW : IsClopen W := by
    have h1 : Continuous fun x : (towerSurface 1).S => x.1 := continuous_sigma fun _ => continuous_const
    exact (isClopen_discrete {i : TowerIndex 1 | i.2 = true}).preimage h1
  have hcW : ∀ (i : Fin 2) (p : S2), (cp i p : (towerSurface 1).S) ∉ W := fun i p h => Bool.false_ne_true h
  have hWp : ∀ x ∈ W, x ∉ (towerData₀ P γ q₀ 1).punct ∧ x ∉ (towerSurface 1).nodalPts := fun x hx => by
    have h1 : x ∉ (towerData₀ P γ q₀ 1).punct := fun h => by
      obtain ⟨i, rfl | rfl⟩ := (tower_punct P γ q₀ 1 x).1 h <;> exact hcW _ _ hx
    exact ⟨h1, fun h => h1 (tower_nodalPts P γ q₀ 1 h)⟩
  have hWd : ∀ x ∈ W, ∃ i p, x = dp i p := fun x hx => by
    obtain ⟨i, p, rfl | rfl⟩ := tower_surj x
    · exact absurd hx (hcW _ _)
    · exact ⟨i, p, rfl⟩
  have hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, R3) ∞ fun p => cone b (f p) := contMDiff_cone.comp hf
  have h₀ := isBuilding_tower q₀ 1 hγ (le_refl 3) (δ.δ 0).δ
  have hB := h₀.withU (u' := towerU b f) le_rfl (fun o => ((δ.δ 0).pos o).le) hW hWp
    (fun x hx => by
      have h1 : x.1.2 = false := by simpa [W] using hx
      change (if x.1.2 then _ else _) = if x.1.2 then _ else _
      rw [h1]; rfl)
    (fun x hx => by
      obtain ⟨i, p, rfl⟩ := hWd x hx
      exact (contMDiffAt_sp_iff (I := TowerIndex 1)).2 (hw p))
    (fun x hx => by
      obtain ⟨i, p, rfl⟩ := hWd x hx
      have h2 := pullOm_cone hb ((hf p).mdifferentiableAt (by simp))
      have key : ∀ v : (spheres (TowerIndex 1)).S → S3, (∀ q, v (sp (i, true) q) = cone b (f q)) →
          pullOm (ellSH hb).om v (sp (i, true) p) = 0 := fun v hv => by
        have h3 := mfderiv_sp (E := R3) (i := (i, true)) (f := v) hv p
        ext a c
        have h4 := congrArg (fun T : E2 →L[ℝ] E2 →L[ℝ] ℝ => T a c) h2
        rw [pullOm_apply] at h4 ⊢
        rw [h3, hv]
        exact h4
      exact key (towerU b f) fun _ => rfl)
    (fun x hx => by
      obtain ⟨i, p, rfl⟩ := hWd x hx
      exact not_isUnstable_tower q₀ 1 hγ i p)
  have hn1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have hz1 : zetaS.symm 1 = zetaS.symm (expPolar 0) := by congr 1; simp [expPolar]
  refine ⟨δ, ⟨towerSurface 1, _, hB⟩, cp 0 zeroS, cp 1 inftyS, cp 0 (zetaS.symm 1), dp 0 p₂, rfl,
    (tower_iface P γ q₀ 1 _ _).2 ⟨0, rfl, rfl⟩, fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases (tower_special P γ q₀ 1 _).1 h with h | ⟨i, p, -, h⟩
    · obtain ⟨i, h | h⟩ := (tower_punct P γ q₀ 1 _).1 h
      · have h1 := congrArg zetaS (cp_inj.1 h).2
        rw [zetaS_zeroS, zetaS_symm_apply] at h1; exact one_ne_zero h1
      · exact mem_zetaS_source.1 (zetaS.map_target (mem_univ (1 : ℂ))) (cp_inj.1 h).2
    · exact cp_ne_dp h
  · rcases (tower_special P γ q₀ 1 _).1 h with h | ⟨i, p, hp, h⟩
    · obtain ⟨i, h | h⟩ := (tower_punct P γ q₀ 1 _).1 h <;> exact cp_ne_dp h.symm
    · have h1 : p₂ = p := (sp_inj.1 h).2
      subst h1
      rcases hp with h2 | h2 | h2
      · have h3 := congrArg zetaS h2
        rw [zetaS_zeroS, zetaS_symm_apply] at h3; exact two_ne_zero h3
      · exact mem_zetaS_source.1 (zetaS.map_target (mem_univ (2 : ℂ))) h2
      · have h3 := congrArg zetaS h2
        rw [zetaS_symm_apply, zetaS_symm_apply] at h3; norm_num at h3
  · exact (BuildingData.isTrivialCyl_withU hW (fun x hx => by
      have h1 : x.1.2 = false := by simpa [W] using hx
      change (if x.1.2 then _ else _) = if x.1.2 then _ else _
      rw [h1]; rfl) (hcW _ _)).2 (isTrivialCyl_tower q₀ 1 hγ 0 _)
  · exact BuildingData.not_isTrivialCyl_of_clopen (B := (towerData q₀ 1 hγ).withU (towerU b f)) hW (fun x hx => (hWp x hx).1) (rfl : (dp 0 p₂ : (towerSurface 1).S) ∈ W)
  · change circ b ((((2 : ℕ) : ℝ) * (cyl (zetaS (zetaS.symm 1))).2 : ℝ) : S¹) = circ b ((0 : ℝ) : S¹)
    rw [zetaS_symm_apply]; simp [cyl]
  · change cone b (f p₂) = cone b 0
    rw [hf0]
  · -- the composition with `σ(s, t)` is the map of `bijective_lin1`
    let F : ℝ × ℝ → ℝ × RN 1 := fun p => (P.1.T * p.1, lin1 (incl (circ b ((((2 : ℕ) : ℝ) * p.2 : ℝ) : S¹))))
    have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × RN 1) ∞ F := by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * (((2 : ℕ) : ℝ) * p.2) := by fun_prop
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R3) ∞ fun p : ℝ × ℝ => circ b ((((2 : ℕ) : ℝ) * p.2 : ℝ) : S¹) :=
        (contMDiff_curve (b := b) pt).comp h1.contMDiff
      have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => P.1.T * p.1 := by fun_prop
      exact (h3.prodMk ((contMDiff_lin lin1).comp h2).contDiff).contMDiff
    have hper : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by
      refine Prod.ext rfl ?_
      change lin1 (incl (circ b ((((2 : ℕ) : ℝ) * (t + 1) : ℝ) : S¹))) = lin1 (incl (circ b ((((2 : ℕ) : ℝ) * t : ℝ) : S¹)))
      exact congrArg (fun q => lin1 (incl q)) (coverCurve_add_one γ 2 t)
    let g : S2 → ℝ × RN 1 := fun p => F (cyl (zetaS p))
    have hs : zetaS.symm 1 ∈ zetaS.source := zetaS.map_target (mem_univ _)
    have hg : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN 1) ∞ g (zetaS.symm 1) :=
      contMDiffAt_cyl (holChart_zetaS.smooth _ hs) (by rw [zetaS_symm_apply]; exact hn1) hF hper
    have hσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (fun p => zetaS.symm (expPolar p)) 0 :=
      ContMDiffAt.comp (0 : ℝ × ℝ) (holChart_zetaS.smooth_symm _ (mem_univ _)) p1wi_contDiff_expPolar.contMDiff.contMDiffAt
    have hgσ : (fun p => g (zetaS.symm (expPolar p))) = F := funext fun p => by
      change F (cyl (zetaS (zetaS.symm (expPolar p)))) = F p
      rw [zetaS_symm_apply, per_cyl hper]
    rw [hz1] at hg
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × RN 1) (fun p => g (zetaS.symm (expPolar p))) 0 = _ :=
      mfderiv_comp (g := g) (f := fun p => zetaS.symm (expPolar p)) (0 : ℝ × ℝ) (hg.mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp))
    have h2 := (bijective_lin1 (b := b) P.1.T_pos.ne' one_le_two).2
    have h3 : Surjective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN 1) g (zetaS.symm (expPolar 0))) := by
      rw [hgσ] at h1
      have h4 : Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × RN 1) F 0) := h2
      rw [h1] at h4
      exact Surjective.of_comp h4
    have h5 := finrank_plane (V := E2) (W := ℝ × RN 1) (by simp) h3
    have h6 := mfderiv_sp (I := TowerIndex 1) (Q := ℝ × RN 1) (E := ℝ × RN 1) (i := ((0 : Fin 2), false)) (g := g)
      (f := fun x : (towerSurface 1).S => (((towerData q₀ 1 hγ).withU (towerU b f)).a x, (tr1 b).h (((towerData q₀ 1 hγ).withU (towerU b f)).u x)))
      (fun _ => rfl) (zetaS.symm 1)
    refine (congrArg (fun T : E2 →L[ℝ] ℝ × RN 1 => Bijective T) h6).mpr ?_
    rw [hz1]; exact h5
  · have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN 2) (fun p => lin2 (incl (cone b (f p)))) p₂ = _ :=
      mfderiv_comp (g := fun p : ℝ × ℝ => lin2 (incl (cone b p))) (f := f) p₂
        (((contMDiff_lin lin2).comp contMDiff_cone).mdifferentiableAt (by simp)) ((hf p₂).mdifferentiableAt (by simp))
    have h2 : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN 2) (fun p => lin2 (incl (cone b (f p)))) p₂) := by
      rw [h1, hf0]
      exact (bijective_lin2 hb).comp hf1
    have h6 := mfderiv_sp (I := TowerIndex 1) (Q := RN 2) (E := RN 2) (i := ((0 : Fin 2), true)) (g := fun p => lin2 (incl (cone b (f p))))
      (f := fun x : (towerSurface 1).S => (tr2 hb).h (((towerData q₀ 1 hγ).withU (towerU b f)).u x)) (fun _ => rfl) p₂
    exact (congrArg (fun T : E2 →L[ℝ] RN 2 => Bijective T) h6).mpr h2

/-- **Constraints of both kinds** for a building of height two over the ellipsoid `S³` with one interface pair: the points are not special, the
conditions on `H_z` and `ā_z` hold, everything is invariant under the automorphisms, and the building is a fixed point of `κ`. -/
theorem exists_constraints_ellipsoid (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (I : Type) (_ : Finite I) (Y : I → NodalSurface 0)
      (B : BuildingData (ellSH hb) (NodedSurface.sigma Y)) (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) (𝔅 : BuildingDisks B)
      (L : BaseLoops B N) (A : Anchors B) (ℛ : RN N → RN N) (O₁ : Set (RN N)) (K : Constraints (E := R3) 𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0),
      B.top = 1 ∧ Nonempty (IfacePair B) ∧ IsCenter 𝔅 L v₀ ∧
        (ContDiff ℝ ∞ ℛ ∧ IsOpen O₁ ∧ range L.emb ⊆ O₁ ∧ (∀ q, ℛ (L.emb q) = L.emb q) ∧ ∀ y ∈ O₁, ℛ y ∈ range L.emb) ∧
        (∃ z ∈ K.pts, (K.type z).lev = none) ∧ (∃ z ∈ K.pts, (K.type z).lev ≠ none) ∧
        (∀ z ∈ K.pts, z ∉ B.special ∧ ConstraintAt A hB (K.type z) z) ∧ (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ) ∧
        v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ := by
  classical
  obtain ⟨δ, α, z, z', y₁, y₂, htop, hi, s1, s2, c1, c2, u1, u2, t1, t2⟩ := exists_building_transversal hb hirr
  obtain ⟨I, _, Y, ⟨e⟩⟩ := α.dom.exists_iso_sigma
  have hB := α.isBuilding.pull e le_rfl (δ.δ 0).pos
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨x', rfl⟩ := e.surjective z'
  obtain ⟨z₁, rfl⟩ := e.surjective y₁
  obtain ⟨z₂, rfl⟩ := e.surjective y₂
  obtain ⟨N, ⟨L⟩⟩ := exists_baseLoops_compact hB
  have hφ : IsProperEmbedding R3 L.emb := IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion
  obtain ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩ := exists_contDiff_retraction hφ
  obtain ⟨A, hA, hA'⟩ := exists_anchors_off hB (F := {z₁, z₂}) (toFinite _)
  obtain ⟨C₁⟩ := exists_sliceChart hφ r1 r2 r3 r4 r5 (tr1 b)
  obtain ⟨C₂⟩ := exists_sliceChart hφ r1 r2 r3 r4 r5 (tr2 hb)
  have c1' : (α.data.pull e).IsTrivialCyl z₁ := (α.data.isTrivialCyl_pull e z₁).2 c1
  have c2' : ¬ (α.data.pull e).IsTrivialCyl z₂ := fun h => c2 ((α.data.isTrivialCyl_pull e z₂).1 h)
  let D₁ := ConstraintType.ofSecond (tr1 b) C₁ ((α.data.pull e).a z₁ - anchorMean A (flo hB z₁) (flo hB z₁).2)
  let D₂ := ConstraintType.ofFirst (tr2 hb) C₂
  let type : (NodedSurface.sigma Y).S → ConstraintType (E := R3) L.emb ℛ := fun x => if (α.data.pull e).IsTrivialCyl x then D₁ else D₂
  have hty1 : type z₁ = D₁ := if_pos c1'
  have hty2 : type z₂ = D₂ := if_neg c2'
  obtain ⟨𝔅, K, v₀, k1, k2, k3, k4, k5, k6, k7, -⟩ := exists_constraints_of_points hB L A hA {z₁, z₂}
    (fun w hw => by
      have h1 : w ∈ ({z₁, z₂} : Set (NodedSurface.sigma Y).S) := by simpa using hw
      refine ⟨?_, fun i h => (hA' i w h).2.2 h1⟩
      rw [BuildingData.special_pull]
      rcases h1 with rfl | rfl
      exacts [s1, s2])
    type (fun f w => by
      have h1 := f.isTrivialCyl le_rfl (δ.δ 0).pos (δ.δ 0).lt w
      change (if _ then _ else _) = if _ then _ else _
      by_cases h : (α.data.pull e).IsTrivialCyl w
      · rw [if_pos h, if_pos (h1.2 h)]
      · rw [if_neg h, if_neg fun h2 => h (h1.1 h2)])
    (fun w hw => by
      have h1 : w = z₁ ∨ w = z₂ := by simpa using hw
      rcases h1 with rfl | rfl
      · rw [hty1]
        refine ⟨u1.symm, fun h => absurd h (by simp [D₁, ConstraintType.ofSecond]), fun r hr => ⟨c1', Option.some.inj hr, ?_⟩⟩
        exact bijective_mfderiv_comp_iso e (g := fun x => (α.data.a x, (tr1 b).h (α.data.u x))) t1
      · rw [hty2]
        refine ⟨u2.symm, fun _ => ⟨c2', ?_⟩, fun r hr => absurd hr (by simp [D₂, ConstraintType.ofFirst])⟩
        exact bijective_mfderiv_comp_iso e (g := fun x => (tr2 hb).h (α.data.u x)) t2)
  refine ⟨δ, I, _, Y, _, hB, N, 𝔅, L, A, ℛ, O₁, K, v₀, htop, ⟨⟨(x, x'), (α.data.isIface_pull e x x').2 hi⟩⟩, k1, ⟨r1, r2, r3, r4, r5⟩,
    ⟨z₂, k2 (by simp), ?_⟩, ⟨z₁, k2 (by simp), ?_⟩, k4, k5, k6, k7⟩
  · rw [k3, hty2]; rfl
  · rw [k3, hty1]; simp [D₁, ConstraintType.ofSecond]

end Ellipsoid

end SFT
