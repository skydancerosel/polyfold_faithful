import SFT.Fredholm.FrozenIso
import SFT.Fredholm.OrbitFrame

/-!
# The linearized Cauchy–Riemann operator at the cylinder over a non-degenerate periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Lemma 18.14, Definition 18.15, Remark 18.20, Definition 18.21;
Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Proposition 4.15, for a node.

`([γ], T, k)` is a periodic orbit of a stable Hamiltonian structure, `J` a compatible complex structure on `ξ`, `Φ` a map `Q → ℝ^ι`, smooth near `γ` and
immersive along `γ` (`OrbitChart`), `γ̂ = Φ ∘ γ`, and `D : CRData` contains an extension `𝐉` of `J̃` near `γ` and the loop `t ↦ γ̂(k t + μ)` at the
parameter `p` (`OrbitChart.IsFrozenAt`).  The operator is `D_p = ∂_s + 𝐉(γ̂(kt+μ)) ∂_t + S(t)`, `S(t) v = (D𝐉(γ̂) v̄)(0, ∂_t γ̂(kt+μ))` (`CRData.zeroOrd`).

* `crMatJ`, `crMatS`, `crMatX`: the matrices of `𝐉`, of `S`, and of `X₁ = (1, 0)`, `X₂ = (0, γ̂'(kt+μ))`.
* `asymS φ P = 0 ⊕ (-k J₀ B(k t))` on `ℂ ⊕ F`; **`asymOp_skewLoop`**: the operator `-J₀ ∂_t + k J₀ B(kt)` of the part `F` is the operator `L_φ` of
  Definition 18.15.
* **`intertwines_orbit`**: in the frame of `SFT.Fredholm.OrbitFrame`, `D_p` is `∂_s + (i ⊕ J₀) ∂_t + asymS (t + μ/k)`.
* **`kernel_orbit`**: if the orbit is non-degenerate, the tangential `1`-periodic solutions of `𝐉 v' + S v = 0` are the combinations of `X₁`, `X₂`.
* **`frozen_orbit`**: for weights `δ_m < 2π` which are admissible for `(γ, J)`, and on every level `m`, `(u, c) ↦ D_p u - 2β'(s) ∑ c_j X_j` is a bijection of the
  tangential maps in `H^{ℓ+1+m,δ_m}` times `ℝ²` onto the tangential maps in `H^{ℓ+m,δ_m}`, and the inverse is bounded by a constant which does not depend on
  the phase `μ`, nor on the extension `𝐉`.  "Tangential" means: with values in `ℝ × TΦ(T_{γ(kt+μ)}Q)`.
* **`isoAt_orbit`**, `bound_orbit`: if `card ι = dim Q`, all maps are tangential, and this is the statement `SFT.Filler.NeckData.IsoAt`.

If `card ι > dim Q`, the extension `𝐉` is arbitrary in the directions normal to the image of `Q`, and only the tangential statement has a meaning.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold.CylinderSobolev GWMemoir.Neck SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F}
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-! ## 1. The matrices -/

/-- The matrix of `𝐉(p, q̄(p, t))`. -/
def crMatJ (D : CRData W ι) : LoopMat W (Option ι) (Option ι) where
  B i j x := entry (D.J (x.1, D.q x)) i j
  smooth i j := (contDiff_apply ℝ ℝ i).comp ((vecE ι).symm.contDiff.comp
    ((D.smooth_J.comp (contDiff_fst.prodMk D.smooth_q)).clm_apply contDiff_const))
  periodic i j p t := by simp only [D.periodic]

/-- The matrix of `S(p, t)`. -/
def crMatS (D : CRData W ι) : LoopMat W (Option ι) (Option ι) where
  B i j x := entry (D.zeroOrd x) i j
  smooth i j := (contDiff_apply ℝ ℝ i).comp ((vecE ι).symm.contDiff.comp (D.contDiff_zeroOrd.clm_apply contDiff_const))
  periodic i j p t := by simp only [D.zeroOrd_periodic]

/-- The vectors `X₁ = (1, 0)`, `X₂ = (0, k⁻¹ ∂_t q̄)`. -/
def crX (D : CRData W ι) (k : ℕ) (x : W × ℝ) (j : Fin 2) : Tgt ι := if j = 0 then (1, 0) else (0, (k : ℝ)⁻¹ • D.qt x)

/-- The matrix with the columns `X₁`, `X₂`. -/
def crMatX (D : CRData W ι) (k : ℕ) : LoopMat W (Option ι) (Fin 2) where
  B i j x := (vecE ι).symm (crX D k x j) i
  smooth i j := by
    refine (contDiff_apply ℝ ℝ i).comp ((vecE ι).symm.contDiff.comp ?_)
    unfold crX
    split_ifs
    · exact contDiff_const
    · exact contDiff_const.prodMk (D.smooth_qt.const_smul (k : ℝ)⁻¹)
  periodic i j p t := by simp only [crX, D.periodic_qt]

theorem app_crMatJ (D : CRData W ι) (p : W) (t : ℝ) (x : Option ι → ℝ) :
    (crMatJ D).app p t x = (vecE ι).symm (D.J (p, D.q (p, t)) (vecE ι x)) := funext fun i => (entry_sum _ x i).symm

theorem app_crMatS (D : CRData W ι) (p : W) (t : ℝ) (x : Option ι → ℝ) :
    (crMatS D).app p t x = (vecE ι).symm (D.zeroOrd (p, t) (vecE ι x)) := funext fun i => (entry_sum _ x i).symm

theorem app_crMatX (D : CRData W ι) (k : ℕ) (p : W) (t : ℝ) (x : Fin 2 → ℝ) :
    (crMatX D k).app p t x = (vecE ι).symm (x 0 • (1, 0) + x 1 • (0, (k : ℝ)⁻¹ • D.qt (p, t))) := by
  funext i
  rw [map_add, map_smul, map_smul]
  change ∑ j, (vecE ι).symm (crX D k (p, t) j) i * x j = _
  rw [Fin.sum_univ_two, mul_comm, mul_comm _ (x 1)]; rfl

/-- The conditions on the data at the parameter `p`: `𝐉(p, ·)` extends `J̃` near `γ`, and `q̄(p, t) = γ̂(k t + μ)`. -/
structure OrbitChart.IsFrozenAt {γ : S¹ → Q} (c : OrbitChart E γ ι) (J : H.CompatibleJ) (k : ℕ) (D : CRData W ι) (p : W) (μ : ℝ) : Prop where
  ext : c.Extends J fun x => D.J (p, x)
  q_eq : ∀ t : ℝ, D.q (p, t) = c.Φ (γ ((k * t + μ : ℝ) : S¹))

/-! ## 2. The asymptotic operator -/

/-- The loop `-J₀ L(t)`. -/
def skewLoop (J₀ : ComplexStr F) (L : C(S¹, F →L[ℝ] F)) : C(S¹, F →L[ℝ] F) :=
  ⟨fun x => -(J₀.J.comp (L x)), (continuous_const.clm_comp L.continuous).neg⟩

theorem skewLoop_apply (L : C(S¹, F →L[ℝ] F)) (x : S¹) (v : F) : skewLoop J₀ L x v = -J₀.J (L x v) := rfl

theorem jLoop_skewLoop (L : C(S¹, F →L[ℝ] F)) : jLoop J₀ (skewLoop J₀ L) = L :=
  ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => by
    change J₀.J (-J₀.J (L x v)) = L x v
    rw [map_neg, J₀.sq, neg_neg]

theorem isSymm_skewLoop {L : C(S¹, F →L[ℝ] F)} (h : IsSymmLoop J₀ L) : IsSymm (skewLoop J₀ L) := fun x u v => by
  rw [skewLoop_apply, skewLoop_apply, inner_neg_left, inner_neg_right, h x u v]

variable {φ : SpecialCoord J J₀} {P : PeriodicOrbit E Q}

/-- **The operator of the part `F` is the operator `L_φ` of Definition 18.15.** -/
theorem asymOp_skewLoop (φ : SpecialCoord J J₀) (P : PeriodicOrbit E Q) :
    asymOp J₀ (skewLoop J₀ (asymLoop φ P)) = SFT.asymOp φ P := by rw [asymOp, jLoop_skewLoop]; rfl

theorem contDiff_B (φ : SpecialCoord J J₀) (τ : ℝ) : ContDiff ℝ ∞ fun t : ℝ => φ.B τ (t : S¹) := by
  have h1 : ContDiff ℝ ∞ (φ.Bhat τ) := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := fderiv ℝ (φ.field τ)) (f := fun u : ℝ => (u, (0 : F))) t
      ((φ.contDiffAt_field τ (φ.axis_mem t)).fderiv_right (by simp)) (contDiff_id.prodMk contDiff_const).contDiffAt
  exact contDiff_const.clm_comp (h1.clm_comp contDiff_const)

theorem isLoopSmooth_skewLoop (φ : SpecialCoord J J₀) (P : PeriodicOrbit E Q) : IsLoopSmooth (skewLoop J₀ (asymLoop φ P)) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => asymLoop φ P (t : S¹) := by
    simp only [asymLoop, coverLoop_coe]
    exact ((contDiff_B φ P.minPeriod).comp (contDiff_const.mul contDiff_id)).const_smul (P.k : ℝ)
  exact (contDiff_const.clm_comp h1).neg

/-- **The loop `0 ⊕ (-k J₀ B(k t))`** on `ℂ ⊕ F`. -/
def asymS (φ : SpecialCoord J J₀) (P : PeriodicOrbit E Q) : C(S¹, SumV F →L[ℝ] SumV F) := sumS (skewLoop J₀ (asymLoop φ P))

theorem isSymm_asymS (hP : IsReebOrbit H P) (hφ : φ.IsFor P) : IsSymm (asymS φ P) :=
  isSymm_sumS (isSymm_skewLoop (isSymmLoop_asymLoop hP hφ))

theorem isLoopSmooth_asymS (φ : SpecialCoord J J₀) (P : PeriodicOrbit E Q) : IsLoopSmooth (asymS φ P) :=
  isLoopSmooth_sumS (isLoopSmooth_skewLoop φ P)

/-! ## 3. The operator in the frame -/

section Frame

variable (c : OrbitChart E φ.loop ι) (P)

/-- The frame along `t ↦ γ̂(k t)`, in the coordinates `Option ι → ℝ` of `ℝ × ℝ^ι`. -/
def OrbitChart.frameK (t : ℝ) : SumV F →L[ℝ] (Option ι → ℝ) :=
  ((vecE ι).symm : Tgt ι →L[ℝ] (Option ι → ℝ)).comp (c.frame P.minPeriod (P.k * t))

theorem OrbitChart.vecE_frameK (t : ℝ) (v : SumV F) : vecE ι (c.frameK P t v) = c.frame P.minPeriod (P.k * t) v :=
  (vecE ι).apply_symm_apply _

theorem OrbitChart.contDiff_frame (τ : ℝ) : ContDiff ℝ ∞ (c.frame τ) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => (fderiv ℝ c.psi (u, 0)).comp (modR F τ) := c.contDiff_dpsi.clm_comp contDiff_const
  have e : c.frame τ = fun u => (ContinuousLinearMap.inl ℝ ℝ (ι → ℝ)).comp
      (Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ F).comp (sumE F : SumV F →L[ℝ] ℂ × F))) +
        (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)).comp ((fderiv ℝ c.psi (u, 0)).comp (modR F τ)) := funext fun u =>
    ContinuousLinearMap.ext fun v => by
      refine Prod.ext ?_ ?_
      · exact (add_zero _).symm
      · exact (zero_add _).symm
  rw [e]
  exact contDiff_const.add (contDiff_const.clm_comp h)

theorem OrbitChart.contDiff_frameK : ContDiff ℝ ∞ (c.frameK P) :=
  contDiff_const.clm_comp ((c.contDiff_frame _).comp (contDiff_const.mul contDiff_id))

theorem OrbitChart.frameK_add_one (t : ℝ) : c.frameK P (t + 1) = c.frameK P t := by
  have h1 : Function.Periodic (c.frame P.minPeriod) 1 := fun u => by simp only [OrbitChart.frame, c.fderiv_psi_add_one]
  have h2 := h1.nat_mul P.k (P.k * t)
  rw [mul_one] at h2
  rw [OrbitChart.frameK, mul_add, mul_one, h2]; rfl

theorem OrbitChart.injective_frameK (t : ℝ) : Injective (c.frameK P t) :=
  (vecE ι).symm.injective.comp (c.injective_frame P.minPeriod_pos.ne' _)

/-- The derivative of the frame. -/
theorem OrbitChart.vecE_deriv_frameK (t : ℝ) (v : SumV F) : vecE ι (deriv (c.frameK P) t v) =
    (0, (P.k : ℝ) • fderiv ℝ (fderiv ℝ c.psi) (P.k * t, 0) (1, 0) (modR F P.minPeriod v)) := by
  have h1 : HasDerivAt (fun t : ℝ => (P.k : ℝ) * t) P.k t := by simpa using (hasDerivAt_id t).const_mul (P.k : ℝ)
  have h2 := (c.hasDerivAt_dpsi (P.k * t)).scomp t h1
  have h3 := (hasDerivAt_const t (sumE F v).1.re).prodMk (h2.clm_apply (hasDerivAt_const t (modR F P.minPeriod v)))
  have h4 : HasDerivAt (c.frameK P) (deriv (c.frameK P) t) t := ((c.contDiff_frameK P).differentiable (by simp) t).hasDerivAt
  have h5 := (vecE ι : (Option ι → ℝ) →L[ℝ] Tgt ι).hasFDerivAt.comp_hasDerivAt t (h4.clm_apply (hasDerivAt_const t v))
  have h6 : HasDerivAt (fun s => vecE ι (c.frameK P s v)) (vecE ι (deriv (c.frameK P) t v)) t := h5.congr_deriv (by simp)
  simp only [c.vecE_frameK] at h6
  refine (h6.unique h3).trans ?_
  simp

variable {c P}

/-- **The operator `∂_s + 𝐉 ∂_t + S` in the frame is `∂_s + (i ⊕ J₀) ∂_t + (0 ⊕ (-k J₀ B(kt + μ)))`**, and `X₁`, `X₂` are the frame applied to the
constants `(1, 0)`, `(τ i, 0)`, `τ = T/k`. -/
theorem intertwines_orbit (hP : IsReebOrbit H P) (hφ : φ.IsFor P) {G : Frame (SumV F) (Option ι)} (hG : G.G = c.frameK P)
    {D : CRData W ι} {p : W} {μ : ℝ} (hD : c.IsFrozenAt J P.k D p μ) :
    G.Intertwines (sumCS J₀) (asymS φ P) (fun j : Fin 2 => if j = 0 then cstLoop F 1 else cstLoop F (P.minPeriod * Complex.I))
      (crMatJ D) (crMatS D) (crMatX D P.k) p (μ / P.k) := by
  have hγ := hφ.solves hP
  have hτ := P.minPeriod_pos.ne'
  have hk := P.k_pos.ne'
  have hu : ∀ t, P.k * (t + μ / P.k) = P.k * t + μ := fun t => by rw [mul_add, mul_div_cancel₀ _ hk]
  have hq : ∀ t, D.q (p, t) = c.Φ (φ.loop ((P.k * t + μ : ℝ) : S¹)) := hD.q_eq
  have hqt : ∀ t, D.qt (p, t) = (P.k : ℝ) • fderiv ℝ c.psi (P.k * t + μ, 0) (1, 0) := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (P.k : ℝ) * t + μ) P.k t := by
      simpa using ((hasDerivAt_id t).const_mul (P.k : ℝ)).add_const μ
    have h2 := (c.hasDerivAt_loop (P.k * t + μ)).scomp t h1
    have h3 := D.hasDerivAt_q p t
    simp only [hq] at h3
    exact h3.unique h2
  have hdJ : ∀ x v, fderiv ℝ D.J (p, x) (0, v) = fderiv ℝ (fun x => D.J (p, x)) x v := fun x v => by
    have h1 : HasFDerivAt D.J (fderiv ℝ D.J (p, x)) (p, x) := (D.smooth_J.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (fun x => D.J (p, x)) ((fderiv ℝ D.J (p, x)).comp (ContinuousLinearMap.inr ℝ W (ι → ℝ))) x :=
      h1.comp x (hasFDerivAt_prodMk_right p x)
    rw [h2.fderiv]; rfl
  have hdiff : ∀ u : ℝ, DifferentiableAt ℝ (fun x => D.J (p, x)) (c.Φ (φ.loop u)) := fun u =>
    ((D.smooth_J.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
  refine ⟨fun t v => ?_, fun t v => ?_, fun t x => ?_⟩
  · rw [hG, app_crMatJ, c.vecE_frameK, hu, hq, hD.ext.frame hγ hτ, OrbitChart.frameK, hu]; rfl
  · rw [hG, app_crMatJ, app_crMatS, c.vecE_frameK, c.vecE_deriv_frameK, hu, ← map_add]
    refine congrArg (vecE ι).symm ?_ |>.trans (?_ : (vecE ι).symm (c.frame P.minPeriod (P.k * t + μ) (asymS φ P ((t + μ / P.k : ℝ) : S¹) v)) = _)
    · rw [CRData.zeroOrd_apply, hdJ, hqt, hq, c.frame_apply]
      set u := P.k * t + μ with hu'
      set A := fun x => D.J (p, x) with hA
      have e1 := hD.ext.fderiv_J_frame hdiff hγ hτ u (P.minPeriod⁻¹ * (sumE F v).1.im) (sumE F v).2
      have e2 : ((0 : ℝ), (P.k : ℝ) • fderiv ℝ c.psi (u, 0) (1, 0)) = (P.k : ℝ) • ((0 : ℝ), fderiv ℝ c.psi (u, 0) (1, 0)) := by simp
      have e3 : ((0 : ℝ), (P.k : ℝ) • fderiv ℝ (fderiv ℝ c.psi) (u, 0) (1, 0) (modR F P.minPeriod v)) =
          (P.k : ℝ) • ((0 : ℝ), fderiv ℝ (fderiv ℝ c.psi) (u, 0) (1, 0) (modR F P.minPeriod v)) := by simp
      have e4 : sumE F (asymS φ P ((t + μ / P.k : ℝ) : S¹) v) = (0, -((P.k : ℝ) • J₀.J (φ.B P.minPeriod (u : S¹) (sumE F v).2))) := by
        rw [asymS, sumE_sumS, skewLoop_apply, asymLoop, coverLoop_coe, hu, _root_.smul_apply, map_smul]
      have e5 : c.frame P.minPeriod u (asymS φ P ((t + μ / P.k : ℝ) : S¹) v) =
          -((P.k : ℝ) • c.frame P.minPeriod u ((sumCS J₀).J ((sumE F).symm (0, φ.B P.minPeriod (u : S¹) (sumE F v).2)))) := by
        rw [← map_smul, ← map_neg]
        congr 1
        refine (sumE F).injective ?_
        rw [e4, map_neg, map_smul]
        change _ = -((P.k : ℝ) • sumE F (sumMap _ _ _))
        rw [sumE_sumMap, (sumE F).apply_symm_apply, map_zero]
        simp
      have e6 := hD.ext.frame hγ hτ u ((sumE F).symm (0, φ.B P.minPeriod (u : S¹) (sumE F v).2))
      have e7 : c.frame P.minPeriod u ((sumE F).symm (0, φ.B P.minPeriod (u : S¹) (sumE F v).2)) =
          (0, fderiv ℝ c.psi (u, 0) (0, φ.B P.minPeriod (u : S¹) (sumE F v).2)) := by
        rw [c.frame_apply, modR_apply, (sumE F).apply_symm_apply]; simp
      rw [e2, e3, map_smul, map_smul, e5, ← e6, e7]
      have e8 : modR F P.minPeriod v = (P.minPeriod⁻¹ * (sumE F v).1.im, (sumE F v).2) := rfl
      rw [e8] at *
      change (P.k : ℝ) • A _ _ + (P.k : ℝ) • fderiv ℝ A _ _ _ = -((P.k : ℝ) • A _ _)
      rw [e1, ← smul_add, ← smul_neg]
      congr 1
      have e9 : ∀ a b : ι → ℝ, ((0 : ℝ), a + b) = (0, a) + (0, b) := fun a b => by simp
      rw [e9, map_add]; abel
    · rw [OrbitChart.frameK, hu]; rfl
  · rw [hG, app_crMatX, hqt, smul_smul, inv_mul_cancel₀ hk, one_smul, Fin.sum_univ_two, OrbitChart.frameK, hu]
    refine congrArg (vecE ι).symm ?_
    rw [map_add, map_smul, map_smul, if_pos rfl, if_neg one_ne_zero]
    simp only [ContinuousLinearMap.coe_coe]
    rw [c.frame_apply, c.frame_apply, modR_apply, modR_apply, sumE_cstLoop, sumE_cstLoop]
    have h1 : P.minPeriod⁻¹ * ((P.minPeriod : ℂ) * Complex.I).im = 1 := by simp [hτ]
    have h2 : ((P.minPeriod : ℂ) * Complex.I).re = 0 := by simp
    rw [h1, h2, Complex.one_re, Complex.one_im, mul_zero, show ((0 : ℝ), (0 : F)) = 0 from rfl, map_zero]

end Frame

/-! ## 4. The kernel -/

theorem surjective_frameQ {τ : ℝ} (hτ : τ ≠ 0) (u : ℝ) : Surjective (frameQ φ τ u) := fun ⟨a, w⟩ => by
  obtain ⟨⟨h, Δ⟩, rfl⟩ := (φ.bij _ (φ.axis_mem u)).2 w
  refine ⟨(sumE F).symm (⟨a, τ * h⟩, Δ), ?_⟩
  rw [frameQ, modR_apply, (sumE F).apply_symm_apply]
  simp only [inv_mul_cancel_left₀ hτ]; rfl

/-- The values of the frame are the tangential vectors. -/
theorem OrbitChart.mem_range_frame (c : OrbitChart E φ.loop ι) {τ : ℝ} (hτ : τ ≠ 0) (u : ℝ) (x : Tgt ι) :
    x ∈ range (c.frame τ u) ↔ ∃ (a : ℝ) (w : E), x = (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (φ.loop u) w) := by
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨_, _, c.frame_eq τ u v⟩
  · rintro ⟨a, w, rfl⟩
    obtain ⟨v, hv⟩ := surjective_frameQ (φ := φ) hτ u (a, w)
    exact ⟨v, by rw [c.frame_eq, hv]⟩

/-- **The kernel on loops**: let the orbit be non-degenerate, and let `v` be a tangential `1`-periodic map `ℝ → ℝ × ℝ^ι`.  Then `𝐉 v' + S v = 0` if and only
if `v = a X₁ + b X₂` with constants `a`, `b`. -/
theorem kernel_orbit [T2Space Q] (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hnd : P.IsNondegenerate H) (c : OrbitChart E φ.loop ι)
    {D : CRData W ι} {p : W} {μ : ℝ} (hD : c.IsFrozenAt J P.k D p μ) {v : ℝ → Tgt ι} (hv : ∀ t, v (t + 1) = v t)
    (htan : ∀ t : ℝ, ∃ (a : ℝ) (w : E), v t = (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (φ.loop ((P.k * t + μ : ℝ) : S¹)) w)) :
    (∀ t, ∃ v', HasDerivAt v v' t ∧ D.J (p, D.q (p, t)) v' + D.zeroOrd (p, t) (v t) = 0) ↔
      ∃ a b : ℝ, ∀ t, v t = a • (1, 0) + b • (0, (P.k : ℝ)⁻¹ • D.qt (p, t)) := by
  have hτ := P.minPeriod_pos.ne'
  have hk := P.k_pos.ne'
  have hu : ∀ t, P.k * (t + μ / P.k) = P.k * t + μ := fun t => by rw [mul_add, mul_div_cancel₀ _ hk]
  obtain ⟨G, hG⟩ := exists_frame (c.contDiff_frameK P) (c.frameK_add_one P) (c.injective_frameK P)
  have hI := intertwines_orbit hP hφ hG hD
  have h0 : (0 : ℝ) ∉ specSet (asymOp J₀ (skewLoop J₀ (asymLoop φ P))) := by
    rw [asymOp_skewLoop]; exact (remark_18_20 hP hφ).1 hnd
  -- the equation for `G w`
  have hJ := fun t v => congrArg (vecE ι) (hI.J_eq t v)
  have hS := fun t v => congrArg (vecE ι) (hI.S_eq t v)
  simp only [app_crMatJ, app_crMatS, map_add, ContinuousLinearEquiv.apply_symm_apply] at hJ hS
  have key : ∀ (w : ℝ → SumV F) (w' : SumV F) (t : ℝ), HasDerivAt w w' (t + μ / P.k) →
      HasDerivAt (fun t => vecE ι (G.G (t + μ / P.k) (w (t + μ / P.k)))) (vecE ι (deriv G.G (t + μ / P.k) (w (t + μ / P.k)) + G.G (t + μ / P.k) w')) t ∧
      D.J (p, D.q (p, t)) (vecE ι (deriv G.G (t + μ / P.k) (w (t + μ / P.k)) + G.G (t + μ / P.k) w')) +
        D.zeroOrd (p, t) (vecE ι (G.G (t + μ / P.k) (w (t + μ / P.k)))) =
          vecE ι (G.G (t + μ / P.k) ((sumCS J₀).J w' + asymS φ P ((t + μ / P.k : ℝ) : S¹) (w (t + μ / P.k)))) := fun w w' t h => by
    constructor
    · have h1 : HasDerivAt G.G (deriv G.G (t + μ / P.k)) (t + μ / P.k) := (G.smooth_G.differentiable (by simp) _).hasDerivAt
      have h2 := (vecE ι : (Option ι → ℝ) →L[ℝ] Tgt ι).hasFDerivAt.comp_hasDerivAt _ (h1.clm_apply h)
      exact h2.comp_add_const t (μ / P.k)
    · rw [map_add, map_add, map_add, map_add, hJ, ← hS]; abel
  constructor
  · intro h
    choose v' hv1 hv2 using h
    let w : ℝ → SumV F := fun s => G.L s ((vecE ι).symm (v (s - μ / P.k)))
    have hw0 : ∀ t, vecE ι (G.G (t + μ / P.k) (w (t + μ / P.k))) = v t := fun t => by
      have h1 : v t ∈ range (c.frame P.minPeriod (P.k * t + μ)) := (c.mem_range_frame hτ _ _).2 (htan t)
      obtain ⟨z, hz⟩ := h1
      have h2 : (vecE ι).symm (v t) = G.G (t + μ / P.k) z := by rw [hG, OrbitChart.frameK, hu, ← hz]; rfl
      simp only [w, add_sub_cancel_right]
      rw [h2, G.left, ← h2, ContinuousLinearEquiv.apply_symm_apply]
    have hwd : ∀ s, ∃ w', HasDerivAt w w' s := fun s => by
      have h1 : HasDerivAt G.L (deriv G.L s) s := (G.smooth_L.differentiable (by simp) _).hasDerivAt
      have h2 : HasDerivAt (fun s => v (s - μ / P.k)) (v' (s - μ / P.k)) s := (hv1 (s - μ / P.k)).comp_sub_const s (μ / P.k)
      exact ⟨_, h1.clm_apply (((vecE ι).symm : Tgt ι →L[ℝ] (Option ι → ℝ)).hasFDerivAt.comp_hasDerivAt s h2)⟩
    choose w' hw' using hwd
    have hwp : Function.Periodic w 1 := fun s => by
      simp only [w]; rw [G.per_L, show s + 1 - μ / P.k = s - μ / P.k + 1 by ring, hv]
    have hwc : Continuous w := continuous_iff_continuousAt.2 fun s => (hw' s).continuousAt
    let u : C(S¹, SumV F) := loopLift w hwp hwc
    have hu' : u ∈ kerLoops (sumCS J₀) (asymS φ P) := mem_kerLoops.2 fun s => by
      obtain ⟨t, rfl⟩ : ∃ t, s = t + μ / P.k := ⟨s - μ / P.k, by ring⟩
      obtain ⟨k1, k2⟩ := key w _ t (hw' _)
      have k3 : HasDerivAt v (vecE ι (deriv G.G (t + μ / P.k) (w (t + μ / P.k)) + G.G (t + μ / P.k) (w' (t + μ / P.k)))) t :=
        k1.congr_of_eventuallyEq (Eventually.of_forall fun t => (hw0 t).symm)
      rw [← (hv1 t).unique k3, hw0, hv2] at k2
      have k4 : (sumCS J₀).J (w' (t + μ / P.k)) + asymS φ P ((t + μ / P.k : ℝ) : S¹) (w (t + μ / P.k)) = 0 := by
        have k5 := (vecE ι).injective (k2.symm.trans (map_zero _).symm)
        have k6 := congrArg (G.L (t + μ / P.k)) k5
        rwa [G.left, map_zero] at k6
      refine (hw' (t + μ / P.k)).congr_deriv ?_
      have k7 := congrArg (sumCS J₀).J (eq_neg_of_add_eq_zero_left k4)
      rw [(sumCS J₀).sq, map_neg] at k7
      rw [zero_smul, add_zero]
      exact neg_injective k7
    obtain ⟨z, hz⟩ := eq_cstLoop h0 hu'
    refine ⟨z.re, P.minPeriod⁻¹ * z.im, fun t => ?_⟩
    have h1 := congrArg (vecE ι) (hI.X_eq t ![z.re, P.minPeriod⁻¹ * z.im])
    rw [app_crMatX, ContinuousLinearEquiv.apply_symm_apply] at h1
    refine Eq.trans ?_ h1.symm
    rw [← hw0 t]
    congr 2
    have h2 : w (t + μ / P.k) = cstLoop F z ((t + μ / P.k : ℝ) : S¹) := by rw [← hz]; rfl
    rw [h2]
    refine (sumE F).injective ?_
    rw [Fin.sum_univ_two, if_pos rfl, if_neg one_ne_zero, map_add, map_smul, map_smul, sumE_cstLoop, sumE_cstLoop, sumE_cstLoop]
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp
    · simp; field_simp
    · simp
  · rintro ⟨a, b, hab⟩ t
    let z : SumV F := a • cstLoop F 1 0 + b • cstLoop F (P.minPeriod * Complex.I) 0
    have h1 : ∀ t, vecE ι (G.G (t + μ / P.k) z) = v t := fun t => by
      have h2 := congrArg (vecE ι) (hI.X_eq t ![a, b])
      rw [app_crMatX, ContinuousLinearEquiv.apply_symm_apply, Fin.sum_univ_two, if_pos rfl, if_neg one_ne_zero] at h2
      exact h2.symm.trans (hab t).symm
    obtain ⟨k1, k2⟩ := key (fun _ => z) 0 t (hasDerivAt_const _ _)
    simp only [h1] at k1 k2
    refine ⟨_, k1, k2.trans ?_⟩
    have h3 : asymS φ P ((t + μ / P.k : ℝ) : S¹) z = 0 := by
      refine (sumE F).injective ?_
      rw [asymS, sumE_sumS, map_add, map_smul, map_smul, sumE_cstLoop, sumE_cstLoop, map_zero]
      simp
    rw [h3, map_zero, add_zero, map_zero, map_zero]

/-! ## 5. The statement (F) -/

/-- **The tangential maps**: `u(s, t) ∈ ℝ × TΦ(T_{γ(kt+μ)}Q)` for almost all `(s, t)`. -/
def OrbitChart.tanSec {γ : S¹ → Q} (c : OrbitChart E γ ι) (k : ℕ) (μ : ℝ) (s : ℕ) {d : ℝ} (hd : 0 ≤ d) : Set (Option ι → Polyfold.CylinderSobolev.H s hd) :=
  {u | ∀ᵐ y ∂cyl, ∃ (a : ℝ) (w : E), vecE ι (vl u y) = (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (γ ((k * y.2 + μ : ℝ) : S¹)) w)}

theorem tan_eq_tanSec (c : OrbitChart E φ.loop ι) {G : Frame (SumV F) (Option ι)} (hG : G.G = c.frameK P) (μ : ℝ) (s : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    G.tan (μ / P.k) s hd = c.tanSec P.k μ s hd := by
  have hk := P.k_pos.ne'
  ext u
  change (∀ᵐ y ∂cyl, vl u y ∈ range (G.G (y.2 + μ / P.k))) ↔ ∀ᵐ y ∂cyl, ∃ (a : ℝ) (w : E),
    vecE ι (vl u y) = (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (φ.loop ((P.k * y.2 + μ : ℝ) : S¹)) w)
  refine eventually_congr (Eventually.of_forall fun y => ?_)
  rw [← c.mem_range_frame P.minPeriod_pos.ne', hG, OrbitChart.frameK, mul_add, mul_div_cancel₀ _ hk]
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v, by rw [← hv]; exact ((vecE ι).apply_symm_apply _).symm⟩
  · rintro ⟨v, hv⟩; exact ⟨v, (vecE ι).injective (((vecE ι).apply_symm_apply _).trans hv)⟩

/-- If `card ι = dim Q`, all maps are tangential. -/
theorem OrbitChart.tanSec_eq_univ {γ : S¹ → Q} (c : OrbitChart E γ ι) (hι : Fintype.card ι = finrank ℝ E) (k : ℕ) (μ : ℝ) (s : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    c.tanSec k μ s hd = univ := eq_univ_of_forall fun u => ae_of_all _ fun y => by
  let L : E →L[ℝ] (ι → ℝ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (γ ((k * y.2 + μ : ℝ) : S¹))
  have hL : Injective (L : E →ₗ[ℝ] (ι → ℝ)) := c.inj _
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_fintype_fun_eq_card, hι])).1 hL (vecE ι (vl u y)).2
  exact ⟨(vecE ι (vl u y)).1, w, Prod.ext rfl hw.symm⟩

/-- Two matrices with the same entries at `p`. -/
theorem app_congr {κ' ι' : Type} [Fintype ι'] {A B : LoopMat W κ' ι'} {p : W} (h : ∀ i j t, A.B i j (p, t) = B.B i j (p, t)) (t : ℝ) (x : ι' → ℝ) :
    A.app p t x = B.app p t x := funext fun i => Finset.sum_congr rfl fun j _ => by rw [h]

section Main

variable [T2Space Q] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

variable (W) in
/-- **The operator over a periodic orbit.**  Let `([γ], T, k)` be a periodic orbit, `γ` a representative, `c` a map to `ℝ^ι` which is smooth near `γ` and
immersive along `γ`, and let the weights `δ_m < 2π` be admissible for `(γ, J)` (so the orbit is non-degenerate).  For every level `m` there is a constant `C` such
that for every extension `𝐉` of `J̃`, every phase `μ` and every parameter `p`: the map `(u, c) ↦ ∂_s u + 𝐉 ∂_t u + S u - 2β'(s)(c₁ X₁ + c₂ X₂)` is a bijection of the
tangential maps in `H^{ℓ+1+m,δ_m}` times `ℝ²` onto the tangential maps in `H^{ℓ+m,δ_m}`, and `‖(u, c)‖ ≤ C ‖f‖` for the image `f` of `(u, c)`. -/
theorem frozen_orbit (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι)
    (hδ : ∀ m, IsAdmissibleWeight J P (δ m) ∧ δ m < 2 * Real.pi) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (D : CRData W ι) (p : W) (μ : ℝ), c.IsFrozenAt J P.k D p μ → ∀ (A S : LoopMat W (Option ι) (Option ι)) (X : LoopMat W (Option ι) (Fin 2)),
      (∀ i j t, A.B i j (p, t) = (crMatJ D).B i j (p, t)) → (∀ i j t, S.B i j (p, t) = (crMatS D).B i j (p, t)) →
      (∀ i j t, X.B i j (p, t) = (crMatX D P.k).B i j (p, t)) →
      BijOn (frozenOp hℓ m (δ_nonneg δ h0 hmono m) hβ A S X p) (c.tanSec P.k μ (ℓ + 1 + m) (δ_nonneg δ h0 hmono m) ×ˢ univ)
        (c.tanSec P.k μ (ℓ + m) (δ_nonneg δ h0 hmono m)) ∧
      ∀ y ∈ c.tanSec P.k μ (ℓ + 1 + m) (δ_nonneg δ h0 hmono m) ×ˢ (univ : Set (Fin 2 → ℝ)),
        ‖y‖ ≤ C * ‖frozenOp hℓ m (δ_nonneg δ h0 hmono m) hβ A S X p y‖ := by
  obtain ⟨φ, hφγ⟩ := lemma_18_13_std (J := J) hP γ hγ
  have hφ : φ.IsFor P := ⟨γ, hγ, hφγ⟩
  revert c
  rw [← hφγ]
  intro c
  have hspec : ∀ ν ∈ specSet (asymOp (stdCS (n - 1)) (skewLoop (stdCS (n - 1)) (asymLoop φ P))), δ m < |ν| := fun ν hν => by
    rw [asymOp_skewLoop, ← jSpectrum_eq hP hφ] at hν
    by_contra hle
    exact (eq_empty_iff_forall_notMem.1 (hδ m).1.2) ν ⟨hν, abs_le.1 (not_lt.1 hle)⟩
  have hpos : 0 < δ m := (hδ m).1.1
  have hz : (0 : ℝ) ∉ specSet (asymOp (stdCS (n - 1)) (skewLoop (stdCS (n - 1)) (asymLoop φ P))) := fun h => by
    have := hspec 0 h; rw [abs_zero] at this; linarith
  obtain ⟨e, e0, e1⟩ := exists_kerBasis hz P.minPeriod_pos.ne'
  obtain ⟨G, hG⟩ := exists_frame (c.contDiff_frameK P) (c.frameK_add_one P) (c.injective_frameK P)
  have he : (fun j => (e j : C(S¹, SumV (GWMemoir.StdE (n - 1))))) =
      fun j : Fin 2 => if j = 0 then cstLoop _ 1 else cstLoop _ (P.minPeriod * Complex.I) := by
    funext j; fin_cases j
    · exact e0
    · exact e1
  have hs := spec_sum (hδ m).2 hspec
  have hS := isSymm_asymS hP hφ
  have hsm := isLoopSmooth_asymS φ P
  obtain ⟨C, hC, hb⟩ := frozen_bound (F := G) W e hℓ m hpos hs hS hsm hβ
  refine ⟨C, hC, fun D p μ hD A S X hA hS' hX => ?_⟩
  have hI := intertwines_orbit hP hφ hG hD
  rw [← he] at hI
  have hI' : G.Intertwines (sumCS (stdCS (n - 1))) (asymS φ P) (fun j => (e j : C(S¹, SumV (GWMemoir.StdE (n - 1))))) A S X p (μ / P.k) :=
    ⟨fun t v => by rw [app_congr hA]; exact hI.J_eq t v, fun t v => by rw [app_congr hA, app_congr hS']; exact hI.S_eq t v,
      fun t x => by rw [app_congr hX]; exact hI.X_eq t x⟩
  rw [← tan_eq_tanSec c hG, ← tan_eq_tanSec c hG]
  exact ⟨frozen_bijOn hI' hℓ hpos hs hS hsm hβ, hb A S X p _ hI'⟩

/-- **The statement (F)** of `SFT.Filler`, for `card ι = dim Q`: over a periodic orbit with admissible weights, for every phase and on every level. -/
theorem isoAt_orbit (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι)
    (hι : Fintype.card ι = finrank ℝ E) (hδ : ∀ m, IsAdmissibleWeight J P (δ m) ∧ δ m < 2 * Real.pi)
    (N : NeckData W (Option ι) (Fin 2)) {D : CRData W ι} {p : W} {μ : ℝ} (hD : c.IsFrozenAt J P.k D p μ)
    (hA : ∀ i j t, N.Jx.B i j (p, t) = (crMatJ D).B i j (p, t)) (hS : ∀ i j t, N.Sx.B i j (p, t) = (crMatS D).B i j (p, t))
    (hX : ∀ i j t, N.Xx.B i j (p, t) = (crMatX D P.k).B i j (p, t)) : N.IsoAt hℓ δ h0 hmono hβ p := fun m => by
  obtain ⟨C, -, h⟩ := frozen_orbit W hℓ h0 hmono hβ hP hγ c hδ m
  have h1 := (h D p μ hD _ _ _ hA hS hX).1
  rw [c.tanSec_eq_univ hι, c.tanSec_eq_univ hι, univ_prod_univ] at h1
  rw [cylOp_eq_frozenOp]
  exact bijOn_univ.1 h1

variable (W) in
/-- **The bound in (F)**, with a constant independent of the phase. -/
theorem bound_orbit (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι)
    (hι : Fintype.card ι = finrank ℝ E) (hδ : ∀ m, IsAdmissibleWeight J P (δ m) ∧ δ m < 2 * Real.pi) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (N : NeckData W (Option ι) (Fin 2)) (D : CRData W ι) (p : W) (μ : ℝ), c.IsFrozenAt J P.k D p μ →
      (∀ i j t, N.Jx.B i j (p, t) = (crMatJ D).B i j (p, t)) → (∀ i j t, N.Sx.B i j (p, t) = (crMatS D).B i j (p, t)) →
      (∀ i j t, N.Xx.B i j (p, t) = (crMatX D P.k).B i j (p, t)) → ∀ y, ‖y‖ ≤ C * ‖N.cylOp hℓ δ h0 hmono hβ 0 p m y‖ := by
  obtain ⟨C, hC, h⟩ := frozen_orbit W hℓ h0 hmono hβ hP hγ c hδ m
  refine ⟨C, hC, fun N D p μ hD hA hS hX y => ?_⟩
  have h1 := (h D p μ hD _ _ _ hA hS hX).2 y
  rw [c.tanSec_eq_univ hι, univ_prod_univ] at h1
  exact h1 (mem_univ _)

end Main

end SFT.Fredholm
