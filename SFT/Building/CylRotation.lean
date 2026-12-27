import SFT.Building.MatchCount
import SFT.Building.CylRegular
import SFT.Building.FormEndOps
import SFT.Building.PiecesNearHol

/-!
# The automorphisms of the standard cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.1: the trivial cylinder `(s, t) ↦ (T s, γ(k t))` over a periodic orbit with covering number `k`.

The domain is the sphere with the punctures `0`, `∞`, and `pt (s, t)` is the point with the coordinates `(s, t)`.

* `CylEnd.shift q`: the automorphism `(s, t) ↦ (s, t) + q` of the domain; `shift_pt`, `shift_p0`, `shift_pI`.
* `CylEnd.dir_shift_z`, `CylEnd.dir_shift_e`: its effect on the directions at the two punctures.
* **`CylEnd.exists_eq_shift`**: an automorphism of the domain which fixes the punctures and preserves the trivial cylinder over an orbit is a rotation `(s, t) ↦ (s, t + b)` with `k b ∈ ℤ`.
* `CylEnd.isDirLimit_z`, `CylEnd.isDirLimit_e`: the limits of `u` along the rays at the punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

/-! ## 1. Multiplication on the sphere -/

open Classical in
/-- The multiplication by `l` on `S² = ℂ ∪ {∞}`. -/
def mulS (l : ℂ) (y : S2) : S2 := if y = inftyS then inftyS else zetaS.symm (l * zetaS y)

theorem mulS_infty (l : ℂ) : mulS l inftyS = inftyS := if_pos rfl

theorem mulS_of_ne (l : ℂ) {y : S2} (h : y ≠ inftyS) : mulS l y = zetaS.symm (l * zetaS y) := if_neg h

theorem mulS_symm (l z : ℂ) : mulS l (zetaS.symm z) = zetaS.symm (l * z) := by
  rw [mulS_of_ne l (mem_zetaS_source.1 (zetaS.map_target (mem_univ z))), zetaS_symm_apply]

theorem mulS_zero (l : ℂ) : mulS l zeroS = zeroS := by rw [zeroS, mulS_symm, mul_zero]

theorem mulS_mulS {l l' : ℂ} (h : l' * l = 1) (y : S2) : mulS l' (mulS l y) = y := by
  by_cases hy : y = inftyS
  · rw [hy, mulS_infty, mulS_infty]
  · rw [mulS_of_ne l hy, mulS_symm, ← mul_assoc, h, one_mul, zetaS.left_inv (mem_zetaS_source.2 hy)]

/-- The multiplication in the coordinate at `∞`. -/
theorem mulS_eta {l : ℂ} (hl : l ≠ 0) {y : S2} (h : y ≠ zeroS) : mulS l y = etaS.symm (l⁻¹ * etaS y) := by
  by_cases hy : y = inftyS
  · rw [hy, mulS_infty, etaS_inftyS, mul_zero, ← etaS_inftyS, etaS.left_inv inftyS_mem_etaS]
  · have h1 := mem_zetaS_source.2 hy
    rw [mulS_of_ne l hy, etaS_eq_inv h1 h, eta_symm (mul_ne_zero (inv_ne_zero hl) (inv_ne_zero (zetaS_ne_zero h1 h))), mul_inv, inv_inv, inv_inv]

theorem zetaS_mulS (l : ℂ) {y : S2} (h : y ≠ inftyS) : zetaS (mulS l y) = l * zetaS y := by rw [mulS_of_ne l h, zetaS_symm_apply]

theorem etaS_mulS {l : ℂ} (hl : l ≠ 0) {y : S2} (h : y ≠ zeroS) : etaS (mulS l y) = l⁻¹ * etaS y := by rw [mulS_eta hl h, etaS_symm_apply]

private theorem smooth_mul (φ : OpenPartialHomeomorph S2 ℂ) (h : HolChart jStd φ) (ht : φ.target = univ) (l : ℂ) {y : S2} (hy : y ∈ φ.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => φ.symm (l * φ x)) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun x => l * φ x) y :=
    ContMDiffAt.comp y (g := fun z : ℂ => l * z) (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt (h.smooth y hy)
  exact ContMDiffAt.comp y (g := φ.symm) (f := fun x => l * φ x) (h.smooth_symm _ (ht ▸ mem_univ _)) h1

theorem contMDiff_mulS {l : ℂ} (hl : l ≠ 0) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (mulS l) := fun y => by
  by_cases hy : y = inftyS
  · have h1 : y ∈ etaS.source := hy ▸ inftyS_mem_etaS
    refine (smooth_mul etaS holChart_etaS etaS_target l⁻¹ h1).congr_of_eventuallyEq ?_
    filter_upwards [etaS.open_source.mem_nhds h1] with x hx
    exact mulS_eta hl (mem_etaS_source.1 hx)
  · have h1 := mem_zetaS_source.2 hy
    refine (smooth_mul zetaS holChart_zetaS zetaS_target l h1).congr_of_eventuallyEq ?_
    filter_upwards [zetaS.open_source.mem_nhds h1] with x hx
    exact mulS_of_ne l (mem_zetaS_source.1 hx)

private theorem holo_mul {φ : OpenPartialHomeomorph S2 ℂ} (h : HolChart jStd φ) {f : S2 → S2} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f) {l : ℂ} {y : S2} (hy : y ∈ φ.source) (hy' : f y ∈ φ.source)
    (he : ∀ᶠ x in 𝓝 y, φ (f x) = l * φ x) :
    (∀ v, dC φ (f y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y v) = l * dC φ y v) ∧ ∀ v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y (jStd.J y v) : E2) = jStd.J (f y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y v) := by
  have h1 : ∀ v, dC φ (f y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y v) = l * dC φ y v := fun v => by
    have h2 := mfderiv_comp y ((h.smooth _ hy').mdifferentiableAt (by simp)) ((hf y).mdifferentiableAt (by simp))
    have h3 : φ ∘ f =ᶠ[𝓝 y] (fun z : ℂ => l * z) ∘ φ := he
    have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => l * z) (φ y) (ContinuousLinearMap.mul ℝ ℂ l) := (ContinuousLinearMap.mul ℝ ℂ l).hasFDerivAt.hasMFDerivAt
    have h5 := (h4.comp y ((h.smooth y hy).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h3.mfderiv_eq, h5] at h2
    exact (congrArg (fun L : E2 →L[ℝ] ℂ => L v) h2).symm
  refine ⟨h1, fun v => h.dC_injective hy' ?_⟩
  refine (h1 (jStd.J y v)).trans ((congrArg (l * ·) (h.holo y hy v)).trans (Eq.trans ?_ (h.holo _ hy' _).symm))
  refine (mul_left_comm _ _ _).trans (congrArg (Complex.I * ·) (h1 v).symm)

private theorem mulS_ne_infty {l : ℂ} {y : S2} (h : y ≠ inftyS) : mulS l y ≠ inftyS := by
  rw [mulS_of_ne l h]; exact mem_zetaS_source.1 (zetaS.map_target (mem_univ _))

private theorem mulS_ne_zero {l : ℂ} (hl : l ≠ 0) {y : S2} (h : y ≠ zeroS) : mulS l y ≠ zeroS := by
  rw [mulS_eta hl h]; exact mem_etaS_source.1 (etaS.map_target (mem_univ _))

theorem dC_mulS_zeta {l : ℂ} (hl : l ≠ 0) {y : S2} (h : y ≠ inftyS) (v : E2) : dC zetaS (mulS l y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mulS l) y v) = l * dC zetaS y v :=
  (holo_mul holChart_zetaS (contMDiff_mulS hl) (mem_zetaS_source.2 h) (mem_zetaS_source.2 (mulS_ne_infty h)) (by
    filter_upwards [zetaS.open_source.mem_nhds (mem_zetaS_source.2 h)] with x hx
    exact zetaS_mulS l (mem_zetaS_source.1 hx))).1 v

theorem dC_mulS_eta {l : ℂ} (hl : l ≠ 0) {y : S2} (h : y ≠ zeroS) (v : E2) : dC etaS (mulS l y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mulS l) y v) = l⁻¹ * dC etaS y v :=
  (holo_mul holChart_etaS (contMDiff_mulS hl) (mem_etaS_source.2 h) (mem_etaS_source.2 (mulS_ne_zero hl h)) (by
    filter_upwards [etaS.open_source.mem_nhds (mem_etaS_source.2 h)] with x hx
    exact etaS_mulS hl (mem_etaS_source.1 hx))).1 v

theorem holo_mulS {l : ℂ} (hl : l ≠ 0) (y : S2) (v : E2) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mulS l) y (jStd.J y v) : E2) = jStd.J (mulS l y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mulS l) y v) := by
  by_cases h : y = inftyS
  · have h : y ≠ zeroS := fun h' => zeroS_ne_inftyS (h'.symm.trans h)
    exact (holo_mul holChart_etaS (contMDiff_mulS hl) (mem_etaS_source.2 h) (mem_etaS_source.2 (mulS_ne_zero hl h)) (by
      filter_upwards [etaS.open_source.mem_nhds (mem_etaS_source.2 h)] with x hx
      exact etaS_mulS hl (mem_etaS_source.1 hx))).2 v
  · exact (holo_mul holChart_zetaS (contMDiff_mulS hl) (mem_zetaS_source.2 h) (mem_zetaS_source.2 (mulS_ne_infty h)) (by
      filter_upwards [zetaS.open_source.mem_nhds (mem_zetaS_source.2 h)] with x hx
      exact zetaS_mulS l (mem_zetaS_source.1 hx))).2 v

namespace CylEnd

/-! ## 2. The automorphisms of the cylinder -/

/-- **The automorphism `(s, t) ↦ (s, t) + q`** of the sphere with the punctures `0`, `∞`. -/
def shift (q : ℝ × ℝ) : Sp.Iso Sp where
  φ :=
    { toFun := fun y => sp () (mulS (expPolar q) y.2)
      invFun := fun y => sp () (mulS (expPolar q)⁻¹ y.2)
      left_inv := fun y => congrArg (sp ()) (mulS_mulS (inv_mul_cancel₀ (expPolar_ne_zero q)) y.2)
      right_inv := fun y => congrArg (sp ()) (mulS_mulS (mul_inv_cancel₀ (expPolar_ne_zero q)) y.2)
      contMDiff_toFun := fun y => by
        obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
        exact contMDiffAt_sp_iff.2 (((contMDiff_sigmaMk (M := fun _ : Unit => S2) ()).comp (contMDiff_mulS (expPolar_ne_zero q))) p)
      contMDiff_invFun := fun y => by
        obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
        exact contMDiffAt_sp_iff.2 (((contMDiff_sigmaMk (M := fun _ : Unit => S2) ()).comp (contMDiff_mulS (inv_ne_zero (expPolar_ne_zero q)))) p) }
  holo y := by
    obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
    have h0 := contMDiff_mulS (expPolar_ne_zero q)
    have h1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : (Sp).S => (sp () (mulS (expPolar q) y.2) : (Sp).S)) (sp () p) : E2 →L[ℝ] E2) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mulS (expPolar q)) p := by
      refine (mfderiv_sp (g := fun p => (sp () (mulS (expPolar q) p) : (Sp).S)) (fun _ => rfl) p).trans ?_
      have h4 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (Sigma.mk (β := fun _ : Unit => S2) ()) := contMDiff_sigmaMk (M := fun _ : Unit => S2) ()
      have h2 := mfderiv_comp p ((h4 (mulS (expPolar q) p)).mdifferentiableAt (by simp)) ((h0 p).mdifferentiableAt (by simp))
      have h3 := mfderiv_sigmaMk (M := fun _ : Unit => S2) (J₀ := 𝓘(ℝ, E2)) () (mulS (expPolar q) p)
      refine h2.trans (ContinuousLinearMap.ext fun v => ?_)
      exact congrArg (fun L : E2 →L[ℝ] E2 => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mulS (expPolar q)) p v)) h3
    refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg (fun L : E2 →L[ℝ] E2 => L (jStd.J p v)) h1).trans ((holo_mulS (expPolar_ne_zero q) p v).trans ?_)
    exact congrArg (fun L : E2 →L[ℝ] E2 => jStd.J (mulS (expPolar q) p) (L v)) h1.symm
  nodes := by
    have : (Sp).nodes = ∅ := nodes_spheres
    rw [this, image_empty]

theorem shift_sp (q : ℝ × ℝ) (y : S2) : (shift q).φ (sp () y) = sp () (mulS (expPolar q) y) := rfl

theorem shift_pt (q p : ℝ × ℝ) : (shift q).φ (pt p) = pt (p + q) := by
  rw [pt, shift_sp, mulS_symm, ← GWMemoir.General.expPolar_add, add_comm]; rfl

theorem shift_p0 (q : ℝ × ℝ) : (shift q).φ p0 = p0 := congrArg (sp ()) (mulS_zero _)

theorem shift_pI (q : ℝ × ℝ) : (shift q).φ pI = pI := congrArg (sp ()) (mulS_infty _)

/-- Every point different from the punctures has coordinates `(s, t)`. -/
theorem exists_pt_eq {y : Sp.S} (h0 : y ≠ p0) (hI : y ≠ pI) : ∃ p, pt p = y := by
  obtain ⟨⟨⟩, q, rfl⟩ := sp_surj y
  have h3 : q ≠ zeroS := fun h' => h0 (congrArg (sp ()) h')
  have h5 := mem_zetaS_source.2 fun h' : q = inftyS => hI (congrArg (sp ()) h')
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq (zetaS_ne_zero h5 h3)
  exact ⟨p, by rw [pt, hp, zetaS.left_inv h5]⟩

theorem continuous_cylPt : Continuous pt :=
  (isOpenEmbedding_sp ()).continuous.comp (continuousOn_univ.1 (zetaS.continuousOn_invFun.mono (zetaS_target ▸ subset_rfl)) |>.comp continuous_expPolar)

theorem pt_ne_p0 (p : ℝ × ℝ) : pt p ≠ p0 := fun h => expPolar_ne_zero p (by rw [← zt_pt, h]; exact hz.2.1)

theorem pt_ne_pI (p : ℝ × ℝ) : pt p ≠ pI := fun h => mem_zetaS_source.1 (zetaS.map_target (mem_univ (expPolar p))) (sp_inj.1 h).2

/-- Two automorphisms which fix the punctures and agree at the other points are equal. -/
theorem iso_ext {f g : Sp.Iso Sp} (h0 : f.φ p0 = g.φ p0) (hI : f.φ pI = g.φ pI) (h : ∀ p, f.φ (pt p) = g.φ (pt p)) : f = g := NodedSurface.Iso.ext fun y => by
  by_cases h1 : y = p0
  · rw [h1, h0]
  by_cases h2 : y = pI
  · rw [h2, hI]
  obtain ⟨p, rfl⟩ := exists_pt_eq h1 h2
  exact h p

/-! ## 3. The directions at the punctures -/

private theorem dφ_of_mul {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) (f : X.Iso X) (hx : f.φ x = x) {l : ℂ} (he : ∀ᶠ y in 𝓝 x, φ (f.φ y) = l * φ y) (v : E2) :
    X.dφ φ x (f.D x v) = l * X.dφ φ x v := by
  have hd := (hφ.2.2 x hφ.1).1
  have h2 := mfderiv_comp x (hx.symm ▸ hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (f.φ x)) (f.mdiff x)
  have h3 : φ ∘ f.φ =ᶠ[𝓝 x] (fun z : ℂ => l * z) ∘ φ := he
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => l * z) (φ x) (ContinuousLinearMap.mul ℝ ℂ l) := (ContinuousLinearMap.mul ℝ ℂ l).hasFDerivAt.hasMFDerivAt
  rw [h3.mfderiv_eq, (h4.comp x hd.hasMFDerivAt).mfderiv, hx] at h2
  exact (congrArg (fun L : E2 →L[ℝ] ℂ => L v) h2).symm

private theorem dir_of_mul {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) (f : X.Iso X) (hx : f.φ x = x) (q : ℝ × ℝ) (he : ∀ᶠ y in 𝓝 x, φ (f.φ y) = expPolar q * φ y) {v : E2} (hv : v ≠ 0) :
    X.dir φ x (f.D x v) = X.dir φ x v + (q.2 : S¹) := by
  obtain ⟨r, hr, θ, h⟩ := hφ.exists_dir hv
  rw [NodedSurface.dir_eq hr h, ← AddCircle.coe_add]
  refine NodedSurface.dir_eq (mul_pos (Real.exp_pos (-2 * Real.pi * q.1)) hr) ?_
  have e : expPolar q * Complex.exp (-2 * Real.pi * θ * Complex.I) = Complex.exp ((-2 * Real.pi * q.1 : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((θ + q.2 : ℝ) : ℂ) * Complex.I) := by
    rw [expPolar, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have e2 : ((Real.exp (-2 * Real.pi * q.1) * r : ℝ) : ℂ) = Complex.exp ((-2 * Real.pi * q.1 : ℝ) : ℂ) * r := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [dφ_of_mul hφ f hx he, h, mul_left_comm, e, e2, mul_left_comm]
  exact (mul_assoc _ _ _).symm

theorem mem_zt_source {y : S2} : sp () y ∈ (zt).source ↔ y ≠ inftyS := by
  have h : (zt).source = sp () '' zetaS.source := OpenPartialHomeomorph.lift_openEmbedding_source _ _
  rw [h, (isOpenEmbedding_sp ()).injective.mem_set_image, mem_zetaS_source]

theorem mem_et_source {y : S2} : sp () y ∈ (et).source ↔ y ≠ zeroS := by
  have h : (et).source = sp () '' etaS.source := OpenPartialHomeomorph.lift_openEmbedding_source _ _
  rw [h, (isOpenEmbedding_sp ()).injective.mem_set_image, mem_etaS_source]

/-- **The rotation adds its angle to the directions at `0`.** -/
theorem dir_shift_z (q : ℝ × ℝ) {v : E2} (hv : v ≠ 0) : Sp.dir zt p0 ((shift q).D p0 v) = Sp.dir zt p0 v + (q.2 : S¹) := by
  refine dir_of_mul hz (shift q) (shift_p0 q) q ?_ hv
  filter_upwards [zt.open_source.mem_nhds hz.1] with y hy
  obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
  exact (liftChart_sp () zetaS _).trans ((zetaS_mulS _ (mem_zt_source.1 hy)).trans (congrArg _ (liftChart_sp () zetaS _).symm))

/-- **It subtracts its angle from the directions at `∞`.** -/
theorem dir_shift_e (q : ℝ × ℝ) {v : E2} (hv : v ≠ 0) : Sp.dir et pI ((shift q).D pI v) = Sp.dir et pI v - (q.2 : S¹) := by
  rw [sub_eq_add_neg, ← AddCircle.coe_neg]
  refine dir_of_mul he (shift q) (shift_pI q) (-q) ?_ hv
  filter_upwards [et.open_source.mem_nhds he.1] with y hy
  obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
  rw [expPolar_neg]
  exact (liftChart_sp () etaS _).trans ((etaS_mulS (expPolar_ne_zero q) (mem_et_source.1 hy)).trans (congrArg _ (liftChart_sp () etaS _).symm))

/-- A rotation which preserves the direction of one vector at `0` is the identity. -/
theorem shift_eq_refl {b : ℝ} (h : (b : S¹) = 0) : shift (0, b) = NodedSurface.Iso.refl Sp := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  rw [zsmul_eq_mul, mul_one] at hm
  refine iso_ext (shift_p0 _) (shift_pI _) fun p => ?_
  rw [shift_pt, ← hm]
  change pt (p.1 + 0, p.2 + m) = pt p
  rw [add_zero, pt, expPolar_add_int]; rfl

/-! ## 4. The trivial cylinder -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q}

theorem coverCurve_nsmul (m : ℕ) (t : ℝ) : coverCurve γ m t = γ.1 (m • (t : S¹)) := by
  rw [coverCurve, ← AddCircle.coe_nsmul, nsmul_eq_mul]

theorem cylA_shift (q : ℝ × ℝ) (p : ℝ × ℝ) : cylA P ((shift q).φ (pt p)) = cylA P (pt p) + P.T * q.1 := by
  rw [shift_pt, cylA_pt, cylA_pt, Prod.fst_add, mul_add]

theorem cylU_shift (q : ℝ × ℝ) (h : P.k • (q.2 : S¹) = 0) (p : ℝ × ℝ) : cylU P γ ((shift q).φ (pt p)) = cylU P γ (pt p) := by
  rw [shift_pt, cylU_pt, cylU_pt, coverCurve_nsmul, coverCurve_nsmul, Prod.snd_add, AddCircle.coe_add, smul_add, h, add_zero]

/-- **The automorphisms of the trivial cylinder over `P` are the rotations by `b` with `k b ∈ ℤ`.** -/
theorem exists_eq_shift (f : Sp.Iso Sp) (h0 : f.φ p0 = p0) (hI : f.φ pI = pI) (ha : ∀ p, cylA P (f.φ (pt p)) = cylA P (pt p)) (hu : ∀ p, cylU P γ (f.φ (pt p)) = cylU P γ (pt p)) :
    ∃ b : ℝ, P.k • (b : S¹) = 0 ∧ f = shift (0, b) := by
  have h1 : ∀ p, ∃ p', pt p' = f.φ (pt p) := fun p =>
    exists_pt_eq (fun h => pt_ne_p0 p (f.φ.injective (h.trans h0.symm))) fun h => pt_ne_pI p (f.φ.injective (h.trans hI.symm))
  choose g hg using h1
  have hg1 : ∀ p, (g p).1 = p.1 := fun p => by
    have h2 := ha p
    rw [← hg, cylA_pt, cylA_pt] at h2
    exact mul_left_cancel₀ P.T_pos.ne' h2
  have hg2 : ∀ p, P.k • ((g p).2 : S¹) = P.k • (p.2 : S¹) := fun p => by
    have h2 := hu p
    rw [← hg, cylU_pt, cylU_pt, coverCurve_nsmul, coverCurve_nsmul] at h2
    exact γ.2.inj h2
  let ζ : ℝ × ℝ → ℂ := fun p => zt (f.φ (pt p)) * (expPolar p)⁻¹
  have hζ : ∀ p, ζ p = expPolar (g p - p) := fun p => by
    change zt _ * _ = _
    rw [← hg, zt_pt, sub_eq_add_neg, GWMemoir.General.expPolar_add, expPolar_neg]
  have hζ1 : ∀ p, ζ p ∈ {z : ℂ | z ^ P.k = 1} := fun p => by
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (show ((P.k * ((g p).2 - p.2) : ℝ) : S¹) = 0 by
      rw [mul_sub, AddCircle.coe_sub, ← nsmul_eq_mul, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_nsmul, hg2, sub_self])
    rw [zsmul_eq_mul, mul_one] at hm
    change ζ p ^ P.k = 1
    rw [hζ, expPolar, ← Complex.exp_nat_mul]
    refine Complex.exp_eq_one_iff.2 ⟨-m, ?_⟩
    have h3 : (g p - p).1 = 0 := by rw [Prod.fst_sub, hg1, sub_self]
    have h4 : (m : ℂ) = P.k * ((g p - p).2 : ℂ) := by rw [Prod.snd_sub]; exact_mod_cast hm
    rw [h3]; push_cast; rw [h4]; ring
  have hfin : {z : ℂ | z ^ P.k = 1}.Finite := by
    have h3 : (Polynomial.X ^ P.k - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by have := P.one_le; omega) 1
    refine (Polynomial.finite_setOfPred_isRoot h3).subset fun z hz => ?_
    simpa [Polynomial.IsRoot, sub_eq_zero] using hz
  have hcont : Continuous ζ := by
    have h3 : Continuous fun p => f.φ (pt p) := f.φ.continuous.comp continuous_cylPt
    refine Continuous.mul (continuous_iff_continuousAt.2 fun p => ?_) (continuous_expPolar.inv₀ expPolar_ne_zero)
    exact ContinuousAt.comp (f := fun p => f.φ (pt p)) (g := zt) (zt.continuousAt (hg p ▸ pt_zs (g p))) h3.continuousAt
  have hconst : ∀ p, ζ p = ζ 0 := fun p =>
    hfin.countable.isTotallyDisconnected _ (range_subset_iff.2 hζ1) (isPreconnected_range hcont) ⟨p, rfl⟩ ⟨0, rfl⟩
  refine ⟨(g 0).2, by have := hg2 0; simpa using this, iso_ext (h0.trans (shift_p0 _).symm) (hI.trans (shift_pI _).symm) fun p => ?_⟩
  have h5 : (0, (g 0).2) = g 0 - 0 := Prod.ext (by rw [Prod.fst_sub, hg1]; simp) (by simp)
  rw [shift_pt, ← hg, pt, pt, h5, GWMemoir.General.expPolar_add, ← hζ, ← hconst p, hζ, ← GWMemoir.General.expPolar_add, add_sub_cancel]

theorem endRep_z (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : Sp.EndRep k δ 1 P (cylA P) (cylU P γ) zt 0 γ where
  a_cls := by
    refine (congrArg (P1WiEnd k δ) (funext fun p => ?_)).mp (EndSystem.p1WiEnd_zero hδ)
    rw [polar_z, cylA_pt]; ring
  u_cls f _ := by
    refine (congrArg (P1WiEnd k δ) (funext fun p => ?_)).mp (EndSystem.p1WiEnd_zero hδ)
    rw [polar_z, cylU_pt, one_mul, coverCurve, sub_self]

theorem endRep_e (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : Sp.EndRep k δ (-1) P (cylA P) (cylU P γ) et 0 γ where
  a_cls := by
    refine (congrArg (P1WiEnd k δ) (funext fun p => ?_)).mp (EndSystem.p1WiEnd_zero hδ)
    rw [polar_e, cylA_pt, Prod.fst_neg]; ring
  u_cls f _ := by
    refine (congrArg (P1WiEnd k δ) (funext fun p => ?_)).mp (EndSystem.p1WiEnd_zero hδ)
    rw [polar_e, cylU_pt, coverCurve, Prod.snd_neg, show (P.k : ℝ) * -p.2 = -1 * P.k * p.2 by ring, sub_self]

/-- **The limits of `u` along the rays at `0`.** -/
theorem isDirLimit_z {v : E2} (hv : v ≠ 0) {q : Q} : Sp.IsDirLimit (cylU P γ) p0 v q ↔ q = γ.1 (P.k • Sp.dir zt p0 v) := by
  obtain ⟨r, hr, θ, h⟩ := hz.exists_dir hv
  have hπ : (1 : ℝ) < 2 * Real.pi := by have := Real.pi_gt_three; linarith
  rw [(endRep_z (P := P) (γ := γ) 3 zero_le_one).isDirLimit_iff (Or.inl rfl) le_rfl hπ hz hr h, NodedSurface.dir_eq hr h, ← AddCircle.coe_nsmul, nsmul_eq_mul, one_mul]

/-- **The limits of `u` along the rays at `∞`.** -/
theorem isDirLimit_e {v : E2} (hv : v ≠ 0) {q : Q} : Sp.IsDirLimit (cylU P γ) pI v q ↔ q = γ.1 (-(P.k • Sp.dir et pI v)) := by
  obtain ⟨r, hr, θ, h⟩ := he.exists_dir hv
  have hπ : (1 : ℝ) < 2 * Real.pi := by have := Real.pi_gt_three; linarith
  rw [(endRep_e (P := P) (γ := γ) 3 zero_le_one).isDirLimit_iff (Or.inr rfl) le_rfl hπ he hr h, NodedSurface.dir_eq hr h, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_neg, neg_one_mul, neg_mul]

end CylEnd

end SFT
