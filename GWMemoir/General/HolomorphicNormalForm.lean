import GWMemoir.General.SemilinearRemovable

/-!
# `J`-holomorphic maps in a chart: the frame adapted to `J` and the normal form

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.3 and Remark 4.10 (p. 104).  A smooth field `J` of complex structures on an open set
of `E` is given (an almost complex structure read in a chart), and `J₀ = J(y₀)`.

* `frame J y₀ y = Φ(y) = ½ (1 - J(y) J₀)`: it satisfies `J(y) Φ(y) = Φ(y) J₀` and `Φ(y₀) = 1`;
  `FrameDomain`: an open set on which `Φ` is invertible; `exists_frameDomain`.
* `IsLocalCurve J O f`: `f_t = J(f) f_s` on `O ⊆ ℂ`; `frameVec`: the vector `v` with
  `f_s = Φ(f) v`, `f_t = Φ(f) J₀ v`.
* **`IsLocalCurve.dbar_frameVec`**: `∂̄v = ½ b(f)(v, v)`, `∂̄ = ½ (∂_s + J₀ ∂_t)`, with
  `b(y)(v, v) = J₀ Φ⁻¹ ((DΦ Φv) J₀v - (DΦ ΦJ₀v) v)`: no second derivatives of `f` occur.
* **`IsLocalCurve.isDbarSolution`**: for `v = ε w` the triple `(f, w, ε)` solves an equation
  `∂̄U = H(U)` with `H` smooth.
* **`exists_frameVec_value_bound`**: `|v(c)| ≤ C (r⁻² ∫_{B_r(c)} |v| + r sup |v|²)`.
* **`exists_curve_iteratedFDeriv_bound`**, **`exists_curve_fderiv_bound`**: all derivatives of `f`
  are bounded, and those of `Df` are bounded by `C sup |v|`.
* **`exists_curve_extension`**: a bounded `f` with bounded `v` on a punctured disc extends smoothly.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff Real
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The frame -/

/-- The frame `Φ(y) = ½ (1 - J(y) J(y₀))`. -/
def frame (Jc : E → E →L[ℝ] E) (y₀ y : E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E - (Jc y).comp (Jc y₀))

lemma frame_apply (Jc : E → E →L[ℝ] E) (y₀ y v : E) :
    frame Jc y₀ y v = (1 / 2 : ℝ) • (v - Jc y (Jc y₀ v)) := rfl

lemma frame_self {Jc : E → E →L[ℝ] E} {y₀ : E} (h : ∀ v, Jc y₀ (Jc y₀ v) = -v) :
    frame Jc y₀ y₀ = ContinuousLinearMap.id ℝ E := by
  ext v; rw [frame_apply, h]; simp only [ContinuousLinearMap.id_apply]; module

/-- `Φ(y) J₀ = J(y) Φ(y)`. -/
lemma frame_J {Jc : E → E →L[ℝ] E} {y₀ y : E} (h₀ : ∀ v, Jc y₀ (Jc y₀ v) = -v)
    (h : ∀ v, Jc y (Jc y v) = -v) (v : E) :
    frame Jc y₀ y (Jc y₀ v) = Jc y (frame Jc y₀ y v) := by
  simp only [frame_apply, h₀, map_smul, map_sub, map_neg, h]; module

/-- An open set on which `J` is a smooth field of complex structures and the frame based at `y₀`
is invertible. -/
structure FrameDomain (Jc : E → E →L[ℝ] E) (y₀ : E) (Ω : Set E) : Prop where
  isOpen : IsOpen Ω
  mem : y₀ ∈ Ω
  smooth : ContDiffOn ℝ ∞ Jc Ω
  sq : ∀ y ∈ Ω, ∀ v, Jc y (Jc y v) = -v
  unit : ∀ y ∈ Ω, IsUnit (frame Jc y₀ y)

lemma contDiffOn_frame {Jc : E → E →L[ℝ] E} {Ω : Set E} (h : ContDiffOn ℝ ∞ Jc Ω) (y₀ : E) :
    ContDiffOn ℝ ∞ (frame Jc y₀) Ω :=
  (contDiffOn_const.sub (h.clm_comp contDiffOn_const)).const_smul (1 / 2 : ℝ)

/-- The frame is invertible near `y₀`. -/
theorem exists_frameDomain {Jc : E → E →L[ℝ] E} {W : Set E} (hW : IsOpen W)
    (hs : ContDiffOn ℝ ∞ Jc W) (hsq : ∀ y ∈ W, ∀ v, Jc y (Jc y v) = -v) {y₀ : E} (hy : y₀ ∈ W) :
    ∃ R > 0, ball y₀ R ⊆ W ∧ FrameDomain Jc y₀ (ball y₀ R) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : ContinuousAt (frame Jc y₀) y₀ :=
    ((contDiffOn_frame hs y₀).contDiffAt (hW.mem_nhds hy)).continuousAt
  have h2 : ∀ᶠ y in 𝓝 y₀, IsUnit (frame Jc y₀ y) := by
    refine h1.eventually (Units.isOpen.mem_nhds ?_)
    rw [mem_ofPred, frame_self (hsq y₀ hy)]; exact isUnit_one
  obtain ⟨R, hR, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (hW.eventually_mem hy))
  exact ⟨R, hR, fun y hy' => (h3 y hy').2, isOpen_ball, mem_ball_self hR,
    hs.mono fun y hy' => (h3 y hy').2, fun y hy' => hsq y (h3 y hy').2, fun y hy' => (h3 y hy').1⟩

namespace FrameDomain

variable {Jc : E → E →L[ℝ] E} {y₀ : E} {Ω : Set E}

lemma mono (h : FrameDomain Jc y₀ Ω) {Ω' : Set E} (hs : Ω' ⊆ Ω) (ho : IsOpen Ω') (hm : y₀ ∈ Ω') :
    FrameDomain Jc y₀ Ω' :=
  ⟨ho, hm, h.smooth.mono hs, fun y hy => h.sq y (hs hy), fun y hy => h.unit y (hs hy)⟩

lemma sq₀ (h : FrameDomain Jc y₀ Ω) : ∀ v, Jc y₀ (Jc y₀ v) = -v := h.sq y₀ h.mem

lemma inverse_frame (h : FrameDomain Jc y₀ Ω) {y : E} (hy : y ∈ Ω) (v : E) :
    Ring.inverse (frame Jc y₀ y) (frame Jc y₀ y v) = v :=
  congrArg (fun A : E →L[ℝ] E => A v) (Ring.inverse_mul_cancel _ (h.unit y hy))

lemma frame_inverse (h : FrameDomain Jc y₀ Ω) {y : E} (hy : y ∈ Ω) (v : E) :
    frame Jc y₀ y (Ring.inverse (frame Jc y₀ y) v) = v :=
  congrArg (fun A : E →L[ℝ] E => A v) (Ring.mul_inverse_cancel _ (h.unit y hy))

lemma contDiffOn_inverse (h : FrameDomain Jc y₀ Ω) :
    ContDiffOn ℝ ∞ (fun y => Ring.inverse (frame Jc y₀ y)) Ω := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro y hy
  obtain ⟨a, ha⟩ := h.unit y hy
  have h1 : ContDiffAt ℝ ∞ (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (frame Jc y₀ y) := by
    rw [← ha]; exact contDiffAt_ringInverse ℝ a
  exact (h1.comp y ((contDiffOn_frame h.smooth y₀).contDiffAt
    (h.isOpen.mem_nhds hy))).contDiffWithinAt

end FrameDomain

/-! ## 2. The equation in the frame -/

/-- The quadratic term `b(y)(v, v) = J₀ Φ⁻¹ ((DΦ Φv) J₀v - (DΦ ΦJ₀v) v)`. -/
def frameQuad (Jc : E → E →L[ℝ] E) (y₀ y v : E) : E :=
  Jc y₀ (Ring.inverse (frame Jc y₀ y)
    ((fderiv ℝ (frame Jc y₀) y (frame Jc y₀ y v)) (Jc y₀ v) -
      (fderiv ℝ (frame Jc y₀) y (frame Jc y₀ y (Jc y₀ v))) v))

lemma frameQuad_smul (Jc : E → E →L[ℝ] E) (y₀ y v : E) (c : ℝ) :
    frameQuad Jc y₀ y (c • v) = (c * c) • frameQuad Jc y₀ y v := by
  simp only [frameQuad, map_smul, smul_apply, map_sub, mul_smul, smul_sub]

/-- `f_t = J(f) f_s` on `O`: a `J`-holomorphic map read in a chart. -/
structure IsLocalCurve (Jc : E → E →L[ℝ] E) (O : Set ℂ) (f : ℂ → E) : Prop where
  smooth : ContDiffOn ℝ ∞ f O
  holo : ∀ z ∈ O, fderiv ℝ f z Complex.I = Jc (f z) (fderiv ℝ f z 1)

lemma IsLocalCurve.mono {Jc : E → E →L[ℝ] E} {O O' : Set ℂ} {f : ℂ → E} (h : IsLocalCurve Jc O f)
    (hO : O' ⊆ O) : IsLocalCurve Jc O' f :=
  ⟨h.smooth.mono hO, fun z hz => h.holo z (hO hz)⟩

/-- The derivative `f_s` in the frame. -/
def frameVec (Jc : E → E →L[ℝ] E) (y₀ : E) (f : ℂ → E) (z : ℂ) : E :=
  Ring.inverse (frame Jc y₀ (f z)) (fderiv ℝ f z 1)

namespace IsLocalCurve

variable {Jc : E → E →L[ℝ] E} {y₀ : E} {Ω : Set E} {O : Set ℂ} {f : ℂ → E}

lemma fderiv_one (hΩ : FrameDomain Jc y₀ Ω) (hm : MapsTo f O Ω) {z : ℂ} (hz : z ∈ O) :
    fderiv ℝ f z 1 = frame Jc y₀ (f z) (frameVec Jc y₀ f z) :=
  (hΩ.frame_inverse (hm hz) _).symm

lemma fderiv_I (h : IsLocalCurve Jc O f) (hΩ : FrameDomain Jc y₀ Ω) (hm : MapsTo f O Ω) {z : ℂ}
    (hz : z ∈ O) :
    fderiv ℝ f z Complex.I = frame Jc y₀ (f z) (Jc y₀ (frameVec Jc y₀ f z)) := by
  rw [h.holo z hz, frame_J hΩ.sq₀ (hΩ.sq _ (hm hz)), ← fderiv_one hΩ hm hz]

lemma contDiffOn_frameVec (h : IsLocalCurve Jc O f) (hΩ : FrameDomain Jc y₀ Ω) (hO : IsOpen O)
    (hm : MapsTo f O Ω) : ContDiffOn ℝ ∞ (frameVec Jc y₀ f) O :=
  (hΩ.contDiffOn_inverse.comp h.smooth hm).clm_apply
    ((h.smooth.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const)

/-- **The equation for the derivative in the frame**: `∂̄v = ½ b(f)(v, v)`. -/
theorem dbar_frameVec (h : IsLocalCurve Jc O f) (hΩ : FrameDomain Jc y₀ Ω) (hO : IsOpen O)
    (hm : MapsTo f O Ω) {z : ℂ} (hz : z ∈ O) :
    dbar (Jc y₀) (frameVec Jc y₀ f) z =
      (1 / 2 : ℝ) • frameQuad Jc y₀ (f z) (frameVec Jc y₀ f z) := by
  set v := frameVec Jc y₀ f with hv
  have hfz : ContDiffAt ℝ ∞ f z := h.smooth.contDiffAt (hO.mem_nhds hz)
  have hfd : HasFDerivAt f (fderiv ℝ f z) z := (hfz.differentiableAt (by simp)).hasFDerivAt
  have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    (((h.smooth.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt
      (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hvd : HasFDerivAt v (fderiv ℝ v z) z :=
    (((h.contDiffOn_frameVec hΩ hO hm).contDiffAt (hO.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have hΦ : HasFDerivAt (frame Jc y₀) (fderiv ℝ (frame Jc y₀) (f z)) (f z) :=
    (((contDiffOn_frame hΩ.smooth y₀).contDiffAt
      (hΩ.isOpen.mem_nhds (hm hz))).differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt (fun w => frame Jc y₀ (f w))
      ((fderiv ℝ (frame Jc y₀) (f z)).comp (fderiv ℝ f z)) z := hΦ.comp z hfd
  have hsymm := (hfz.isSymmSndFDerivAt (by simpa using two_le_infty)).eq Complex.I 1
  -- the derivative of `f_s = Φ(f) v`
  have h1 : ∀ w, fderiv ℝ (fderiv ℝ f) z w 1 =
      (fderiv ℝ (frame Jc y₀) (f z) (fderiv ℝ f z w)) (v z) +
        frame Jc y₀ (f z) (fderiv ℝ v z w) := by
    intro w
    have e : (fun x => fderiv ℝ f x 1) =ᶠ[𝓝 z] fun x => frame Jc y₀ (f x) (v x) := by
      filter_upwards [hO.mem_nhds hz] with x hx using fderiv_one hΩ hm hx
    have e1 := ((hf2.clm_apply (hasFDerivAt_const (1 : ℂ) z)).congr_of_eventuallyEq e.symm).unique
      (hA.clm_apply hvd)
    have e2 := congrArg (fun A : ℂ →L[ℝ] E => A w) e1
    simpa [add_comm] using e2
  have h2 : ∀ w, fderiv ℝ (fderiv ℝ f) z w Complex.I =
      (fderiv ℝ (frame Jc y₀) (f z) (fderiv ℝ f z w)) (Jc y₀ (v z)) +
        frame Jc y₀ (f z) (Jc y₀ (fderiv ℝ v z w)) := by
    intro w
    have e : (fun x => fderiv ℝ f x Complex.I) =ᶠ[𝓝 z]
        fun x => frame Jc y₀ (f x) (Jc y₀ (v x)) := by
      filter_upwards [hO.mem_nhds hz] with x hx using h.fderiv_I hΩ hm hx
    have e1 := ((hf2.clm_apply (hasFDerivAt_const Complex.I z)).congr_of_eventuallyEq
      e.symm).unique (hA.clm_apply ((Jc y₀).hasFDerivAt.comp z hvd))
    have e2 := congrArg (fun A : ℂ →L[ℝ] E => A w) e1
    simpa [add_comm] using e2
  rw [h1, h2, h.fderiv_I hΩ hm hz, fderiv_one hΩ hm hz] at hsymm
  change _ = (1 / 2 : ℝ) • frameQuad Jc y₀ (f z) (v z)
  rw [dbar]
  congr 1
  have h3 : frame Jc y₀ (f z) (fderiv ℝ v z Complex.I - Jc y₀ (fderiv ℝ v z 1)) =
      (fderiv ℝ (frame Jc y₀) (f z) (frame Jc y₀ (f z) (v z))) (Jc y₀ (v z)) -
      (fderiv ℝ (frame Jc y₀) (f z) (frame Jc y₀ (f z) (Jc y₀ (v z)))) (v z) := by
    rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm, hsymm, add_comm]
  rw [frameQuad, ← h3, hΩ.inverse_frame (hm hz), map_sub, hΩ.sq₀]
  abel

end IsLocalCurve

/-- The complex structure on the space of the triples `(f, w, ε)`. -/
def nfJ (J₀ : E →L[ℝ] E) : (E × E × ℂ) →L[ℝ] (E × E × ℂ) :=
  J₀.prodMap (J₀.prodMap (ContinuousLinearMap.mul ℝ ℂ Complex.I))

lemma nfJ_sq {J₀ : E →L[ℝ] E} (h : ∀ v, J₀ (J₀ v) = -v) (p : E × E × ℂ) :
    nfJ J₀ (nfJ J₀ p) = -p := by
  refine Prod.ext (h _) (Prod.ext (h _) ?_)
  change Complex.I * (Complex.I * p.2.2) = -p.2.2
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- The right-hand side of the normal form. -/
def nfH (Jc : E → E →L[ℝ] E) (y₀ : E) (p : E × E × ℂ) : E × E × ℂ :=
  ((p.2.2.re / 2) • (frame Jc y₀ p.1 p.2.1 + Jc y₀ (frame Jc y₀ p.1 (Jc y₀ p.2.1))),
    (p.2.2.re / 2) • frameQuad Jc y₀ p.1 p.2.1, 0)

lemma FrameDomain.contDiffOn_nfH {Jc : E → E →L[ℝ] E} {y₀ : E} {Ω : Set E}
    (h : FrameDomain Jc y₀ Ω) : ContDiffOn ℝ ∞ (nfH Jc y₀) (Ω ×ˢ univ) := by
  have hm : MapsTo Prod.fst (Ω ×ˢ (univ : Set (E × ℂ))) Ω := fun p hp => hp.1
  have hΦ : ContDiffOn ℝ ∞ (fun p : E × E × ℂ => frame Jc y₀ p.1) (Ω ×ˢ univ) :=
    (contDiffOn_frame h.smooth y₀).comp contDiffOn_fst hm
  have hΨ : ContDiffOn ℝ ∞ (fun p : E × E × ℂ => Ring.inverse (frame Jc y₀ p.1)) (Ω ×ˢ univ) :=
    h.contDiffOn_inverse.comp contDiffOn_fst hm
  have hD : ContDiffOn ℝ ∞ (fun p : E × E × ℂ => fderiv ℝ (frame Jc y₀) p.1) (Ω ×ˢ univ) :=
    ((contDiffOn_frame h.smooth y₀).fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).comp
      contDiffOn_fst hm
  have hw : ContDiffOn ℝ ∞ (fun p : E × E × ℂ => p.2.1) (Ω ×ˢ univ) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hJw : ContDiffOn ℝ ∞ (fun p : E × E × ℂ => Jc y₀ p.2.1) (Ω ×ˢ univ) :=
    (Jc y₀).contDiff.comp_contDiffOn hw
  have he : ContDiffOn ℝ ∞ (fun p : E × E × ℂ => p.2.2.re / 2) (Ω ×ˢ univ) :=
    ((Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).div_const 2).contDiffOn
  refine (he.smul ((hΦ.clm_apply hw).add ((Jc y₀).contDiff.comp_contDiffOn
    (hΦ.clm_apply hJw)))).prodMk ((he.smul ((Jc y₀).contDiff.comp_contDiffOn
      (hΨ.clm_apply (((hD.clm_apply (hΦ.clm_apply hw)).clm_apply hJw).sub
        ((hD.clm_apply (hΦ.clm_apply hJw)).clm_apply hw))))).prodMk contDiffOn_const)

/-- **The normal form**: for `v = ε w` the triple `(f, w, ε)` solves `∂̄U = H(U)`. -/
theorem IsLocalCurve.isDbarSolution {Jc : E → E →L[ℝ] E} {y₀ : E} {Ω K : Set E} {O : Set ℂ}
    {f : ℂ → E} (h : IsLocalCurve Jc O f) (hΩ : FrameDomain Jc y₀ Ω) (hO : IsOpen O) (hK : K ⊆ Ω)
    (hm : MapsTo f O K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hv : ∀ z ∈ O, ‖frameVec Jc y₀ f z‖ ≤ ε) :
    IsDbarSolution (nfJ (Jc y₀)) (nfH Jc y₀) (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)) O
      fun z => (f z, ε⁻¹ • frameVec Jc y₀ f z, (ε : ℂ)) := by
  have hm' : MapsTo f O Ω := fun z hz => hK (hm hz)
  have hvs := h.contDiffOn_frameVec hΩ hO hm'
  refine ⟨h.smooth.prodMk ((hvs.const_smul ε⁻¹).prodMk contDiffOn_const), fun z hz => ?_,
    fun z hz => ?_⟩
  · refine ⟨hm hz, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
        inv_mul_le_iff₀ hε, mul_one]
      exact hv z hz
    · simpa [abs_of_pos hε] using hε1
  · have hfd := ((h.smooth.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hvd := ((hvs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hd := (hfd.prodMk ((hvd.fun_const_smul ε⁻¹).prodMk (hasFDerivAt_const (ε : ℂ) z))).fderiv
    have e0 : frameVec Jc y₀ f z = ε • (ε⁻¹ • frameVec Jc y₀ f z) :=
      (smul_inv_smul₀ hε.ne' _).symm
    have e1 : dbar (Jc y₀) f z = (ε / 2) • (frame Jc y₀ (f z) (ε⁻¹ • frameVec Jc y₀ f z) +
        Jc y₀ (frame Jc y₀ (f z) (Jc y₀ (ε⁻¹ • frameVec Jc y₀ f z)))) := by
      rw [dbar, fderiv_one hΩ hm' hz, h.fderiv_I hΩ hm' hz]
      nth_rewrite 1 [e0]
      nth_rewrite 2 [e0]
      simp only [map_smul]; module
    have e2 : ε⁻¹ • dbar (Jc y₀) (frameVec Jc y₀ f) z =
        (ε / 2) • frameQuad Jc y₀ (f z) (ε⁻¹ • frameVec Jc y₀ f z) := by
      rw [h.dbar_frameVec hΩ hO hm' hz, frameQuad_smul, smul_smul, smul_smul]
      congr 1; field_simp
    have e3 : dbar (nfJ (Jc y₀)) (fun z => (f z, ε⁻¹ • frameVec Jc y₀ f z, (ε : ℂ))) z =
        (dbar (Jc y₀) f z, ε⁻¹ • dbar (Jc y₀) (frameVec Jc y₀ f) z, 0) := by
      rw [dbar, hd]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · change (1 / 2 : ℝ) • (ε⁻¹ • fderiv ℝ (frameVec Jc y₀ f) z 1 +
          Jc y₀ (ε⁻¹ • fderiv ℝ (frameVec Jc y₀ f) z Complex.I)) = ε⁻¹ • dbar _ _ z
        rw [dbar, map_smul]; module
      · simp [nfJ]
    rw [e3, e1, e2]
    simp [nfH]

/-- The normal form without rescaling: `(f, v, 1)` solves `∂̄U = H(U)`. -/
theorem IsLocalCurve.isDbarSolution_of_le {Jc : E → E →L[ℝ] E} {y₀ : E} {Ω K : Set E} {O : Set ℂ}
    {f : ℂ → E} (hf : IsLocalCurve Jc O f) (hΩ : FrameDomain Jc y₀ Ω) (hO : IsOpen O) (hK : K ⊆ Ω)
    (hm : MapsTo f O K) {B : ℝ} (hB : ∀ z ∈ O, ‖frameVec Jc y₀ f z‖ ≤ B) :
    IsDbarSolution (nfJ (Jc y₀)) (nfH Jc y₀) (K ×ˢ (closedBall 0 B ×ˢ closedBall 0 1)) O
      fun z => (f z, frameVec Jc y₀ f z, (1 : ℂ)) := by
  have hm' : MapsTo f O Ω := fun z hz => hK (hm hz)
  have hvs := hf.contDiffOn_frameVec hΩ hO hm'
  refine ⟨hf.smooth.prodMk (hvs.prodMk contDiffOn_const),
    fun z hz => ⟨hm hz, by simpa using hB z hz, by simp⟩, fun z hz => ?_⟩
  have hfd := ((hf.smooth.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hvd := ((hvs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hd := (hfd.prodMk (hvd.prodMk (hasFDerivAt_const (1 : ℂ) z))).fderiv
  have e1 : dbar (Jc y₀) f z = (1 / 2 : ℝ) • (frame Jc y₀ (f z) (frameVec Jc y₀ f z) +
      Jc y₀ (frame Jc y₀ (f z) (Jc y₀ (frameVec Jc y₀ f z)))) := by
    rw [dbar, IsLocalCurve.fderiv_one hΩ hm' hz, hf.fderiv_I hΩ hm' hz]
  have e3 : dbar (nfJ (Jc y₀)) (fun z => (f z, frameVec Jc y₀ f z, (1 : ℂ))) z =
      (dbar (Jc y₀) f z, dbar (Jc y₀) (frameVec Jc y₀ f) z, 0) := by
    rw [dbar, hd]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp [nfJ]
  rw [e3, e1, hf.dbar_frameVec hΩ hO hm' hz]
  simp [nfH]

/-! ## 3. The estimates -/

section Estimates

variable {Jc : E → E →L[ℝ] E} {y₀ : E} {Ω K : Set E}

/-- The quadratic term is bounded by `M |v|²` on compact sets. -/
theorem exists_frameQuad_bound (hΩ : FrameDomain Jc y₀ Ω) (hKc : IsCompact K) (hK : K ⊆ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, ∀ v, ‖frameQuad Jc y₀ y v‖ ≤ M * ‖v‖ ^ 2 := by
  have hq : ContinuousOn (fun p : E × E => frameQuad Jc y₀ p.1 p.2) (K ×ˢ closedBall 0 1) := by
    have h1 : ContinuousOn (fun p : E × E => (nfH Jc y₀ (p.1, p.2, 2)).2.1)
        (K ×ˢ closedBall 0 1) := by
      refine (continuous_fst.comp continuous_snd).comp_continuousOn
        (hΩ.contDiffOn_nfH.continuousOn.comp (Continuous.continuousOn (by fun_prop)) ?_)
      exact fun p hp => ⟨hK hp.1, mem_univ _⟩
    refine h1.congr fun p _ => ?_
    simp [nfH]
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_compact (hKc.prod (isCompact_closedBall (0 : E) 1)) hq
  refine ⟨M, hM0, fun y hy v => ?_⟩
  by_cases hv : v = 0
  · subst hv; simp [frameQuad]
  have hn := norm_pos_iff.2 hv
  have h1 := hM (y, ‖v‖⁻¹ • v) ⟨hy, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  rw [frameQuad_smul, norm_smul, norm_mul, norm_inv, norm_norm] at h1
  have h2 : ‖v‖⁻¹ * ‖v‖⁻¹ * ‖frameQuad Jc y₀ y v‖ = ‖frameQuad Jc y₀ y v‖ / ‖v‖ ^ 2 := by
    field_simp
  rwa [h2, div_le_iff₀ (by positivity)] at h1

/-- **The value at the centre**: `|v(c)| ≤ C (r⁻² ∫_{B_r(c)} |v| + r sup |v|²)`. -/
theorem exists_frameVec_value_bound (hΩ : FrameDomain Jc y₀ Ω) (hKc : IsCompact K) (hK : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → E) (O : Set ℂ), IsOpen O → IsLocalCurve Jc O f → MapsTo f O K →
      ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ O →
      ∀ B : ℝ, (∀ z ∈ closedBall c r, ‖frameVec Jc y₀ f z‖ ≤ B) →
      ‖frameVec Jc y₀ f c‖ ≤
        C * (r⁻¹ ^ 2 * (∫ z in ball c r, ‖frameVec Jc y₀ f z‖) + r * B ^ 2) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C, hC0, hC⟩ := exists_value_estimate hΩ.sq₀
  obtain ⟨M, hM0, hM'⟩ := exists_frameQuad_bound hΩ hKc hK
  refine ⟨C * (1 + M), by positivity, fun f O hO hf hm c r hr hsub B hB => ?_⟩
  have hm' : MapsTo f O Ω := fun z hz => hK (hm hz)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB c (mem_closedBall_self hr.le))
  have h := hC (frameVec Jc y₀ f) O c r hr hO hsub
    ((hf.contDiffOn_frameVec hΩ hO hm').of_le (by simp)) (M * B ^ 2) fun z hz => by
      rw [hf.dbar_frameVec hΩ hO hm' (hsub hz), norm_smul]
      have h1 := hM' _ (hm (hsub hz)) (frameVec Jc y₀ f z)
      have h2 : ‖frameVec Jc y₀ f z‖ ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hB z hz) 2
      have h3 := mul_le_mul_of_nonneg_left h2 hM0
      rw [show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
      nlinarith [norm_nonneg (frameQuad Jc y₀ (f z) (frameVec Jc y₀ f z))]
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have hI : 0 ≤ r⁻¹ ^ 2 * ∫ z in ball c r, ‖frameVec Jc y₀ f z‖ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have h4 : 0 ≤ r * B ^ 2 := by positivity
  nlinarith [mul_nonneg hM0 hI]

/-- **Bounds for all derivatives** of a `J`-holomorphic map with bounded first derivative. -/
theorem exists_curve_iteratedFDeriv_bound (hΩ : FrameDomain Jc y₀ Ω) (hKc : IsCompact K)
    (hK : K ⊆ Ω) (n : ℕ) {r' r : ℝ} (hr : r' < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → E) (c : ℂ), IsLocalCurve Jc (ball c r) f →
      MapsTo f (ball c r) K → (∀ z ∈ ball c r, ‖frameVec Jc y₀ f z‖ ≤ 1) →
      ∀ z ∈ ball c r', ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_comp_bound n (nfJ_sq hΩ.sq₀)
    (hΩ.isOpen.prod isOpen_univ) hΩ.contDiffOn_nfH
    (hKc.prod ((isCompact_closedBall (0 : E) 1).prod (isCompact_closedBall (0 : ℂ) 1)))
    (prod_mono hK (subset_univ _)) (P := fun p : E × E × ℂ => p.1) contDiffOn_fst hr
  exact ⟨C, hC0, fun f c hf hm hv z hz =>
    hC c _ (hf.isDbarSolution hΩ isOpen_ball hK hm one_pos le_rfl hv) z hz⟩

/-- Bounds for all derivatives in terms of any bound of the first one. -/
theorem exists_curve_iteratedFDeriv_bound_of_le (hΩ : FrameDomain Jc y₀ Ω) (hKc : IsCompact K)
    (hK : K ⊆ Ω) (B : ℝ) (n : ℕ) {r' r : ℝ} (hr : r' < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → E) (c : ℂ), IsLocalCurve Jc (ball c r) f →
      MapsTo f (ball c r) K → (∀ z ∈ ball c r, ‖frameVec Jc y₀ f z‖ ≤ B) →
      ∀ z ∈ ball c r', ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_comp_bound n (nfJ_sq hΩ.sq₀)
    (hΩ.isOpen.prod isOpen_univ) hΩ.contDiffOn_nfH
    (hKc.prod ((isCompact_closedBall (0 : E) B).prod (isCompact_closedBall (0 : ℂ) 1)))
    (prod_mono hK (subset_univ _)) (P := fun p : E × E × ℂ => p.1) contDiffOn_fst hr
  exact ⟨C, hC0, fun f c hf hm hv z hz =>
    hC c _ (hf.isDbarSolution_of_le hΩ isOpen_ball hK hm hv) z hz⟩

/-- **The derivatives of `Df` are bounded linearly in `sup |v|`.** -/
theorem exists_curve_fderiv_bound (hΩ : FrameDomain Jc y₀ Ω) (hKc : IsCompact K)
    (hK : K ⊆ Ω) (n : ℕ) {r' r : ℝ} (hr : r' < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → E) (c : ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      IsLocalCurve Jc (ball c r) f →
      MapsTo f (ball c r) K → (∀ z ∈ ball c r, ‖frameVec Jc y₀ f z‖ ≤ ε) →
      ∀ z ∈ ball c r', ‖iteratedFDeriv ℝ n (fderiv ℝ f) z‖ ≤ C * ε := by
  -- the derivative as a smooth function of `(f, w)`
  set P : E × E × ℂ → ℂ →L[ℝ] E := fun p =>
    Complex.reCLM.smulRight (frame Jc y₀ p.1 p.2.1) +
      Complex.imCLM.smulRight (frame Jc y₀ p.1 (Jc y₀ p.2.1)) with hP
  have hm0 : MapsTo Prod.fst (Ω ×ˢ (univ : Set (E × ℂ))) Ω := fun p hp => hp.1
  have hΦ : ContDiffOn ℝ ∞ (fun p : E × E × ℂ => frame Jc y₀ p.1) (Ω ×ˢ univ) :=
    (contDiffOn_frame hΩ.smooth y₀).comp contDiffOn_fst hm0
  have hw : ContDiffOn ℝ ∞ (fun p : E × E × ℂ => p.2.1) (Ω ×ˢ univ) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hPs : ContDiffOn ℝ ∞ P (Ω ×ˢ univ) :=
    (((ContinuousLinearMap.smulRightL ℝ ℂ E Complex.reCLM).contDiff).comp_contDiffOn
      (hΦ.clm_apply hw)).add
    (((ContinuousLinearMap.smulRightL ℝ ℂ E Complex.imCLM).contDiff).comp_contDiffOn
      (hΦ.clm_apply ((Jc y₀).contDiff.comp_contDiffOn hw)))
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_comp_bound n (nfJ_sq hΩ.sq₀)
    (hΩ.isOpen.prod isOpen_univ) hΩ.contDiffOn_nfH
    (hKc.prod ((isCompact_closedBall (0 : E) 1).prod (isCompact_closedBall (0 : ℂ) 1)))
    (prod_mono hK (subset_univ _)) hPs hr
  refine ⟨C, hC0, fun f c ε hε hε1 hf hm hv z hz => ?_⟩
  have hm' : MapsTo f (ball c r) Ω := fun z hz => hK (hm hz)
  have hsol := hf.isDbarSolution hΩ isOpen_ball hK hm hε hε1 hv
  have h := hC c _ hsol z hz
  have hzr := ball_subset_ball hr.le hz
  have e : fderiv ℝ f =ᶠ[𝓝 z]
      ε • fun z => P (f z, ε⁻¹ • frameVec Jc y₀ f z, (ε : ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds hzr] with w hw
    ext x
    have hx : x = x.re • (1 : ℂ) + x.im • Complex.I := by apply Complex.ext <;> simp
    rw [show fderiv ℝ f w x = x.re • fderiv ℝ f w 1 + x.im • fderiv ℝ f w Complex.I by
      conv_lhs => rw [hx]
      simp only [map_add, map_smul],
      IsLocalCurve.fderiv_one hΩ hm' hw, hf.fderiv_I hΩ hm' hw]
    simp only [hP, Pi.smul_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, map_smul, smul_add]
    rw [smul_comm ε x.re, smul_comm ε x.im, smul_inv_smul₀ hε.ne', smul_inv_smul₀ hε.ne']
  have hPc : ContDiffAt ℝ n (fun z => P (f z, ε⁻¹ • frameVec Jc y₀ f z, (ε : ℂ))) z :=
    ((hPs.contDiffAt ((hΩ.isOpen.prod isOpen_univ).mem_nhds ⟨hm' hzr, mem_univ _⟩)).comp z
      (hsol.smooth.contDiffAt (isOpen_ball.mem_nhds hzr))).of_le (by exact_mod_cast le_top)
  rw [e.iteratedFDeriv ℝ n |>.self_of_nhds, iteratedFDeriv_const_smul_apply hPc, norm_smul,
    Real.norm_of_nonneg hε.le, mul_comm]
  exact mul_le_mul_of_nonneg_right h hε.le

/-- **Removal of a point in a chart**: a `J`-holomorphic map with bounded derivative on a punctured
disc extends smoothly. -/
theorem exists_curve_extension (hΩ : FrameDomain Jc y₀ Ω) (hKc : IsCompact K) (hK : K ⊆ Ω)
    {r : ℝ} (hr : 0 < r) {f : ℂ → E} (hf : IsLocalCurve Jc (ball 0 r \ {0}) f)
    (hm : MapsTo f (ball 0 r \ {0}) K) {B : ℝ}
    (hB : ∀ z ∈ ball (0 : ℂ) r \ {0}, ‖frameVec Jc y₀ f z‖ ≤ B) :
    ∃ q ∈ K, Tendsto f (𝓝[≠] 0) (𝓝 q) ∧ ContDiffOn ℝ ∞ (Function.update f 0 q) (ball 0 r) := by
  have hm' : MapsTo f (ball 0 r \ {0}) Ω := fun z hz => hK (hm hz)
  have hO := isOpen_puncturedBall r
  have hsol := hf.isDbarSolution_of_le hΩ hO hK hm hB
  obtain ⟨q, hqK, hq, hs⟩ := exists_smooth_extension (nfJ_sq hΩ.sq₀)
    (hΩ.isOpen.prod isOpen_univ) hΩ.contDiffOn_nfH
    (hKc.prod ((isCompact_closedBall (0 : E) B).prod (isCompact_closedBall (0 : ℂ) 1)))
    (prod_mono hK (subset_univ _)) hr hsol
  refine ⟨q.1, hqK.1, (continuous_fst.tendsto _).comp hq,
    (contDiff_fst.comp_contDiffOn hs).congr fun z _ => ?_⟩
  by_cases hz : z = 0
  · subst hz; simp
  · simp [Function.update_of_ne hz]

end Estimates

end GWMemoir.General
