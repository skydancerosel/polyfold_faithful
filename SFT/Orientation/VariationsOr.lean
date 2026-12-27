import SFT.Orientation.FloorKodaira
import SFT.Orientation.CentreFamily
import SFT.Orientation.NeckConstants
import SFT.Orientation.ComplexSum
import GWMemoir.General.DomainFamilyComplexLinear

/-!
# Variations of the domain at a glued surface: the parameters of the necks and the complex structure

Sources: H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1 (Definition 2.12, Theorem 2.13); J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Section 18.3.

Let `F` be the family `α_{(a, v)}` over a neighborhood of `α`, and `o₀ = (a₀, v₀)` a parameter. Near `α_{o₀}` the family is described on the fixed surface `α_{o₀}` by complex structures `j*(z, v)`, one complex number `z_e` for each node with `a₀(e) ≠ 0`: the plumbing constant at the node `e` is `c(a₀(e)) exp(-2π z_e)`, so `z_e = dR_e + i dϑ_e` is the change of the length and of the twist of the neck.

* `neckJ`: the structures `j*(z, v)`; **`neckVar`**: their derivatives at `0` as a space of variations at `α_{o₀}`, for every `o₀` of a uniformizing family;
* **`neckVar_rot`**: the complex structure of this space which comes from `H¹` is multiplication by `i` on `(z, v)`;
* `bijective_of_cls`, `rot_of_cls`, **`conjOr_of_cls`**: a linear map of two spaces of variations which is an isomorphism `Λ` on the classes is an isomorphism, complex linear, and takes the complex orientation to the complex orientation;
* **`cls_transition`**: the derivative of the transition to another family is such a map, with `Λ = ψ_*` for the isomorphism `ψ` of the surfaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily

noncomputable section

namespace SFT.Orientation

/-! ## 1. Families of parameters with complex differentiable plumbing constants -/

section Frozen

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {κ : GluingProfile} (hs : F.Short κ) (o₀ : F.O)

/-- **The derivative of the structures on the surface with frozen gluing parameters is complex linear**, along every family of parameters whose plumbing constants are complex differentiable and whose deformation parameter has a complex linear derivative. The gluing profile is arbitrary. -/
theorem KSfield_frozen_smul_I {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] (h𝔡 : F.𝔡.IsStronglyComplex) {τ : W → F.O} {w₀ : W} (h0 : τ w₀ = o₀)
    (h1 : ContDiffAt ℝ ∞ (fun w => (τ w).1) w₀) (h2 : ∀ e, DifferentiableAt ℂ (fun w => κ.const ((τ w).1.1 e)) w₀) (h3 : ∀ δ, fderiv ℝ (fun w => (τ w).1.2) w₀ (Complex.I • δ) = Complex.I • fderiv ℝ (fun w => (τ w).1.2) w₀ δ)
    (h : SmoothJ (fun w => K (frozenTwist hs o₀) (F.gpar κ (τ w))) w₀) (δ : W) : KSfield _ h (Complex.I • δ) = Complex.I • KSfield _ h δ := by
  obtain ⟨h8, h9⟩ := smooth_gpar hs h1
  have h10 : DifferentiableAt ℂ (fun w => (F.gpar κ (τ w)).2.1) w₀ := by
    refine differentiableAt_pi.2 fun e => ?_
    refine ((h2 e).const_mul ((twoScale.1 : ℂ) ^ 2)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    refine (innerPar_val (hs (τ w)) e).trans ?_
    rw [c, GluingProfile.par_val]; rfl
  have hI : ∀ p u, fderiv ℝ (fun w => (F.gpar κ (τ w)).1.1.J p) w₀ (Complex.I • δ) u = (F.gpar κ (τ w₀)).1.1.J p (fderiv ℝ (fun w => (F.gpar κ (τ w)).1.1.J p) w₀ δ u) := fun p u => by
    have a1 : HasFDerivAt (fun v => (F.𝔡.j v).J p) (fderiv ℝ (fun v => (F.𝔡.j v).J p) (τ w₀).1.2) (τ w₀).1.2 := ((SmoothFamilyAt.contDiffAt (F.smoothJ (τ w₀)) p).differentiableAt (by simp)).hasFDerivAt
    have a2 : HasFDerivAt (fun w => (τ w).1.2) (fderiv ℝ (fun w => (τ w).1.2) w₀) w₀ := ((contDiffAt_snd.comp w₀ h1).differentiableAt (by simp)).hasFDerivAt
    have a3 : fderiv ℝ (fun w => (F.gpar κ (τ w)).1.1.J p) w₀ = (fderiv ℝ (fun v => (F.𝔡.j v).J p) (τ w₀).1.2).comp (fderiv ℝ (fun w => (τ w).1.2) w₀) := (HasFDerivAt.comp w₀ (g := fun v => (F.𝔡.j v).J p) a1 a2).fderiv
    rw [a3, ContinuousLinearMap.comp_apply, h3, ContinuousLinearMap.comp_apply]
    have a4 := congrArg (fun A : Omega01 (F.𝔡.j (τ w₀).1.2) => A.val p u) (h𝔡 (τ w₀).1.2 (F.v_mem (τ w₀)) (fderiv ℝ (fun w => (τ w).1.2) w₀ δ))
    rw [Omega01.smul_apply, KSfield_apply, KSfield_apply, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add] at a4
    exact a4
  have key := fderiv_K_smul_I (frozenTwist hs o₀) (τ := fun w => F.gpar κ (τ w)) (w₀ := w₀) (congrArg (F.gpar κ) h0) h8 h9 h10 hI
  refine Omega01.ext fun y v => ?_
  rw [Omega01.smul_apply, KSfield_apply, KSfield_apply, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]
  exact key y v

end Frozen

/-! ## 2. The variations of a glued surface -/

section Neck

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} (o₀ : F.O)

/-- The numbers `e^{-2π z_n}`. -/
def neckFac (z : F.Npar o₀) (e : α.X.nodes) : ℂ := Complex.exp (-2 * Real.pi * z.1 e)

/-- **The parameter with the gluing lengths `R_n + Re z_n`, the twists `ϑ_n + Im z_n` and the deformation `v₀ + e`**: its plumbing constants are `c_n e^{-2π z_n}`. -/
def neckPar (w : F.Npar o₀ × F.𝔡.E) : F.Param := (fun e => mulPar (o₀.1.1 e, neckFac o₀ w.1 e), o₀.1.2 + w.2)

lemma neckFac_zero (e : α.X.nodes) : neckFac o₀ 0 e = 1 := by
  change Complex.exp (-2 * Real.pi * (0 : ℂ)) = 1
  rw [mul_zero, Complex.exp_zero]

lemma norm_const_lt (e : α.X.nodes) : ‖gluingConst (o₀.1.1 e)‖ < 1 := by
  have h := (F.c .exponential o₀).2 e
  rwa [show (F.c .exponential o₀).1 e = gluingConst (o₀.1.1 e) from GluingProfile.par_val .exponential _ e] at h

lemma neckPar_zero : neckPar o₀ 0 = o₀.1 := by
  refine Prod.ext (funext fun e => ?_) (add_zero _)
  change mulPar (o₀.1.1 e, neckFac o₀ 0 e) = _
  rw [neckFac_zero, mulPar_one (norm_const_lt o₀ e)]

lemma contDiff_neckFac (e : α.X.nodes) : ContDiff ℂ ∞ fun w : F.Npar o₀ × F.𝔡.E => neckFac o₀ w.1 e := by
  have h1 : ContDiff ℂ ∞ fun w : F.Npar o₀ × F.𝔡.E => w.1.1 e := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α.X.nodes => ℂ) e).comp (F.Npar o₀).subtypeL).comp (ContinuousLinearMap.fst ℂ (F.Npar o₀) F.𝔡.E)).contDiff
  exact (contDiff_const.mul h1).cexp

lemma contDiffAt_mulPar_comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ℂ} (ha : ‖gluingConst a‖ < 1) {u : W → ℂ} {w₀ : W} (hu : ContDiffAt ℝ ∞ u w₀) (h1 : u w₀ = 1) : ContDiffAt ℝ ∞ (fun w => mulPar (a, u w)) w₀ := by
  have h2 : ContDiffAt ℝ ∞ mulPar (a, u w₀) := by rw [h1]; exact contDiffAt_mulPar one_ne_zero (by rwa [mul_one])
  exact ContDiffAt.comp w₀ (g := mulPar) (f := fun w => (a, u w)) h2 (contDiffAt_const.prodMk hu)

lemma contDiffAt_neckGl (e : α.X.nodes) : ContDiffAt ℝ ∞ (fun w : F.Npar o₀ × F.𝔡.E => mulPar (o₀.1.1 e, neckFac o₀ w.1 e)) 0 :=
  contDiffAt_mulPar_comp (norm_const_lt o₀ e) ((contDiff_neckFac o₀ e).restrict_scalars ℝ).contDiffAt (neckFac_zero o₀ e)

lemma contDiffAt_neckPar : ContDiffAt ℝ ∞ (neckPar o₀) 0 :=
  ContDiffAt.prodMk (contDiffAt_pi.2 fun e => contDiffAt_neckGl o₀ e) (contDiffAt_const.add contDiffAt_snd)

/-- The plumbing constants. -/
lemma eventually_const : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∀ e, gluingConst ((neckPar o₀ w).1 e) = gluingConst (o₀.1.1 e) * neckFac o₀ w.1 e := by
  refine eventually_all.2 fun e => ?_
  have h1 : ContinuousAt (fun w : F.Npar o₀ × F.𝔡.E => ‖gluingConst (o₀.1.1 e) * neckFac o₀ w.1 e‖) 0 := (continuous_const.mul (contDiff_neckFac o₀ e).continuous).norm.continuousAt
  have h2 : ‖gluingConst (o₀.1.1 e) * neckFac o₀ (0 : F.Npar o₀ × F.𝔡.E).1 e‖ < 1 := by
    change ‖gluingConst (o₀.1.1 e) * neckFac o₀ 0 e‖ < 1
    rw [neckFac_zero, mul_one]; exact norm_const_lt o₀ e
  filter_upwards [h1.eventually (gt_mem_nhds h2)] with w hw
  exact gluingConst_mulPar (Complex.exp_ne_zero _) hw

open Classical in
/-- The parameter as an element of `O`. -/
def neckO (w : F.Npar o₀ × F.𝔡.E) : F.O := if h : neckPar o₀ w ∈ F.O then ⟨_, h⟩ else o₀

lemma eventually_neckO : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), (neckO o₀ w).1 = neckPar o₀ w := by
  have h1 : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), neckPar o₀ w ∈ F.O := (contDiffAt_neckPar o₀).continuousAt.eventually (by rw [neckPar_zero]; exact F.isOpen_O.mem_nhds o₀.2)
  filter_upwards [h1] with w h
  exact congrArg Subtype.val (dif_pos h)

lemma neckO_zero : neckO o₀ 0 = o₀ := Subtype.ext ((eventually_neckO o₀).self_of_nhds.trans (neckPar_zero o₀))

lemma contDiffAt_neckO : ContDiffAt ℝ ∞ (fun w => (neckO o₀ w).1) 0 := (contDiffAt_neckPar o₀).congr_of_eventuallyEq (eventually_neckO o₀)

/-- **The structures `j*(z, e)` on the glued surface `α_{o₀}`**: `(α_{o₀}, j*(z, e))` is the member with the parameter `neckPar o₀ (z, e)`. -/
def neckJ (w : F.Npar o₀ × F.𝔡.E) : AlmostComplexStructure E2 (F.surf .exponential o₀).X.S := K (frozenTwist (short_exponential F) o₀) (F.gpar .exponential (neckO o₀ w))

lemma neckJ_zero : neckJ o₀ 0 = (F.surf .exponential o₀).X.j := by
  rw [neckJ, neckO_zero]; exact K_base (frozenTwist (short_exponential F) o₀)

theorem smoothJ_neckJ : SmoothJ (neckJ o₀) 0 := by
  obtain ⟨h8, h9⟩ := smooth_gpar (short_exponential F) (contDiffAt_neckO o₀)
  refine smoothJ_K _ ?_ h8 h9
  rw [neckO_zero]; exact (eventually_gpar_mem (short_exponential F) o₀).self_of_nhds

/-- **The derivative of the structures is complex linear** in `(dR_n + i dϑ_n, e)`. -/
theorem KSfield_neckJ_smul_I (h𝔡 : F.𝔡.IsStronglyComplex) (w : F.Npar o₀ × F.𝔡.E) : KSfield (neckJ o₀) (smoothJ_neckJ o₀) (Complex.I • w) = Complex.I • KSfield (neckJ o₀) (smoothJ_neckJ o₀) w := by
  refine KSfield_frozen_smul_I (short_exponential F) o₀ h𝔡 (neckO_zero o₀) (contDiffAt_neckO o₀) (fun e => ?_) (fun δ => ?_) _ w
  · refine (((contDiff_const (c := gluingConst (o₀.1.1 e))).mul (contDiff_neckFac o₀ e)).contDiffAt.differentiableAt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_neckO o₀, eventually_const o₀] with w h1 h2
    rw [h1]; exact h2 e
  · have e1 : (fun w => (neckO o₀ w).1.2) =ᶠ[𝓝 0] fun w : F.Npar o₀ × F.𝔡.E => o₀.1.2 + w.2 := (eventually_neckO o₀).mono fun w h => by
      change (neckO o₀ w).1.2 = _
      rw [h]; rfl
    have e2 : HasFDerivAt (fun w : F.Npar o₀ × F.𝔡.E => o₀.1.2 + w.2) (ContinuousLinearMap.snd ℝ (F.Npar o₀) F.𝔡.E) 0 := hasFDerivAt_snd.const_add _
    rw [e1.fderiv_eq, e2.fderiv]; rfl

/-! ### The variations -/

/-- **Near the special points the structures do not depend on the parameters.** -/
theorem neckJ_const {ζ : (F.surf .exponential o₀).X.S} (hζ : ζ ∈ (F.surf .exponential o₀).Z) : ∀ᶠ y in 𝓝 ζ, ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), (neckJ o₀ w).J y = (F.surf .exponential o₀).X.j.J y := by
  have hs := short_exponential F
  let Bs := frozenBase hs o₀
  obtain ⟨p, hpZ, hf, hq⟩ : ∃ p ∈ α.Z, Bs.Free p ∧ Bs.q p = ζ := by
    rcases hζ with h | h
    · obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.1 h
      have hp' : p ∈ α.marks := mem_iUnion_of_mem l hp
      have hf : Bs.Free p := free_of_notMem hs o₀ fun x hx => disjoint_left.1 F.off_marks (mem_union.2 ⟨x, hx⟩) hp'
      exact ⟨p, Or.inl hp', hf, frozenBase_q hs o₀ hf.mem_dom⟩
    · obtain ⟨x, h0, h1⟩ := (mem_nodalPts_glueC (F.agreesOn o₀)).1 h
      have hf : Bs.Free x.1 := free_nodal ((frozenBase_at_eq_zero hs o₀).2 h0)
      exact ⟨x.1, Or.inr x.2, hf, (frozenBase_q hs o₀ hf.mem_dom).trans h1⟩
  subst hq
  obtain ⟨U, u1, u2, u3⟩ := F.𝔡.constant
  have hsec : ContinuousAt (Bs.sec hf.mem_dom) (Bs.q p) := (contMDiffAt_sec hf.mem_dom).continuousAt
  have hsec' : Tendsto (Bs.sec hf.mem_dom) (𝓝 (Bs.q p)) (𝓝 p) := by
    have := hsec.tendsto; rwa [sec_q] at this
  have hw : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), (F.gpar .exponential (neckO o₀ w)).2.1 ∈ (frozenTwist hs o₀).V := by
    have h1 : ContinuousAt (neckO o₀) 0 := Topology.IsInducing.subtypeVal.continuousAt_iff.2 (contDiffAt_neckO o₀).continuousAt
    exact h1.eventually (by rw [neckO_zero]; exact eventually_gpar_mem hs o₀)
  filter_upwards [eventually_q_sec hf.mem_dom, hsec'.eventually (Bs.isOpen_free.mem_nhds hf), hsec'.eventually (u1.mem_nhds (u2 hpZ))] with y y1 y2 y3
  filter_upwards [hw] with w w1
  rw [← y1]
  refine K_eq_of_free _ w1 y2 ?_
  exact (u3 _ (F.v_mem (neckO o₀ w)) _ y3).trans (u3 _ (F.v_mem o₀) _ y3).symm

/-- The parameters of the frozen family of the memoir which belong to `(z, e)`. -/
def neckShift (w : F.Npar o₀ × F.𝔡.E) : F.Npar o₀ × F.𝔡.E := (toNpar o₀ ((neckPar o₀ w).1 - o₀.1.1), w.2)

lemma addPar_neckShift (w : F.Npar o₀ × F.𝔡.E) : addPar o₀ (neckShift o₀ w) = neckPar o₀ w := by
  refine Prod.ext ?_ rfl
  change o₀.1.1 + (toNpar o₀ ((neckPar o₀ w).1 - o₀.1.1)).1 = (neckPar o₀ w).1
  rw [toNpar_eq o₀ fun e he => ?_, add_sub_cancel]
  change mulPar (o₀.1.1 e, neckFac o₀ w.1 e) - o₀.1.1 e = 0
  rw [he, mulPar_zero_left, sub_zero]

lemma neckShift_zero : neckShift o₀ 0 = 0 := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (toNpar o₀ ((neckPar o₀ 0).1 - o₀.1.1)).1 = 0
  rw [neckPar_zero, sub_self]
  exact toNpar_eq o₀ fun _ _ => rfl

lemma contDiffAt_neckShift : ContDiffAt ℝ ∞ (neckShift o₀) 0 :=
  ((contDiff_toNpar o₀).contDiffAt.comp (0 : F.Npar o₀ × F.𝔡.E) ((contDiffAt_fst.comp _ (contDiffAt_neckPar o₀)).sub contDiffAt_const)).prodMk contDiffAt_snd

lemma eventually_frozenJ : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), frozenJ (short_exponential F) o₀ (neckShift o₀ w) = neckJ o₀ w := by
  filter_upwards [eventually_neckO o₀] with w hw
  have h1 : addPar o₀ (neckShift o₀ w) ∈ F.O := by rw [addPar_neckShift, ← hw]; exact (neckO o₀ w).2
  refine (dif_pos h1).trans ?_
  exact congrArg (fun o : F.O => K (frozenTwist (short_exponential F) o₀) (F.gpar .exponential o)) (Subtype.ext ((addPar_neckShift o₀ w).trans hw.symm))

/-- The derivative of the change of parameters is bijective. -/
theorem bijective_fderiv_neckShift : Bijective (fderiv ℝ (neckShift o₀) 0) := by
  set D := fderiv ℝ (neckShift o₀) 0 with hD
  have h1 : HasFDerivAt (neckShift o₀) D 0 := ((contDiffAt_neckShift o₀).differentiableAt (by simp)).hasFDerivAt
  have hi : Injective D := (injective_iff_map_eq_zero D).2 fun δ hδ => by
    have a1 : (D δ).2 = δ.2 := by
      have b1 : HasFDerivAt (fun w => (neckShift o₀ w).2) ((ContinuousLinearMap.snd ℝ (F.Npar o₀) F.𝔡.E).comp D) 0 := HasFDerivAt.comp (0 : F.Npar o₀ × F.𝔡.E) (g := ContinuousLinearMap.snd ℝ (F.Npar o₀) F.𝔡.E) (f := neckShift o₀) (ContinuousLinearMap.snd ℝ (F.Npar o₀) F.𝔡.E).hasFDerivAt h1
      have b2 : HasFDerivAt (fun w => (neckShift o₀ w).2) (ContinuousLinearMap.snd ℝ (F.Npar o₀) F.𝔡.E) 0 := hasFDerivAt_snd
      exact congrArg (fun T : (F.Npar o₀ × F.𝔡.E) →L[ℝ] F.𝔡.E => T δ) (b1.unique b2)
    refine Prod.ext (Subtype.ext (funext fun e => ?_)) (by rw [← a1, hδ])
    change δ.1.1 e = 0
    by_cases he : o₀.1.1 e = 0
    · exact δ.1.2 e he
    let ev : (F.Npar o₀ × F.𝔡.E) →L[ℝ] ℂ := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α.X.nodes => ℂ) e).comp (F.Npar o₀).subtypeL).comp (ContinuousLinearMap.fst ℂ (F.Npar o₀) F.𝔡.E)).restrictScalars ℝ
    have b1 : HasFDerivAt (fun w => o₀.1.1 e + ev (neckShift o₀ w)) (ev.comp D) 0 := (ev.hasFDerivAt.comp (0 : F.Npar o₀ × F.𝔡.E) h1).const_add _
    have b2 : HasFDerivAt gluingConst (fderiv ℝ gluingConst (o₀.1.1 e + ev (neckShift o₀ 0))) (o₀.1.1 e + ev (neckShift o₀ 0)) := (contDiff_gluingConst.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have b3 := HasFDerivAt.comp (0 : F.Npar o₀ × F.𝔡.E) (g := gluingConst) b2 b1
    have b4 : HasFDerivAt (fun w : F.Npar o₀ × F.𝔡.E => gluingConst (o₀.1.1 e) * Complex.exp (-2 * Real.pi * ev w)) (gluingConst (o₀.1.1 e) • (Complex.exp (-2 * Real.pi * ev 0) • ((-2 * Real.pi : ℂ) • ev))) 0 := ((ev.hasFDerivAt.const_mul (-2 * Real.pi : ℂ)).cexp).const_mul _
    have b5 : (gluingConst ∘ fun w => o₀.1.1 e + ev (neckShift o₀ w)) =ᶠ[𝓝 0] fun w : F.Npar o₀ × F.𝔡.E => gluingConst (o₀.1.1 e) * Complex.exp (-2 * Real.pi * ev w) := by
      filter_upwards [eventually_const o₀] with w hw
      have c1 : o₀.1.1 e + ev (neckShift o₀ w) = (neckPar o₀ w).1 e := congrFun (congrArg Prod.fst (addPar_neckShift o₀ w)) e
      rw [comp_apply, c1]; exact hw e
    have b6 := congrArg (fun T : (F.Npar o₀ × F.𝔡.E) →L[ℝ] ℂ => T δ) (b3.unique (b4.congr_of_eventuallyEq b5))
    have b7 : gluingConst (o₀.1.1 e) * (Complex.exp (-2 * Real.pi * ev 0) * ((-2 * Real.pi : ℂ) * δ.1.1 e)) = 0 := by
      refine b6.symm.trans ?_
      change (fderiv ℝ gluingConst _) (ev (D δ)) = 0
      rw [hδ, map_zero, map_zero]
    have hpi : (-2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 b7).resolve_left fun h => he (gluingConst_eq_zero_iff.1 h))).resolve_left (Complex.exp_ne_zero _))).resolve_left hpi
  exact ⟨hi, LinearMap.surjective_of_injective (f := (D : (F.Npar o₀ × F.𝔡.E) →ₗ[ℝ] _)) hi⟩

/-- Classes of forms for equal complex structures. -/
theorem bijective_mk_congr {M W : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k k' : AlmostComplexStructure E2 M} (e : k = k') {Z : Set M} {a : W → Omega01 k} {a' : W → Omega01 k'} (h : ∀ w, (a w).val = (a' w).val)
    (hb : Bijective fun w => General.H1.mk k Z (a w)) : Bijective fun w => General.H1.mk k' Z (a' w) := by
  subst e
  have h1 : a = a' := funext fun w => Omega01.ext fun x v => by rw [h w]
  rwa [← h1]

/-- **The variations are all of `H¹(α_{o₀})`.** -/
theorem bijective_neckJ (hF : IsUniformizing .exponential F) : Bijective fun w => General.H1.mk (neckJ o₀ 0) (F.surf .exponential o₀).Z (KSfield (neckJ o₀) (smoothJ_neckJ o₀) w) := by
  have hs := short_exponential F
  obtain ⟨S, hS, -⟩ := hF.kodaira o₀
  have h1 : Bijective (frozenFamily hs o₀).pks := (S.bijective_pks_iff hF.adm _).1 hS
  have h2 : SmoothJ (frozenJ hs o₀) 0 := (frozenFamily hs o₀).smooth
  have h3 : ∀ v, v = 0 → ∀ h : SmoothJ (frozenJ hs o₀) v, Bijective (ks (frozenJ hs o₀) (F.surf .exponential o₀).Z h) := by rintro _ rfl h; exact h1
  have h4 : SmoothJ (frozenJ hs o₀) (neckShift o₀ 0) := by rw [neckShift_zero]; exact h2
  have h5 : SmoothJ (fun w => frozenJ hs o₀ (neckShift o₀ w)) 0 := smoothJ_congr (smoothJ_neckJ o₀) (eventually_frozenJ o₀)
  have h6 : Bijective (ks (fun w => frozenJ hs o₀ (neckShift o₀ w)) (F.surf .exponential o₀).Z h5) := by
    have e : (ks (fun w => frozenJ hs o₀ (neckShift o₀ w)) (F.surf .exponential o₀).Z h5 : _ → _) = ks (frozenJ hs o₀) (F.surf .exponential o₀).Z h4 ∘ fderiv ℝ (neckShift o₀) 0 := funext fun δ => ks_comp (contDiffAt_neckShift o₀) h4 h5 δ
    rw [e]; exact (h3 _ (neckShift_zero o₀) h4).comp (bijective_fderiv_neckShift o₀)
  refine bijective_mk_congr (eventually_frozenJ o₀).self_of_nhds (a := fun w => KSfield (fun w => frozenJ hs o₀ (neckShift o₀ w)) h5 w) (fun w => funext fun x => ?_) h6
  have e : (fun w => (frozenJ hs o₀ (neckShift o₀ w)).J x) =ᶠ[𝓝 0] fun w => (neckJ o₀ w).J x := (eventually_frozenJ o₀).mono fun w hw => by dsimp only; rw [hw]
  rw [KSfield_apply, KSfield_apply, e.fderiv_eq]

/-- **The variations of the glued surface `α_{o₀}`**: the space is `N(o₀) × E`, that is the changes `dR_n + i dϑ_n` of the gluing lengths and twists of the necks, and the parameters of the deformation of the surface before gluing. -/
def neckVar (hF : IsUniformizing .exponential F) : DomainVar (F.surf .exponential o₀).X.j (F.surf .exponential o₀).Z (F.Npar o₀ × F.𝔡.E) :=
  DomainVar.castJ (neckJ_zero o₀)
    { A :=
        { toFun := fun δ => KSfield (neckJ o₀) (smoothJ_neckJ o₀) δ
          map_add' := fun δ δ' => Omega01.ext fun x w => by
            rw [Omega01.add_apply, KSfield_apply, KSfield_apply, KSfield_apply, map_add]; rfl
          map_smul' := fun r δ => by
            rw [RingHom.id_apply]
            refine Omega01.ext fun x w => ?_
            rw [DomainVar.val_smul, KSfield_apply, map_smul]; rfl }
      off := fun v x hx => by
        filter_upwards [neckJ_const o₀ hx] with y hy
        change fderiv ℝ (fun w => (neckJ o₀ w).J y) 0 v = 0
        have e : (fun w => (neckJ o₀ w).J y) =ᶠ[𝓝 0] fun _ => (F.surf .exponential o₀).X.j.J y := hy
        rw [e.fderiv_eq, fderiv_const_apply]; rfl
      bij := bijective_neckJ o₀ hF }

theorem neckVar_val (hF : IsUniformizing .exponential F) (w : F.Npar o₀ × F.𝔡.E) (x : (F.surf .exponential o₀).X.S) : ((neckVar o₀ hF).A w).val x = fderiv ℝ (fun w => (neckJ o₀ w).J x) 0 w :=
  congrFun (DomainVar.castJ_val (neckJ_zero o₀) _ w) x

/-- **The complex structure of the variations of a glued surface** is the multiplication by `i` on `dR_n + i dϑ_n` and on `E`. This holds at every parameter `o₀` of the family. -/
theorem neckVar_rot (hF : IsUniformizing .exponential F) (h𝔡 : F.𝔡.IsStronglyComplex) (w : F.Npar o₀ × F.𝔡.E) : (neckVar o₀ hF).rot w = Complex.I • w := by
  refine (neckVar o₀ hF).cls.injective ?_
  rw [DomainVar.cls_rot, DomainVar.cls_apply, DomainVar.cls_apply, ← DomainVar.mk_smul]
  refine congrArg _ (Omega01.ext fun x v => ?_)
  have h1 := congrArg (fun A : Omega01 (neckJ o₀ 0) => A.val x v) (KSfield_neckJ_smul_I o₀ h𝔡 w)
  have h2 : (neckJ o₀ 0).J x = (F.surf .exponential o₀).X.j.J x := by rw [neckJ_zero]
  rw [Omega01.smul_apply, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add, h2] at h1
  rw [Omega01.smul_apply, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add, neckVar_val, neckVar_val]
  exact h1.symm

end Neck

/-! ## 3. The comparison of two spaces of variations -/

section Compare

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M'] {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'} {Z : Set M} {Z' : Set M'}
  {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] (𝒱 : DomainVar k Z V) (𝒱' : DomainVar k' Z' V')
  {Λ : General.H1 k Z →ₗ[ℂ] General.H1 k' Z'} (hΛ : Bijective Λ) {δ : V →ₗ[ℝ] V'} (h : ∀ v, 𝒱'.cls (δ v) = Λ (𝒱.cls v))

include hΛ h in
/-- A map of the variations which gives a bijection of the classes is bijective. -/
theorem bijective_of_cls : Bijective δ := by
  have h1 : (δ : V → V') = 𝒱'.cls.symm ∘ Λ ∘ 𝒱.cls := funext fun v => by rw [comp_apply, comp_apply, ← h, LinearEquiv.symm_apply_apply]
  rw [h1]; exact 𝒱'.cls.symm.bijective.comp (hΛ.comp 𝒱.cls.bijective)

include h in
/-- **It is complex linear** for the complex structures which come from the classes. -/
theorem rot_of_cls (v : V) : δ (𝒱.rot v) = 𝒱'.rot (δ v) := 𝒱'.cls.injective (by rw [h, DomainVar.cls_rot, DomainVar.cls_rot, h, map_smul])

include h in
/-- **It takes the complex orientation to the complex orientation.** -/
theorem conjOr_of_cls (δ' : V ≃L[ℝ] V') (hδ : ∀ v, δ' v = δ v) : conjOr δ' (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ') (vcx 𝒱.rot_rot) = vcx 𝒱'.rot_rot :=
  conjOr_vcx _ _ _ (fun v => by rw [hδ, hδ]; exact rot_of_cls 𝒱 𝒱' h v) _

theorem bijective_H1map {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞} (hg : IsHolDiffeo g k k') (hZ : MapsTo g.symm Z' Z) (hZ' : MapsTo g Z Z') : Bijective (General.H1.map hg hZ) := by
  refine bijective_iff_has_inverse.2 ⟨General.H1.map hg.symm hZ', fun a => ?_, fun a => ?_⟩
  · obtain ⟨A, rfl⟩ : ∃ A : Omega01 k, General.H1.mk k Z A = a := Submodule.mkQ_surjective (imDbar k Z) a
    refine congrArg (General.H1.mk k Z) (Omega01.ext fun x v => ?_)
    rw [Omega01.push_apply, Omega01.push_apply]
    change General.dg g.symm (g x) (General.dg g (g.symm (g x)) (A.val (g.symm (g x)) (General.dg g.symm (g x) (General.dg g x v)))) = _
    rw [g.symm_apply_apply, General.dg_symm_dg, General.dg_symm_dg]
  · obtain ⟨A, rfl⟩ : ∃ A : Omega01 k', General.H1.mk k' Z' A = a := Submodule.mkQ_surjective (imDbar k' Z') a
    refine congrArg (General.H1.mk k' Z') (Omega01.ext fun x v => ?_)
    rw [Omega01.push_apply, Omega01.push_apply]
    change General.dg g (g.symm x) (General.dg g.symm (g (g.symm x)) (A.val (g (g.symm x)) (General.dg g (g.symm x) (General.dg g.symm x v)))) = _
    rw [General.dg_dg_symm, g.apply_symm_apply, General.dg_dg_symm]

end Compare

section Transition

variable {m : ℕ} {Y Y' : NodalSurface m} {Z : Set Y.S} {Z' : Set Y'.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  (𝒱 : DomainVar Y.j Z V) (𝒱' : DomainVar Y'.j Z' V')

/-- The structures transported by an isomorphism depend smoothly on the parameter. -/
theorem smoothJ_pushJ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (ψ : Y.Iso Y') {j : W → AlmostComplexStructure E2 Y'.S} {w : W} (h : SmoothJ j w) : SmoothJ (fun w => pushJ ψ.φ.symm (j w)) w :=
  smoothJ_of_intertwines h fun _ => ⟨fun z => ψ.φ z.2, ψ.φ.contMDiffAt.comp _ contMDiffAt_snd, immersive_diffeo _, Eventually.of_forall fun _ => intertwines_pull _ _ _⟩

theorem imDbar_cast {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k₀ k₁ : AlmostComplexStructure E2 M} (e : k₀ = k₁) {Z : Set M} {A : Omega01 k₀} (hA : A ∈ imDbar k₀ Z) : ∃ B ∈ imDbar k₁ Z, ∀ p, B.val p = A.val p := by
  subst e; exact ⟨A, hA, fun _ => rfl⟩

/-- **The derivative of the transition to another family.** The variations `𝒱`, `𝒱'` are the derivatives of families `k(w)`, `k'(v)` of complex structures, and `g_w : (Y, k(w)) → (Y', k'(ν(w)))` are isomorphisms, smooth off the nodal points, which are equal to `ψ = g_0` at the points of `Z`.
Then `Dν(0)` takes the class of `A_δ` to its image under `ψ`. -/
theorem cls_transition (hZf : Z.Finite) {k : V → AlmostComplexStructure E2 Y.S} {k' : V' → AlmostComplexStructure E2 Y'.S} (hk : SmoothJ k 0) (hk' : SmoothJ k' 0) (hk0 : k 0 = Y.j) (hk0' : k' 0 = Y'.j)
    (h𝒱 : ∀ v x, (𝒱.A v).val x = fderiv ℝ (fun w => (k w).J x) 0 v) (h𝒱' : ∀ v x, (𝒱'.A v).val x = fderiv ℝ (fun w => (k' w).J x) 0 v) {ν : V → V'} (hν : ContDiffAt ℝ ∞ ν 0) (hν0 : ν 0 = 0)
    (ψ : Y.Iso Y') (hZ : MapsTo ψ.φ.symm Z' Z) {g : V → Y.S → Y'.S} (hiso : ∀ᶠ w in 𝓝 (0 : V), ∃ Φ : (withJ Y (k w)).Iso (withJ Y' (k' (ν w))), ∀ p, Φ.φ p = g w p) (h0 : ∀ p, g 0 p = ψ.φ p)
    (hfix : ∀ᶠ w in 𝓝 (0 : V), ∀ z ∈ Z, z ∉ nodalPts Y → g w z = ψ.φ z) (hoff : ∀ p ∉ nodalPts Y, ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : V × Y.S => g z.1 z.2) (0, p)) (δ : V) :
    𝒱'.cls (fderiv ℝ ν 0 δ) = General.H1.map ψ.holo hZ (𝒱.cls δ) := by
  have hkν : SmoothJ (fun w => k' (ν w)) 0 := SmoothFamilyAt.comp (A := fun v => (k' v).J) (by rw [hν0]; exact hk') hν
  let k'' : V → AlmostComplexStructure E2 Y.S := fun w => pushJ ψ.φ.symm (k' (ν w))
  have hk'' : SmoothJ k'' 0 := smoothJ_pushJ ψ hkν
  have hk0'' : k'' 0 = Y.j := by
    refine acs_ext fun q => pushJ_symm_eq ψ ?_
    rw [hν0, hk0']
  have hiso' : ∀ᶠ w in 𝓝 (0 : V), ∃ Φ : (withJ Y (k w)).Iso (withJ Y (k'' w)), ∀ p, Φ.φ p = ψ.φ.symm (g w p) := by
    filter_upwards [hiso] with w ⟨Φ, hΦ⟩
    let ψ' : (withJ Y (k'' w)).Iso (withJ Y' (k' (ν w))) := { ψ with holo := isHolDiffeo_pushJ_symm ψ.φ (k' (ν w)) }
    exact ⟨Φ.trans ψ'.symm, fun p => congrArg ψ.φ.symm (hΦ p)⟩
  obtain ⟨A, hA, hA'⟩ : ∃ A ∈ imDbar Y.j Z, ∀ p, A.val p = (KSfield k hk δ).val p - (KSfield k'' hk'' δ).val p := by
    obtain ⟨A, hA, hA'⟩ := comparison_of_isomorphisms (g := fun w p => ψ.φ.symm (g w p)) hZf hk hk'' (hk0.trans hk0''.symm) hiso' (fun p => by rw [h0]; exact ψ.φ.symm_apply_apply p) (hfix.mono fun w hw z hz hn => by rw [hw z hz hn]; exact ψ.φ.symm_apply_apply z)
      (fun p hp => ψ.φ.symm.contMDiffAt.comp ((0 : V), p) (hoff p hp)) δ
    obtain ⟨B, hB, hB'⟩ := imDbar_cast hk0'' hA
    exact ⟨B, hB, fun p => (hB' p).trans (hA' p)⟩
  have key : Omega01.push ψ.holo (𝒱.A δ - A) = 𝒱'.A (fderiv ℝ ν 0 δ) := by
    have h2 := KSfield_push (ContinuousLinearMap.id ℝ V) hk'' hkν ψ.φ (Eventually.of_forall fun w => isHolDiffeo_pushJ_symm ψ.φ (k' (ν w))) δ
    refine Omega01.ext fun y u => ?_
    have h3 := congrArg (fun B : Omega01 (k' (ν 0)) => B.val y u) h2
    replace h3 := h3.trans (Omega01.push_apply _ (KSfield k'' hk'' δ) y u)
    refine (Omega01.push_apply ψ.holo (𝒱.A δ - A) y u).trans ?_
    have h4 : (𝒱.A δ - A).val (ψ.φ.symm y) = (KSfield k'' hk'' δ).val (ψ.φ.symm y) := by
      change (𝒱.A δ).val _ - A.val _ = _
      rw [hA', h𝒱]; exact sub_sub_cancel _ _
    rw [h4, h𝒱']
    refine h3.symm.trans ?_
    have h5 : HasFDerivAt (fun v => (k' v).J y) (fderiv ℝ (fun v => (k' v).J y) 0) (ν 0) := by rw [hν0]; exact ((SmoothFamilyAt.contDiffAt hk' y).differentiableAt (by simp)).hasFDerivAt
    have h6 := (h5.comp (0 : V) (hν.differentiableAt (by simp)).hasFDerivAt).fderiv
    exact congrArg (fun T : V →L[ℝ] E2 →L[ℝ] E2 => T δ u) h6
  have h7 : General.H1.mk Y.j Z (𝒱.A δ - A) = General.H1.mk Y.j Z (𝒱.A δ) :=
    (map_sub (imDbar Y.j Z).mkQ _ _).trans (by rw [show (imDbar Y.j Z).mkQ A = 0 from (Submodule.Quotient.mk_eq_zero _).2 hA, sub_zero]; rfl)
  rw [DomainVar.cls_apply, DomainVar.cls_apply, ← key, ← h7]; rfl

end Transition

end SFT.Orientation
