import GWMemoir.NTDomInst
import GWMemoir.LevelsNodesFredholm

/-!
# The kernel of the Cauchy–Riemann operator at a constant map from a tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118,
level `0`, `a = 0`), at the constant map `u ≡ q` from a tree of spheres `T.X` (`GWMemoir.NTDom`).
On `twoSpheres` the statements are `eq_const_of_holo_twoSpheres`, `eq_const_of_isFormRep_zero`
and `linOpN_eq_zero_iff` (`GWMemoir.LinearCRNodes`, `GWMemoir.LinearCRNodesKernel`,
`GWMemoir.LinearCRNodesOpNeck`).

## How the `twoSpheres` proof uses the surface

`holo_off_of_isFormRep_zero` (a section whose form `½(dη + J(q) ∘ dη ∘ j)` has representative
`0` is holomorphic off the nodal points) and `isFormRep_linOpN` (`D v` represents that form) hold
on any nodal surface with charts onto `ℝ²` and differentiable inverse neck charts.  Only the last
step, *a continuous matching section, holomorphic off the nodal points, is constant*, uses the
surface; it is isolated here as the property `NTHoloConst X E`.

## Contents

* `ntConst_of_CR_off`: Liouville for a continuous bounded `f : ℂ → E` with `df(iv) = J₀ df(v)`
  off one point (the singularity is removable for each `ℓ ∘ f - i ℓ ∘ J₀ ∘ f`).
* **`ntEq_of_holo_off_signPts`**: a continuous `η : S² → E`, holomorphic off `±e₂`, is constant.
* **`ntEq_of_isLocallyConstant`**: on any nodal surface, a locally constant matching function is
  constant (it descends to the connected quotient by the nodal pairs).
* `NTHoloConst X E`; `ntHoloConst_twoSpheres`; **`SphTree.ntHoloConst`**: every tree of spheres
  has the property (constant on each sphere by `ntEq_of_holo_off_signPts`, hence locally
  constant, hence constant).
* For any `X` with `ChartsOnto X`, `NeckSmooth A` and `NTHoloConst X E`:
  **`ntEqConst_of_isFormRep_zero`** (`Dη = 0` forces `η ≡ e` and `v = constBlocks e`),
  **`ntLinOpN_eq_zero_iff`** (`D v = 0` iff `v = constBlocks e`), `ntConstBlocks_mem`,
  `ntLinOpN_constBlocks`.
* Trees: **`SphTree.ntLinOpN_eq_zero_iff`** for an atlas with the neck charts `nodeChart`
  (`T.IsStdNeck A`); `ntChain3_linOpN_ker`: an instance on the chain of three spheres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Liouville off one point -/

section Liouville

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Liouville with a removable point**: a continuous bounded `f : ℂ → E`, differentiable with
`df(i v) = J₀ df(v)` off `c`, is constant. -/
theorem ntConst_of_CR_off {f : ℂ → E} (hfc : Continuous f) (c : ℂ)
    (hf : ∀ z, z ≠ c → DifferentiableAt ℝ f z) (J₀ : E →L[ℝ] E) (hJ : ∀ w, J₀ (J₀ w) = -w)
    (hCR : ∀ z, z ≠ c → ∀ v, fderiv ℝ f z (Complex.I * v) = J₀ (fderiv ℝ f z v))
    (hb : Bornology.IsBounded (range f)) (z : ℂ) : f z = f 0 := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  set Φ : E →L[ℝ] ℂ := ℓ.smulRight (1 : ℂ) + (ℓ.comp J₀).smulRight (-Complex.I)
  have hΦ : ∀ w, Φ w = (ℓ w : ℂ) - Complex.I * (ℓ (J₀ w) : ℂ) := by
    intro w
    simp only [Φ, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, Complex.real_smul, mul_one, mul_neg]
    ring
  have hgo : ∀ x, x ≠ c → DifferentiableAt ℂ (Φ ∘ f) x := by
    intro x hx
    have hd : HasFDerivAt (Φ ∘ f) (Φ.comp (fderiv ℝ f x)) x :=
      Φ.hasFDerivAt.comp x (hf x hx).hasFDerivAt
    set M := Φ.comp (fderiv ℝ f x)
    have hI : M Complex.I = Complex.I * M 1 := by
      have h1 := hCR x hx 1
      rw [mul_one] at h1
      simp only [M, ContinuousLinearMap.comp_apply, h1, hΦ, hJ, map_neg, Complex.ofReal_neg]
      linear_combination (ℓ (J₀ (fderiv ℝ f x 1)) : ℂ) * Complex.I_sq
    refine (hasFDerivAt_of_restrictScalars ℝ hd
      (f' := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (M 1)) ?_).differentiableAt
    refine ContinuousLinearMap.ext fun v => ?_
    change v • M 1 = M v
    have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul, hI]
    simp only [smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im v]
    ring
  have hg : Differentiable ℂ (Φ ∘ f) := by
    have hdo : DifferentiableOn ℂ (Φ ∘ f) (univ \ {c}) := fun w hw =>
      (hgo w hw.2).differentiableWithinAt
    have hcont : ContinuousAt (Φ ∘ f) c := (Φ.continuous.comp hfc).continuousAt
    exact differentiableOn_univ.1
      ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff univ_mem).1 ⟨hdo, hcont⟩)
  have hbg : Bornology.IsBounded (range (Φ ∘ f)) := by
    rw [range_comp]; exact Φ.lipschitz.isBounded_image hb
  have := congrArg Complex.re (hg.apply_eq_apply_of_bounded hbg z 0)
  simpa [hΦ] using this

end Liouville

/-! ## 2. Holomorphic maps `S² → E` off `±e₂` are constant -/

section Sphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A continuous `η : S² → E`, differentiable with `dη ∘ j = J₀ ∘ dη` off `e₂` and `-e₂`, is
constant.**  In the chart `σ₁`, whose image misses `e₂` and which takes `-e₂` to `0`,
`ntConst_of_CR_off`; at `e₂` by continuity. -/
theorem ntEq_of_holo_off_signPts {η : S2 → E} (hc : Continuous η) (J₀ : E →L[ℝ] E)
    (hJ : ∀ w, J₀ (J₀ w) = -w)
    (hmd : ∀ y, y ≠ pt 2 → y ≠ -pt 2 → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y)
    (hh : ∀ y, y ≠ pt 2 → y ≠ -pt 2 → ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η y (jStdMap y w) =
      J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η y w)) (y : S2) :
    η y = η (pt 2) := by
  set f : ℂ → E := fun z => η (sig.symm z)
  have hne : ∀ z, sig.symm z ≠ pt 2 := fun z => (mem_sig_source_iff _).1 (sig_symm_mem z)
  have hsig0 : sig (-pt 2) = 0 := ntSgnHol_signPt false
  have hne' : ∀ z, z ≠ 0 → sig.symm z ≠ -pt 2 := by
    intro z hz h
    apply hz
    rw [← hsig0, ← h, sig.right_inv (mem_univ z)]
  have hτ := fun z => mdifferentiable_holChart_symm 1 (by norm_num) z
  have hfc : Continuous f :=
    continuous_iff_continuousAt.2 fun z => hc.continuousAt.comp (hτ z).continuousAt
  have hfm : ∀ z, z ≠ 0 → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z := fun z hz =>
    (hmd _ (hne z) (hne' z hz)).comp z (hτ z)
  have hf : ∀ z, z ≠ 0 → DifferentiableAt ℝ f z := fun z hz =>
    mdifferentiableAt_iff_differentiableAt.1 (hfm z hz)
  have hmf : ∀ z, z ≠ 0 → ∀ v,
      fderiv ℝ f z v = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (sig.symm z) (Dtau z v) := by
    intro z hz v
    have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (sig.symm z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) sig.symm z) :=
      mfderiv_comp z (hmd _ (hne z) (hne' z hz)) (hτ z)
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun T => T v) h
  have hCR : ∀ z, z ≠ 0 → ∀ v, fderiv ℝ f z (Complex.I * v) = J₀ (fderiv ℝ f z v) := by
    intro z hz v; rw [hmf z hz, hmf z hz, Dtau_I]; exact hh _ (hne z) (hne' z hz) _
  have hb : Bornology.IsBounded (range f) :=
    (isCompact_range hc).isBounded.subset (range_comp_subset_range _ _)
  have hsig : ∀ y, y ≠ pt 2 → η y = f 0 := by
    intro y hy
    rw [← sig.left_inv ((mem_sig_source_iff y).2 hy)]
    exact ntConst_of_CR_off hfc 0 hf J₀ hJ hCR hb (sig y)
  have h2 : η (pt 2) = f 0 := by
    set τ' := (holChart (-1) (by norm_num)).symm
    have hτ'c : ContinuousAt (fun w => η (τ' w)) 0 :=
      hc.continuousAt.comp (mdifferentiable_holChart_symm (-1) (by norm_num) 0).continuousAt
    have h1 : Tendsto (fun w => η (τ' w)) (𝓝[≠] 0) (𝓝 (η (pt 2))) := by
      rw [← holChart_neg_symm_zero]; exact hτ'c.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w => η (τ' w)) (𝓝[≠] 0) (𝓝 (f 0)) := by
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
      have e : τ' w = sig.symm w⁻¹ := by
        rw [← holChart_neg_symm_inv w⁻¹ (inv_ne_zero hw), inv_inv]
      change f 0 = η (τ' w)
      rw [e]
      exact (hsig _ (hne _)).symm
    exact tendsto_nhds_unique h1 h2
  by_cases hy : y = pt 2
  · rw [hy]
  · rw [hsig y hy, h2]

end Sphere

/-! ## 3. Locally constant matching functions on a nodal surface -/

section Connected

variable {m : ℕ}

/-- **On a nodal surface, a locally constant function with matching values at the nodal pairs is
constant**: it descends to the quotient by the nodal pairs, which is connected. -/
theorem ntEq_of_isLocallyConstant (X : NodalSurface m) {α : Type*} {η : X.S → α}
    (hl : IsLocallyConstant η) (hm : ∀ x y, s(x, y) ∈ X.nodes → η x = η y) (x y : X.S) :
    η x = η y := by
  have := X.connected
  let r := fun x y : X.S => s(x, y) ∈ X.nodes
  let g : Quot r → α := Quot.lift η fun a b h => hm a b h
  have hg : IsLocallyConstant g := fun s => isOpen_coinduced.2 (hl s)
  exact hg.apply_eq_of_preconnectedSpace (Quot.mk r x) (Quot.mk r y)

end Connected

/-! ## 4. The property `NTHoloConst` -/

section HoloConst

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : ℕ}

variable (E) in
/-- **Continuous matching sections, holomorphic off the nodal points, are constant**: for every
complex structure `J₀` on `E`, a continuous `η : X.S → E` with matching values at the nodal pairs,
differentiable with `dη ∘ j = J₀ ∘ dη` off the nodal points, takes one value.  This is the only
step of the kernel of `D` at a constant map which uses the whole surface. -/
def NTHoloConst (X : NodalSurface m) : Prop :=
  ∀ η : X.S → E, Continuous η → ∀ J₀ : E →L[ℝ] E, (∀ w, J₀ (J₀ w) = -w) →
    (∀ y, (∀ p ∈ X.nodes, y ∉ p) → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y) →
    (∀ y, (∀ p ∈ X.nodes, y ∉ p) → ∀ w,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η y (X.j.J y w) = J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η y w)) →
    IsMatchingSection X η → ∀ y y', η y = η y'

/-- `twoSpheres` has the property (`eq_const_of_holo_twoSpheres`). -/
theorem ntHoloConst_twoSpheres : NTHoloConst E twoSpheres :=
  fun _ hc J₀ hJ hmd hh hm y y' =>
    (eq_const_of_holo_twoSpheres hc J₀ hJ hmd hh hm y).trans
      (eq_const_of_holo_twoSpheres hc J₀ hJ hmd hh hm y').symm

namespace SphTree

variable (T : SphTree m)

/-- A point `comp v z` with `z ≠ ±e₂` is off the nodal points of `T.X`. -/
theorem ntOffNode_comp {v : Fin (T.k + 1)} {z : S2} (h2 : z ≠ pt 2) (h2' : z ≠ -pt 2) :
    ∀ p ∈ T.X.nodes, (NTSph.comp T.k v z : T.X.S) ∉ p := fun p hp hz => by
  rcases T.nodal_on_comp ⟨p, hp, hz⟩ with h | h
  exacts [h2 h, h2' h]

/-- A function on `T.X` which is constant on each component is locally constant. -/
theorem ntIsLocallyConstant_of_comp {α : Type*} {η : T.X.S → α}
    (h : ∀ v z, η (NTSph.comp T.k v z) = η (NTSph.comp T.k v (pt 2))) :
    IsLocallyConstant η := by
  refine (IsLocallyConstant.iff_eventually_eq η).2 fun x => ?_
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := T.k) x
  have ho : range (NTSph.comp T.k v) ∈ 𝓝 (NTSph.comp T.k v z) :=
    (NTSph.isOpenEmbedding_comp T.k v).isOpen_range.mem_nhds ⟨z, rfl⟩
  filter_upwards [ho] with y hy
  obtain ⟨z', rfl⟩ := hy
  exact (h v z').trans (h v z).symm

/-- **On a tree of spheres, a continuous matching section, holomorphic off the nodal points, is
constant**: on the component `v` the map `η ∘ comp v` is holomorphic off `±e₂`, hence constant
(`ntEq_of_holo_off_signPts`); so `η` is locally constant, and constant by
`ntEq_of_isLocallyConstant`. -/
theorem ntHoloConst : NTHoloConst E T.X := by
  intro η hc J₀ hJ hmd hh hm
  refine ntEq_of_isLocallyConstant T.X (T.ntIsLocallyConstant_of_comp fun v z => ?_) hm
  refine ntEq_of_holo_off_signPts (η := η ∘ NTSph.comp T.k v)
    (hc.comp (NTSph.continuous_comp T.k v)) J₀ hJ (fun y h2 h2' => ?_) (fun y h2 h2' w => ?_) z
  · exact (NTSph.mdifferentiableAt_comp_iff T.k v η y).1 (hmd _ (T.ntOffNode_comp h2 h2'))
  · rw [← NTSph.mfderiv_comp_eq T.k v η y, ← NTSph.ntJ_comp T.k v y]
    exact hh _ (T.ntOffNode_comp h2 h2') w

end SphTree

end HoloConst

/-! ## 5. The kernel of `D` on a nodal surface with `NTHoloConst` -/

section Kernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
  {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (hsm : NeckSmooth A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A point of a nodal surface (the quotient by the nodal pairs is connected, hence nonempty). -/
theorem ntExists_pt (X : NodalSurface m) : Nonempty X.S := by
  have := X.connected
  obtain ⟨x⟩ := (inferInstance : Nonempty (Quot fun x y : X.S => s(x, y) ∈ X.nodes))
  induction x using Quot.ind with
  | mk x => exact ⟨x⟩

include hT hsm in
/-- **`Dη = 0` forces `η` constant** on any nodal surface with `NTHoloConst`: a continuous
matching section with representative `v` and `projF J(q) dη` of representative `0` is a constant
`e`, and `v = constBlocks e`. -/
theorem ntEqConst_of_isFormRep_zero (hL : NTHoloConst E X) {η : Section E X}
    (hc : IsContSection (fun _ => q) η) (hm : IsMatchingSection X η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hD : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (projF (J.J q) (dForm η)) 0) (x₀ : X.S) :
    η = (fun _ => η x₀) ∧ v = constBlocks A δ h0 hmono (η x₀) := by
  have hu : ∀ x, (fun _ : X.S => q) x = q := fun _ => rfl
  have hηc := continuous_of_isContSection hu hc
  have H := fun y hy => holo_off_of_isFormRep_zero J hT hsm hc hr hD y hy
  have hconst : η = fun _ => η x₀ :=
    funext fun y => hL η hηc (J.J q) (J.J_J q) (fun y hy => (H y hy).1)
      (fun y hy => (H y hy).2) hm y x₀
  exact ⟨hconst, IsRep.unique' (hconst ▸ hr) (isRep_constBlocks A _)⟩

variable (A δ h0 hmono) in
/-- The constant blocks lie in `H^{3,δ₀}_c`. -/
theorem ntConstBlocks_mem (e : E) : constBlocks A δ h0 hmono e ∈ sectionSpace A δ h0 hmono :=
  Submodule.le_topologicalClosure _ (constBlocks_mem A δ h0 hmono e)

include hsm in
/-- `D` vanishes on the constants. -/
theorem ntLinOpN_constBlocks (G : GlueDataN A) (e : E) :
    linOpN hT G δ h0 hmono (J.J q) (constBlocks A δ h0 hmono e) = 0 := by
  have hu : ∀ x, (fun _ : X.S => q) x = q := fun _ => rfl
  have hD : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (projF (J.J q) (dForm (fun _ : X.S => e))) 0 := by
    rw [dForm_const, projF_zero]
    exact isFormRep_zero
  exact (isFormRep_linOpN hT hsm G (isContSection_of_const hu continuous_const)
    (isRep_constBlocks A e) (J.J q)).unique hD

include hsm in
/-- **The kernel of `D` is the constants** on any nodal surface with `NTHoloConst`: for
`v ∈ H^{3,δ₀}_c`, `D v = 0` iff `v = constBlocks e`. -/
theorem ntLinOpN_eq_zero_iff (hL : NTHoloConst E X) (G : GlueDataN A)
    {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    linOpN hT G δ h0 hmono (J.J q) v = 0 ↔ ∃ e : E, v = constBlocks A δ h0 hmono e := by
  constructor
  · intro h
    rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono] at hv
    obtain ⟨η, hc, hm, hr⟩ := hv
    have h1 := isFormRep_linOpN hT hsm G hc hr (J.J q)
    rw [h] at h1
    obtain ⟨x₀⟩ := ntExists_pt X
    exact ⟨_, (ntEqConst_of_isFormRep_zero J hT hsm hL hc hm hr h1 x₀).2⟩
  · rintro ⟨e, rfl⟩
    exact ntLinOpN_constBlocks J hT hsm G e

end Kernel

/-! ## 6. Trees of spheres -/

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} (T : SphTree m) {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **`Dη = 0` forces `η` constant on a tree of spheres**, for an atlas whose neck charts are
`nodeChart`. -/
theorem SphTree.ntEqConst_of_isFormRep_zero (hA : T.IsStdNeck A) {η : Section E T.X}
    (hc : IsContSection (fun _ => q) η) (hm : IsMatchingSection T.X η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hD : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (projF (J.J q) (dForm η)) 0) (x₀ : T.X.S) :
    η = (fun _ => η x₀) ∧ v = constBlocks A δ h0 hmono (η x₀) :=
  GWMemoir.ntEqConst_of_isFormRep_zero J T.chartsOnto (T.neckSmooth_of_isStdNeck hA)
    T.ntHoloConst hc hm hr hD x₀

/-- **The kernel of `D` at a constant map from a tree of spheres is the constants** (Memoir
Proposition 4.23, `a = 0`), for an atlas whose neck charts are `nodeChart`. -/
theorem SphTree.ntLinOpN_eq_zero_iff (hA : T.IsStdNeck A) (G : GlueDataN A)
    {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    linOpN T.chartsOnto G δ h0 hmono (J.J q) v = 0 ↔ ∃ e : E, v = constBlocks A δ h0 hmono e :=
  GWMemoir.ntLinOpN_eq_zero_iff J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) T.ntHoloConst G hv

end Tree

/-! ## 7. Instances -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- `NTHoloConst` on the chain of three spheres and on `sphTree2.X = twoSpheres`. -/
theorem ntHoloConst_chain3_sphTree2 : NTHoloConst E chain3.X ∧ NTHoloConst E sphTree2.X :=
  ⟨chain3.ntHoloConst, sphTree2.ntHoloConst⟩

/-- **The kernel statement on the chain of three spheres** is not vacuous: there is an atlas of
the constant map with the neck charts `nodeChart`, and for it and any gluing data `D v = 0` iff
`v` is a constant. -/
theorem ntChain3_linOpN_ker (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ A : SectionAtlas (E := E) chain3.X (fun _ => q), chain3.IsStdNeck A ∧
      ∀ (G : GlueDataN A) (v : (blocks A δ h0 hmono) 0), v ∈ sectionSpace A δ h0 hmono →
        (linOpN chain3.chartsOnto G δ h0 hmono (J.J q) v = 0 ↔
          ∃ e : E, v = constBlocks A δ h0 hmono e) := by
  obtain ⟨A, hA⟩ := chain3.exists_stdNeck_atlas (E := E) q
  exact ⟨A, hA, fun G v hv => chain3.ntLinOpN_eq_zero_iff J hA G hv⟩

end Witness

end GWMemoir
