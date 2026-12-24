import GWMemoir.General.DomainFamilyLinear
import GWMemoir.General.DomainFamilyExponential
import GWMemoir.General.DeformationOpenness
import GWMemoir.General.CRSectionLocalCharts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The nonlinear Cauchy–Riemann equation for maps near the identity

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19: the equation for the isomorphisms `(S, k) → (S, J(v))` near the
identity, for a structure `k` near `j` and a smooth family `J(v)` with `J(0) = j`.

For a small vector field `V` let `ψ_V(x) = exp_x(V(x))` and

`B = (D₂exp(x, V(x)))⁻¹ (Tψ_V ∘ k - J(v)(ψ_V) ∘ Tψ_V)`,

a field of endomorphisms of `TS`; the equation is that the part of `B` which is antilinear for `j` vanishes.
In a holomorphic disc it is a smooth function of the readings `(z, k, v, V, DV)`.

## Main results

* `exists_contDiff_extension`: smooth functions near a compact set.
* `crB`, `eqDom`, `contDiffAt_crB`: the local formula, and the open set on which it is smooth.
* `bField`, **`readE_bField`**, `smoothField_bField`: the global field for smooth data.
* `eq_zero_of_antiPart`: for small data the equation implies `Tψ_V ∘ k = J(v) ∘ Tψ_V`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Smooth functions near a compact set -/

/-- **A smooth function on a neighbourhood of a compact set** agrees near the set with a smooth function on the
whole space. -/
theorem exists_contDiff_extension {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V] {K O : Set A} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) {f : A → V} (hf : ∀ a ∈ O, ContDiffAt ℝ ∞ f a) :
    ∃ g : A → V, ContDiff ℝ ∞ g ∧ ∃ ε > 0, ∀ b ∈ K, ∀ a, dist a b < ε → a ∈ O ∧ g a = f a := by
  have := FiniteDimensional.proper_real A
  obtain ⟨T, hT, hKT, hTO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, A)
    hK.isClosed hKT
  have hχ : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  refine ⟨fun a => χ a • f a, contDiff_iff_contDiffAt.2 fun a => ?_, ?_⟩
  · by_cases ha : a ∈ O
    · exact hχ.contDiffAt.smul (hf a ha)
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [hT.isClosed.isOpen_compl.mem_nhds fun h => ha (hTO h)] with b hb
      rw [h0 b hb, zero_smul]
  · have h2 : {a | a ∈ O ∧ χ a = 1} ∈ 𝓝ˢ K := by
      filter_upwards [hO.mem_nhdsSet.2 hKO, h1] with a h3 h4 using ⟨h3, h4⟩
    obtain ⟨ε, hε, h3⟩ := hK.exists_thickening_subset_open isOpen_interior
      (subset_interior_iff_mem_nhdsSet.2 h2)
    refine ⟨ε, hε, fun b hb a hab => ?_⟩
    obtain ⟨h4, h5⟩ := interior_subset (h3 (mem_thickening_iff.2 ⟨b, hb, hab⟩))
    refine ⟨h4, ?_⟩
    change χ a • f a = f a
    rw [h5, one_smul]

/-! ## 2. The local formula -/

variable {m : ℕ} {X : NodalSurface m} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The data `(z, K, v, u, D)` at a point of a disc: the point, the structure of the source, the parameter, the
value and the derivative of the vector field. -/
abbrev CRData (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type :=
  ℂ × (ℂ →L[ℝ] ℂ) × E × ℂ × (ℂ →L[ℝ] ℂ)

section Local

variable (L : LocalAddition E2 X.S) (J : E → AlmostComplexStructure E2 X.S)
  (φ : OpenPartialHomeomorph X.S ℂ)

/-- The derivative of `z ↦ e(z, u(z))`. -/
def crT (a : CRData E) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ (exR L φ) (a.1, a.2.2.2.1)).comp ((ContinuousLinearMap.id ℝ ℂ).prod a.2.2.2.2)

/-- The derivative of `e` along the fibre. -/
def crP (a : CRData E) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ (exR L φ) (a.1, a.2.2.2.1)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)

/-- The structure of the target at the image point. -/
def crJ (a : CRData E) : ℂ →L[ℝ] ℂ :=
  readE φ (J a.2.2.1).J (exR L φ (a.1, a.2.2.2.1))

/-- **`P⁻¹ (T K - J T)`**, the field `B` in the chart. -/
def crB (a : CRData E) : ℂ →L[ℝ] ℂ :=
  Ring.inverse (crP L φ a) * (crT L φ a * a.2.1 - crJ L J φ a * crT L φ a)

/-- The set on which the formula is smooth. -/
def eqDom : Set (CRData E) :=
  {a | (a.1, a.2.2.2.1) ∈ addDom L φ ∧ IsUnit (crP L φ a) ∧ ∀ᶠ v in 𝓝 a.2.2.1, SmoothJ J v}

variable {L J φ}

lemma contDiffAt_dexR (hφ : SmoothChart φ) {a : CRData E} (ha : (a.1, a.2.2.2.1) ∈ addDom L φ) :
    ContDiffAt ℝ ∞ (fun a : CRData E => fderiv ℝ (exR L φ) (a.1, a.2.2.2.1)) a := by
  have h1 := (contDiffAt_exR hφ ha).fderiv_right (m := ∞) (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun a : CRData E => (a.1, a.2.2.2.1)) a := by fun_prop
  exact ContDiffAt.comp a (g := fderiv ℝ (exR L φ)) h1 h2

lemma contDiffAt_crT (hφ : SmoothChart φ) {a : CRData E} (ha : (a.1, a.2.2.2.1) ∈ addDom L φ) :
    ContDiffAt ℝ ∞ (crT L φ) a := by
  refine (contDiffAt_dexR hφ ha).clm_comp ?_
  have h1 : ContDiffAt ℝ ∞ (fun a : CRData E => ContinuousLinearMap.inl ℝ ℂ ℂ +
      ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ × ℂ) (ContinuousLinearMap.inr ℝ ℂ ℂ) a.2.2.2.2) a :=
    contDiffAt_const.add (ContDiffAt.comp a (ContinuousLinearMap.contDiff _).contDiffAt (by fun_prop))
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  ext w <;> simp

lemma contDiffAt_crP (hφ : SmoothChart φ) {a : CRData E} (ha : (a.1, a.2.2.2.1) ∈ addDom L φ) :
    ContDiffAt ℝ ∞ (crP L φ : CRData E → _) a :=
  (contDiffAt_dexR hφ ha).clm_comp contDiffAt_const

/-- The readings of a smooth family. -/
lemma contDiffAt_readE_family {k : AlmostComplexStructure E2 X.S} (hφ : HolChart k φ) {v : E}
    (h : SmoothJ J v) {z : ℂ} (hz : z ∈ φ.target) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => readE φ (J p.1).J p.2) (v, z) := by
  have h1 := SmoothFamilyAt.read (X := withJ X k) (κ := φ) h ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
    (φ.map_target hz)
  rw [φ.right_inv hz] at h1
  exact h1

lemma contDiffAt_crJ {k : AlmostComplexStructure E2 X.S} (hφ : HolChart k φ) {a : CRData E}
    (ha : a ∈ eqDom L J φ) : ContDiffAt ℝ ∞ (crJ L J φ) a := by
  have h1 := contDiffAt_readE_family (J := J) hφ ha.2.2.self_of_nhds (exR_mem_target ha.1)
  have h2 : ContDiffAt ℝ ∞ (fun a : CRData E => (a.2.2.1, exR L φ (a.1, a.2.2.2.1))) a := by
    refine ContDiffAt.prodMk (by fun_prop) ?_
    exact ContDiffAt.comp a (g := exR L φ) (contDiffAt_exR hφ.smoothChart ha.1) (by fun_prop)
  exact ContDiffAt.comp a (g := fun p : E × ℂ => readE φ (J p.1).J p.2) h1 h2

/-- **The local formula is smooth.** -/
theorem contDiffAt_crB {k : AlmostComplexStructure E2 X.S} (hφ : HolChart k φ) {a : CRData E}
    (ha : a ∈ eqDom L J φ) : ContDiffAt ℝ ∞ (crB L J φ) a := by
  obtain ⟨U, hU⟩ := ha.2.1
  have h1 : ContDiffAt ℝ ∞ (fun a => Ring.inverse (crP L φ a)) a :=
    ContDiffAt.comp a (g := Ring.inverse) (by rw [← hU]; exact contDiffAt_ringInverse ℝ U)
      (contDiffAt_crP hφ.smoothChart ha.1)
  have h2 := contDiffAt_crT (E := E) (L := L) hφ.smoothChart ha.1
  have h3 : ContDiffAt ℝ ∞ (fun a : CRData E => a.2.1) a := by fun_prop
  exact h1.mul ((h2.mul h3).sub ((contDiffAt_crJ hφ ha).mul h2))

lemma isOpen_eqDom (hφ : SmoothChart φ) : IsOpen (eqDom L J φ) := isOpen_iff_mem_nhds.2 fun a ha => by
  have h1 : ContinuousAt (fun a : CRData E => (a.1, a.2.2.2.1)) a := by fun_prop
  have h2 : ContinuousAt (fun a : CRData E => a.2.2.1) a := by fun_prop
  filter_upwards [h1.preimage_mem_nhds ((isOpen_addDom hφ).mem_nhds ha.1),
    (contDiffAt_crP hφ ha.1).continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds ha.2.1),
    h2.eventually ha.2.2.eventually_nhds] with b hb1 hb2 hb3 using ⟨hb1, hb2, hb3⟩

/-- The data of the identity. -/
def crBase (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (z : ℂ) : CRData E := (z, mulI, 0, 0, 0)

lemma crP_base (hφ : SmoothChart φ) {z : ℂ} (hz : z ∈ φ.target) :
    crP L φ (crBase E z) = 1 := by
  change (fderiv ℝ (exR L φ) (z, 0)).comp _ = _
  rw [fderiv_exR_zero hφ hz]
  ext; simp

lemma crT_base (hφ : SmoothChart φ) {z : ℂ} (hz : z ∈ φ.target) (D : ℂ →L[ℝ] ℂ) (K : ℂ →L[ℝ] ℂ)
    (v : E) : crT L φ (z, K, v, 0, D) = 1 + D := by
  change (fderiv ℝ (exR L φ) (z, 0)).comp _ = _
  rw [fderiv_exR_zero hφ hz]
  ext; simp

lemma crBase_mem (hφ : SmoothChart φ) (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v) {z : ℂ}
    (hz : z ∈ φ.target) : crBase E z ∈ eqDom L J φ :=
  ⟨zero_mem_addDom hz, by rw [crP_base hφ hz]; exact isUnit_one, hJ⟩

end Local

/-! ## 3. The global field -/

section Global

variable (L : LocalAddition E2 X.S) (J : E → AlmostComplexStructure E2 X.S)

/-- The derivative of `exp_x` at `V(x)`. -/
def expFib (V : X.S → E2) (x : X.S) : E2 →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => L.ex ⟨x, v⟩) (V x)

/-- The derivative of `ψ_V`. -/
def expTan (V : X.S → E2) (x : X.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (expId L V) x

/-- **The field `B = (D₂exp)⁻¹ (Tψ_V ∘ k - J(v) ∘ Tψ_V)`.** -/
def bField (K : X.S → E2 →L[ℝ] E2) (v : E) (V : X.S → E2) (x : X.S) : E2 →L[ℝ] E2 :=
  Ring.inverse (expFib L V x) * (expTan L V x * K x - (J v).J (expId L V x) * expTan L V x)

variable {L J} {φ : OpenPartialHomeomorph X.S ℂ}

/-- The data of `(K, v, V)` at the point `z` of a chart. -/
def dataAt (φ : OpenPartialHomeomorph X.S ℂ) (K : X.S → E2 →L[ℝ] E2) (v : E) (V : X.S → E2) (z : ℂ) :
    CRData E := (z, readE φ K z, v, readV φ V z, fderiv ℝ (readV φ V) z)

/-- **The derivative of `ψ_V` in a chart**, for a field which is differentiable at the point. -/
theorem hasMFDerivAt_expId (hφ : SmoothChart φ) {K : X.S → E2 →L[ℝ] E2} {v : E} {V : X.S → E2}
    {x : X.S} (hx : x ∈ φ.source) (hV : DifferentiableAt ℝ (readV φ V) (φ x))
    (hd : (φ x, readV φ V (φ x)) ∈ addDom L φ) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (expId L V) x
      ((dci φ (expId L V x)).comp ((crT L φ (dataAt φ K v V (φ x))).comp (dc φ x))) := by
  have hy := expId_mem_source (V := V) hφ hx hd
  have h1 : HasFDerivAt (fun z => exR L φ (z, readV φ V z)) (crT L φ (dataAt φ K v V (φ x))) (φ x) :=
    HasFDerivAt.comp (φ x) (g := exR L φ)
      ((contDiffAt_exR hφ hd).differentiableAt (by simp)).hasFDerivAt
      ((hasFDerivAt_id (φ x)).prodMk hV.hasFDerivAt)
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun x => exR L φ (φ x, readV φ V (φ x))) x
      ((crT L φ (dataAt φ K v V (φ x))).comp (dc φ x)) :=
    HasMFDerivAt.comp x (g := fun z => exR L φ (z, readV φ V z)) h1.hasMFDerivAt (hφ.hasMFDerivAt hx)
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => φ.symm (exR L φ (φ x, readV φ V (φ x)))) x
      ((dci φ (expId L V x)).comp ((crT L φ (dataAt φ K v V (φ x))).comp (dc φ x))) :=
    HasMFDerivAt.comp x (g := φ.symm)
      (by rw [← expId_read hφ V hx]; exact hφ.hasMFDerivAt_symm hy) h2
  refine h3.congr_of_eventuallyEq ?_
  have h4 : ContinuousAt (fun x => (φ x, readV φ V (φ x))) x :=
    (φ.continuousAt hx).prodMk (ContinuousAt.comp (g := readV φ V) hV.continuousAt (φ.continuousAt hx))
  filter_upwards [φ.open_source.mem_nhds hx, h4.preimage_mem_nhds ((isOpen_addDom hφ).mem_nhds hd)]
    with y hy1 hy2
  rw [← expId_read hφ V hy1, φ.left_inv (expId_mem_source hφ hy1 hy2)]

/-- The derivative along the fibre in a chart. -/
theorem hasMFDerivAt_expFib (hφ : SmoothChart φ) {K : X.S → E2 →L[ℝ] E2} {v : E} {V : X.S → E2}
    {x : X.S} (hx : x ∈ φ.source) (hd : (φ x, readV φ V (φ x)) ∈ addDom L φ) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w : E2 => L.ex ⟨x, w⟩) (V x)
      ((dci φ (expId L V x)).comp ((crP L φ (dataAt φ K v V (φ x))).comp (dc φ x))) := by
  have hy := expId_mem_source (V := V) hφ hx hd
  have hdc : HasFDerivAt (fun w : E2 => dc φ x w) (dc φ x) (V x) := (dc φ x).hasFDerivAt
  rw [readV_apply hx] at hd
  have h1 : HasFDerivAt (fun u : ℂ => exR L φ (φ x, u)) (crP L φ (dataAt φ K v V (φ x)))
      (dc φ x (V x)) := by
    have e : crP L φ (dataAt φ K v V (φ x)) =
        (fderiv ℝ (exR L φ) (φ x, dc φ x (V x))).comp (ContinuousLinearMap.inr ℝ ℂ ℂ) := by
      rw [crP, dataAt, readV_apply hx]
    rw [e]
    exact HasFDerivAt.comp (dc φ x (V x)) (g := exR L φ)
      ((contDiffAt_exR hφ hd).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right (φ x) (dc φ x (V x)))
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun w : E2 => exR L φ (φ x, dc φ x w)) (V x)
      ((crP L φ (dataAt φ K v V (φ x))).comp (dc φ x)) :=
    (HasFDerivAt.comp (V x) (g := fun u : ℂ => exR L φ (φ x, u)) h1 hdc).hasMFDerivAt
  have hval : exR L φ (φ x, dc φ x (V x)) = φ (expId L V x) := by
    rw [expId_read hφ V hx, readV_apply hx]
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w : E2 => φ.symm (exR L φ (φ x, dc φ x w))) (V x)
      ((dci φ (expId L V x)).comp ((crP L φ (dataAt φ K v V (φ x))).comp (dc φ x))) :=
    HasMFDerivAt.comp (V x) (g := φ.symm) (by rw [hval]; exact hφ.hasMFDerivAt_symm hy) h2
  refine h3.congr_of_eventuallyEq ?_
  have h4 : ContinuousAt (fun w : E2 => (φ x, dc φ x w)) (V x) :=
    continuousAt_const.prodMk hdc.continuousAt
  filter_upwards [h4.preimage_mem_nhds ((isOpen_addDom hφ).mem_nhds hd)] with w hw
  have h5 := hw.2.2
  have h6 : tvc φ (φ x, dc φ x w) = ⟨x, w⟩ := tvc_read hφ hx w
  rw [h6] at h5
  rw [exR, h6, φ.left_inv h5]

/-- The algebra of the change of coordinates. -/
lemma conj_inverse_mul {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {a b : V →L[ℝ] W} {a' b' : W →L[ℝ] V} (h1 : a.comp a' = 1) (h2 : a'.comp a = 1)
    (h3 : b.comp b' = 1) (h4 : b'.comp b = 1) {P T : W →L[ℝ] W} (hP : IsUnit P) (K J : V →L[ℝ] V) :
    a.comp ((Ring.inverse (b'.comp (P.comp a)) *
      ((b'.comp (T.comp a)) * K - J * (b'.comp (T.comp a)))).comp a') =
      Ring.inverse P * (T * (a.comp (K.comp a')) - (b.comp (J.comp b')) * T) := by
  obtain ⟨U, rfl⟩ := hP
  have e1 : ∀ w, a (a' w) = w := fun w => congrArg (fun T : W →L[ℝ] W => T w) h1
  have e2 : ∀ w, a' (a w) = w := fun w => congrArg (fun T : V →L[ℝ] V => T w) h2
  have e3 : ∀ w, b (b' w) = w := fun w => congrArg (fun T : W →L[ℝ] W => T w) h3
  have e4 : ∀ w, b' (b w) = w := fun w => congrArg (fun T : V →L[ℝ] V => T w) h4
  have e5 : ∀ w, (U : W →L[ℝ] W) ((↑U⁻¹ : W →L[ℝ] W) w) = w := fun w =>
    congrArg (fun T : W →L[ℝ] W => T w) U.mul_inv
  have e6 : ∀ w, (↑U⁻¹ : W →L[ℝ] W) ((U : W →L[ℝ] W) w) = w := fun w =>
    congrArg (fun T : W →L[ℝ] W => T w) U.inv_mul
  let U' : (V →L[ℝ] V)ˣ := ⟨b'.comp ((U : W →L[ℝ] W).comp a), a'.comp ((↑U⁻¹ : W →L[ℝ] W).comp b),
    ContinuousLinearMap.ext fun w => by
      change b' ((U : W →L[ℝ] W) (a (a' ((↑U⁻¹ : W →L[ℝ] W) (b w))))) = w
      rw [e1, e5, e4],
    ContinuousLinearMap.ext fun w => by
      change a' ((↑U⁻¹ : W →L[ℝ] W) (b (b' ((U : W →L[ℝ] W) (a w))))) = w
      rw [e3, e6, e2]⟩
  rw [show Ring.inverse (b'.comp ((U : W →L[ℝ] W).comp a)) = a'.comp ((↑U⁻¹ : W →L[ℝ] W).comp b) from
    Ring.inverse_unit U', Ring.inverse_unit]
  refine ContinuousLinearMap.ext fun w => ?_
  change a (a' ((↑U⁻¹ : W →L[ℝ] W) (b (b' (T (a (K (a' w)))) - J (b' (T (a (a' w)))))))) =
    (↑U⁻¹ : W →L[ℝ] W) (T (a (K (a' w))) - b (J (b' (T w))))
  rw [e1, e1, map_sub b, e3]

/-- **`B` in a chart** is given by the local formula. -/
theorem readE_bField (hφ : SmoothChart φ) {K : X.S → E2 →L[ℝ] E2} {v : E} {V : X.S → E2} {x : X.S}
    (hx : x ∈ φ.source) (hV : DifferentiableAt ℝ (readV φ V) (φ x))
    (ha : dataAt φ K v V (φ x) ∈ eqDom L J φ) :
    readE φ (bField L J K v V) (φ x) = crB L J φ (dataAt φ K v V (φ x)) := by
  have hd := ha.1
  have hy := expId_mem_source (V := V) hφ hx hd
  have h1 : expTan L V x = (dci φ (expId L V x)).comp
      ((crT L φ (dataAt φ K v V (φ x))).comp (dc φ x)) := (hasMFDerivAt_expId hφ hx hV hd).mfderiv
  have h2 : expFib L V x = (dci φ (expId L V x)).comp
      ((crP L φ (dataAt φ K v V (φ x))).comp (dc φ x)) := (hasMFDerivAt_expFib hφ hx hd).mfderiv
  have h3 := conj_inverse_mul (hφ.dc_comp_dci hx) (hφ.dci_comp_dc hx) (hφ.dc_comp_dci hy)
    (hφ.dci_comp_dc hy) (T := crT L φ (dataAt φ K v V (φ x))) ha.2.1 (K x) ((J v).J (expId L V x))
  have h4 : crJ L J φ (dataAt φ K v V (φ x)) =
      (dc φ (expId L V x)).comp (((J v).J (expId L V x)).comp (dci φ (expId L V x))) := by
    change readE φ (J v).J (exR L φ (φ x, readV φ V (φ x))) = _
    rw [← expId_read hφ V hx, readE, φ.left_inv hy]
  have h5 : (dataAt φ K v V (φ x)).2.1 = (dc φ x).comp ((K x).comp (dci φ x)) := by
    change readE φ K (φ x) = _
    rw [readE, φ.left_inv hx]
  rw [readE, φ.left_inv hx, bField, h1, h2, h3, crB, h4, h5]

/-- `B` is smooth for smooth data. -/
theorem smoothField_bField {K : X.S → E2 →L[ℝ] E2} (hK : SmoothField K) {v : E} {V : X.S → E2}
    (hV : SmoothVectorField V)
    (h : ∀ x, ∃ (k : AlmostComplexStructure E2 X.S) (φ : OpenPartialHomeomorph X.S ℂ), HolChart k φ ∧
      x ∈ φ.source ∧ dataAt φ K v V (φ x) ∈ eqDom L J φ) :
    SmoothField (bField L J K v V) := smoothField_of_read (F := ℂ) fun x => by
  obtain ⟨k, φ, hφ, hx, hd⟩ := h x
  have hs := hφ.smoothChart
  have h1 : ContDiffAt ℝ ∞ (dataAt φ K v V) (φ x) :=
    contDiffAt_id.prodMk ((hK.read hs hx).prodMk (contDiffAt_const.prodMk
      ((hV.read hs hx).prodMk ((hV.read hs hx).fderiv_right (by simp)))))
  refine ⟨φ, hs, hx, (ContDiffAt.comp (φ x) (contDiffAt_crB hφ hd) h1).congr_of_eventuallyEq ?_⟩
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hx),
    h1.continuousAt.preimage_mem_nhds ((isOpen_eqDom hs).mem_nhds hd)] with z hz hz'
  have h2 := readE_bField (K := K) (v := v) (V := V) (J := J) hs (φ.map_target hz)
    (((hV.read hs (φ.map_target hz))).differentiableAt (by simp)) (by rw [φ.right_inv hz]; exact hz')
  rwa [φ.right_inv hz] at h2

end Global

/-! ## 4. The equation for small data -/

lemma antiPart_eq_piI (B : ℂ →L[ℝ] ℂ) : DiscAtlas.antiPart B = piI B := by
  ext1 w
  rfl

/-- **For small data the antilinear part determines the field**: if `K² = -1`, `J² = -1` are near `i` and
the antilinear part of `P⁻¹ (T K - J T)` vanishes, then `T K = J T`. -/
theorem eq_zero_of_antiPart : ∃ ε > 0, ∀ P T K J : ℂ →L[ℝ] ℂ, IsUnit P → ‖P - 1‖ < ε →
    ‖K - mulI‖ < ε → ‖J - mulI‖ < ε → K * K = -1 → J * J = -1 →
    piI (Ring.inverse P * (T * K - J * T)) = 0 → T * K = J * T := by
  -- `(B, K, J') ↦ B K + J' B` is near `B ↦ B i + i B`
  let Φ : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) → ℝ := fun p => ‖Ring.inverse p.1 * p.2 * p.1 - mulI‖
  have hΦ : ContinuousAt Φ (1, mulI) := by
    have h1 : ContinuousAt Ring.inverse (1 : ℂ →L[ℝ] ℂ) :=
      (contDiffAt_ringInverse ℝ (n := ∞) (1 : (ℂ →L[ℝ] ℂ)ˣ)).continuousAt
    have h2 : ContinuousAt (fun p : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) => Ring.inverse p.1) (1, mulI) :=
      ContinuousAt.comp (g := Ring.inverse) (f := Prod.fst) h1 continuousAt_fst
    exact (((h2.mul continuousAt_snd).mul continuousAt_fst).sub continuousAt_const).norm
  have h0 : Φ (1, mulI) < 1 / 2 := by
    change ‖Ring.inverse 1 * mulI * 1 - mulI‖ < _
    rw [Ring.inverse_one, one_mul, mul_one, sub_self, norm_zero]; norm_num
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hΦ.eventually (gt_mem_nhds h0))
  refine ⟨min ε (1 / 2), by positivity, fun P T K J hP hP1 hK hJ hKK hJJ hB => ?_⟩
  obtain ⟨U, rfl⟩ := hP
  set B : ℂ →L[ℝ] ℂ := Ring.inverse (U : ℂ →L[ℝ] ℂ) * (T * K - J * T) with hBd
  set J' : ℂ →L[ℝ] ℂ := Ring.inverse (U : ℂ →L[ℝ] ℂ) * J * U with hJ'
  have hi : Ring.inverse (U : ℂ →L[ℝ] ℂ) = ↑U⁻¹ := Ring.inverse_unit U
  have h2 : ‖J' - mulI‖ < 1 / 2 := h1 (y := ((U : ℂ →L[ℝ] ℂ), J)) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (hP1.trans_le (min_le_left _ _)) (hJ.trans_le (min_le_left _ _)))
  have h3 : B * K + J' * B = 0 := by
    rw [hBd, hJ', hi]
    calc _ = (↑U⁻¹ : ℂ →L[ℝ] ℂ) * (T * (K * K) - J * T * K) +
          ↑U⁻¹ * J * ((U : ℂ →L[ℝ] ℂ) * ↑U⁻¹) * (T * K - J * T) := by noncomm_ring
      _ = 0 := by
        have e : (↑U⁻¹ : ℂ →L[ℝ] ℂ) * J * (J * T) = -(↑U⁻¹ * T) := by
          rw [mul_assoc, ← mul_assoc J J T, hJJ]; noncomm_ring
        rw [hKK, U.mul_inv, mul_one, mul_sub (↑U⁻¹ * J : ℂ →L[ℝ] ℂ), e]
        noncomm_ring
  have h4 : B * mulI = mulI * B := by
    have h5 : B + mulI * (B * mulI) = 0 := by
      have := congrArg (fun T : ℂ →L[ℝ] ℂ => (2 : ℝ) • T) hB
      simpa [piI, smul_smul] using this
    have h6 : mulI * (B + mulI * (B * mulI)) = mulI * B - B * mulI := by
      rw [mul_add, ← mul_assoc mulI mulI, mulI_sq]; noncomm_ring
    rw [h5, mul_zero] at h6
    exact (sub_eq_zero.1 h6.symm).symm
  have h5 : (2 : ℝ) • (mulI * B) = -(B * (K - mulI) + (J' - mulI) * B) := by
    have : B * (K - mulI) + (J' - mulI) * B = (B * K + J' * B) - (B * mulI + mulI * B) := by
      noncomm_ring
    rw [this, h3, h4, two_smul]; abel
  have h6 : ‖B‖ ≤ ‖mulI * B‖ := by
    have : B = -(mulI * (mulI * B)) := by rw [← mul_assoc, mulI_sq]; noncomm_ring
    calc ‖B‖ = ‖mulI * (mulI * B)‖ := by rw [← norm_neg (mulI * (mulI * B)), ← this]
      _ ≤ ‖mulI‖ * ‖mulI * B‖ := norm_mul_le _ _
      _ ≤ 1 * ‖mulI * B‖ := mul_le_mul_of_nonneg_right norm_mulI_le (norm_nonneg _)
      _ = _ := one_mul _
  have h7 : 2 * ‖B‖ ≤ ‖B‖ * ‖K - mulI‖ + ‖J' - mulI‖ * ‖B‖ := by
    calc 2 * ‖B‖ ≤ ‖(2 : ℝ) • (mulI * B)‖ := by
          rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith
      _ ≤ _ := by
          rw [h5, norm_neg]
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have hB0 : B = 0 := by
    by_contra hne
    have hpos := norm_pos_iff.2 hne
    have h8 := hK.trans_le (min_le_right _ _)
    nlinarith
  have h9 : (U : ℂ →L[ℝ] ℂ) * B = T * K - J * T := by
    rw [hBd, hi, ← mul_assoc, U.mul_inv, one_mul]
  rw [hB0, mul_zero] at h9
  exact sub_eq_zero.1 h9.symm

end GWMemoir.General
