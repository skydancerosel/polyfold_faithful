import GWMemoir.General.FilledCRSectionDiscs
import GWMemoir.General.FormsStructureChange
import GWMemoir.General.LinearCROperator

/-!
# The derivative of the Cauchy–Riemann section at an arbitrary section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.4: the section
`η ↦ Γ(exp_u η, u)⁻¹ ∘ ½ [T(exp_u η) + J(exp_u η) ∘ T(exp_u η) ∘ j'] ∘ δ⁻¹` over `S`, and its
derivative in the direction of a section `v` at a section `k`, pointwise off the nodal points.  In a
holomorphic coordinate and a chart of `Q` the section is a smooth function of the parameter of the
structure `j'`, of the coordinate, and of the reading of `η` and of its first derivatives.

* `crRead`: this function; **`contDiffAt_crRead`**, **`crSection_crRead`**.
* `crReadD`: its derivative in the reading of `η`; `contDiffAt_crReadD`; `crReadD_snd`: the part of first
  order.
* `crDer u J L j' k v`: the derivative of the section; **`hasDerivAt_crDer_and_read`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas _root_.GWMemoir.P1soHolChart LocalAddition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. The reading as a smooth function -/

section Read

variable (u) (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
  (φ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (j : W → AlmostComplexStructure E2 X.S)

/-- **The reading of the Cauchy–Riemann section** at `((v, z), c, (w, D))`: the value on the
coordinate vector `c` at the point with the coordinate `z`, for the structure `j(v)`, `w` the reading
of `η` and `D` its derivative. -/
def crRead (s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E)) : E :=
  crFst J L ψ (mapAt u φ ψ s.1.2, s.2.2.1)
      (fderiv ℝ (mapAt u φ ψ) s.1.2 (strRead φ (j s.1.1) (φ.symm s.1.2) s.2.1),
        s.2.2.2 (strRead φ (j s.1.1) (φ.symm s.1.2) s.2.1)) +
    crSnd J L ψ (mapAt u φ ψ s.1.2, s.2.2.1)
      (fderiv ℝ (mapAt u φ ψ) s.1.2 (strRead φ (j s.1.1) (φ.symm s.1.2) (Complex.I * s.2.1)),
        s.2.2.2 (strRead φ (j s.1.1) (φ.symm s.1.2) (Complex.I * s.2.1)))

/-- The points at which the reading is smooth. -/
def crReadDom : Set ((W × ℂ) × ℂ × E × (ℂ →L[ℝ] E)) :=
  {s | SmoothJ j s.1.1 ∧ s.1.2 ∈ φ.target ∧ u (φ.symm s.1.2) ∈ ψ.source ∧
    IsUnit (deltaMap X (j s.1.1) (φ.symm s.1.2)) ∧ (mapAt u φ ψ s.1.2, s.2.2.1) ∈ crDom J L ψ}

/-- **The derivative of the reading** in `(w, D)`. -/
def crReadD (s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E)) : E × (ℂ →L[ℝ] E) →L[ℝ] E :=
  (fderiv ℝ (crRead u J L φ ψ j) s).comp
    ((ContinuousLinearMap.inr ℝ (W × ℂ) (ℂ × E × (ℂ →L[ℝ] E))).comp
      (ContinuousLinearMap.inr ℝ ℂ (E × (ℂ →L[ℝ] E))))

variable {u J L φ ψ j} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hφ : P1soHolChart X φ)
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

include hu hφ hψ

lemma contDiffAt_mapAt_of_mem {z : ℂ} (hz : z ∈ φ.target) (huz : u (φ.symm z) ∈ ψ.source) :
    ContDiffAt ℝ ∞ (mapAt u φ ψ) z := by
  have h := contDiffAt_mapRead hφ hψ (φ.map_target hz) hu huz
  rwa [φ.right_inv hz] at h

/-- **The reading is smooth.** -/
theorem contDiffAt_crRead {s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E)}
    (hs : s ∈ crReadDom u J L φ ψ j) : ContDiffAt ℝ ∞ (crRead u J L φ ψ j) s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have h0 := contDiffAt_mapAt_of_mem hu hφ hψ h2 h3
  have hz : ContDiffAt ℝ ∞ (fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) => s.1.2) s := by fun_prop
  have hw : ContDiffAt ℝ ∞ (fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) => s.2.2.1) s := by fun_prop
  have hD : ContDiffAt ℝ ∞ (fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) => s.2.2.2) s := by fun_prop
  have hv : ContDiffAt ℝ ∞ (fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) => s.1) s := by fun_prop
  have hc : ContDiffAt ℝ ∞ (fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) => s.2.1) s := by fun_prop
  have hU : ContDiffAt ℝ ∞ (fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) =>
      (mapAt u φ ψ s.1.2, s.2.2.1)) s := (ContDiffAt.comp (g := mapAt u φ ψ) s h0 hz).prodMk hw
  have hDU : ContDiffAt ℝ ∞ (fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) =>
      fderiv ℝ (mapAt u φ ψ) s.1.2) s :=
    ContDiffAt.comp (g := fderiv ℝ (mapAt u φ ψ)) s (h0.fderiv_right (m := ∞) (by simp)) hz
  have hF : ContDiffAt ℝ ∞ (fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) =>
      crFst J L ψ (mapAt u φ ψ s.1.2, s.2.2.1)) s :=
    ContDiffAt.comp (g := crFst J L ψ) s (contDiffAt_crFst hψ h5) hU
  have hS : ContDiffAt ℝ ∞ (fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) =>
      crSnd J L ψ (mapAt u φ ψ s.1.2, s.2.2.1)) s :=
    ContDiffAt.comp (g := crSnd J L ψ) s (contDiffAt_crSnd hψ h5) hU
  have hP : ContDiffAt ℝ ∞ (fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) =>
      strRead φ (j s.1.1) (φ.symm s.1.2)) s := by
    have h6 := contDiffAt_strRead h1 hφ (φ.map_target h2) h4
    rw [φ.right_inv h2] at h6
    exact ContDiffAt.comp (g := fun p : W × ℂ => strRead φ (j p.1) (φ.symm p.2))
      (f := fun s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E) => s.1) s h6 hv
  have hPc := hP.clm_apply hc
  have hPi := hP.clm_apply ((contDiffAt_const (c := Complex.I)).mul hc)
  exact (hF.clm_apply ((hDU.clm_apply hPc).prodMk (hD.clm_apply hPc))).add
    (hS.clm_apply ((hDU.clm_apply hPi).prodMk (hD.clm_apply hPi)))

/-- **The derivative is smooth** in all the variables. -/
theorem contDiffAt_crReadD {s : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E)}
    (hs : s ∈ crReadDom u J L φ ψ j) : ContDiffAt ℝ ∞ (crReadD u J L φ ψ j) s :=
  ((contDiffAt_crRead hu hφ hψ hs).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

lemma hasDerivAt_crRead {t : W × ℂ} {c : ℂ} {q : E × (ℂ →L[ℝ] E)}
    (hs : (t, c, q) ∈ crReadDom u J L φ ψ j) (r : E × (ℂ →L[ℝ] E)) :
    HasDerivAt (fun ε : ℝ => crRead u J L φ ψ j (t, c, q + ε • r))
      (crReadD u J L φ ψ j (t, c, q) r) 0 := by
  have h1 : HasFDerivAt (crRead u J L φ ψ j) (fderiv ℝ (crRead u J L φ ψ j) (t, c, q))
      ((t, c, q + (0 : ℝ) • r) : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E)) := by
    rw [zero_smul, add_zero]
    exact ((contDiffAt_crRead hu hφ hψ hs).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun ε : ℝ => q + ε • r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add q
  have h3 : HasDerivAt (fun ε : ℝ => ((t, c, q + ε • r) : (W × ℂ) × ℂ × E × (ℂ →L[ℝ] E)))
      (0, 0, r) 0 := (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk h2)
  exact h1.comp_hasDerivAt 0 h3

/-- **The part of first order** of the derivative. -/
lemma crReadD_snd {t : W × ℂ} {c : ℂ} {q : E × (ℂ →L[ℝ] E)}
    (hs : (t, c, q) ∈ crReadDom u J L φ ψ j) (D : ℂ →L[ℝ] E) :
    crReadD u J L φ ψ j (t, c, q) (0, D) =
      crFst J L ψ (mapAt u φ ψ t.2, q.1) (0, D (strRead φ (j t.1) (φ.symm t.2) c)) +
        crSnd J L ψ (mapAt u φ ψ t.2, q.1)
          (0, D (strRead φ (j t.1) (φ.symm t.2) (Complex.I * c))) := by
  refine (hasDerivAt_crRead hu hφ hψ hs (0, D)).unique ?_
  set a := crFst J L ψ (mapAt u φ ψ t.2, q.1) (0, D (strRead φ (j t.1) (φ.symm t.2) c)) +
    crSnd J L ψ (mapAt u φ ψ t.2, q.1) (0, D (strRead φ (j t.1) (φ.symm t.2) (Complex.I * c)))
    with ha
  have e : ∀ ε : ℝ, crRead u J L φ ψ j (t, c, q + ε • ((0, D) : E × (ℂ →L[ℝ] E))) =
      crRead u J L φ ψ j (t, c, q) + ε • a := fun ε => by
    have hq : (q + ε • ((0, D) : E × (ℂ →L[ℝ] E))).1 = q.1 := by simp
    have hD : ∀ b, (q + ε • ((0, D) : E × (ℂ →L[ℝ] E))).2 b = q.2 b + ε • D b := fun b => rfl
    have hsum : ∀ (T : E × E →L[ℝ] E) (x y y' : E),
        T (x, y + ε • y') = T (x, y) + ε • T (0, y') := fun T x y y' => by
      rw [← map_smul, ← map_add]; congr 1; ext <;> simp
    simp only [crRead, hq, hD, hsum, ha, smul_add]
    abel
  simp only [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (crRead u J L φ ψ j (t, c, q))

end Read

/-! ## 2. The section and its derivative -/

section Derivative

variable (u) (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

/-- **The derivative of the Cauchy–Riemann section** for the structure `j'` at the section `k` in
the direction `v`, at the points of `S`. -/
def crDer (j' : AlmostComplexStructure E2 X.S) (k v : Section E X) : Form E X := fun y =>
  deriv (fun ε : ℝ => crSection u J L j' (k + ε • v) y) 0

/-- The reading of `η` and of its derivative at the point `y`. -/
def jetRead (φ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (η : Section E X) (y : X.S) : E × (ℂ →L[ℝ] E) :=
  (secRead u ψ η y, fderiv ℝ (fun z => secRead u ψ η (φ.symm z)) (φ y))

variable {u J L} {j' : AlmostComplexStructure E2 X.S} {k v : Section E X} {y : X.S}

lemma crDer_node (hy : y ∈ nodalPts X) : crDer u J L j' k v y = 0 := by
  have e : (fun ε : ℝ => crSection u J L j' (k + ε • v) y) = fun _ => 0 :=
    funext fun _ => crSection_node hy
  rw [crDer, e, deriv_const]

variable {φ : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph Q E}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {j : W → AlmostComplexStructure E2 X.S}
  {w : W} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hφ : P1soHolChart X φ)
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

lemma jetRead_add_smul (hk : DifferentiableAt ℝ (fun z => secRead u ψ k (φ.symm z)) (φ y))
    (hv : DifferentiableAt ℝ (fun z => secRead u ψ v (φ.symm z)) (φ y)) (ε : ℝ) :
    jetRead u φ ψ (k + ε • v) y = jetRead u φ ψ k y + ε • jetRead u φ ψ v y ∧
      DifferentiableAt ℝ (fun z => secRead u ψ (k + ε • v) (φ.symm z)) (φ y) := by
  have e : secRead u ψ (k + ε • v) = fun z => secRead u ψ k z + ε • secRead u ψ v z := by
    rw [CROperator.secRead_add, CROperator.secRead_smul]
  have h1 := hk.hasFDerivAt.add (hv.hasFDerivAt.const_smul ε)
  have e2 : (fun z => secRead u ψ (k + ε • v) (φ.symm z)) =
      (fun z => secRead u ψ k (φ.symm z)) + ε • fun z => secRead u ψ v (φ.symm z) :=
    funext fun z => congrFun e (φ.symm z)
  refine ⟨Prod.ext (congrFun e y) ?_, by rw [e2]; exact h1.differentiableAt⟩
  change fderiv ℝ (fun z => secRead u ψ (k + ε • v) (φ.symm z)) (φ y) = _
  rw [e2, h1.fderiv]; rfl

include hu hφ hψ

/-- **The reading of the section.** -/
theorem crSection_crRead {η : Section E X} (hy : y ∈ φ.source) (hyn : y ∉ nodalPts X)
    (huy : u y ∈ ψ.source) (hη : DifferentiableAt ℝ (fun z => secRead u ψ η (φ.symm z)) (φ y))
    (hO : vecAt u η y ∈ L.O) (c : ℂ) :
    rd ψ (u y) (crSection u J L (j w) η y (Dsymm φ (φ y) c)) =
      crRead u J L φ ψ j ((w, φ y), c, jetRead u φ ψ η y) := by
  have h := crSection_read (J := J) (L := L) (j' := j w) hu hφ hψ hy hyn huy hη hO c
  rw [h]
  simp only [crTot, crRead, jetRead, mapAt, φ.left_inv hy]
  rfl

omit hφ in
lemma mem_crReadDom (hy : y ∈ φ.source) (huy : u y ∈ ψ.source) (hj : SmoothJ j w)
    (hunit : IsUnit (deltaMap X (j w) y)) (hk : vecAt u k y ∈ transportUnits L J) (c : ℂ)
    (D : ℂ →L[ℝ] E) : ((w, φ y), c, secRead u ψ k y, D) ∈ crReadDom u J L φ ψ j := by
  refine ⟨hj, φ.map_source hy, ?_, ?_, ?_⟩
  · change u (φ.symm (φ y)) ∈ _; rwa [φ.left_inv hy]
  · change IsUnit (deltaMap X (j w) (φ.symm (φ y))); rwa [φ.left_inv hy]
  · change (ψ (u (φ.symm (φ y))), secRead u ψ k y) ∈ _
    rw [φ.left_inv hy]; exact mem_crDom_of hψ huy hk

/-- **The section is differentiable along the line `k + ε v`**, and the reading of the derivative is
given by `crReadD`. -/
theorem hasDerivAt_crDer_and_read (hy : y ∈ φ.source) (hyn : y ∉ nodalPts X)
    (huy : u y ∈ ψ.source) (hj : SmoothJ j w) (hunit : IsUnit (deltaMap X (j w) y))
    (hO : vecAt u k y ∈ transportUnits L J)
    (hk : DifferentiableAt ℝ (fun z => secRead u ψ k (φ.symm z)) (φ y))
    (hv : DifferentiableAt ℝ (fun z => secRead u ψ v (φ.symm z)) (φ y)) :
    HasDerivAt (fun ε : ℝ => crSection u J L (j w) (k + ε • v) y)
        (crDer u J L (j w) k v y) 0 ∧
      ∀ c, rd ψ (u y) (crDer u J L (j w) k v y (Dsymm φ (φ y) c)) =
        crReadD u J L φ ψ j ((w, φ y), c, jetRead u φ ψ k y) (jetRead u φ ψ v y) := by
  -- the vectors stay in the domain of `exp`
  have hdom : ∀ᶠ ε : ℝ in 𝓝 0, vecAt u (k + ε • v) y ∈ L.O := by
    have h1 : Tendsto (fun ε : ℝ => ((ψ (u y), secRead u ψ k y + ε • secRead u ψ v y) : E × E))
        (𝓝 0) (𝓝 (ψ (u y), secRead u ψ k y)) := by
      have : Continuous fun ε : ℝ =>
        ((ψ (u y), secRead u ψ k y + ε • secRead u ψ v y) : E × E) := by fun_prop
      simpa using this.tendsto 0
    have h2 := h1.eventually ((isOpen_crDom (J := J) (L := L) hψ).mem_nhds
      (mem_crDom_of hψ huy hO))
    filter_upwards [h2] with ε hε
    have h3 := hε.2.1
    have e : secRead u ψ k y + ε • secRead u ψ v y = rd ψ (u y) ((k + ε • v) y) := by
      have := congrFun (CROperator.secRead_add (u := u) ψ k (ε • v)) y
      rw [CROperator.secRead_smul] at this
      exact this.symm
    rw [e, tvec_read hψ huy] at h3
    exact h3
  have hread : ∀ c, HasDerivAt
      (fun ε : ℝ => rd ψ (u y) (crSection u J L (j w) (k + ε • v) y (Dsymm φ (φ y) c)))
      (crReadD u J L φ ψ j ((w, φ y), c, jetRead u φ ψ k y) (jetRead u φ ψ v y)) 0 := fun c => by
    refine (hasDerivAt_crRead hu hφ hψ (mem_crReadDom hu hψ hy huy hj hunit hO c _)
      (jetRead u φ ψ v y)).congr_of_eventuallyEq ?_
    filter_upwards [hdom] with ε hε
    obtain ⟨h1, h2⟩ := jetRead_add_smul hk hv ε
    rw [crSection_crRead (j := j) (w := w) hu hφ hψ hy hyn huy h2 hε c, h1]
    rfl
  -- the reconstruction from the value on one vector
  let JJ : ComplexAlong (E := E) u := ComplexAlong.of J hu
  let R : E →L[ℝ] (E2 →L[ℝ] E) := (reconL φ y 1 (JJ.J y)).comp (rdInv ψ (u y))
  have e : ∀ ε : ℝ, crSection u J L (j w) (k + ε • v) y =
      R (rd ψ (u y) (crSection u J L (j w) (k + ε • v) y (Dsymm φ (φ y) 1))) := fun ε => by
    change _ = reconL φ y 1 (JJ.J y) (rdInv ψ (u y) (rd ψ (u y) _))
    rw [rdInv_rd hψ huy]
    exact (recon_eq (JJ := JJ) hφ hy one_ne_zero (crSection_anti (j w) _ y)).symm
  have hd : HasDerivAt (fun ε : ℝ => crSection u J L (j w) (k + ε • v) y)
      (R (crReadD u J L φ ψ j ((w, φ y), 1, jetRead u φ ψ k y) (jetRead u φ ψ v y))) 0 := by
    have h1 := R.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hread 1)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall e)
  have hd' : HasDerivAt (fun ε : ℝ => crSection u J L (j w) (k + ε • v) y)
      (crDer u J L (j w) k v y) 0 := hd.differentiableAt.hasDerivAt
  refine ⟨hd', fun c => ?_⟩
  let T : (E2 →L[ℝ] E) →L[ℝ] E :=
    (rd ψ (u y)).comp (ContinuousLinearMap.apply ℝ E (Dsymm φ (φ y) c))
  exact (T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd').unique (hread c)

end Derivative

end GWMemoir.General
