import GWMemoir.General.CylinderClasses
import GWMemoir.General.SectionReading
import GWMemoir.General.ComplexTransport
import GWMemoir.G1YD7
import GWMemoir.P1Sol3

/-!
# Local classes of `(0,1)`-forms along a map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 6–8): the classes
`H^k_loc` off the nodes and `(k, δ)` in holomorphic polar coordinates at the nodes, for complex
anti-linear forms `ξ(y) : T_yS → T_{u(y)}Q`.  (For sections see `SecClass`.)

The complex structure along `u` is a smooth field `𝒥(y)` of complex structures on `T_{u(y)}Q`
(`ComplexAlong u`); the main case is `𝒥 = J ∘ u` (`ComplexAlong.of`).

* `secRead ψ η`, `formRead κ ψ ξ`: a section read in a chart `ψ` of `Q`; a form read in `ψ` and in a
  holomorphic chart `κ` of the surface, by its value on `∂_x`.
* `paramRead κ ψ e e' ξ`: the form read in the coordinate `κ⁻¹ ∘ e` by its value on `∂_s`; for the
  two conformal maps `e(s,t) = 4(s + i(t - 1/2))` (discs) and `e(s,t) = e^{-2π(s+it)}` (necks).
* `ComplexAlong.IsAnti.apply`: an anti-linear form is determined by its value on one vector.
* `FormReg k ξ y`, `FormEnd k δ ξ x`: the classes; **`FormReg.all`**, **`FormEnd.all`**: they do not
  depend on the charts of `Q` and on the holomorphic charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

/-! ## 1. Smooth matrices act on the local classes -/

section Mul

variable {V W V₀ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] {k : ℕ}

/-- A smooth family of linear maps acts on functions of class `k`. -/
theorem sobInvAt_mul {L : (ℝ × ℝ) ≃L[ℝ] V₀} {M : V₀ → V →L[ℝ] W} {f : V₀ → V} {w : V₀}
    (hM : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ M z) (hf : SobInvAt L k f w) :
    SobInvAt L k (fun z => M z (f z)) w := by
  have h1 := p1wi_sum (L := L) (k := k) (w := w) Finset.univ fun i _ =>
    p1wi_sum (L := L) (k := k) (w := w) Finset.univ fun j _ =>
      gwIsoCmpA_sobInvAt_vec ((p1wi_coord hf i).smul
        (h := fun z => p1wiCo W j (M z (Module.finBasis ℝ V i)))
        (hM.mono fun z hz => (p1wiCo W j).contDiff.contDiffAt.comp z
          (hz.clm_apply contDiffAt_const))) (Module.finBasis ℝ W j)
  refine h1.congr (Eventually.of_forall fun z => ?_)
  change _ = M z (f z)
  conv_rhs => rw [← p1wiCo_sum (f z)]
  simp only [map_sum, map_smul, smul_eq_mul, mul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← p1wiCo_sum (M z (Module.finBasis ℝ V i))]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end Mul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {δ : ℝ}

section Surf

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A function on the surface, smooth near `y`. -/
def SmoothNear (f : X.S → V) (y : X.S) : Prop :=
  ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ f z

lemma SmoothNear.read {f : X.S → V} {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ)
    {y : X.S} (hy : y ∈ κ.source) (hf : SmoothNear f y) :
    ∀ᶠ z in 𝓝 (κ y), ContDiffAt ℝ ∞ (fun z => f (κ.symm z)) z := by
  have h1 : ∀ᶠ z in 𝓝 (κ y), z ∈ κ.target := κ.open_target.mem_nhds (κ.map_source hy)
  have h2 : Tendsto κ.symm (𝓝 (κ y)) (𝓝 y) := by
    have := κ.continuousAt_symm (κ.map_source hy)
    rwa [ContinuousAt, κ.left_inv hy] at this
  filter_upwards [h1, h2.eventually hf] with z hz hz'
  exact contMDiffAt_iff_contDiffAt.1 (hz'.comp z (hκ.smooth_symm z hz))

lemma SmoothNear.comp_param {f : X.S → V} {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {e : ℝ × ℝ → ℂ} (he : ContDiff ℝ ∞ e) {p : ℝ × ℝ}
    (hp : e p ∈ κ.target) (hf : SmoothNear f (κ.symm (e p))) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (fun q => f (κ.symm (e q))) q := by
  have h1 := hf.read hκ (κ.map_target hp)
  rw [κ.right_inv hp] at h1
  filter_upwards [he.continuous.continuousAt.eventually h1] with q hq
  exact hq.comp q he.contDiffAt

/-- A smooth family of linear maps acts on the local class. -/
theorem sobInvHloc_mul {M : X.S → V →L[ℝ] W} {f : X.S → V} {y : X.S} (hM : SmoothNear M y)
    (hf : SobInvHloc k f y) : SobInvHloc k (fun z => M z (f z)) y := by
  obtain ⟨κ, hκ, hy, -⟩ := p1so_exists_holChart X y
  rw [sobInvHloc_iff_chart sobInv_Lℂ κ hκ.smooth hκ.smooth_symm hy] at hf ⊢
  exact sobInvAt_mul (hM.read hκ hy) hf

lemma sobInvHloc_congr {f g : X.S → V} {y : X.S} (hf : SobInvHloc k f y) (h : f =ᶠ[𝓝 y] g) :
    SobInvHloc k g y := by
  obtain ⟨κ, hκ, hy, -⟩ := p1so_exists_holChart X y
  rw [sobInvHloc_iff_chart sobInv_Lℂ κ hκ.smooth hκ.smooth_symm hy] at hf ⊢
  have h2 : Tendsto κ.symm (𝓝 (κ y)) (𝓝 y) := by
    have := κ.continuousAt_symm (κ.map_source hy)
    rwa [ContinuousAt, κ.left_inv hy] at this
  exact hf.congr (h2.eventually h)

end Surf

/-! ## 2. Complex structures along `u` and anti-linear forms -/

/-- `𝒥(y) = Tψ(u(y)) J(y) Tψ(u(y))⁻¹`, a field of endomorphisms read in the chart `ψ`. -/
def fieldRead (u : X.S → Q) (J : X.S → E →L[ℝ] E) (ψ : OpenPartialHomeomorph Q E) (y : X.S) :
    E →L[ℝ] E := (rd ψ (u y)).comp ((J y).comp (rdInv ψ (u y)))

variable (u) in
/-- **A smooth complex structure on the bundle `u^*TQ`.** -/
structure ComplexAlong where
  /-- The complex structure on `T_{u(y)}Q`. -/
  J : X.S → E →L[ℝ] E
  sq : ∀ y v, J y (J y v) = -v
  smooth : ∀ y, ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y ∈ ψ.source →
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (fieldRead u J ψ) y

/-- The complex structure `J ∘ u` of an almost complex structure on `Q`. -/
def ComplexAlong.of (J : AlmostComplexStructure E Q) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    ComplexAlong (E := E) u where
  J y := J.J (u y)
  sq y v := by
    have := congrArg (fun L : E →L[ℝ] E => L v) (J.sq (u y))
    simpa using this
  smooth y ψ hψ hy := by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun z => readJ J ψ (ψ (u z))) y := by
      have h2 := (contDiffAt_readJ (J := J) hψ (ψ.map_source hy)).contMDiffAt
      have h3 := ((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hy)
      exact h2.comp y (h3.comp y (hu y))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hy)]
      with z hz
    rw [fieldRead, readJ, ψ.left_inv hz]; rfl

variable (JJ : ComplexAlong (E := E) u)

/-- `𝒥` read in the chart `ψ`. -/
def ComplexAlong.mat (ψ : OpenPartialHomeomorph Q E) (y : X.S) : E →L[ℝ] E := fieldRead u JJ.J ψ y

/-- `ξ` is complex anti-linear at `y`: `ξ ∘ j = -𝒥 ∘ ξ`. -/
def ComplexAlong.IsAnti (ξ : Form E X) (y : X.S) : Prop :=
  ∀ v, ξ y (X.j.J y v) = -(JJ.J y (ξ y v))

variable {JJ}

lemma ComplexAlong.mat_rd {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source) (v : E) :
    JJ.mat ψ y (rd ψ (u y) v) = rd ψ (u y) (JJ.J y v) := by
  change rd ψ (u y) (JJ.J y (rdInv ψ (u y) (rd ψ (u y) v))) = _
  rw [rdInv_rd hψ hy]

lemma ComplexAlong.mat_sq {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source) (v : E) :
    JJ.mat ψ y (JJ.mat ψ y v) = -v := by
  obtain ⟨w, rfl⟩ : ∃ w, rd ψ (u y) w = v := ⟨rdInv ψ (u y) v, rd_rdInv hψ hy v⟩
  rw [mat_rd hψ hy, mat_rd hψ hy, JJ.sq, map_neg]

lemma eventually_source (hu : Continuous u) {ψ : OpenPartialHomeomorph Q E} {y : X.S}
    (hy : u y ∈ ψ.source) : ∀ᶠ z in 𝓝 y, u z ∈ ψ.source :=
  hu.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hy)

lemma ComplexAlong.smoothNear_mat (hu : Continuous u) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source) :
    SmoothNear (JJ.mat ψ) y :=
  (eventually_source hu hy).mono fun z hz => JJ.smooth z ψ hψ hz

/-- `Re c - Im c · K`, the action of `c ∈ ℂ` on the values of an anti-linear form. -/
def cmat (c : ℂ) (K : E →L[ℝ] E) : E →L[ℝ] E := c.re • ContinuousLinearMap.id ℝ E - c.im • K

lemma cmat_apply (c : ℂ) (K : E →L[ℝ] E) (v : E) : cmat c K v = c.re • v - c.im • K v := rfl

lemma cmat_one (K : E →L[ℝ] E) : cmat 1 K = ContinuousLinearMap.id ℝ E := by simp [cmat]

lemma cmat_mul {c d : ℂ} {K : E →L[ℝ] E} (hK : ∀ v, K (K v) = -v) (v : E) :
    cmat c K (cmat d K v) = cmat (c * d) K v := by
  simp only [cmat_apply, map_sub, map_smul, hK, Complex.mul_re, Complex.mul_im]
  module

lemma contDiff_cmat : ContDiff ℝ ∞ fun q : ℂ × (E →L[ℝ] E) => cmat q.1 q.2 :=
  ((Complex.reCLM.contDiff.comp contDiff_fst).smul contDiff_const).sub
    ((Complex.imCLM.contDiff.comp contDiff_fst).smul contDiff_snd)

/-- **An anti-linear form is determined by its value on one tangent vector.** -/
theorem ComplexAlong.IsAnti.apply {ξ : Form E X} {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {z : ℂ} (hz : z ∈ κ.target) (h : JJ.IsAnti ξ (κ.symm z)) (c d : ℂ) :
    ξ (κ.symm z) (Dsymm κ z (c * d)) = cmat c (JJ.J (κ.symm z)) (ξ (κ.symm z) (Dsymm κ z d)) := by
  have e : c * d = c.re • d + c.im • (Complex.I * d) := by
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [Complex.real_smul]; ring
  rw [e, map_add, map_smul, map_smul, hκ.Dsymm_I hz, map_add, map_smul, map_smul, h, cmat_apply,
    smul_neg, sub_eq_add_neg]

/-! ## 3. Readings -/

/-- `Tψ(u(y)) η(y)`. -/
def secRead (u : X.S → Q) (ψ : OpenPartialHomeomorph Q E) (η : Section E X) (y : X.S) : E :=
  rd ψ (u y) (η y)

/-- `Tψ(u(y)) ξ(y)(∂_x)`, `∂_x` the coordinate vector of the holomorphic chart `κ`. -/
def formRead (u : X.S → Q) (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (ξ : Form E X) (y : X.S) : E := rd ψ (u y) (ξ y (Dsymm κ (κ y) 1))

/-- `Tψ ξ(∂_s σ)` for `σ = κ⁻¹ ∘ e`, with `∂_s e = e'`. -/
def paramRead (u : X.S → Q) (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (e e' : ℝ × ℝ → ℂ) (ξ : Form E X) (p : ℝ × ℝ) : E :=
  rd ψ (u (κ.symm (e p))) (ξ (κ.symm (e p)) (Dsymm κ (e p) (e' p)))

/-- `∂_s e` for the polar coordinates `e(s, t) = e^{-2π(s+it)}`. -/
def dPolar (p : ℝ × ℝ) : ℂ := -2 * π * expPolar p

/-- The form in holomorphic polar coordinates. -/
abbrev polarRead (u : X.S → Q) (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (ξ : Form E X) : ℝ × ℝ → E := paramRead u κ ψ expPolar dPolar ξ

theorem paramRead_eq {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {e e' : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hp : e p ∈ κ.target) (hy : u (κ.symm (e p)) ∈ ψ.source)
    {ξ : Form E X} (h : JJ.IsAnti ξ (κ.symm (e p))) :
    paramRead u κ ψ e e' ξ p =
      cmat (e' p) (JJ.mat ψ (κ.symm (e p))) (formRead u κ ψ ξ (κ.symm (e p))) := by
  have h1 := h.apply hκ hp (e' p) 1
  rw [mul_one] at h1
  rw [paramRead, h1, formRead, κ.right_inv hp, cmat_apply, cmat_apply, map_sub, map_smul, map_smul,
    JJ.mat_rd hψ hy]

section Change

variable {κ κ' : OpenPartialHomeomorph X.S ℂ} {ψ ψ' : OpenPartialHomeomorph Q E}

lemma secRead_change (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source)
    (hy' : u y ∈ ψ'.source) (η : Section E X) :
    secRead u ψ' η y = chg ψ ψ' (ψ (u y)) (secRead u ψ η y) := rd_trans hψ hψ' hy hy' _

/-- The derivative of the change of holomorphic charts, `D(κ ∘ κ'⁻¹)(1)`. -/
def holFactor (κ κ' : OpenPartialHomeomorph X.S ℂ) (y : X.S) : ℂ :=
  X.areaMD κ y (Dsymm κ' (κ' y) 1)

lemma dsymm_change (hκ : P1soHolChart X κ) {y : X.S} (hy : y ∈ κ.source) :
    Dsymm κ' (κ' y) 1 = Dsymm κ (κ y) (holFactor κ κ' y) := by
  have := hκ.Dsymm_D (κ.map_source hy) (Dsymm κ' (κ' y) 1)
  rw [κ.left_inv hy] at this
  exact this.symm

lemma formRead_change (hκ : P1soHolChart X κ) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : y ∈ κ.source)
    (huy : u y ∈ ψ.source) (huy' : u y ∈ ψ'.source) {ξ : Form E X} (h : JJ.IsAnti ξ y) :
    formRead u κ' ψ' ξ y = (chg ψ ψ' (ψ (u y))).comp (cmat (holFactor κ κ' y) (JJ.mat ψ y))
      (formRead u κ ψ ξ y) := by
  have h0 := κ.left_inv hy
  have h1 := ComplexAlong.IsAnti.apply (JJ := JJ) (ξ := ξ) hκ (κ.map_source hy) (by rwa [h0])
    (holFactor κ κ' y) 1
  rw [h0, mul_one] at h1
  rw [formRead, dsymm_change hκ hy, h1, rd_trans hψ hψ' huy huy', ContinuousLinearMap.comp_apply]
  congr 1
  rw [cmat_apply, cmat_apply, map_sub, map_smul, map_smul, formRead, JJ.mat_rd hψ huy]

lemma smoothNear_chg (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source)
    (hy' : u y ∈ ψ'.source) : SmoothNear (fun z => chg ψ ψ' (ψ (u z))) y := by
  filter_upwards [eventually_source hu.continuous hy, eventually_source hu.continuous hy']
    with z hz hz'
  have h1 := (contDiffAt_chg hψ hψ' (ψ.map_source hz) (by rwa [ψ.left_inv hz])).contMDiffAt
  exact h1.comp z (((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hz).comp z (hu z))

lemma smoothNear_holFactor (hκ : P1soHolChart X κ) (hκ' : P1soHolChart X κ') {y : X.S}
    (hy : y ∈ κ.source) (hy' : y ∈ κ'.source) : SmoothNear (holFactor κ κ') y := by
  have hO : κ.source ∩ κ'.source ∈ 𝓝 y := (κ.open_source.inter κ'.open_source).mem_nhds ⟨hy, hy'⟩
  have h1 : ∀ z ∈ κ.source ∩ κ'.source,
      ContDiffAt ℝ ∞ (fun w => fderiv ℝ (fun w => κ (κ'.symm w)) w 1) (κ' z) := fun z hz => by
    have h2 : ContDiffAt ℝ ∞ (fun w => κ (κ'.symm w)) (κ' z) := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (κ' z) ?_
        (hκ'.smooth_symm _ (κ'.map_source hz.2)))
      rw [κ'.left_inv hz.2]; exact hκ.smooth z hz.1
    exact (h2.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h3 : ∀ z ∈ κ.source ∩ κ'.source,
      holFactor κ κ' z = fderiv ℝ (fun w => κ (κ'.symm w)) (κ' z) 1 := fun z hz => by
    have h4 := (hκ'.mdiff_symm (κ'.map_source hz.2)).hasMFDerivAt
    have h5 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) κ (κ'.symm (κ' z))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) κ (κ'.symm (κ' z))) := by
      refine MDifferentiableAt.hasMFDerivAt ?_
      rw [κ'.left_inv hz.2]; exact hκ.mdiff hz.1
    have h6 : HasFDerivAt (fun w => κ (κ'.symm w))
        ((X.areaMD κ (κ'.symm (κ' z))).comp (Dsymm κ' (κ' z))) (κ' z) :=
      (HasMFDerivAt.comp (κ' z) h5 h4).hasFDerivAt
    rw [h6.fderiv, ContinuousLinearMap.comp_apply, κ'.left_inv hz.2]; rfl
  filter_upwards [eventually_mem_nhds_iff.2 hO] with z hz
  have hz' := mem_of_mem_nhds hz
  refine (((h1 z hz').contMDiffAt).comp z (hκ'.smooth z hz'.2)).congr_of_eventuallyEq ?_
  filter_upwards [hz] with w hw
  exact h3 w hw

lemma smoothNear_cmat {c : X.S → ℂ} {K : X.S → E →L[ℝ] E} {y : X.S} (hc : SmoothNear c y)
    (hK : SmoothNear K y) : SmoothNear (fun z => cmat (c z) (K z)) y := by
  filter_upwards [hc, hK] with z h1 h2
  exact (contDiff_cmat.contMDiff.contMDiffAt (x := (c z, K z))).comp z (h1.prodMk_space h2)

lemma SmoothNear.clm_comp {V W V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {A : X.S → W →L[ℝ] V'} {B : X.S → V →L[ℝ] W}
    {y : X.S} (hA : SmoothNear A y) (hB : SmoothNear B y) :
    SmoothNear (fun z => (A z).comp (B z)) y := by
  filter_upwards [hA, hB] with z h1 h2
  exact h1.clm_comp h2

end Change

/-! ## 4. The classes at a point off the nodes -/

variable (u) in
/-- `ξ` is of class `H^k` near `y`. -/
def FormReg (k : ℕ) (ξ : Form E X) (y : X.S) : Prop :=
  ∃ κ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X κ ∧ y ∈ κ.source ∧
    ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y ∈ ψ.source ∧ SobInvHloc k (formRead u κ ψ ξ) y

/-- **The class of an anti-linear form does not depend on the charts.** -/
theorem FormReg.all (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : Form E X} {y : X.S}
    (hξ : ∀ᶠ z in 𝓝 y, JJ.IsAnti ξ z)
    (h : FormReg u k ξ y) {κ' : OpenPartialHomeomorph X.S ℂ} (hκ' : P1soHolChart X κ')
    (hyκ' : y ∈ κ'.source) {ψ' : OpenPartialHomeomorph Q E}
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy' : u y ∈ ψ'.source) :
    SobInvHloc k (formRead u κ' ψ' ξ) y := by
  obtain ⟨κ, hκ, hyκ, ψ, hψ, hy, h⟩ := h
  refine sobInvHloc_congr (sobInvHloc_mul ((smoothNear_chg hu hψ hψ' hy hy').clm_comp
    (smoothNear_cmat (smoothNear_holFactor hκ hκ' hyκ hyκ')
      (JJ.smoothNear_mat hu.continuous hψ hy))) h) ?_
  filter_upwards [eventually_source hu.continuous hy, eventually_source hu.continuous hy',
    κ.open_source.mem_nhds hyκ, hξ] with z hz hz' hzκ hzξ
  exact (formRead_change hκ hψ hψ' hzκ hz hz' hzξ).symm

/-! ## 5. The classes at a nodal point -/

section End

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {κ κ' : OpenPartialHomeomorph X.S ℂ} {x : X.S}

/-- Points near `x`, other than `x`, are the points `κ⁻¹(e^{-2π(s+it)})` with large `s`. -/
lemma eventually_polar_near (hx : x ∈ κ.source) (h0 : κ x = 0) {P : X.S → Prop}
    (h : ∀ᶠ y in 𝓝[≠] x, P y) : ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 →
      expPolar p ∈ κ.target ∧ P (κ.symm (expPolar p)) := by
  have h0t : (0 : ℂ) ∈ κ.target := h0 ▸ κ.map_source hx
  have hs : κ.symm 0 = x := by rw [← h0, κ.left_inv hx]
  have h2 : Tendsto κ.symm (𝓝 0) (𝓝 x) := by
    have := κ.continuousAt_symm h0t
    rwa [ContinuousAt, hs] at this
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ κ.target ∧ (κ.symm z ≠ x → P (κ.symm z)) :=
    Filter.Eventually.and (κ.open_target.mem_nhds h0t)
      (h2.eventually (eventually_nhdsWithin_iff.1 h))
  obtain ⟨s₁, hs₁⟩ := eventually_polar h3
  refine ⟨s₁, fun p hp => ⟨(hs₁ p hp).1, (hs₁ p hp).2 fun hh => expPolar_ne_zero p ?_⟩⟩
  rw [← κ.right_inv (hs₁ p hp).1, hh, h0]

/-- Smooth families of linear maps act on the class at a nodal point. -/
lemma endClass_mul_surf (hκ : P1soHolChart X κ) (hx : x ∈ κ.source) (h0 : κ x = 0)
    {M : X.S → V →L[ℝ] W} (hM : SmoothNear M x) {F : ℝ × ℝ → V} (hF : P1WiEnd k δ F) :
    P1WiEnd k δ fun p => M (κ.symm (expPolar p)) (F p) := by
  have h1 := hM.read hκ hx
  rw [h0] at h1
  exact endClass_mul h1 hF

/-- A smooth function which vanishes at the nodal point. -/
lemma endClass_smooth_surf (hκ : P1soHolChart X κ) (hx : x ∈ κ.source) (h0 : κ x = 0)
    {a : X.S → V} (ha : SmoothNear a x) (hax : a x = 0) (hδ : 0 ≤ δ) (hδ' : δ < 2 * π) :
    P1WiEnd k δ fun p => a (κ.symm (expPolar p)) := by
  have h1 := ha.read hκ hx
  rw [h0] at h1
  refine endClass_polar (a := fun z => a (κ.symm z)) h1 ?_ hδ hδ'
  rw [← h0, κ.left_inv hx, hax]

lemma isHolChart_of (hκ : P1soHolChart X κ) (hx : x ∈ κ.source) (h0 : κ x = 0) :
    X.IsHolChart κ x := hκ.isHolChart hx h0

/-- **The factor of the change of polar coordinates**: for `ψ = κ ∘ κ'⁻¹` near `0`,
`z ψ'(z) = c(z) ψ(z)` with `c` smooth near `0`. -/
lemma exists_polar_factor (hκ : P1soHolChart X κ) (hx : x ∈ κ.source) (h0 : κ x = 0)
    (hκ' : P1soHolChart X κ') (hx' : x ∈ κ'.source) (h0' : κ' x = 0) :
    ∃ c : ℂ → ℂ, (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ c z) ∧ ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ κ'.target ∧
      κ'.symm z ∈ κ.source ∧ Dsymm κ' z (-2 * π * z) =
        Dsymm κ (κ (κ'.symm z)) (c z * (-2 * π * κ (κ'.symm z))) := by
  obtain ⟨ha, hψ0, hd⟩ := g1yd_chg (isHolChart_of hκ hx h0) (isHolChart_of hκ' hx' h0')
  obtain ⟨g, r, hr, A, -, hgd, hg⟩ := AreaR.areaR_factor ha hψ0 hd
  have h0t : (0 : ℂ) ∈ κ'.target := h0' ▸ κ'.map_source hx'
  have hs : κ'.symm 0 = x := by rw [← h0', κ'.left_inv hx']
  have hball : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ hr
  have hga : ∀ z ∈ Metric.ball (0 : ℂ) r, AnalyticAt ℂ g z := fun z hz =>
    hgd.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  refine ⟨fun z => 1 + z * deriv g z, ?_, ?_⟩
  · filter_upwards [hball] with z hz
    have h1 : ContDiffAt ℂ ∞ (fun z => 1 + z * deriv g z) z :=
      contDiffAt_const.add (contDiffAt_id.mul (hga z hz).deriv.contDiffAt)
    exact h1.restrict_scalars ℝ
  · have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), κ'.symm z ∈ κ.source := by
      refine (κ'.continuousAt_symm h0t).preimage_mem_nhds ?_
      rw [hs]; exact κ.open_source.mem_nhds hx
    filter_upwards [κ'.open_target.mem_nhds h0t, h2, hball] with z hz hz2 hzb
    refine ⟨hz, hz2, ?_⟩
    set lam := deriv (fun z => κ (κ'.symm z)) 0
    -- the complex derivative
    have h3 : HasDerivAt (fun z => κ (κ'.symm z)) (lam * Complex.exp (g z) * (1 + z * deriv g z))
        z := by
      have h4 : HasDerivAt (fun z => lam * z * Complex.exp (g z))
          (lam * Complex.exp (g z) * (1 + z * deriv g z)) z := by
        have h5 := (hga z hzb).differentiableAt.hasDerivAt
        have h6 := ((hasDerivAt_id z).const_mul lam).mul h5.cexp
        refine h6.congr_deriv ?_
        simp only [id]; ring
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hzb] with w hw
      exact (hg w hw).1
    have h7 : HasFDerivAt (fun w => κ (κ'.symm w))
        ((X.areaMD κ (κ'.symm z)).comp (Dsymm κ' z)) z :=
      (HasMFDerivAt.comp z (hκ.mdiff hz2).hasMFDerivAt (hκ'.mdiff_symm hz).hasMFDerivAt).hasFDerivAt
    have h8 := (h3.hasFDerivAt.restrictScalars ℝ).unique h7
    have h9 := congrArg (fun T : ℂ →L[ℝ] ℂ => T (-2 * π * z)) h8
    have h10 : (-2 * π * z) * (lam * Complex.exp (g z) * (1 + z * deriv g z)) =
        X.areaMD κ (κ'.symm z) (Dsymm κ' z (-2 * π * z)) := by
      simpa [ContinuousLinearMap.comp_apply] using h9
    have h11 := hκ.Dsymm_D (κ.map_source hz2) (Dsymm κ' z (-2 * π * z))
    rw [κ.left_inv hz2, ← h10] at h11
    rw [← h11]
    congr 1
    rw [(hg z hzb).1]; ring

end End

variable (u) in
/-- `ξ` is of class `(k, δ)` at the nodal point `x`: in holomorphic polar coordinates
`ξ(∂_s) ∈ H^{k,δ}` for large `s`. -/
def FormEnd (k : ℕ) (δ : ℝ) (ξ : Form E X) (x : X.S) : Prop :=
  ∃ κ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X κ ∧ x ∈ κ.source ∧ κ x = 0 ∧
    ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u x ∈ ψ.source ∧ P1WiEnd k δ (polarRead u κ ψ ξ)

/-- **Independence of the charts**, for forms which are anti-linear near `x`. -/
theorem FormEnd.all (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : Form E X}
    {x : X.S} (hξ : ∀ᶠ z in 𝓝[≠] x, JJ.IsAnti ξ z) (h : FormEnd u k δ ξ x)
    {κ' : OpenPartialHomeomorph X.S ℂ} (hκ' : P1soHolChart X κ')
    (hx' : x ∈ κ'.source) (h0' : κ' x = 0) {ψ' : OpenPartialHomeomorph Q E}
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy' : u x ∈ ψ'.source) :
    P1WiEnd k δ (polarRead u κ' ψ' ξ) := by
  obtain ⟨κ, hκ, hx, h0, ψ, hψ, hy, h⟩ := h
  -- the chart of `Q`
  have h1 := endClass_mul_surf hκ hx h0 (smoothNear_chg hu hψ hψ' hy hy') h
  obtain ⟨s₁, hs₁⟩ := eventually_polar_near (P := fun z => u z ∈ ψ.source ∧ u z ∈ ψ'.source) hx h0
    (((eventually_source hu.continuous hy).and (eventually_source hu.continuous hy')).filter_mono
      nhdsWithin_le_nhds)
  have h4 : P1WiEnd k δ (polarRead u κ ψ' ξ) := h1.congr (s₁ := s₁) fun p hp =>
    (rd_trans hψ hψ' (hs₁ p hp).2.1 (hs₁ p hp).2.2 _).symm
  -- the holomorphic chart
  obtain ⟨ha, hψ0, hd⟩ := g1yd_chg (isHolChart_of hκ hx h0) (isHolChart_of hκ' hx' h0')
  obtain ⟨c, hc, hcz⟩ := exists_polar_factor hκ hx h0 hκ' hx' h0'
  obtain ⟨s₂, hs₂⟩ := eventually_polar hcz
  have h5 : P1WiEnd k δ fun p => rd ψ' (u (κ'.symm (expPolar p))) (ξ (κ'.symm (expPolar p))
      (Dsymm κ (κ (κ'.symm (expPolar p))) (-2 * π * κ (κ'.symm (expPolar p))))) := by
    refine p1wi_end_transfer h4 ha hψ0 hd (s₂ := s₂) fun p q hp hq => ?_
    rw [polarRead, paramRead, dPolar, hq, κ.left_inv (hs₂ p hp).2.1]
  have hsm : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun z => cmat (c z) (JJ.mat ψ' (κ'.symm z))) z := by
    have h6 := (JJ.smoothNear_mat hu.continuous hψ' hy').read hκ' hx'
    rw [h0'] at h6
    filter_upwards [hc, h6] with z h7 h8
    exact (contDiff_cmat.contDiffAt (x := (c z, _))).comp z (h7.prodMk h8)
  obtain ⟨s₃, hs₃⟩ := eventually_polar_near (P := fun z => JJ.IsAnti ξ z ∧ u z ∈ ψ'.source) hx' h0'
    (hξ.and ((eventually_source hu.continuous hy').filter_mono nhdsWithin_le_nhds))
  refine (endClass_mul hsm h5).congr (s₁ := max s₂ s₃) fun p hp => ?_
  obtain ⟨k1, k2, k3⟩ := hs₂ p ((le_max_left _ _).trans hp)
  obtain ⟨-, k4, k5⟩ := hs₃ p ((le_max_right _ _).trans hp)
  set y := κ'.symm (expPolar p)
  have h9 := ComplexAlong.IsAnti.apply (JJ := JJ) (ξ := ξ) hκ (κ.map_source k2)
    (by rwa [κ.left_inv k2]) (c (expPolar p)) (-2 * π * κ y)
  rw [κ.left_inv k2] at h9
  change _ = rd ψ' (u y) (ξ y (Dsymm κ' (expPolar p) (-2 * π * expPolar p)))
  rw [k3, h9, cmat_apply, cmat_apply, map_sub, map_smul, map_smul, JJ.mat_rd hψ' k5]

end GWMemoir.General
