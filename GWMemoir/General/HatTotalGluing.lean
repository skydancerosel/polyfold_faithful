import GWMemoir.General.TotalGluing
import GWMemoir.General.FormSplicing

/-!
# The hat gluing of the `(0,1)`-forms at all the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 50–54 (the hat gluing
`⊕̂_a`, the hat anti-gluing `⊖̂_a`, the total hat gluing), used at all the nodes in §3.6, p. 92.

`X` is an arbitrary nodal surface with pairwise disjoint coordinate discs at the nodal points, `u`
a smooth map, `𝒥` a complex structure along `u`.  As in `GWMemoir.General.TotalGluing` a
`(0,1)`-form over the glued surface `S_a` is described by a form over the core and by its values
`ξ(∂_s)` on the necks `[0, R] × S¹`, in the chart of `Q` at the nodal value.  Since `∂_s` at the
nodal point `x` is `-∂_s` at its partner, the values at the two points of a pair differ by the sign.

## Main results

* `dsVal`: the value of a form on `∂_s` in a holomorphic chart; **`formReg_iff_dsVal`**: the class
  `H^k_loc` in terms of it.
* `HolAtlas.capForm F x`: the anti-linear form on the disc at `x` with the value `F` on `∂_s`;
  `HolAtlas.nval ξ x z`: the value of `ξ` on `∂_s` at the point `z` of the disc.
* `HolAtlas.IsGluedForm`, `HolAtlas.gluedForms`: the continuous `(0,1)`-forms over `S_a`;
  `IsGluedForm.neck_eq`: the values on a neck in its two coordinates.
* **`HolAtlas.hatTotalGlue`**: the hat gluing `⊕̂_a`: `ξ` on the core and
  `β_a ξ_x(∂_s)(s, t) + (1 - β_a) ξ_y(∂_{s'})(s - R, t - ϑ)` on the necks.
* **`HolAtlas.projForm_eq_unglue`**: `ρ_a ξ` is obtained from `⊕̂_a ξ`;
  **`hatTotalGlue_projForm`**: `⊕̂_a (ρ_a ξ) = ⊕̂_a ξ`.
* **`HolAtlas.hatTotalGlueEquiv`**: `⊕̂_a` is a linear bijection from `{ξ | ρ_a ξ = ξ}` onto the
  continuous `(0,1)`-forms over `S_a`.
* `HolAtlas.hatAntiGlue`: the hat anti-gluing; **`projForm_eq_self_iff_antiGlue`**: `ρ_a ξ = ξ` if
  and only if `⊖̂_a ξ = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

lemma neg_two_pi_ne_zero : (-2 * Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)

variable {JJ : ComplexAlong (E := E) u}

open HolAtlas (rd rdInv rd_rdInv)

/-! ## 1. The value of a form on `∂_s` -/

section Value

variable {κ : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph Q E} {z : X.S}

/-- The value of `ξ` on `∂_s` at the point with the coordinate `κ(z) = e^{-2π(s+it)}`, in the chart
`ψ` of `Q`. -/
def dsVal (u : X.S → Q) (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (ξ : Form E X) (z : X.S) : E :=
  rd ψ (u z) (ξ z (Dsymm κ (κ z) (-2 * Real.pi * κ z)))

lemma dsVal_symm (ξ : Form E X) {p : ℝ × ℝ} (hp : expPolar p ∈ κ.target) :
    dsVal u κ ψ ξ (κ.symm (expPolar p)) = polarRead u κ ψ ξ p := by
  rw [dsVal, κ.right_inv hp]; rfl

/-- **An anti-linear map is determined by its value** on the vector with the coordinate `c ≠ 0`. -/
lemma antiExt_self (hκ : P1soHolChart X κ) (hz : z ∈ κ.source) {c : ℂ} (hc : c ≠ 0)
    {K : E →L[ℝ] E} {L : E2 →L[ℝ] E} (hL : ∀ v, L (X.j.J z v) = -(K (L v))) :
    antiExt X κ z c K (L (Dsymm κ (κ z) c)) = L := by
  have ht := κ.map_source hz
  have hs := κ.left_inv hz
  ext v
  set w := c⁻¹ * X.areaMD κ z v with hw
  have h1 : Dsymm κ (κ z) (w * c) = v := by
    have h2 := hκ.Dsymm_D ht v
    rw [hs] at h2
    rw [hw, mul_comm, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, h2]
  have h3 : w * c = w.re • c + w.im • (Complex.I * c) := by
    conv_lhs => rw [← Complex.re_add_im w]
    simp only [Complex.real_smul]; ring
  have h4 := hκ.Dsymm_I ht c
  rw [hs] at h4
  rw [antiExt_apply, ← hw]
  conv_rhs => rw [← h1, h3, map_add, map_smul, map_smul, h4, map_add, map_smul, map_smul, hL]
  rw [cmat_apply, smul_neg, sub_eq_add_neg]

/-- The reading of an anti-linear form in a holomorphic chart, by its value on `∂_s`. -/
lemma formRead_eq_dsVal (hκ : P1soHolChart X κ) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hz : z ∈ κ.source) (h0 : κ z ≠ 0) (hy : u z ∈ ψ.source) {ξ : Form E X} (h : JJ.IsAnti ξ z) :
    formRead u κ ψ ξ z =
      cmat (-2 * Real.pi * κ z : ℂ)⁻¹ (JJ.mat ψ z) (dsVal u κ ψ ξ z) := by
  have e1 : expPolar (logE (κ z)) = κ z := expPolar_logE h0
  have e2 : κ.symm (expPolar (logE (κ z))) = z := by rw [e1, κ.left_inv hz]
  have h5 := formRead_eq (JJ := JJ) (e := expPolar) (e' := dPolar) (p := logE (κ z))
    (ξ := ξ) hκ hψ (by rw [e1]; exact κ.map_source hz) (by rw [e2]; exact hy)
    (by rw [dPolar, e1]; exact mul_ne_zero neg_two_pi_ne_zero h0) (by rw [e2]; exact h)
  rw [e2, dPolar, e1, paramRead, e2, dPolar, e1] at h5
  exact h5

lemma eventually_dsVal (hκ : P1soHolChart X κ) (hu : Continuous u) (hz : z ∈ κ.source)
    (h0 : κ z ≠ 0) (hy : u z ∈ ψ.source) :
    ∀ᶠ y in 𝓝 z, y ∈ κ.source ∧ κ y ≠ 0 ∧ u y ∈ ψ.source := by
  filter_upwards [κ.open_source.mem_nhds hz, (κ.continuousAt hz).eventually_ne h0,
    eventually_source hu hy] with y h1 h2 h3 using ⟨h1, h2, h3⟩

lemma smoothNear_dsFactor (hκ : P1soHolChart X κ) (hz : z ∈ κ.source) (h0 : κ z ≠ 0) :
    SmoothNear (fun y => (-2 * Real.pi * κ y : ℂ)) z ∧
      SmoothNear (fun y => (-2 * Real.pi * κ y : ℂ)⁻¹) z := by
  have hc : SmoothNear (fun y => (-2 * Real.pi * κ y : ℂ)) z := by
    filter_upwards [κ.open_source.mem_nhds hz] with y hy
    have h1 : ContDiff ℝ ∞ fun w : ℂ => (-2 * Real.pi * w : ℂ) := contDiff_const.mul contDiff_id
    exact h1.contDiffAt.contMDiffAt.comp y (hκ.smooth y hy)
  refine ⟨hc, ?_⟩
  filter_upwards [hc, (κ.continuousAt hz).eventually_ne h0] with y h1 h2
  exact (contDiffAt_inv ℝ (mul_ne_zero neg_two_pi_ne_zero h2)).contMDiffAt.comp y h1

/-- The value on `∂_s` from the reading in the chart. -/
lemma dsVal_eq_formRead (hκ : P1soHolChart X κ) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hz : z ∈ κ.source) (h0 : κ z ≠ 0) (hy : u z ∈ ψ.source) {ξ : Form E X} (h : JJ.IsAnti ξ z) :
    dsVal u κ ψ ξ z = cmat (-2 * Real.pi * κ z : ℂ) (JJ.mat ψ z) (formRead u κ ψ ξ z) := by
  rw [formRead_eq_dsVal hκ hψ hz h0 hy h, cmat_mul (JJ.mat_sq hψ hy),
    mul_inv_cancel₀ (mul_ne_zero neg_two_pi_ne_zero h0), cmat_one]; rfl

/-- **The class `H^k_loc` of an anti-linear form** off the centre of a holomorphic chart is that of
its value on `∂_s`. -/
theorem formReg_iff_dsVal (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hκ : P1soHolChart X κ)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hz : z ∈ κ.source) (h0 : κ z ≠ 0)
    (hy : u z ∈ ψ.source) {ξ : Form E X} (hξ : ∀ᶠ y in 𝓝 z, JJ.IsAnti ξ y) {k : ℕ} :
    FormReg u k ξ z ↔ SobInvHloc k (dsVal u κ ψ ξ) z := by
  have hev := (eventually_dsVal hκ hu.continuous hz h0 hy).and hξ
  obtain ⟨hc, hc'⟩ := smoothNear_dsFactor hκ hz h0
  have hJ := JJ.smoothNear_mat hu.continuous hψ hy
  constructor
  · intro h
    refine sobInvHloc_congr (sobInvHloc_mul (smoothNear_cmat hc hJ) (h.all hu hξ hκ hz hψ hy)) ?_
    filter_upwards [hev] with y ⟨⟨h1, h2, h3⟩, h4⟩ using (dsVal_eq_formRead hκ hψ h1 h2 h3 h4).symm
  · intro h
    refine ⟨κ, hκ, hz, ψ, hψ, hy, sobInvHloc_congr (sobInvHloc_mul (smoothNear_cmat hc' hJ) h) ?_⟩
    filter_upwards [hev] with y ⟨⟨h1, h2, h3⟩, h4⟩ using (formRead_eq_dsVal hκ hψ h1 h2 h3 h4).symm

/-- The continuity of an anti-linear form, by its value on `∂_s`. -/
theorem formCont_of_dsVal (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hκ : P1soHolChart X κ)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hz : z ∈ κ.source) (h0 : κ z ≠ 0)
    (hy : u z ∈ ψ.source) {ξ : Form E X} (hξ : ∀ᶠ y in 𝓝 z, JJ.IsAnti ξ y)
    (h : ContinuousAt (dsVal u κ ψ ξ) z) : FormCont u ξ z := by
  have hev := (eventually_dsVal hκ hu.continuous hz h0 hy).and hξ
  refine ⟨κ, hκ, hz, ψ, hψ, hy, ?_⟩
  refine ((smoothNear_cmat (smoothNear_dsFactor hκ hz h0).2
    (JJ.smoothNear_mat hu.continuous hψ hy)).continuousAt.clm_apply h).congr ?_
  filter_upwards [hev] with y ⟨⟨h1, h2, h3⟩, h4⟩ using (formRead_eq_dsVal hκ hψ h1 h2 h3 h4).symm

end Value

namespace HolAtlas

variable (A : HolAtlas (E := E) X u) (JJ : ComplexAlong (E := E) u)

/-! ## 2. Forms on the coordinate discs at the nodal points -/

/-- The value of `ξ` on `∂_s` at the point `z` of the coordinate disc at `x`, in the chart of
`Q`. -/
def nval (ξ : Form E X) (x : nodalPts X) : X.S → E := dsVal u (A.neck x) (A.neckQ x) ξ

/-- **The anti-linear form** on the coordinate disc at `x` with the value `F(s, t)` on `∂_s`. -/
def capForm (F : ℝ × ℝ → E) (x : nodalPts X) (z : X.S) : E2 →L[ℝ] E :=
  antiExt X (A.neck x) z (-2 * Real.pi * A.neck x z) (JJ.J z)
    (rdInv (A.neckQ x) (u z) (F (logE (A.neck x z))))

variable {A JJ}

lemma nval_neckPt (ξ : Form E X) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.nval ξ x (A.neckPt x p) = A.formVal ξ x p := dsVal_symm ξ (A.mem_neck_target hp)

lemma nval_eq {ξ : Form E X} {x : nodalPts X} {z : X.S} (hz : z ∈ A.deep x 0) (hzx : z ≠ x.1) :
    A.nval ξ x z = A.formVal ξ x (logE (A.neck x z)) := by
  obtain ⟨-, hp, hpt⟩ := polar_of_mem_deep hz hzx
  rw [← nval_neckPt ξ x hp, hpt]

lemma neck_ne_zero {x : nodalPts X} {z : X.S} (hz : z ∈ (A.neck x).source) (hzx : z ≠ x.1) :
    A.neck x z ≠ 0 := fun e =>
  hzx ((A.neck x).injOn hz (A.neck_mem x) (e.trans (A.neck_zero x).symm))

/-- Two anti-linear forms with the same value on `∂_s` are equal. -/
lemma eq_of_nval {ξ ζ : Form E X} {x : nodalPts X} {z : X.S} (hz : z ∈ (A.neck x).source)
    (hzx : z ≠ x.1) (h : JJ.IsAnti ξ z) (h' : JJ.IsAnti ζ z)
    (e : A.nval ξ x z = A.nval ζ x z) : ξ z = ζ z := by
  have hw := mul_ne_zero neg_two_pi_ne_zero (neck_ne_zero hz hzx)
  have e1 := rd_injective (A.neckQ_mem x) (A.neck_image x z hz) e
  rw [← antiExt_self (A.neck_hol x) hz hw h, ← antiExt_self (A.neck_hol x) hz hw h', e1]

lemma capForm_anti {F : ℝ × ℝ → E} {x : nodalPts X} {z : X.S} (hz : z ∈ (A.neck x).source)
    (v : E2) :
    A.capForm JJ F x z (X.j.J z v) = -(JJ.J z (A.capForm JJ F x z v)) :=
  antiExt_anti (A.neck_hol x) hz _ (JJ.sq z) _ v

/-- The value of the form on `∂_s`. -/
lemma nval_of_cap {ξ : Form E X} {F : ℝ × ℝ → E} {x : nodalPts X} {z : X.S}
    (hz : z ∈ (A.neck x).source) (hzx : z ≠ x.1) (h : ξ z = A.capForm JJ F x z) :
    A.nval ξ x z = F (logE (A.neck x z)) := by
  have hw := mul_ne_zero neg_two_pi_ne_zero (neck_ne_zero hz hzx)
  have h4 := antiExt_Dsymm (A.neck_hol x) ((A.neck x).map_source hz) hw (JJ.J z)
    (rdInv (A.neckQ x) (u z) (F (logE (A.neck x z))))
  rw [(A.neck x).left_inv hz] at h4
  rw [nval, dsVal, h, capForm]
  exact (congrArg (rd (A.neckQ x) (u z)) h4).trans
    (rd_rdInv (A.neckQ_mem x) (A.neck_image x z hz) _)

/-- The reading of an anti-linear form in the holomorphic chart of the disc. -/
lemma formRead_neck {ξ : Form E X} {x : nodalPts X} {z : X.S} (hz : z ∈ (A.neck x).source)
    (hzx : z ≠ x.1) (h : JJ.IsAnti ξ z) : formRead u (A.neck x) (A.neckQ x) ξ z =
      cmat (-2 * Real.pi * A.neck x z : ℂ)⁻¹ (JJ.mat (A.neckQ x) z) (A.nval ξ x z) :=
  formRead_eq_dsVal (A.neck_hol x) (A.neckQ_mem x) hz (neck_ne_zero hz hzx) (A.neck_image x z hz) h

lemma continuousAt_cmat_neck {x : nodalPts X} {z : X.S} (hz : z ∈ (A.neck x).source)
    (hzx : z ≠ x.1) : ContinuousAt (fun z => cmat (-2 * Real.pi * A.neck x z : ℂ)⁻¹
      (JJ.mat (A.neckQ x) z)) z := by
  have h2 : ContinuousAt (JJ.mat (A.neckQ x)) z :=
    (JJ.smooth z _ (A.neckQ_mem x) (A.neck_image x z hz)).continuousAt
  have h3 : ContinuousAt (fun z => (-2 * Real.pi * A.neck x z : ℂ)⁻¹) z :=
    (continuousAt_const.mul ((A.neck x).continuousAt hz)).inv₀
      (mul_ne_zero neg_two_pi_ne_zero (neck_ne_zero hz hzx))
  exact ContinuousAt.comp (f := fun z => ((-2 * Real.pi * A.neck x z : ℂ)⁻¹, JJ.mat (A.neckQ x) z))
    (g := fun q : ℂ × (E →L[ℝ] E) => cmat q.1 q.2) contDiff_cmat.continuous.continuousAt
    (h3.prodMk h2)

/-! ## 3. Forms over the glued surface -/

variable (A JJ) in
/-- **Continuous `(0,1)`-forms over `S_a`**: a form `ζ.1` over the core, `0` at the nodal points,
and the values `ζ.2 x` on `∂_s` on the necks, in the coordinates `(s, t)` at `x`. -/
structure IsGluedForm (a : X.nodes → ℂ) (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) : Prop where
  core_anti : ∀ z ∈ A.glueCore a, z ∉ nodalPts X → JJ.IsAnti ζ.1 z
  core_cont : ∀ z ∈ A.glueCore a, z ∉ nodalPts X → ∀ κ : OpenPartialHomeomorph X.S ℂ,
    P1soHolChart X κ → z ∈ κ.source → ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u z ∈ ψ.source →
      ContinuousWithinAt (formRead u κ ψ ζ.1) (A.glueCore a) z
  core_node : ∀ z ∈ nodalPts X, ζ.1 z = 0
  periodic : ∀ x s t, ζ.2 x (s, t + 1) = ζ.2 x (s, t)
  neck_cont : ∀ x, a (nodeOf x) ≠ 0 → ContinuousOn (ζ.2 x) (Icc 0 (lenAt a x) ×ˢ univ)
  /-- The two coordinates of a neck: `∂_s` changes the sign. -/
  symm : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
    ζ.2 (partner x) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) = -ζ.2 x p
  /-- The neck and the core agree on the boundary circle. -/
  boundary : ∀ x, a (nodeOf x) ≠ 0 → ∀ t, ζ.2 x (0, t) = A.formVal ζ.1 x (0, t)
  core_supp : ∀ z ∉ A.glueCore a, ζ.1 z = 0
  neck_supp : ∀ x p, ¬ (a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x)) → ζ.2 x p = 0

/-- **The values on a neck** at points identified by `z_x z_y = e^{-2π(R + iϑ)}`. -/
theorem IsGluedForm.neck_eq {a : X.nodes → ℂ} {ζ : Form E X × (nodalPts X → ℝ × ℝ → E)}
    (hζ : A.IsGluedForm JJ a ζ) {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z w : ℂ}
    (hz : 0 ≤ (logE z).1) (hw : 0 ≤ (logE w).1)
    (h : z * w = expPolar (lenAt a x, glTwist (a (nodeOf x)))) :
    ζ.2 (partner x) (logE w) = -ζ.2 x (logE z) := by
  have hzw : z * w ≠ 0 := by rw [h]; exact expPolar_ne_zero _
  have e1 : expPolar (logE z + logE w) = expPolar (lenAt a x, glTwist (a (nodeOf x))) := by
    rw [expPolar_add, expPolar_logE (left_ne_zero_of_mul hzw),
      expPolar_logE (right_ne_zero_of_mul hzw), h]
  obtain ⟨h1, n, h2⟩ := expPolar_injOn e1
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  rw [← hζ.symm x ha (logE z) ⟨hz, by linarith⟩]
  have hp : Function.Periodic (fun t => ζ.2 (partner x) ((logE w).1, t)) 1 :=
    fun t => hζ.periodic _ _ t
  have h3 : logE w = ((logE w).1, glTwist (a (nodeOf x)) - (logE z).2 + (n : ℝ)) :=
    Prod.ext rfl (by simp only; linarith)
  have h4 : lenAt a x - (logE z).1 = (logE w).1 := by linarith
  rw [h4]
  conv_lhs => rw [h3]
  simpa using hp.int_mul n (glTwist (a (nodeOf x)) - (logE z).2)

variable (A JJ) in
/-- **The space of the continuous `(0,1)`-forms over `S_a`.** -/
def gluedForms (a : X.nodes → ℂ) : Submodule ℝ (Form E X × (nodalPts X → ℝ × ℝ → E)) where
  carrier := {ζ | A.IsGluedForm JJ a ζ}
  zero_mem' :=
    { core_anti := fun _ _ _ v => by simp
      core_cont := fun z _ _ κ _ _ ψ _ _ => by
        have : formRead u κ ψ (0 : Form E X) = fun _ => 0 := by funext z; simp [formRead]
        rw [Prod.fst_zero, this]; exact continuousWithinAt_const
      core_node := fun _ _ => rfl
      periodic := fun _ _ _ => rfl
      neck_cont := fun _ _ => continuousOn_const
      symm := fun _ _ _ _ => by simp
      boundary := fun x _ t => by simp [formVal_apply]
      core_supp := fun _ _ => rfl
      neck_supp := fun _ _ _ => rfl }
  add_mem' := fun {ζ ξ} h h' =>
    { core_anti := fun z hz hn => (h.core_anti z hz hn).add (h'.core_anti z hz hn)
      core_cont := fun z hz hn κ hκ hzκ ψ hψ hs =>
        ((h.core_cont z hz hn κ hκ hzκ ψ hψ hs).add (h'.core_cont z hz hn κ hκ hzκ ψ hψ hs)).congr
          (fun y _ => formRead_add κ ψ ζ.1 ξ.1 y) (formRead_add κ ψ ζ.1 ξ.1 z)
      core_node := fun z hz => by
        rw [Prod.fst_add, Pi.add_apply, h.core_node z hz, h'.core_node z hz, add_zero]
      periodic := fun x s t => congrArg₂ (· + ·) (h.periodic x s t) (h'.periodic x s t)
      neck_cont := fun x hx => (h.neck_cont x hx).add (h'.neck_cont x hx)
      symm := fun x hx p hp => by
        simp only [Prod.snd_add, Pi.add_apply, h.symm x hx p hp, h'.symm x hx p hp, neg_add]
      boundary := fun x hx t => by
        rw [Prod.fst_add, formVal_add, ← h.boundary x hx, ← h'.boundary x hx]; rfl
      core_supp := fun z hz => by
        rw [Prod.fst_add, Pi.add_apply, h.core_supp z hz, h'.core_supp z hz, add_zero]
      neck_supp := fun x p hp => by
        rw [Prod.snd_add, Pi.add_apply, Pi.add_apply, h.neck_supp x p hp, h'.neck_supp x p hp,
          add_zero] }
  smul_mem' := fun c ζ h =>
    { core_anti := fun z hz hn => (h.core_anti z hz hn).smul c
      core_cont := fun z hz hn κ hκ hzκ ψ hψ hs =>
        ((h.core_cont z hz hn κ hκ hzκ ψ hψ hs).const_smul c).congr
          (fun y _ => formRead_smul κ ψ c ζ.1 y) (formRead_smul κ ψ c ζ.1 z)
      core_node := fun z hz => by rw [Prod.smul_fst, Pi.smul_apply, h.core_node z hz, smul_zero]
      periodic := fun x s t => congrArg (c • ·) (h.periodic x s t)
      neck_cont := fun x hx => (h.neck_cont x hx).const_smul c
      symm := fun x hx p hp => by
        simp only [Prod.smul_snd, Pi.smul_apply, h.symm x hx p hp, smul_neg]
      boundary := fun x hx t => by
        rw [Prod.smul_fst, formVal_smul, ← h.boundary x hx]; rfl
      core_supp := fun z hz => by
        rw [Prod.smul_fst, Pi.smul_apply, h.core_supp z hz, smul_zero]
      neck_supp := fun x p hp => by
        rw [Prod.smul_snd, Pi.smul_apply, Pi.smul_apply, h.neck_supp x p hp, smul_zero] }

/-! ## 4. The hat gluing and its inverse -/

variable (A JJ) (β : ℝ → ℝ) (a : X.nodes → ℂ)

open Classical in
/-- **The hat gluing `⊕̂_a`** at all the nodes: `ξ` on the core, and on the necks the value on `∂_s`
is `β_a ξ_x(∂_s)(s, t) - (1 - β_a) ξ_y(∂_s)(R - s, ϑ - t)`, in positive polar coordinates at both
points. -/
def hatTotalGlue : Form E X →ₗ[ℝ] Form E X × (nodalPts X → ℝ × ℝ → E) where
  toFun ξ := (fun z => if z ∈ A.glueCore a then ξ z else 0,
    fun x p => if a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x) then
      glueVal β (lenAt a x) (glTwist (a (nodeOf x))) (A.formVal ξ x)
        (fun q => -A.formVal ξ (partner x) q) p else 0)
  map_add' η ζ := by
    refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
    · simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> simp
    · simp only [Prod.snd_add, Pi.add_apply]
      split_ifs
      · simp only [glueVal, formVal_add]; module
      · simp
  map_smul' c η := by
    refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
    · simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
      split_ifs
      · simp only [glueVal, formVal_smul]; module
      · simp

/-- **The hat anti-gluing `⊖̂_a`** on the cylinder of the nodal point `x`. -/
def hatAntiGlue (ξ : Form E X) (x : nodalPts X) : ℝ × ℝ → E :=
  antiVal β (lenAt a x) (glTwist (a (nodeOf x))) 0 (A.formVal ξ x)
    (fun q => -A.formVal ξ (partner x) q)

/-- The value on `∂_s` of the inverse of the hat gluing on the neck at `x`. -/
def hatUnglueNeck (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) (x : nodalPts X) : ℝ × ℝ → E :=
  unglueVal β (lenAt a x) 0 (stripExt (lenAt a x) (ζ.2 x))

open Classical in
/-- **The inverse of the hat gluing**, with vanishing hat anti-glued part. -/
def hatUnglue (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) : Form E X := fun z =>
  if h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1 then
    A.capForm JJ (hatUnglueNeck β a ζ h.choose) h.choose z else ζ.1 z

variable {A JJ β a}

lemma hatTotalGlue_core {ξ : Form E X} {z : X.S} (hz : z ∈ A.glueCore a) :
    (A.hatTotalGlue β a ξ).1 z = ξ z := if_pos hz

lemma hatTotalGlue_neck {ξ : Form E X} {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 (lenAt a x)) : (A.hatTotalGlue β a ξ).2 x p =
      glueVal β (lenAt a x) (glTwist (a (nodeOf x))) (A.formVal ξ x)
        (fun q => -A.formVal ξ (partner x) q) p := if_pos ⟨ha, hp⟩

lemma hatUnglue_of_mem (hA : A.DisjointNecks) (ζ : Form E X × (nodalPts X → ℝ × ℝ → E))
    {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.openDisc x) (hzx : z ≠ x.1) :
    A.hatUnglue JJ β a ζ z = A.capForm JJ (hatUnglueNeck β a ζ x) x z := by
  have h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1 := ⟨x, ha, hz, hzx⟩
  have hx : h.choose = x :=
    hA.eq_of_mem (openDisc_subset _ h.choose_spec.2.1) (openDisc_subset _ hz)
  rw [hatUnglue, dif_pos h, hx]

lemma hatUnglue_core (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) {z : X.S}
    (hz : z ∈ A.glueCore a) : A.hatUnglue JJ β a ζ z = ζ.1 z :=
  dif_neg fun ⟨x, h1, h2, _⟩ => hz x h1 h2

/-- At a nodal point the inverse is `ζ.1`. -/
lemma hatUnglue_node (hA : A.DisjointNecks) (ζ : Form E X × (nodalPts X → ℝ × ℝ → E))
    (x : nodalPts X) : A.hatUnglue JJ β a ζ x.1 = ζ.1 x.1 :=
  dif_neg fun ⟨x', _, h2, h3⟩ => h3 (congrArg Subtype.val
    (hA.eq_of_mem (self_mem_deep x 0) (openDisc_subset _ h2)))

/-- The intersection of an open disc with the core. -/
lemma mem_core_or (hA : A.DisjointNecks) {x : nodalPts X} {z : X.S} (hz : z ∈ A.deep x 0) :
    z ∈ A.openDisc x ∨ z ∈ A.glueCore a := by
  by_cases h : z ∈ A.openDisc x
  · exact Or.inl h
  · refine Or.inr fun x' _ h' => h ?_
    have := hA.eq_of_mem hz (openDisc_subset x' h')
    subst this; exact h'

section Small

variable (hA : A.DisjointNecks) (ha : ∀ n, ‖a n‖ < 1 / 2) (hβ : IsCutoff β)

lemma continuousOn_formVal (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated)
    {ξ : Form E X} (hξ : IsForm JJ ξ) (x : nodalPts X) :
    ContinuousOn (A.formVal ξ x) (Ici 0 ×ˢ univ) := fun _ hp =>
  (continuousAt_neck_read hu hS hξ x hp.1).continuousWithinAt

include hβ in
/-- **`⊕̂_a ξ` is a continuous `(0,1)`-form over `S_a`.** -/
theorem isGluedForm_hatTotalGlue (hA : A.DisjointNecks) (ha : ∀ n, ‖a n‖ < 1 / 2)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated) {ξ : Form E X}
    (hξ : IsForm JJ ξ) : A.IsGluedForm JJ a (A.hatTotalGlue β a ξ) where
  core_anti z hz hn v := by rw [hatTotalGlue_core hz]; exact hξ.anti z hn v
  core_cont z hz hn κ hκ hzκ ψ hψ hs :=
    ((hξ.cont z hn).all hu (eventually_anti hξ.anti hn) hκ hzκ hψ hs).continuousWithinAt.congr
      (fun y hy => by rw [formRead, formRead, hatTotalGlue_core hy])
      (by rw [formRead, formRead, hatTotalGlue_core hz])
  core_node z hz := by
    by_cases h : z ∈ A.glueCore a
    · rw [hatTotalGlue_core h, hξ.node z hz]
    · exact if_neg h
  periodic x s t := by
    by_cases h : a (nodeOf x) ≠ 0 ∧ s ∈ Icc 0 (lenAt a x)
    · rw [hatTotalGlue_neck h.1 (p := (s, t + 1)) h.2, hatTotalGlue_neck h.1 (p := (s, t)) h.2]
      have e : A.formVal ξ (partner x) (lenAt a x - s, glTwist (a (nodeOf x)) - (t + 1)) =
          A.formVal ξ (partner x) (lenAt a x - s, glTwist (a (nodeOf x)) - t) := by
        rw [← A.formVal_periodic ξ (partner x) (lenAt a x - s) (glTwist (a (nodeOf x)) - (t + 1))]
        congr 2; ring
      simp only [glueVal, A.formVal_periodic, e]
    · exact (if_neg h).trans (if_neg h).symm
  neck_cont x hx := by
    have hb : Continuous fun q : ℝ × ℝ => βa β (lenAt a x) q.1 :=
      (Neck.continuous_βa hβ).comp continuous_fst
    have h1 : ContinuousOn (A.formVal ξ x) (Icc 0 (lenAt a x) ×ˢ univ) :=
      (continuousOn_formVal hu hS hξ x).mono fun p hp => ⟨hp.1.1, mem_univ _⟩
    have h2 : ContinuousOn (fun q : ℝ × ℝ => A.formVal ξ (partner x)
        (lenAt a x - q.1, glTwist (a (nodeOf x)) - q.2)) (Icc 0 (lenAt a x) ×ˢ univ) :=
      (continuousOn_formVal hu hS hξ (partner x)).comp (by fun_prop)
        fun p hp => ⟨sub_nonneg.2 hp.1.2, mem_univ _⟩
    exact ((hb.continuousOn.smul h1).add ((continuous_const.sub hb).continuousOn.smul h2.neg)).congr
      fun p hp => hatTotalGlue_neck hx hp.1
  symm x hx p hp := by
    have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
    rw [hatTotalGlue_neck hx hp, hatTotalGlue_neck hx' (by
      rw [lenAt_partner]; exact ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩)]
    simp only [lenAt_partner, nodeOf_partner, partner_partner, glueVal, βa_refl hβ, sub_sub_cancel]
    module
  boundary x hx t := by
    have hR := four_lt_lenAt ha hx
    rw [hatTotalGlue_neck hx (p := (0, t)) ⟨le_rfl, by linarith⟩, glueVal,
      Neck.βa_one hβ (by simp only; linarith)]
    simp only [one_smul, sub_self, zero_smul, add_zero]
    rw [formVal_apply, formVal_apply, hatTotalGlue_core (neckPt_zero_mem_glueCore hA x t)]
  core_supp z hz := if_neg hz
  neck_supp x p hp := if_neg hp

/-- `ρ_a ξ` is complex anti-linear, of the form `capForm`, and the value on `∂_s` is that of
`hatUnglue`. -/
lemma isAnti_hatUnglue (hA : A.DisjointNecks) {ζ : Form E X × (nodalPts X → ℝ × ℝ → E)}
    (hζ : ∀ z ∈ A.glueCore a, z ∉ nodalPts X → JJ.IsAnti ζ.1 z) {z : X.S} (hn : z ∉ nodalPts X) :
    JJ.IsAnti (A.hatUnglue JJ β a ζ) z := by
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
  · obtain ⟨x, hx, hz⟩ := h
    intro v
    rw [hatUnglue_of_mem hA ζ hx hz fun e => hn (e ▸ x.2)]
    exact capForm_anti hz.1 v
  · have hz : z ∈ A.glueCore a := fun x hx h' => h ⟨x, hx, h'⟩
    intro v
    rw [hatUnglue_core ζ hz]; exact hζ z hz hn v

include hA ha hβ in
/-- **`ρ_a ξ` is the inverse of the hat gluing applied to `⊕̂_a ξ`.** -/
theorem projForm_eq_unglue {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    {ξ : Form E X} (hξ : IsForm JJ ξ) :
    A.projForm JJ β a ξ = A.hatUnglue JJ β a (A.hatTotalGlue β a ξ) := by
  funext z
  by_cases hn : z ∈ nodalPts X
  · have h1 : A.projForm JJ β a ξ z = ξ z := dif_neg (by
      rintro ⟨x, hx, hz, hne⟩
      refine hne (congrArg Subtype.val (hD.eq_of_mem (self_mem_deep ⟨z, hn⟩ 0) ?_))
      exact deep_mono (hs.le_len hx) hz)
    rw [h1, hatUnglue_node hA _ ⟨z, hn⟩]
    by_cases hc : z ∈ A.glueCore a
    · rw [hatTotalGlue_core hc]
    · rw [hξ.node z hn]; exact (if_neg hc).symm
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
  · obtain ⟨x, hx, hz⟩ := h
    have hR := four_lt_lenAt ha hx
    have hzx : z ≠ x.1 := fun e => hn (e ▸ x.2)
    have hz0 := openDisc_subset x hz
    obtain ⟨-, hp, -⟩ := polar_of_mem_deep hz0 hzx
    refine eq_of_nval hz.1 hzx (isAnti_projForm (hξ.anti z hn))
      (isAnti_hatUnglue hA (fun y hy hy' v => by
        rw [hatTotalGlue_core hy]; exact hξ.anti y hy' v) hn) ?_
    rw [nval_of_cap hz.1 hzx (hatUnglue_of_mem hA _ hx hz hzx), nval_eq hz0 hzx,
      formVal_projForm hD hs hβ hx hp, formFormula, hatFormula, neckFormula_eq_unglueVal,
      hatUnglueNeck]
    set p := logE (A.neck x z)
    rcases le_or_gt p.1 (lenAt a x) with h1 | h1
    · rw [unglueVal, unglueVal, stripExt_of_mem ⟨hp, h1⟩, hatTotalGlue_neck hx ⟨hp, h1⟩]
    · rw [unglueVal, unglueVal, Neck.βa_zero hβ (by linarith), Neck.F3_zero]; simp
  · have hz : z ∈ A.glueCore a := fun x hx h' => h ⟨x, hx, h'⟩
    rw [hatUnglue_core _ hz, hatTotalGlue_core hz]
    refine projForm_of_not fun x hx h' => hz x hx ⟨h'.1, h'.2.trans_lt ?_⟩
    have hR := four_lt_lenAt ha hx
    rw [Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]

/-! ### The inverse -/

variable {ζ : Form E X × (nodalPts X → ℝ × ℝ → E)} (hζ : A.IsGluedForm JJ a ζ)

include hζ in
lemma hatUnglueNeck_periodic (x : nodalPts X) (s t : ℝ) :
    hatUnglueNeck β a ζ x (s, t + 1) = hatUnglueNeck β a ζ x (s, t) := by
  simp only [hatUnglueNeck, unglueVal, stripExt, hζ.periodic]

include hζ ha hβ in
lemma continuous_hatUnglueNeck {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) :
    Continuous (hatUnglueNeck β a ζ x) := by
  have hR := four_lt_lenAt ha hx
  have hF3 : Continuous fun q : ℝ × ℝ => F3 (βa β (lenAt a x) q.1) :=
    Neck.contDiff_F3.continuous.comp ((Neck.continuous_βa hβ).comp continuous_fst)
  exact ((continuous_const.sub hF3).smul continuous_const).add
    (hF3.smul (continuous_stripExt (by linarith) (hζ.neck_cont x hx)))

include hA hζ ha hβ in
/-- **The value of the inverse on `∂_s`** on the coordinate disc at `x`. -/
lemma nval_hatUnglue {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.deep x 0)
    (hzx : z ≠ x.1) :
    A.nval (A.hatUnglue JJ β a ζ) x z = hatUnglueNeck β a ζ x (logE (A.neck x z)) := by
  have hR := four_lt_lenAt ha hx
  by_cases h : z ∈ A.openDisc x
  · exact nval_of_cap hz.1 hzx (hatUnglue_of_mem hA ζ hx h hzx)
  · have hc := (mem_core_or (a := a) hA hz).resolve_left h
    obtain ⟨hw, hp, hpt⟩ := polar_of_mem_deep hz hzx
    set p := logE (A.neck x z) with hpd
    have hp0 : p = (0, p.2) := by
      refine Prod.ext (le_antisymm ?_ hp) rfl
      by_contra hc'
      exact h (hpt ▸ neckPt_mem_openDisc (not_le.1 hc'))
    have h1 : F3 1 = 1 := by norm_num [F3]
    have e1 : A.nval (A.hatUnglue JJ β a ζ) x z = A.nval ζ.1 x z := by
      rw [nval, nval, dsVal, dsVal, hatUnglue_core _ hc]
    rw [e1, nval_eq hz hzx, ← hpd, hatUnglueNeck, unglueVal,
      Neck.βa_one hβ (by rw [hp0]; simp only; linarith), h1, sub_self, zero_smul, zero_add,
      one_smul, stripExt_of_mem ⟨hp, by rw [hp0]; simp only; linarith⟩, hp0, hζ.boundary x hx]

include hA hζ ha hβ in
lemma formVal_hatUnglue {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.formVal (A.hatUnglue JJ β a ζ) x p = hatUnglueNeck β a ζ x p := by
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp)
  rw [← nval_neckPt _ x hp, nval_hatUnglue hA ha hβ hζ hx ((neckPt_mem_deep hp).2 hp)
    (A.neckPt_ne hp), h, comp_logE_expPolar (hatUnglueNeck_periodic hζ x)]

include hA hζ ha hβ in
/-- **`⊕̂_a` of the inverse is the identity.** -/
theorem hatTotalGlue_hatUnglue : A.hatTotalGlue β a (A.hatUnglue JJ β a ζ) = ζ := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · by_cases hz : z ∈ A.glueCore a
    · rw [hatTotalGlue_core hz, hatUnglue_core _ hz]
    · rw [hζ.core_supp z hz]; exact if_neg hz
  · by_cases h : a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x)
    · obtain ⟨hx, hp⟩ := h
      have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
      have hq : (lenAt a x - p.1) ∈ Icc 0 (lenAt a x) :=
        ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩
      have e1 := formVal_hatUnglue hA ha hβ hζ hx hp.1
      have e2 := formVal_hatUnglue hA ha hβ hζ hx'
        (p := (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2)) hq.1
      have e3 := glueVal_unglueVal (R := lenAt a x) (ϑ := glTwist (a (nodeOf x)))
        (M := (0 : E)) hβ (G := stripExt (lenAt a x) (ζ.2 x))
        (G' := fun q => -stripExt (lenAt a x) (ζ.2 (partner x)) q) (p := p) (by
          rw [stripExt_of_mem hq, stripExt_of_mem hp, hζ.symm x hx p hp, neg_neg])
      rw [hatTotalGlue_neck hx hp]
      rw [stripExt_of_mem hp] at e3
      refine Eq.trans ?_ e3
      rw [glueVal, glueVal, e1, e2, hatUnglueNeck, hatUnglueNeck, lenAt_partner]
      simp only [unglueVal, smul_zero, zero_add, smul_neg]
    · rw [hζ.neck_supp x p h]; exact if_neg h

include hA hζ ha hβ in
/-- **The inverse is a continuous `(0,1)`-form.** -/
theorem isForm_hatUnglue (hu : Continuous u) : IsForm JJ (A.hatUnglue JJ β a ζ) where
  anti y hy := isAnti_hatUnglue hA hζ.core_anti hy
  node y hy := by rw [hatUnglue_node hA ζ ⟨y, hy⟩]; exact hζ.core_node y hy
  cont z hn := by
    have hanti : ∀ y ∉ nodalPts X, JJ.IsAnti (A.hatUnglue JJ β a ζ) y := fun y hy =>
      isAnti_hatUnglue hA hζ.core_anti hy
    by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x 0
    · obtain ⟨x, hx, hz⟩ := h
      have hzx : z ≠ x.1 := fun e => hn (e ▸ x.2)
      refine ⟨A.neck x, A.neck_hol x, hz.1, A.neckQ x, A.neckQ_mem x, A.neck_image x z hz.1, ?_⟩
      -- the formula on the closed disc
      have hF : ContinuousAt (fun y => hatUnglueNeck β a ζ x (logE (A.neck x y))) z :=
        ContinuousAt.comp (g := fun w => hatUnglueNeck β a ζ x (logE w))
          (continuousAt_comp_logE (hatUnglueNeck_periodic hζ x) (neck_ne_zero hz.1 hzx) fun _ =>
            (continuous_hatUnglueNeck ha hβ hζ hx).continuousAt) ((A.neck x).continuousAt hz.1)
      have h0 := (continuousAt_cmat_neck (JJ := JJ) hz.1 hzx).clm_apply hF
      have hoff : (nodalPts X)ᶜ ∈ 𝓝 z := eventually_off hn
      have e0 : ∀ y ∈ A.deep x 0 ∩ (nodalPts X)ᶜ,
          formRead u (A.neck x) (A.neckQ x) (A.hatUnglue JJ β a ζ) y =
            cmat (-2 * Real.pi * A.neck x y : ℂ)⁻¹ (JJ.mat (A.neckQ x) y)
              (hatUnglueNeck β a ζ x (logE (A.neck x y))) := fun y hy => by
        have hyx : y ≠ x.1 := fun e => hy.2 (e ▸ x.2)
        rw [formRead_neck hy.1.1 hyx (hanti y hy.2), nval_hatUnglue hA ha hβ hζ hx hy.1 hyx]
      have h1 : ContinuousWithinAt (formRead u (A.neck x) (A.neckQ x) (A.hatUnglue JJ β a ζ))
          (A.deep x 0 ∩ (nodalPts X)ᶜ) z :=
        h0.continuousWithinAt.congr e0 (e0 z ⟨hz, hn⟩)
      by_cases hz1 : z ∈ A.openDisc x
      · refine h1.continuousAt (inter_mem ?_ hoff)
        exact Filter.mem_of_superset ((isOpen_openDisc x).mem_nhds hz1) (openDisc_subset x)
      · have hzc := (mem_core_or (a := a) hA hz).resolve_left hz1
        have h2 : ContinuousWithinAt (formRead u (A.neck x) (A.neckQ x) (A.hatUnglue JJ β a ζ))
            (A.glueCore a) z :=
          (hζ.core_cont z hzc hn _ (A.neck_hol x) hz.1 _ (A.neckQ_mem x)
            (A.neck_image x z hz.1)).congr
            (fun y hy => by rw [formRead, formRead, hatUnglue_core _ hy])
            (by rw [formRead, formRead, hatUnglue_core _ hzc])
        refine (h1.union h2).continuousAt ?_
        have h3 : ∀ᶠ y in 𝓝 z, ∀ x', x' ≠ x → y ∉ A.deep x' 0 := by
          refine eventually_all.2 fun x' => ?_
          by_cases hx' : x' = x
          · exact Eventually.of_forall fun _ h' => absurd hx' h'
          · have hz' : z ∉ A.deep x' 0 := fun h' => hx' (hA.eq_of_mem h' hz)
            filter_upwards
              [(isCompact_deep (A := A) (x := x') le_rfl).isClosed.isOpen_compl.mem_nhds
              hz'] with y hy _ using hy
        filter_upwards [h3, hoff] with y hy hyn
        by_cases hyx : y ∈ A.deep x 0
        · exact Or.inl ⟨hyx, hyn⟩
        · refine Or.inr fun x' _ h' => ?_
          by_cases hx' : x' = x
          · subst hx'; exact hyx (openDisc_subset _ h')
          · exact hy x' hx' (openDisc_subset _ h')
    · simp only [not_exists, not_and] at h
      obtain ⟨κ, hκ, hzκ, -⟩ := p1so_exists_holChart X z
      refine ⟨κ, hκ, hzκ, chartAt E (u z), chartAt_mem (u z), mem_chart_source E (u z), ?_⟩
      have h1 : ∀ᶠ y in 𝓝 z, ∀ x, a (nodeOf x) ≠ 0 → y ∉ A.deep x 0 := by
        refine eventually_all.2 fun x => ?_
        by_cases hx : a (nodeOf x) = 0
        · exact Eventually.of_forall fun _ h' => absurd hx h'
        · filter_upwards [(isCompact_deep (A := A) (x := x) le_rfl).isClosed.isOpen_compl.mem_nhds
            (h x hx)] with y hy _ using hy
      have h2 : A.glueCore a ∈ 𝓝 z := by
        filter_upwards [h1] with y hy x hx h' using hy x hx (openDisc_subset x h')
      refine ((hζ.core_cont z (mem_of_mem_nhds h2) hn κ hκ hzκ _ (chartAt_mem (u z))
        (mem_chart_source E (u z))).continuousAt h2).congr ?_
      filter_upwards [h2] with y hy
      rw [formRead, formRead, hatUnglue_core _ hy]

/-! ## 5. The bijection -/

variable {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a)

include hA hD hs hβ in
/-- **`⊕̂_a (ρ_a ξ) = ⊕̂_a ξ`.** -/
theorem hatTotalGlue_projForm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated)
    {ξ : Form E X} (hξ : IsForm JJ ξ) :
    A.hatTotalGlue β a (A.projForm JJ β a ξ) = A.hatTotalGlue β a ξ := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  rw [projForm_eq_unglue hA ha hβ hD hs hξ]
  exact hatTotalGlue_hatUnglue hA ha hβ (isGluedForm_hatTotalGlue hβ hA ha hu hS hξ)

include hA hD hs hβ hζ in
/-- **`ρ_a` fixes the inverse.** -/
theorem projForm_hatUnglue (hu : Continuous u) :
    A.projForm JJ β a (A.hatUnglue JJ β a ζ) = A.hatUnglue JJ β a ζ := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  rw [projForm_eq_unglue hA ha hβ hD hs (isForm_hatUnglue hA ha hβ hζ hu),
    hatTotalGlue_hatUnglue hA ha hβ hζ]

include hA hD hs hβ in
/-- `ρ_a ξ = ξ` if and only if `ξ` is the inverse of the hat gluing applied to `⊕̂_a ξ`. -/
lemma projForm_eq_self_iff_unglue {ξ : Form E X} (hξ : IsForm JJ ξ) :
    A.projForm JJ β a ξ = ξ ↔ A.hatUnglue JJ β a (A.hatTotalGlue β a ξ) = ξ := by
  rw [projForm_eq_unglue hA (fun n => (hs n).1) hβ hD hs hξ]

/-- The map `ζ ↦ hatUnglue ζ` is linear. -/
lemma hatUnglue_add (hA : A.DisjointNecks) (ζ ζ' : Form E X × (nodalPts X → ℝ × ℝ → E)) :
    A.hatUnglue JJ β a (ζ + ζ') = A.hatUnglue JJ β a ζ + A.hatUnglue JJ β a ζ' := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1
  · obtain ⟨x, hx, hz, hzx⟩ := h
    rw [Pi.add_apply, hatUnglue_of_mem hA _ hx hz hzx, hatUnglue_of_mem hA _ hx hz hzx,
      hatUnglue_of_mem hA _ hx hz hzx]
    have e : hatUnglueNeck β a (ζ + ζ') x (logE (A.neck x z)) =
        hatUnglueNeck β a ζ x (logE (A.neck x z)) + hatUnglueNeck β a ζ' x (logE (A.neck x z)) := by
      simp only [hatUnglueNeck, unglueVal, stripExt, Prod.snd_add, Pi.add_apply]; module
    ext v
    simp only [capForm, e, map_add, antiExt_apply, cmat_apply, add_apply]
  · rw [Pi.add_apply, hatUnglue, hatUnglue, hatUnglue, dif_neg h, dif_neg h, dif_neg h]; rfl

lemma hatUnglue_smul (hA : A.DisjointNecks) (c : ℝ) (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) :
    A.hatUnglue JJ β a (c • ζ) = c • A.hatUnglue JJ β a ζ := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1
  · obtain ⟨x, hx, hz, hzx⟩ := h
    rw [Pi.smul_apply, hatUnglue_of_mem hA _ hx hz hzx, hatUnglue_of_mem hA _ hx hz hzx]
    have e : hatUnglueNeck β a (c • ζ) x (logE (A.neck x z)) =
        c • hatUnglueNeck β a ζ x (logE (A.neck x z)) := by
      simp only [hatUnglueNeck, unglueVal, stripExt, Prod.smul_snd, Pi.smul_apply]; module
    ext v
    simp only [capForm, e, map_smul, antiExt_apply, cmat_apply, smul_apply]
  · rw [Pi.smul_apply, hatUnglue, hatUnglue, dif_neg h, dif_neg h]; rfl

/-- **The continuous `(0,1)`-forms with `ρ_a ξ = ξ`.** -/
def fixedForms (JJ : ComplexAlong (E := E) u) (hA : A.DisjointNecks) (hD : A.DeepNecks σ T)
    (hs : SmallFor σ a) (hβ : IsCutoff β) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    Submodule ℝ (Form E X) where
  carrier := {ξ | IsForm JJ ξ ∧ A.projForm JJ β a ξ = ξ}
  zero_mem' := by
    refine ⟨isForm_zero, ?_⟩
    rw [projForm_eq_self_iff_unglue hA hβ hD hs isForm_zero, map_zero]
    have h := hatUnglue_smul (JJ := JJ) (β := β) (a := a) hA 0 0
    rwa [zero_smul, zero_smul] at h
  add_mem' := by
    rintro ξ ξ' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨h1.add hu h1', ?_⟩
    rw [projForm_eq_self_iff_unglue hA hβ hD hs h1] at h2
    rw [projForm_eq_self_iff_unglue hA hβ hD hs h1'] at h2'
    rw [projForm_eq_self_iff_unglue hA hβ hD hs (h1.add hu h1'), map_add, hatUnglue_add hA, h2,
      h2']
  smul_mem' := by
    rintro c ξ ⟨h1, h2⟩
    refine ⟨h1.smul c, ?_⟩
    rw [projForm_eq_self_iff_unglue hA hβ hD hs h1] at h2
    rw [projForm_eq_self_iff_unglue hA hβ hD hs (h1.smul c), map_smul, hatUnglue_smul hA, h2]

/-- **The hat gluing `⊕̂_a` is a linear bijection** from the continuous `(0,1)`-forms `ξ` along `u`
with `ρ_a ξ = ξ` onto the continuous `(0,1)`-forms over `S_a`, for all the nodes of an arbitrary
nodal surface. -/
def hatTotalGlueEquiv (JJ : ComplexAlong (E := E) u) (hA : A.DisjointNecks) (hD : A.DeepNecks σ T)
    (hs : SmallFor σ a) (hβ : IsCutoff β) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hS : A.IsSeparated) :
    fixedForms JJ hA hD hs hβ hu ≃ₗ[ℝ] A.gluedForms JJ a where
  toFun ξ := ⟨A.hatTotalGlue β a ξ.1,
    isGluedForm_hatTotalGlue hβ hA (fun n => (hs n).1) hu hS ξ.2.1⟩
  map_add' ξ ζ := Subtype.ext (map_add (A.hatTotalGlue β a) ξ.1 ζ.1)
  map_smul' c ξ := Subtype.ext (map_smul (A.hatTotalGlue β a) c ξ.1)
  invFun ζ := ⟨A.hatUnglue JJ β a ζ.1, isForm_hatUnglue hA (fun n => (hs n).1) hβ ζ.2 hu.continuous,
    projForm_hatUnglue hA hβ ζ.2 hD hs hu.continuous⟩
  left_inv ξ := Subtype.ext ((projForm_eq_self_iff_unglue hA hβ hD hs ξ.2.1).1 ξ.2.2)
  right_inv ζ := Subtype.ext (hatTotalGlue_hatUnglue hA (fun n => (hs n).1) hβ ζ.2)

/-! ## 6. The hat anti-gluing -/

include hβ in
/-- The hat anti-gluings at the two points of a pair agree. -/
lemma hatAntiGlue_partner (ξ : Form E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.hatAntiGlue β a ξ (partner x) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) =
      A.hatAntiGlue β a ξ x p := by
  simp only [hatAntiGlue, antiVal, lenAt_partner, nodeOf_partner, partner_partner, βa_refl hβ,
    sub_sub_cancel]
  module

include hA hD hs hβ in
/-- **`ρ_a ξ = ξ` if and only if `⊖̂_a ξ = 0`** on the cylinders of the nodal points with
`a ≠ 0`. -/
theorem projForm_eq_self_iff_antiGlue {ξ : Form E X} (hξ : IsForm JJ ξ) :
    A.projForm JJ β a ξ = ξ ↔ ∀ x, a (nodeOf x) ≠ 0 → ∀ p, A.hatAntiGlue β a ξ x p = 0 := by
  constructor
  · intro h x hx p
    have hR := hs.four_le hx
    have key : ∀ y, a (nodeOf y) ≠ 0 → ∀ q : ℝ × ℝ, 0 ≤ q.1 →
        A.formFormula β a ξ y q = A.formVal ξ y q := fun y hy q hq => by
      rw [← formVal_projForm (JJ := JJ) hD hs hβ hy hq, h]
    have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
    refine antiVal_eq_zero hβ (fun hb => key x hx p ?_) fun hb => ?_
    · by_contra hc
      exact hb (Neck.βa_one hβ (by linarith))
    · have h1 := key _ hx' (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) (by
        by_contra hc
        exact hb (Neck.βa_zero hβ (by simp only at hc; linarith)))
      simp only [formFormula, hatFormula, lenAt_partner, nodeOf_partner, partner_partner] at h1
      have h2 : neckFormula β (lenAt a x) (glTwist (a (nodeOf x))) 0
          (fun q => -A.formVal ξ (partner x) q) (A.formVal ξ x)
          (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) =
          -neckFormula β (lenAt a x) (glTwist (a (nodeOf x))) 0 (A.formVal ξ (partner x))
            (fun q => -A.formVal ξ x q) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) := by
        simp only [neckFormula]; module
      rw [h2, h1]
  · intro h
    funext z
    by_cases hz : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (lenAt a x / 2 - 1) ∧ z ≠ x.1
    · obtain ⟨x, hx, hz, hzx⟩ := hz
      have hR := hs.four_le hx
      have hz0 : z ∈ A.deep x 0 := deep_mono (by linarith) hz
      have hn : z ∉ nodalPts X := fun hn => hzx (congrArg Subtype.val
        (hA.eq_of_mem (self_mem_deep ⟨z, hn⟩ 0) hz0))
      obtain ⟨-, hp, -⟩ := polar_of_mem_deep hz0 hzx
      refine eq_of_nval hz0.1 hzx (isAnti_projForm (hξ.anti z hn)) (hξ.anti z hn) ?_
      rw [nval_eq hz0 hzx, nval_eq hz0 hzx, formVal_projForm hD hs hβ hx hp]
      have h2 := neckFormula_sub (β := β) (R := lenAt a x) (ϑ := glTwist (a (nodeOf x)))
        (M := (0 : E)) (Gx := A.formVal ξ x) (Gy := fun q => -A.formVal ξ (partner x) q)
        (logE (A.neck x z))
      have h3 : antiVal β (lenAt a x) (glTwist (a (nodeOf x))) 0 (A.formVal ξ x)
        (fun q => -A.formVal ξ (partner x) q) (logE (A.neck x z)) = 0 := h x hx _
      rw [h3, smul_zero] at h2
      exact sub_eq_zero.1 h2
    · exact dif_neg hz

end Small

end HolAtlas

end GWMemoir.General
