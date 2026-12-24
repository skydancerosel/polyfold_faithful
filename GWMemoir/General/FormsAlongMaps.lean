import GWMemoir.General.SobolevMultipliers

/-!
# `(0,1)`-forms along maps of finite regularity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 6–8) and §3.6
(pp. 92–94).  The fibre of `W` over a stable map `(S, j, M, D, w)` of class `(3, δ₀)` consists of the
complex anti-linear forms `ξ(z) : (T_zS, j) → (T_{w(z)}Q, J(w(z)))` of class `(2, δ₀)`.  The map `w` is
of class `(3, δ₀)` only; the classes `(k, δ)` of forms along maps of class `H^m`, `m ≥ 3`, are
defined for `2 ≤ k ≤ m`.

The complex structure along `w` is a family `K(z)` of complex structures of `T_{w(z)}Q`; the main case
is `K = J ∘ w`.  Maps and structures of class `(m, ρ)`, for any weight `ρ ≥ 0`, are of class `(m, 0)`,
which is what is needed.

## Main definitions and results

* `IsComplexAlong m w K`: `w` and `K` are of class `m`; `IsComplexAlong.of`: for `K = J ∘ w`;
  `IsComplexAlong.ofSmooth`: for smooth `w` and `K`.
* `IsAntiAlong K ξ y`: `ξ` is complex anti-linear at `y`.
* **`IsComplexAlong.formReg_all`**, **`IsComplexAlong.formEnd_all`**: the classes `H^k_loc` and
  `(k, δ)` do not depend on the charts.
* **`formsAlong`**: the vector space of the `(0,1)`-forms of class `(k, δ)` along `w`.
* `IsBundleMap m w w' T`: a family of linear maps `T(z) : T_{w(z)}Q → T_{w'(z)}Q` of class `m`;
  **`formClass_bundleMap`**: `ξ ↦ T ∘ ξ` preserves the classes; **`bundleMapEquiv`**: for invertible
  complex linear `T` it is a linear bijection of the spaces of forms.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {X : NodalSurface n} {w w' : X.S → Q} {k m : ℕ} {δ : ℝ}

/-! ## 1. Complex structures along a map -/

/-- **A complex structure `K` along a map `w`**, both of class `m`. -/
structure IsComplexAlong (m : ℕ) (w : X.S → Q) (K : X.S → E →L[ℝ] E) : Prop where
  three_le : 3 ≤ m
  map : MapClass (E := E) m 0 w
  sq : ∀ y v, K y (K y v) = -v
  cls : ∀ y, ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, w y ∈ ψ.source →
    PtClass m 0 (fieldRead w K ψ) y

/-- `ξ` is complex anti-linear at `y`: `ξ ∘ j = -K ∘ ξ`. -/
def IsAntiAlong (K : X.S → E →L[ℝ] E) (ξ : Form E X) (y : X.S) : Prop :=
  ∀ v, ξ y (X.j.J y v) = -(K y (ξ y v))

variable {K K' : X.S → E →L[ℝ] E} {ξ ξ' : Form E X} {y : X.S}

lemma eventually_antiAlong (hξ : ∀ y ∉ nodalPts X, IsAntiAlong K ξ y) (hy : y ∉ nodalPts X) :
    ∀ᶠ z in 𝓝 y, IsAntiAlong K ξ z := (eventually_off hy).mono hξ

lemma eventually_antiAlong_node (hξ : ∀ y ∉ nodalPts X, IsAntiAlong K ξ y) (y : X.S) :
    ∀ᶠ z in 𝓝[≠] y, IsAntiAlong K ξ z := (eventually_off_node y).mono hξ

lemma fieldRead_rd {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : w y ∈ ψ.source) (v : E) :
    fieldRead w K ψ y (rd ψ (w y) v) = rd ψ (w y) (K y v) := by
  change rd ψ (w y) (K y (rdInv ψ (w y) (rd ψ (w y) v))) = _
  rw [rdInv_rd hψ hy]

/-- **An anti-linear form is determined by its value on one tangent vector.** -/
theorem IsAntiAlong.apply {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {z : ℂ}
    (hz : z ∈ κ.target) (h : IsAntiAlong K ξ (κ.symm z)) (c d : ℂ) :
    ξ (κ.symm z) (Dsymm κ z (c * d)) = cmat c (K (κ.symm z)) (ξ (κ.symm z) (Dsymm κ z d)) := by
  have e : c * d = c.re • d + c.im • (Complex.I * d) := by
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [Complex.real_smul]; ring
  rw [e, map_add, map_smul, map_smul, hκ.Dsymm_I hz, map_add, map_smul, map_smul, h, cmat_apply,
    smul_neg, sub_eq_add_neg]

/-- The class of a function of a map of class `m`. -/
lemma ptClass_comp_map {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (hm : 3 ≤ m)
    (hw : MapClass (E := E) m 0 w) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : w y ∈ ψ.source) {F : E → V}
    {U : Set Q} (hU : U ∈ 𝓝 (w y)) (hF : ∀ a ∈ ψ.target, ψ.symm a ∈ U → ContDiffAt ℝ ∞ F a) :
    PtClass m 0 (fun z => F (ψ (w z))) y := by
  refine (hw.read hm hψ hy).comp hm ?_
  have ht := ψ.map_source hy
  filter_upwards [ψ.open_target.mem_nhds ht, (ψ.continuousAt_symm ht).preimage_mem_nhds
    (by rwa [ψ.left_inv hy])] with a ha ha'
  exact hF a ha ha'

lemma ptClass_chg (hm : 3 ≤ m) (hw : MapClass (E := E) m 0 w) {ψ ψ' : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : w y ∈ ψ.source) (hy' : w y ∈ ψ'.source) :
    PtClass m 0 (fun z => chg ψ ψ' (ψ (w z))) y :=
  ptClass_comp_map hm hw hψ hy (ψ'.open_source.mem_nhds hy')
    fun _ ha ha' => contDiffAt_chg hψ hψ' ha ha'

/-- **The structure `J ∘ w`** of an almost complex structure on `Q`. -/
theorem IsComplexAlong.of (J : AlmostComplexStructure E Q) (hm : 3 ≤ m)
    (hw : MapClass (E := E) m 0 w) : IsComplexAlong m w fun y => J.J (w y) where
  three_le := hm
  map := hw
  sq y v := by
    have := congrArg (fun L : E →L[ℝ] E => L v) (J.sq (w y))
    simpa using this
  cls y ψ hψ hy := by
    refine (ptClass_comp_map hm hw hψ hy (F := readJ J ψ) univ_mem
      fun _ ha _ => contDiffAt_readJ (J := J) hψ ha).congr ?_
    filter_upwards [eventually_source hw.continuous hy] with z hz
    rw [fieldRead, readJ, ψ.left_inv hz]; rfl

/-- Smooth structures along smooth maps. -/
theorem IsComplexAlong.ofSmooth (JJ : ComplexAlong (E := E) w) (hm : 3 ≤ m)
    (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w) : IsComplexAlong m w JJ.J where
  three_le := hm
  map := MapClass.of_contMDiff hw hm le_rfl (by positivity)
  sq := JJ.sq
  cls y ψ hψ hy := PtClass.of_smooth hm le_rfl (by positivity)
    (JJ.smoothNear_mat hw.continuous hψ hy)

/-! ## 2. Independence of the charts -/

section Charts

variable (hK : IsComplexAlong m w K) (hk : 2 ≤ k) (hkm : k ≤ m)

lemma formRead_change_along {κ κ' : OpenPartialHomeomorph X.S ℂ} {ψ ψ' : OpenPartialHomeomorph Q E}
    (hκ : P1soHolChart X κ) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : y ∈ κ.source)
    (hwy : w y ∈ ψ.source) (hwy' : w y ∈ ψ'.source) (h : IsAntiAlong K ξ y) :
    formRead w κ' ψ' ξ y = (chg ψ ψ' (ψ (w y))).comp (cmat (holFactor κ κ' y) (fieldRead w K ψ y))
      (formRead w κ ψ ξ y) := by
  have h0 := κ.left_inv hy
  have h1 := IsAntiAlong.apply (K := K) (ξ := ξ) hκ (κ.map_source hy) (by rwa [h0])
    (holFactor κ κ' y) 1
  rw [h0, mul_one] at h1
  rw [formRead, dsymm_change hκ hy, h1, rd_trans hψ hψ' hwy hwy', ContinuousLinearMap.comp_apply]
  congr 1
  rw [cmat_apply, cmat_apply, map_sub, map_smul, map_smul, formRead, fieldRead_rd hψ hwy]

include hK hk hkm in
/-- **The class `H^k_loc` of a form does not depend on the charts.** -/
theorem IsComplexAlong.formReg_all (hyn : y ∉ nodalPts X) (hξ : ∀ᶠ z in 𝓝 y, IsAntiAlong K ξ z)
    (h : FormReg w k ξ y) {κ' : OpenPartialHomeomorph X.S ℂ} (hκ' : P1soHolChart X κ')
    (hyκ' : y ∈ κ'.source) {ψ' : OpenPartialHomeomorph Q E}
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy' : w y ∈ ψ'.source) :
    SobInvHloc k (formRead w κ' ψ' ξ) y := by
  obtain ⟨κ, hκ, hyκ, ψ, hψ, hy, h⟩ := h
  have hm := hK.three_le
  have h1 : PtClass m 0 (fun z => (chg ψ ψ' (ψ (w z))).comp
      (cmat (holFactor κ κ' z) (fieldRead w K ψ z))) y := by
    have h2 : PtClass m 0 (holFactor κ κ') y :=
      PtClass.of_smooth hm le_rfl (by positivity) (smoothNear_holFactor hκ hκ' hyκ hyκ')
    refine ((ptClass_chg hm hK.map hψ hψ' hy hy').pair (h2.pair (hK.cls y ψ hψ hy))).comp hm
      (T := fun q : (E →L[ℝ] E) × (ℂ × (E →L[ℝ] E)) => q.1.comp (cmat q.2.1 q.2.2))
      (Eventually.of_forall fun q => ?_)
    exact contDiffAt_fst.clm_comp ((contDiff_cmat.comp contDiff_snd).contDiffAt)
  refine sobInvHloc_congr (sobInvHloc_clm_apply hm hk hkm (h1.off hyn) h) ?_
  filter_upwards [eventually_source hK.map.continuous hy, eventually_source hK.map.continuous hy',
    κ.open_source.mem_nhds hyκ, hξ] with z hz hz' hzκ hzξ
  exact (formRead_change_along hκ hψ hψ' hzκ hz hz' hzξ).symm

include hK hk hkm in
/-- **The class `(k, δ)` at a nodal point does not depend on the charts.** -/
theorem IsComplexAlong.formEnd_all {x : X.S} (hxn : x ∈ nodalPts X)
    (hξ : ∀ᶠ z in 𝓝[≠] x, IsAntiAlong K ξ z) (h : FormEnd w k δ ξ x)
    {κ' : OpenPartialHomeomorph X.S ℂ} (hκ' : P1soHolChart X κ') (hx' : x ∈ κ'.source)
    (h0' : κ' x = 0) {ψ' : OpenPartialHomeomorph Q E}
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy' : w x ∈ ψ'.source) :
    P1WiEnd k δ (polarRead w κ' ψ' ξ) := by
  obtain ⟨κ, hκ, hx, h0, ψ, hψ, hy, h⟩ := h
  have hm := hK.three_le
  have hwc := hK.map.continuous
  -- the chart of `Q`
  have h1 := EndClass.clm_apply_end hm hk hkm
    ((ptClass_chg hm hK.map hψ hψ' hy hy').node_read hxn hκ hx h0) h
  obtain ⟨s₁, hs₁⟩ := eventually_polar_near (P := fun z => w z ∈ ψ.source ∧ w z ∈ ψ'.source) hx h0
    (((eventually_source hwc hy).and (eventually_source hwc hy')).filter_mono nhdsWithin_le_nhds)
  have h4 : P1WiEnd k δ (polarRead w κ ψ' ξ) := h1.congr (s₁ := s₁) fun p hp =>
    (rd_trans hψ hψ' (hs₁ p hp).2.1 (hs₁ p hp).2.2 _).symm
  -- the holomorphic chart
  obtain ⟨ha, hψ0, hd⟩ := g1yd_chg (isHolChart_of hκ hx h0) (isHolChart_of hκ' hx' h0')
  obtain ⟨c, hc, hcz⟩ := exists_polar_factor hκ hx h0 hκ' hx' h0'
  obtain ⟨s₂, hs₂⟩ := eventually_polar hcz
  have h5 : P1WiEnd k δ fun p => rd ψ' (w (κ'.symm (expPolar p))) (ξ (κ'.symm (expPolar p))
      (Dsymm κ (κ (κ'.symm (expPolar p))) (-2 * π * κ (κ'.symm (expPolar p))))) := by
    refine p1wi_end_transfer h4 ha hψ0 hd (s₂ := s₂) fun p q hp hq => ?_
    rw [polarRead, paramRead, dPolar, hq, κ.left_inv (hs₂ p hp).2.1]
  have hsm : EndClass m 0 (fun p => cmat (c (expPolar p)) (fieldRead w K ψ' (κ'.symm (expPolar p))))
      (cmat (c 0) (fieldRead w K ψ' x)) := by
    have h6 : EndClass m 0 (fun p => c (expPolar p)) (c 0) :=
      EndClass.of_smooth le_rfl (by positivity) hc
    exact (h6.pair ((hK.cls x ψ' hψ' hy').node_read hxn hκ' hx' h0')).comp hm
      (T := fun q : ℂ × (E →L[ℝ] E) => cmat q.1 q.2)
      (Eventually.of_forall fun _ => contDiff_cmat.contDiffAt)
  obtain ⟨s₃, hs₃⟩ := eventually_polar_near (P := fun z => IsAntiAlong K ξ z ∧ w z ∈ ψ'.source) hx'
    h0' (hξ.and ((eventually_source hwc hy').filter_mono nhdsWithin_le_nhds))
  refine (hsm.clm_apply_end hm hk hkm h5).congr (s₁ := max s₂ s₃) fun p hp => ?_
  obtain ⟨k1, k2, k3⟩ := hs₂ p ((le_max_left _ _).trans hp)
  obtain ⟨-, k4, k5⟩ := hs₃ p ((le_max_right _ _).trans hp)
  set y := κ'.symm (expPolar p)
  have h9 := IsAntiAlong.apply (K := K) (ξ := ξ) hκ (κ.map_source k2)
    (by rwa [κ.left_inv k2]) (c (expPolar p)) (-2 * π * κ y)
  rw [κ.left_inv k2] at h9
  change _ = rd ψ' (w y) (ξ y (Dsymm κ' (expPolar p) (-2 * π * expPolar p)))
  rw [k3, h9, cmat_apply, cmat_apply, map_sub, map_smul, map_smul, fieldRead_rd hψ' k5]

/-! ## 3. The spaces of forms -/

include hK hk hkm in
lemma FormClassAt.add_along (hξ' : ∀ y ∉ nodalPts X, IsAntiAlong K ξ' y)
    (h : FormClassAt w k δ ξ y) (h' : FormClassAt w k δ ξ' y) :
    FormClassAt w k δ (ξ + ξ') y := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨κ, hκ, hyκ, ψ, hψ, hyψ, h1⟩ := h.1 hy
    exact ⟨κ, hκ, hyκ, ψ, hψ, hyψ, sobInvHloc_congr
      (LocClass.add h1 (hK.formReg_all hk hkm hy (eventually_antiAlong hξ' hy) (h'.1 hy) hκ hyκ hψ
        hyψ)) (Eventually.of_forall fun z => (formRead_add κ ψ ξ ξ' z).symm)⟩
  · obtain ⟨κ, hκ, hyκ, h0, ψ, hψ, hyψ, h1⟩ := h.2 hy
    exact ⟨κ, hκ, hyκ, h0, ψ, hψ, hyψ, (P1WiEnd.add h1
      (hK.formEnd_all hk hkm hy (eventually_antiAlong_node hξ' y) (h'.2 hy) hκ hyκ h0 hψ
        hyψ)).congr (s₁ := 0) fun p _ => (paramRead_add κ ψ _ _ ξ ξ' p).symm⟩

/-- **The space of the `(0,1)`-forms of class `(k, δ)` along `w`**: the forms which are complex
anti-linear off the nodal points and of class `H^k_loc` there, and of class `(k, δ)` at the nodal
points; at a nodal point, where the memoir does not define `ξ`, the value is `0`. -/
def formsAlong (hδ : 0 ≤ δ) : Submodule ℝ (Form E X) where
  carrier := {ξ | (∀ y ∉ nodalPts X, IsAntiAlong K ξ y) ∧ (∀ y ∈ nodalPts X, ξ y = 0) ∧
    FormClass w k δ ξ}
  zero_mem' := ⟨fun y _ v => by simp, fun _ _ => rfl, FormClass.zero hδ⟩
  add_mem' {ξ ξ'} h h' := ⟨fun y hy v => by
      change ξ y _ + ξ' y _ = -(K y (ξ y v + ξ' y v))
      rw [h.1 y hy, h'.1 y hy, map_add]; abel,
    fun y hy => by change ξ y + ξ' y = 0; rw [h.2.1 y hy, h'.2.1 y hy, add_zero],
    formClass_iff_forall.2 fun y => FormClassAt.add_along hK hk hkm h'.1
      (formClass_iff_forall.1 h.2.2 y) (formClass_iff_forall.1 h'.2.2 y)⟩
  smul_mem' c ξ h := ⟨fun y hy v => by
      change c • ξ y _ = -(K y (c • ξ y v))
      rw [h.1 y hy, map_smul, smul_neg],
    fun y hy => by change c • ξ y = 0; rw [h.2.1 y hy, smul_zero],
    formClass_iff_forall.2 fun y => (formClass_iff_forall.1 h.2.2 y).smul c⟩

lemma mem_formsAlong {hδ : 0 ≤ δ} : ξ ∈ formsAlong hK hk hkm hδ ↔
    (∀ y ∉ nodalPts X, IsAntiAlong K ξ y) ∧ (∀ y ∈ nodalPts X, ξ y = 0) ∧ FormClass w k δ ξ :=
  Iff.rfl

end Charts

/-! ## 4. Bundle maps -/

/-- **A family `T(z) : T_{w(z)}Q → T_{w'(z)}Q` of linear maps of class `m`**, read in charts of `Q`. -/
def IsBundleMap (m : ℕ) (w w' : X.S → Q) (T : X.S → E →L[ℝ] E) : Prop :=
  ∀ y, ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, ∃ ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q,
    w y ∈ ψ.source ∧ w' y ∈ ψ'.source ∧
      PtClass m 0 (fun z => (rd ψ' (w' z)).comp ((T z).comp (rdInv ψ (w z)))) y

/-- The form `T ∘ ξ`. -/
def compForm (T : X.S → E →L[ℝ] E) : Form E X →ₗ[ℝ] Form E X where
  toFun ξ y := (T y).comp (ξ y)
  map_add' _ _ := by funext y; ext v; simp
  map_smul' _ _ := by funext y; ext v; simp

lemma compForm_apply (T : X.S → E →L[ℝ] E) (ξ : Form E X) (y : X.S) (v : E2) :
    compForm T ξ y v = T y (ξ y v) := rfl

section BundleMap

variable (hK : IsComplexAlong m w K) (hK' : IsComplexAlong m w' K') (hk : 2 ≤ k) (hkm : k ≤ m)
  {T T' : X.S → E →L[ℝ] E}

include hK hk hkm in
/-- **`ξ ↦ T ∘ ξ` preserves the classes.** -/
theorem formClass_bundleMap (hT : IsBundleMap m w w' T) (hξ : ∀ y ∉ nodalPts X, IsAntiAlong K ξ y)
    (h : FormClass w k δ ξ) : FormClass w' k δ (compForm T ξ) := by
  have hm := hK.three_le
  refine formClass_iff_forall.2 fun y => ?_
  obtain ⟨ψ, hψ, ψ', hψ', hs, hs', hT⟩ := hT y
  have e : ∀ {z : X.S}, w z ∈ ψ.source → ∀ v, (rd ψ' (w' z)).comp ((T z).comp (rdInv ψ (w z)))
      (rd ψ (w z) v) = rd ψ' (w' z) (T z v) := fun {z} hz v => by
    simp only [ContinuousLinearMap.comp_apply]
    rw [rdInv_rd hψ hz]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨κ, hκ, hyκ, -⟩ := p1so_exists_holChart X y
    refine ⟨κ, hκ, hyκ, ψ', hψ', hs', sobInvHloc_congr (sobInvHloc_clm_apply hm hk hkm (hT.off hy)
      (hK.formReg_all hk hkm hy (eventually_antiAlong hξ hy) (h.1 y hy) hκ hyκ hψ hs)) ?_⟩
    filter_upwards [eventually_source hK.map.continuous hs] with z hz
    exact e hz _
  · obtain ⟨κ, hκ, hyκ, h0⟩ := p1so_exists_holChart X y
    obtain ⟨s₁, hs₁⟩ := eventually_polar_near (P := fun z => w z ∈ ψ.source) hyκ h0
      ((eventually_source hK.map.continuous hs).filter_mono nhdsWithin_le_nhds)
    refine ⟨κ, hκ, hyκ, h0, ψ', hψ', hs', (EndClass.clm_apply_end hm hk hkm
      (hT.node_read hy hκ hyκ h0) (hK.formEnd_all hk hkm hy (eventually_antiAlong_node hξ y)
        (h.2 y hy) hκ hyκ h0 hψ hs)).congr (s₁ := s₁) fun p hp => ?_⟩
    exact e (hs₁ p hp).2 _

include hK hk hkm in
theorem compForm_mem {hδ : 0 ≤ δ} (hT : IsBundleMap m w w' T)
    (hTK : ∀ y ∉ nodalPts X, ∀ v, T y (K y v) = K' y (T y v)) (h : ξ ∈ formsAlong hK hk hkm hδ) :
    compForm T ξ ∈ formsAlong hK' hk hkm hδ :=
  ⟨fun y hy v => by rw [compForm_apply, compForm_apply, h.1 y hy, map_neg, hTK y hy],
    fun y hy => by
      change (T y).comp (ξ y) = 0; rw [h.2.1 y hy, ContinuousLinearMap.comp_zero],
    formClass_bundleMap hK hk hkm hT h.1 h.2.2⟩

/-- **The composition with an invertible complex linear bundle map** as a linear bijection of the
spaces of `(0,1)`-forms of class `(k, δ)`. -/
def bundleMapEquiv (hδ : 0 ≤ δ) (hT : IsBundleMap m w w' T) (hT' : IsBundleMap m w' w T')
    (hTK : ∀ y v, T y (K y v) = K' y (T y v)) (h1 : ∀ y v, T' y (T y v) = v)
    (h2 : ∀ y v, T y (T' y v) = v) :
    formsAlong hK hk hkm hδ ≃ₗ[ℝ] formsAlong hK' hk hkm hδ where
  toFun ξ := ⟨compForm T ξ.1, compForm_mem hK hK' hk hkm hT (fun y _ => hTK y) ξ.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun ξ := ⟨compForm T' ξ.1, compForm_mem hK' hK hk hkm hT' (fun y _ v => by
    rw [← h1 y (K y (T' y v)), hTK, h2]) ξ.2⟩
  left_inv ξ := Subtype.ext (by funext y; ext v; rw [compForm_apply, compForm_apply, h1])
  right_inv ξ := Subtype.ext (by funext y; ext v; rw [compForm_apply, compForm_apply, h2])

end BundleMap

end GWMemoir.General
