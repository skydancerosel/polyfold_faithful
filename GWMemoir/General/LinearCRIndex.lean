import GWMemoir.General.LinearCRLinearization

/-!
# The index of the linearized operator depends only on the complex bundle

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 and Theorem 4.6:
the Fredholm index is a topological number.  Here: the index of an operator of Cauchy–Riemann type
along `u : S → Q` depends only on the isomorphism class of the complex vector bundle
`(u^*TQ, 𝒥) → S` with its identifications at the nodal pairs.

* `BundleIso 𝒥 𝒥'`: smooth complex linear isomorphisms `T_{u(y)}Q → T_{u'(y)}Q'`, equal at the points
  of a nodal pair; `BundleIso.refl`, `BundleIso.symm`, `BundleIso.trans`.
* `CROperator.ofLocal`: operators of Cauchy–Riemann type from local formulas.
* **`BundleIso.transport`**: `T⁻¹ ∘ D' ∘ T` is of Cauchy–Riemann type.
* **`BundleIso.index_eq`**: the indices along `u` and along `u'` agree; in particular
  (`CROperator.index_atlas`) the index does not depend on the atlas.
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
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']
  {Q'' : Type} [TopologicalSpace Q''] [ChartedSpace E Q''] [IsManifold 𝓘(ℝ, E) ∞ Q'']
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {u' : X.S → Q'} {u'' : X.S → Q''}

/-! ## 1. Operators from local formulas -/

section Local

variable {JJ : ComplexAlong (E := E) u}

/-- Near a point the only possible nodal point is the point itself. -/
lemma eventually_nodal_eq (y : X.S) : ∀ᶠ z in 𝓝 y, z ∈ nodalPts X → z = y := by
  filter_upwards [((finite_nodalPts X).subset (sdiff_subset (t := {y}))).isClosed.isOpen_compl.mem_nhds
    (fun h => h.2 rfl)] with z hz h
  by_contra hne; exact hz ⟨h, hne⟩

/-- **An operator of Cauchy–Riemann type from local formulas.** -/
def CROperator.ofLocal (D : Section E X → Form E X)
    (anti : ∀ η, ∀ y ∉ nodalPts X, JJ.IsAnti (D η) y) (node : ∀ η, ∀ y ∈ nodalPts X, D η y = 0)
    (loc : ∀ κ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X κ →
      ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, ∀ y₀ ∈ κ.source, u y₀ ∈ ψ.source →
        ∃ B : X.S → E →L[ℝ] E, SmoothNear B y₀ ∧ ∀ᶠ y in 𝓝 y₀, ∀ η, y ∉ nodalPts X →
          DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) →
          formRead u κ ψ (D η) y =
            (1 / 2 : ℝ) • (fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) 1 +
              JJ.mat ψ y (fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) Complex.I)) +
            B y (secRead u ψ η y)) : CROperator JJ where
  toFun := D
  anti := anti
  node := node
  formula κ hκ ψ hψ himg := by
    classical
    choose B hB hD using fun y₀ : κ.source => loc κ hκ ψ hψ y₀.1 y₀.2 (himg y₀.1 y₀.2)
    let B' : X.S → E →L[ℝ] E := fun y => if hy : y ∈ κ.source then B ⟨y, hy⟩ y else 0
    have hB' : ∀ y (hy : y ∈ κ.source), B' y = B ⟨y, hy⟩ y := fun y hy => dif_pos hy
    -- the local terms agree
    have key : ∀ y₀ (hy₀ : y₀ ∈ κ.source), B' =ᶠ[𝓝 y₀] B ⟨y₀, hy₀⟩ := fun y₀ hy₀ => by
      filter_upwards [κ.open_source.mem_nhds hy₀, hD ⟨y₀, hy₀⟩, eventually_nodal_eq y₀]
        with z hz h1 h2
      rw [hB' z hz]
      by_cases hzn : z ∈ nodalPts X
      · obtain rfl := h2 hzn; rfl
      ext v
      let η : Section E X := fun y => rdInv ψ (u y) v
      have h3 : (fun w => secRead u ψ η (κ.symm w)) =ᶠ[𝓝 (κ z)] fun _ => v := by
        filter_upwards [κ.open_target.mem_nhds (κ.map_source hz)] with w hw
        exact rd_rdInv hψ (himg _ (κ.map_target hw)) v
      have h4 : DifferentiableAt ℝ (fun w => secRead u ψ η (κ.symm w)) (κ z) :=
        (differentiableAt_const v).congr_of_eventuallyEq h3
      have h5 := (hD ⟨z, hz⟩).self_of_nhds η hzn h4
      have h6 := h1 η hzn h4
      have h7 : secRead u ψ η z = v := rd_rdInv hψ (himg z hz) v
      rw [h7] at h5 h6
      exact add_left_cancel (h5.symm.trans h6)
    refine ⟨B', fun y hy => ?_, fun η y hy hyn hη => ?_⟩
    · filter_upwards [hB ⟨y, hy⟩, eventually_eventually_nhds.2 (key y hy)] with z h1 h2
      exact h1.congr_of_eventuallyEq h2
    · rw [hB' y hy]; exact (hD ⟨y, hy⟩).self_of_nhds η hyn hη

/-- Restrictions of holomorphic coordinates. -/
lemma isHol_restrOpen {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) (S : Set X.S)
    (hS : IsOpen S) : P1soHolChart X (κ.restrOpen S hS) := by
  have hs : ∀ y ∈ (κ.restrOpen S hS).source, y ∈ κ.source := fun y hy => by
    rw [OpenPartialHomeomorph.restrOpen_source] at hy; exact hy.1
  have ht : ∀ z ∈ (κ.restrOpen S hS).target, z ∈ κ.target := fun z hz => by
    have h1 := (κ.restrOpen S hS).map_target hz
    have h2 := (κ.restrOpen S hS).right_inv hz
    rw [← h2]; exact κ.map_source (hs _ h1)
  exact ⟨fun y hy => hκ.smooth y (hs y hy), fun z hz => hκ.smooth_symm z (ht z hz),
    fun y hy v => hκ.holo y (hs y hy) v⟩

end Local

/-! ## 2. Isomorphisms of complex bundles -/

/-- The reading of a family of linear maps `T_{u(y)}Q → T_{u'(y)}Q'` in charts. -/
def homRead {S : Type} (u : S → Q) (u' : S → Q') (T : S → E →L[ℝ] E) (ψ : OpenPartialHomeomorph Q E)
    (ψ' : OpenPartialHomeomorph Q' E) (y : S) : E →L[ℝ] E :=
  (rd ψ' (u' y)).comp ((T y).comp (rdInv ψ (u y)))

lemma homRead_apply {S : Type} {u : S → Q} {u' : S → Q'} {T : S → E →L[ℝ] E} {ψ : OpenPartialHomeomorph Q E}
    {ψ' : OpenPartialHomeomorph Q' E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : S}
    (hy : u y ∈ ψ.source) (v : E) :
    homRead u u' T ψ ψ' y (rd ψ (u y) v) = rd ψ' (u' y) (T y v) := by
  change rd ψ' (u' y) (T y (rdInv ψ (u y) (rd ψ (u y) v))) = _
  rw [rdInv_rd hψ hy]

lemma homRead_comp {S : Type} {u : S → Q} {u' : S → Q'} {u'' : S → Q''}
    {T : S → E →L[ℝ] E} {T' : S → E →L[ℝ] E} {ψ : OpenPartialHomeomorph Q E}
    {ψ' : OpenPartialHomeomorph Q' E} {ψ'' : OpenPartialHomeomorph Q'' E}
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q') {y : S} (hy : u' y ∈ ψ'.source) :
    homRead u u'' (fun y => (T' y).comp (T y)) ψ ψ'' y =
      (homRead u' u'' T' ψ' ψ'' y).comp (homRead u u' T ψ ψ' y) := by
  ext v
  change _ = homRead u' u'' T' ψ' ψ'' y (rd ψ' (u' y) (T y (rdInv ψ (u y) v)))
  rw [homRead_apply hψ' hy]; rfl

/-- **An isomorphism of the complex bundles** `(u^*TQ, 𝒥)` and `(u'^*TQ', 𝒥')` over the nodal
surface. -/
structure BundleIso (JJ : ComplexAlong (E := E) u) (JJ' : ComplexAlong (E := E) u') where
  /-- The isomorphism. -/
  T : X.S → E →L[ℝ] E
  /-- The inverse. -/
  Ti : X.S → E →L[ℝ] E
  left_inv : ∀ y v, Ti y (T y v) = v
  right_inv : ∀ y v, T y (Ti y v) = v
  comm : ∀ y v, T y (JJ.J y v) = JJ'.J y (T y v)
  smooth : ∀ y, ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y ∈ ψ.source →
    ∀ ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q', u' y ∈ ψ'.source →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (homRead u u' T ψ ψ') y
  smooth_inv : ∀ y, ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y ∈ ψ.source →
    ∀ ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q', u' y ∈ ψ'.source →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (homRead u' u Ti ψ' ψ) y
  matching : ∀ x y, s(x, y) ∈ X.nodes → T x = T y

namespace BundleIso

variable {JJ : ComplexAlong (E := E) u} {JJ' : ComplexAlong (E := E) u'}
  {JJ'' : ComplexAlong (E := E) u''}

/-- The inverse isomorphism. -/
def symm (Φ : BundleIso JJ JJ') : BundleIso JJ' JJ where
  T := Φ.Ti
  Ti := Φ.T
  left_inv := Φ.right_inv
  right_inv := Φ.left_inv
  comm y v := by
    conv_lhs => rw [← Φ.right_inv y v, ← Φ.comm, Φ.left_inv]
  smooth y ψ hψ hy ψ' hψ' hy' := Φ.smooth_inv y ψ' hψ' hy' ψ hψ hy
  smooth_inv y ψ hψ hy ψ' hψ' hy' := Φ.smooth y ψ' hψ' hy' ψ hψ hy
  matching x y h := by
    ext v
    rw [← Φ.left_inv y (Φ.Ti x v), ← Φ.matching x y h, Φ.right_inv]

/-- Compositions. -/
def trans (hu' : Continuous u') (Φ : BundleIso JJ JJ') (Φ' : BundleIso JJ' JJ'') :
    BundleIso JJ JJ'' where
  T y := (Φ'.T y).comp (Φ.T y)
  Ti y := (Φ.Ti y).comp (Φ'.Ti y)
  left_inv y v := by
    change Φ.Ti y (Φ'.Ti y (Φ'.T y (Φ.T y v))) = v
    rw [Φ'.left_inv, Φ.left_inv]
  right_inv y v := by
    change Φ'.T y (Φ.T y (Φ.Ti y (Φ'.Ti y v))) = v
    rw [Φ.right_inv, Φ'.right_inv]
  comm y v := by
    change Φ'.T y (Φ.T y (JJ.J y v)) = JJ''.J y (Φ'.T y (Φ.T y v))
    rw [Φ.comm, Φ'.comm]
  smooth y ψ hψ hy ψ'' hψ'' hy'' := by
    have h0 : u' y ∈ (chartAt E (u' y)).source := mem_chart_source E _
    refine ((Φ'.smooth y _ (HolAtlas.chartAt_mem (u' y)) h0 ψ'' hψ'' hy'').clm_comp
      (Φ.smooth y ψ hψ hy _ (HolAtlas.chartAt_mem (u' y)) h0)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu' h0] with z hz
      using homRead_comp (HolAtlas.chartAt_mem (u' y)) hz
  smooth_inv y ψ hψ hy ψ'' hψ'' hy'' := by
    have h0 : u' y ∈ (chartAt E (u' y)).source := mem_chart_source E _
    refine ((Φ.smooth_inv y ψ hψ hy _ (HolAtlas.chartAt_mem (u' y)) h0).clm_comp
      (Φ'.smooth_inv y _ (HolAtlas.chartAt_mem (u' y)) h0 ψ'' hψ'' hy'')).congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu' h0] with z hz
      using homRead_comp (HolAtlas.chartAt_mem (u' y)) hz
  matching x y h := by rw [Φ.matching x y h, Φ'.matching x y h]

/-- The identity. -/
def refl (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (JJ : ComplexAlong (E := E) u) :
    BundleIso JJ JJ where
  T _ := ContinuousLinearMap.id ℝ E
  Ti _ := ContinuousLinearMap.id ℝ E
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  comm _ _ := rfl
  smooth y ψ hψ hy ψ' hψ' hy' := by
    refine (smoothNear_chg hu hψ hψ' hy hy').self_of_nhds.congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu.continuous hy, eventually_source hu.continuous hy']
      with z hz hz'
    ext v
    have h1 := rd_trans hψ hψ' hz hz' (rdInv ψ (u z) v)
    rw [rd_rdInv hψ hz] at h1; exact h1
  smooth_inv y ψ hψ hy ψ' hψ' hy' := by
    refine (smoothNear_chg hu hψ' hψ hy' hy).self_of_nhds.congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu.continuous hy, eventually_source hu.continuous hy']
      with z hz hz'
    ext v
    have h1 := rd_trans hψ' hψ hz' hz (rdInv ψ' (u z) v)
    rw [rd_rdInv hψ' hz'] at h1; exact h1
  matching _ _ _ := rfl

variable (Φ : BundleIso JJ JJ')

lemma smoothNear (hu : Continuous u) (hu' : Continuous u') {y : X.S}
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hy : u y ∈ ψ.source) {ψ' : OpenPartialHomeomorph Q' E}
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q') (hy' : u' y ∈ ψ'.source) :
    SmoothNear (homRead u u' Φ.T ψ ψ') y := by
  filter_upwards [eventually_source hu hy, eventually_source hu' hy'] with z hz hz'
    using Φ.smooth z ψ hψ hz ψ' hψ' hz'

/-! ## 3. The action on sections and forms -/

/-- `T η`. -/
def mapSec : Section E X →ₗ[ℝ] Section E X where
  toFun η y := Φ.T y (η y)
  map_add' η η' := funext fun y => map_add (Φ.T y) (η y : E) (η' y)
  map_smul' c η := funext fun y => map_smul (Φ.T y) c (η y : E)

/-- `T ∘ ξ`. -/
def mapForm : Form E X →ₗ[ℝ] Form E X where
  toFun ξ y := (Φ.T y).comp (ξ y)
  map_add' ξ ξ' := funext fun y => (Φ.T y).comp_add (ξ y) (ξ' y)
  map_smul' c ξ := funext fun y => (Φ.T y).comp_smul c (ξ y)

lemma mapSec_symm (η : Section E X) : Φ.symm.mapSec (Φ.mapSec η) = η :=
  funext fun y => Φ.left_inv y (η y)

lemma mapForm_symm (ξ : Form E X) : Φ.symm.mapForm (Φ.mapForm ξ) = ξ :=
  funext fun y => ContinuousLinearMap.ext fun v => Φ.left_inv y (ξ y v)

lemma secRead_mapSec {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {ψ' : OpenPartialHomeomorph Q' E} {y : X.S}
    (hy : u y ∈ ψ.source) (η : Section E X) :
    secRead u' ψ' (Φ.mapSec η) y = homRead u u' Φ.T ψ ψ' y (secRead u ψ η y) :=
  (homRead_apply hψ hy _).symm

lemma isMatching_mapSec {η : Section E X} (h : IsMatchingSection X η) :
    IsMatchingSection X (Φ.mapSec η) := fun x y hxy => by
  change Φ.T x (η x) = Φ.T y (η y)
  rw [Φ.matching x y hxy, h x y hxy]

/-- `T` preserves the classes of sections. -/
theorem secClass_mapSec (hu : Continuous u) (hu' : Continuous u') {k : ℕ} {δ : ℝ} (hk : 3 ≤ k)
    (hδ : 0 ≤ δ) (hδ' : δ < 2 * π) {η : Section E X} (h : SecClass k δ u η) :
    SecClass k δ u' (Φ.mapSec η) := fun y => by
  obtain ⟨ψ, h1, h2, h3⟩ := h y
  have h0 : u' y ∈ (chartAt E (u' y)).source := mem_chart_source E _
  refine ⟨chartAt E (u' y), HolAtlas.chartAt_mem _, h0, (PtClass.clm_apply hk
    (PtClass.of_smooth hk hδ hδ' (Φ.smoothNear hu hu' h1 h2 (HolAtlas.chartAt_mem (u' y)) h0))
    h3).congr ?_⟩
  filter_upwards [eventually_source hu h2] with z hz using (Φ.secRead_mapSec h1 hz η).symm

lemma anti_mapForm {ξ : Form E X} {y : X.S} (h : JJ.IsAnti ξ y) : JJ'.IsAnti (Φ.mapForm ξ) y :=
  fun v => by
    change Φ.T y (ξ y (X.j.J y v)) = -(JJ'.J y (Φ.T y (ξ y v)))
    rw [h v, map_neg, Φ.comm]

/-- `T` preserves the classes of forms. -/
theorem formClass_mapForm (hu : Continuous u) (hu' : Continuous u') {k : ℕ} {δ : ℝ}
    {ξ : Form E X} (h : FormClass u k δ ξ) : FormClass u' k δ (Φ.mapForm ξ) := by
  have key : ∀ {ψ : OpenPartialHomeomorph Q E}, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
      ∀ {z : X.S}, u z ∈ ψ.source → ∀ (ψ' : OpenPartialHomeomorph Q' E) (v : E2),
        homRead u u' Φ.T ψ ψ' z (rd ψ (u z) (ξ z v)) = rd ψ' (u' z) (Φ.mapForm ξ z v) :=
    fun hψ _ hz ψ' v => homRead_apply hψ hz _
  refine ⟨fun y hyn => ?_, fun x hxn => ?_⟩
  · obtain ⟨κ, h1, h2, ψ, h3, h4, h5⟩ := h.1 y hyn
    have h0 : u' y ∈ (chartAt E (u' y)).source := mem_chart_source E _
    refine ⟨κ, h1, h2, chartAt E (u' y), HolAtlas.chartAt_mem _, h0, sobInvHloc_congr
      (sobInvHloc_mul (Φ.smoothNear hu hu' h3 h4 (HolAtlas.chartAt_mem (u' y)) h0) h5) ?_⟩
    filter_upwards [eventually_source hu h4] with z hz using key h3 hz _ _
  · obtain ⟨κ, h1, h2, h2', ψ, h3, h4, h5⟩ := h.2 x hxn
    have h0 : u' x ∈ (chartAt E (u' x)).source := mem_chart_source E _
    have h6 := endClass_mul_surf h1 h2 h2'
      (Φ.smoothNear hu hu' h3 h4 (HolAtlas.chartAt_mem (u' x)) h0) h5
    obtain ⟨s₁, hs₁⟩ := eventually_polar_near (P := fun z => u z ∈ ψ.source) h2 h2'
      ((eventually_source hu h4).filter_mono nhdsWithin_le_nhds)
    exact ⟨κ, h1, h2, h2', chartAt E (u' x), HolAtlas.chartAt_mem _, h0,
      h6.congr (s₁ := s₁) fun p hp =>
      key h3 (hs₁ p hp).2 (chartAt E (u' x)) _⟩

/-! ## 4. The transported operator -/

/-- **`T⁻¹ ∘ D' ∘ T` is of Cauchy–Riemann type.** -/
def transport (hu : Continuous u) (hu' : Continuous u') (D' : CROperator JJ') : CROperator JJ :=
  CROperator.ofLocal (fun η => Φ.symm.mapForm (D'.toFun (Φ.mapSec η)))
    (fun η y hy => Φ.symm.anti_mapForm (D'.anti _ y hy))
    (fun η y hy => by
      change (Φ.Ti y).comp (D'.toFun (Φ.mapSec η) y) = 0
      rw [D'.node _ y hy, ContinuousLinearMap.comp_zero])
    fun κ hκ ψ hψ y₀ hy₀ huy₀ => by
      set ψ' := chartAt E (u' y₀)
      have hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q' := HolAtlas.chartAt_mem _
      have h0 : u' y₀ ∈ ψ'.source := mem_chart_source E _
      have hS : IsOpen (u' ⁻¹' ψ'.source) := ψ'.open_source.preimage hu'
      set κ' := κ.restrOpen _ hS
      have hκ' : P1soHolChart X κ' := isHol_restrOpen hκ _ hS
      have hsrc : κ'.source = κ.source ∩ u' ⁻¹' ψ'.source :=
        OpenPartialHomeomorph.restrOpen_source _ _ _
      obtain ⟨B', hB', hD'⟩ := D'.formula κ' hκ' ψ' hψ' fun y hy => by
        rw [hsrc] at hy; exact hy.2
      set H := homRead u u' Φ.T ψ ψ'
      set Hi := homRead u' u Φ.Ti ψ' ψ
      have hH : SmoothNear H y₀ := Φ.smoothNear hu hu' hψ huy₀ hψ' h0
      have hHi : SmoothNear Hi y₀ := Φ.symm.smoothNear hu' hu hψ' h0 hψ huy₀
      set dH : ℂ → X.S → E →L[ℝ] E := fun c y => fderiv ℝ (fun z => H (κ.symm z)) (κ y) c
      have hdH : ∀ c, SmoothNear (dH c) y₀ := fun c => by
        have h1 := (hH.read hκ hy₀).mono fun _ hz => hz.fderiv_right (m := ∞) (by simp)
        filter_upwards [κ.open_source.mem_nhds hy₀, (κ.continuousAt hy₀).eventually h1]
          with z hz h3
        exact ((h3.clm_apply contDiffAt_const).contMDiffAt).comp z (hκ.smooth z hz)
      have hy₀' : y₀ ∈ κ'.source := by rw [hsrc]; exact ⟨hy₀, h0⟩
      refine ⟨fun y => (Hi y).comp ((1 / 2 : ℝ) • (dH 1 y + (JJ'.mat ψ' y).comp (dH Complex.I y)) +
        (B' y).comp (H y)), ?_, ?_⟩
      · filter_upwards [hHi, hdH 1, hdH Complex.I, hB' y₀ hy₀', hH,
          JJ'.smoothNear_mat hu' hψ' h0] with z h1 h2 h3 h4 h5 h6
        have h7 : ContDiff ℝ ∞ fun L : E →L[ℝ] E => (1 / 2 : ℝ) • L := contDiff_const_smul _
        exact h1.clm_comp ((h7.contMDiff.contMDiffAt.comp z (h2.add (h6.clm_comp h3))).add
          (h4.clm_comp h5))
      · filter_upwards [κ'.open_source.mem_nhds hy₀', eventually_source hu huy₀, hH] with y hy huy hHy
        intro η hyn hη
        rw [hsrc] at hy
        have hκy : κ.symm (κ y) = y := κ.left_inv hy.1
        set F := fun z => secRead u ψ η (κ.symm z)
        have hHd : DifferentiableAt ℝ (fun z => H (κ.symm z)) (κ y) := by
          have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun z => H (κ.symm z)) (κ y) :=
            ContMDiffAt.comp (g := H) (κ y) (by rw [hκy]; exact hHy)
              (hκ.smooth_symm _ (κ.map_source hy.1))
          exact h1.contDiffAt.differentiableAt (by simp)
        have hev : (fun z => secRead u' ψ' (Φ.mapSec η) (κ.symm z)) =ᶠ[𝓝 (κ y)]
            fun z => H (κ.symm z) (F z) := by
          have h1 : ∀ᶠ z in 𝓝 (κ y), u (κ.symm z) ∈ ψ.source := by
            have h2 := κ.continuousAt_symm (κ.map_source hy.1)
            rw [ContinuousAt, hκy] at h2
            exact h2.eventually (eventually_source hu huy)
          filter_upwards [h1] with z hz using Φ.secRead_mapSec hψ hz η
        have hd' : DifferentiableAt ℝ (fun z => secRead u' ψ' (Φ.mapSec η) (κ.symm z)) (κ y) :=
          (hHd.clm_apply hη).congr_of_eventuallyEq hev
        have hFy : F (κ y) = secRead u ψ η y := by
          change secRead u ψ η (κ.symm (κ y)) = _; rw [hκy]
        have hder : ∀ c, fderiv ℝ (fun z => secRead u' ψ' (Φ.mapSec η) (κ.symm z)) (κ y) c =
            H y (fderiv ℝ F (κ y) c) + dH c y (secRead u ψ η y) := fun c => by
          rw [hev.fderiv_eq, fderiv_clm_apply hHd hη]
          simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
          rw [hκy, hFy]
        have hMH : ∀ v, JJ'.mat ψ' y (H y v) = H y (JJ.mat ψ y v) := fun v => by
          obtain ⟨w, rfl⟩ : ∃ w, rd ψ (u y) w = v := ⟨rdInv ψ (u y) v, rd_rdInv hψ huy v⟩
          rw [homRead_apply hψ huy, JJ.mat_rd hψ huy, homRead_apply hψ huy, JJ'.mat_rd hψ' hy.2,
            Φ.comm]
        have hHiH : ∀ v, Hi y (H y v) = v := fun v => by
          obtain ⟨w, rfl⟩ : ∃ w, rd ψ (u y) w = v := ⟨rdInv ψ (u y) v, rd_rdInv hψ huy v⟩
          rw [homRead_apply hψ huy, homRead_apply hψ' hy.2, Φ.left_inv]
        have h1 := hD' (Φ.mapSec η) y (by rw [hsrc]; exact hy) hyn hd'
        have h2 : formRead u κ ψ (Φ.symm.mapForm (D'.toFun (Φ.mapSec η))) y =
            Hi y (formRead u' κ' ψ' (D'.toFun (Φ.mapSec η)) y) :=
          (homRead_apply hψ' hy.2 _).symm
        rw [h2, h1]
        change Hi y ((1 / 2 : ℝ) • (fderiv ℝ (fun z => secRead u' ψ' (Φ.mapSec η) (κ.symm z))
          (κ y) 1 + JJ'.mat ψ' y (fderiv ℝ (fun z => secRead u' ψ' (Φ.mapSec η) (κ.symm z))
            (κ y) Complex.I)) + B' y (secRead u' ψ' (Φ.mapSec η) y)) = _
        rw [hder, hder, Φ.secRead_mapSec hψ huy, map_add (JJ'.mat ψ' y), hMH]
        simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul, hHiH]
        module

/-! ## 5. The index -/

variable {A : HolAtlas (E := E) X u} {A' : HolAtlas (E := E) X u'} {δ : ℕ → ℝ}
  (h : IsCentre A δ) (h' : IsCentre A' δ)

theorem exists_opSec : ∃ T : ScOperator h.sections h'.sections,
    ∀ v, h'.sec (T 0 v) = Φ.mapSec (h.sec v) :=
  h'.exists_opSections (Φ.mapSec ∘ₗ h.sec)
    (fun y => (Φ.T y).continuous.comp (h.continuous_sec y))
    (fun v => Φ.isMatching_mapSec (h.isMatching_sec v))
    fun n v => Φ.secClass_mapSec h.smooth.continuous h'.smooth.continuous (Nat.le_add_right 3 n)
      (h.nonneg n) (h.lt n) (h.secClass_toBase v)

theorem exists_opForm : ∃ T : ScOperator (h.forms JJ) (h'.forms JJ'),
    ∀ v, h'.form JJ' (T 0 v) = Φ.mapForm (h.form JJ v) := by
  have hc := fun n (v : h.forms JJ n) => Φ.formClass_mapForm h.smooth.continuous
    h'.smooth.continuous (h.formClass_toBase v)
  refine h'.exists_opForms (Φ.mapForm ∘ₗ h.form JJ) (fun y => ?_) (fun v => ?_) hc
  · exact continuous_const.clm_comp (h.continuous_form y)
  · refine ⟨fun y hy => Φ.anti_mapForm ((h.isForm_form v).anti y hy),
      fun y hy => ((hc 0 v).1 y hy).cont, fun y hy => ?_⟩
    change (Φ.T y).comp (h.form JJ v y) = 0
    rw [(h.isForm_form v).node y hy, ContinuousLinearMap.comp_zero]

/-- **The index depends only on the isomorphism class of the complex bundle `(u^*TQ, 𝒥)`** with its
identifications at the nodal pairs. -/
theorem index_eq (Φ : BundleIso JJ JJ') (D : CROperator JJ) (D' : CROperator JJ') : D.index h = D'.index h' := by
  have hu := h.smooth.continuous
  have hu' := h'.smooth.continuous
  rw [← D.index_eq (Φ.transport hu hu' D') h]
  set D₁ := Φ.transport hu hu' D'
  have hD₁ : ∀ η, D₁.toFun η = Φ.symm.mapForm (D'.toFun (Φ.mapSec η)) := fun η => rfl
  obtain ⟨S, hS⟩ := Φ.exists_opSec h h'
  obtain ⟨S', hS'⟩ := Φ.symm.exists_opSec h' h
  obtain ⟨R, hR⟩ := Φ.symm.exists_opForm h' h
  obtain ⟨R', hR'⟩ := Φ.exists_opForm h h'
  let eS : h.sections 0 ≃ₗ[ℝ] h'.sections 0 := LinearEquiv.ofLinearMap (S 0 : _ →ₗ[ℝ] _)
    (S' 0 : _ →ₗ[ℝ] _)
    (LinearMap.ext fun v => h'.sec_injective (by
      change h'.sec (S 0 (S' 0 v)) = h'.sec v
      rw [hS, hS']; exact Φ.symm.mapSec_symm _))
    (LinearMap.ext fun v => h.sec_injective (by
      change h.sec (S' 0 (S 0 v)) = h.sec v
      rw [hS', hS]; exact Φ.mapSec_symm _))
  let eF : h'.forms JJ' 0 ≃ₗ[ℝ] h.forms JJ 0 := LinearEquiv.ofLinearMap (R 0 : _ →ₗ[ℝ] _)
    (R' 0 : _ →ₗ[ℝ] _)
    (LinearMap.ext fun v => h.form_injective (by
      change h.form JJ (R 0 (R' 0 v)) = h.form JJ v
      rw [hR, hR']; exact Φ.mapForm_symm _))
    (LinearMap.ext fun v => h'.form_injective (by
      change h'.form JJ' (R' 0 (R 0 v)) = h'.form JJ' v
      rw [hR', hR]; exact Φ.symm.mapForm_symm _))
  have key : (D₁.op h 0 : h.sections 0 →ₗ[ℝ] h.forms JJ 0) = (eF : _ →ₗ[ℝ] _) ∘ₗ
      ((D'.op h' 0 : h'.sections 0 →ₗ[ℝ] h'.forms JJ' 0) ∘ₗ (eS : _ →ₗ[ℝ] _)) :=
    LinearMap.ext fun v => h.form_injective (by
      change h.form JJ (D₁.op h 0 v) = h.form JJ (R 0 (D'.op h' 0 (S 0 v)))
      rw [D₁.op_spec, hR, D'.op_spec, hS, hD₁])
  have h1 := Polyfold.IsFredholm.hasFiniteIndex (D'.isFredholm h' 0)
  change linIndex (D₁.op h 0 : h.sections 0 →ₗ[ℝ] h.forms JJ 0) =
    linIndex (D'.op h' 0 : h'.sections 0 →ₗ[ℝ] h'.forms JJ' 0)
  rw [key, linIndex_comp ((HasFiniteIndex.equiv eS).comp h1) (HasFiniteIndex.equiv eF),
    linIndex_comp (HasFiniteIndex.equiv eS) h1, linIndex_equiv, linIndex_equiv, zero_add, add_zero]

end BundleIso

/-- **The index does not depend on the atlas.** -/
theorem CROperator.index_atlas {JJ : ComplexAlong (E := E) u} (D : CROperator JJ)
    {A A' : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (h' : IsCentre A' δ) :
    D.index h = D.index h' := BundleIso.index_eq h h' (BundleIso.refl h.smooth JJ) D D

end GWMemoir.General
