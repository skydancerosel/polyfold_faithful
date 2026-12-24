import GWMemoir.General.GoodFamily
import GWMemoir.General.GluedFormSymmetry
import GWMemoir.General.StrongSplicing

/-!
# The lifted family `K̂ → W`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 91–94.

Let `D` be good data centred at the stable map `α = (S, j, M, D, u)` with smooth `u`, with automorphism
group `G`, let `q = (a, v, η) ↦ α_q` be the good uniformizing family over `O`, (3.2), and `J` an almost
complex structure on `Q`.  The strong bundle `K̂ → O` consists of the pairs `(q, ξ)` with `ρ_a ξ = ξ`.
The lifted family assigns to `(q, ξ)` the tuple `(S_a, j(a, v), M_a, D_a, ⊕_a exp_u(η), Ξ(a, v, η, ξ))`,
where `Ξ` is the form (3.9).

* `shiftJ_injective_of_orient`: `δ(v) = ½ (1 - j j(v))` is invertible if `j(v)` induces the orientation
  of `j`.
* `GoodData.IsShort`: the sections in `U` are so short that the maps `Γ` of (3.9) are invertible along
  them; **`GoodData.exists_isShort`**: this holds after `U` is replaced by a smaller neighbourhood;
  `exists_goodData_isShort`: every stable map with smooth `u` has such good data.
* `GoodData.hatTotal`: the total space of the strong bundle `K̂ → O`;
  **`GoodData.mem_hatTotal_iff`**: it consists of the pairs `(q, ξ)` with `q ∈ O`, `ρ_a ξ = ξ`.
* `GoodData.liftForm`: the form `Ξ(q, ξ)`; **`GoodData.liftFibreEquiv`**: for `q` of level `n` and
  `i ≤ n + 1` the map `ξ ↦ Ξ(q, ξ)` is a linear bijection from the elements of level `i` of the fibre
  of `K̂` over `q` onto the `(0,1)`-forms of class `(2 + i, δ_i)` along the map of `α_q`;
  **`GoodData.liftFibre`**: the case `n = i = 0`, onto the fibre of `W` over `α_q`.
* `GoodData.actF`: the sc-operator `ξ ↦ ξ ∘ Tg⁻¹`; **`GoodData.instMulActionHatTotal`**: the action
  `g ∗ (a, v, η, ξ) = (g ∗ a, g ∗ v, η ∘ g⁻¹, ξ ∘ Tg⁻¹)` of `G` on `K̂`;
  **`GoodData.isStrongBundleMap_act`**: `G` acts by strong bundle maps.
* **`GoodData.pullbackForm_liftForm`**: `Ξ(g ∗ (q, ξ)) ∘ Tg_a = Ξ(q, ξ)`.
* **`GoodData.lift`**: the map `K̂ → W`; `GoodData.proj_lift`: it covers `O → Z`;
  **`GoodData.lift_smul`**: it is invariant under `G`; `GoodData.exists_lift_eq`: its image over the
  class of `α_q` is the whole fibre of `W`; **`GoodData.eq_smul_of_tuple_iso`**: isomorphisms of the
  tuples which come from `G` come from the action of `G` on `K̂`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. The maps `δ(v)` -/

/-- A complex structure `κ` on the plane with `κ v = -j v` for a vector `v ≠ 0` is `-j`. -/
lemma eq_neg_of_apply_eq {j κ : E2 →L[ℝ] E2} (hj : ∀ v, j (j v) = -v) (hκ : ∀ v, κ (κ v) = -v)
    {v : E2} (hv : v ≠ 0) (h : κ v = -j v) (w : E2) : κ w = -j w := by
  have hli : LinearIndependent ℝ ![v, j v] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h1 : s • j v - t • v = 0 := by
      have := congrArg j hst
      rw [map_add, map_smul, map_smul, hj, map_zero, smul_neg] at this
      rw [sub_eq_add_neg]; exact this
    have h2 : (s * s + t * t) • v = 0 := by
      have e : (s * s + t * t) • v = s • (s • v + t • j v) - t • (s • j v - t • v) := by module
      rw [e, hst, h1, smul_zero, smul_zero, sub_zero]
    have h3 := (smul_eq_zero.1 h2).resolve_right hv
    constructor <;> nlinarith [mul_self_nonneg s, mul_self_nonneg t]
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp)
  have hw : w ∈ Submodule.span ℝ (range ![v, j v]) := by rw [hspan]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union] at hw
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hw
  have h4 : κ (j v) = v := by
    have := hκ v
    rw [h, map_neg, neg_inj] at this
    exact this
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h, h4, hj]
  module

/-- **`δ(v)` is invertible** if `κ = j(v)` induces the orientation of `j`. -/
theorem shiftJ_injective_of_orient {n : ℕ} {X : NodalSurface n} {κ : AlmostComplexStructure E2 X.S}
    (h : PreservesOrientation X κ) (y : X.S) : Function.Injective (shiftJ X.j κ y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hne
  have h1 : v = X.j.J y (κ.J y v) := by
    rw [shiftJ_apply] at hv
    exact sub_eq_zero.1 ((smul_eq_zero.1 hv).resolve_left (by norm_num))
  have h2 : κ.J y v = -X.j.J y v := by
    conv_rhs => rw [h1, AlmostComplexStructure.apply_apply, neg_neg]
  have h3 := eq_neg_of_apply_eq (fun v => AlmostComplexStructure.apply_apply X.j y v)
    (fun v => AlmostComplexStructure.apply_apply κ y v) hne h2
  -- the signs in the chart at `y`
  set t := extChartAt 𝓘(ℝ, E2) y y with ht
  have htt : t ∈ (extChartAt 𝓘(ℝ, E2) y).target := mem_extChartAt_target y
  have hpt : X.areaPt y t = y := extChartAt_to_inv y
  have h4 : (withJ X κ).areaJ y t (areaE 0) = -X.areaJ y t (areaE 0) := by
    have key : ∀ x : X.S, x = y → ∀ T T' : E2 →L[ℝ] E2, ∀ w,
        T ((withJ X κ).j.J x (T' w)) = -T (X.j.J x (T' w)) := by
      rintro x rfl T T' w
      exact (congrArg T (h3 (T' w))).trans (map_neg T _)
    exact key _ hpt _ _ _
  have h5 := h y t htt
  have h6 := NodalSurface.areaJ_ne (X := X) htt
  have h7 : (withJ X κ).areaJ y t (areaE 0) 1 = -X.areaJ y t (areaE 0) 1 := by rw [h4]; rfl
  rw [NodalSurface.areaSgn, NodalSurface.areaSgn, h7] at h5
  rcases lt_or_gt_of_ne h6 with h8 | h8
  · rw [sign_neg h8, sign_pos (neg_pos.2 h8)] at h5; norm_num at h5
  · rw [sign_pos h8, sign_neg (neg_neg_iff_pos.2 h8)] at h5; norm_num at h5

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable (D : GoodData α) (J : AlmostComplexStructure E Q)

/-! ## 2. Short sections -/

/-- **The sections in `U` are short**: there is `ε > 0` such that `Γ` is invertible along all vectors
of length `< ε`, and `|η(z)| < ε` for `η ∈ U` and all `z ∈ S`. -/
def IsShort : Prop :=
  ∃ ε, (∀ x : TangentBundle 𝓘(ℝ, E) Q, metricNorm D.g x < ε → x ∈ transportUnits D.L J) ∧
    ∀ v ∈ D.U, ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ε

/-- The good data with a smaller invariant neighbourhood `U'`. -/
def restrict (U' : Set (D.centre.sections 0)) (ho : IsOpen U') (h0 : 0 ∈ U') (hs : U' ⊆ D.U)
    (hi : ∀ g : StableMap.Iso α α, ∀ v ∈ U', D.centre.act g 0 v ∈ U') : GoodData α :=
  { D with
    U := U'
    isOpen_U := ho
    zero_mem_U := h0
    invariant_U := hi
    inDomain := fun v hv => D.inDomain v (hs hv)
    small := fun v hv => D.small v (hs hv)
    slice_U := fun v hv => D.slice_U v (hs hv) }

/-- The lengths of the vectors `η(g⁻¹(z))` are the lengths of the vectors `η(z)`. -/
lemma vecAt_act (g : StableMap.Iso α α) (v : D.centre.sections 0) (z : α.dom.S) :
    vecAt α.u (D.centre.sec (D.centre.act g 0 v)) (g.φ.φ z) = vecAt α.u (D.centre.sec v) z := by
  rw [IsCentre.act, D.centre.sec_push D.centre g.φ g.comm]
  exact Bundle.TotalSpace.ext (g.comm z) (heq_of_eq (pushSec_apply (E := E) g.φ _ z))

/-- **After `U` is replaced by a smaller neighbourhood the sections in `U` are short.** -/
theorem exists_isShort [CompactSpace Q] [T2Space Q] :
    ∃ (U' : Set (D.centre.sections 0)) (ho : IsOpen U') (h0 : 0 ∈ U') (hs : U' ⊆ D.U)
      (hi : ∀ g : StableMap.Iso α α, ∀ v ∈ U', D.centre.act g 0 v ∈ U'),
      (D.restrict U' ho h0 hs hi).IsShort J := by
  obtain ⟨ρ, hρ⟩ := exists_radius_transportUnits J D.L D.g
  have hsub : Tendsto (fun v : D.centre.sections 0 => v.1) (𝓝 0) (𝓝 (0 : _)) :=
    (continuous_subtype_val (p := fun x => x ∈ D.A.sectionSpace δ D.centre.pos.le
      D.centre.mono)).tendsto (0 : D.centre.sections 0)
  have e1 := hsub.eventually (HolAtlas.eventually_vecAt_mem (A := D.A) (h0 := D.centre.pos.le)
    (hmono := D.centre.mono) α.continuous
    (isOpen_lt (continuous_metricNorm D.g) (continuous_const (y := ρ.ε))) fun z => by
      rw [mem_setOf_eq, metricNorm_zero]; exact ρ.pos)
  have e2 : ∀ᶠ v in 𝓝 (0 : D.centre.sections 0),
      ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε := e1.mono fun v hv z =>
    hv _ (D.centre.isContSection_sec v) (D.centre.isRep_sec v) z
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 e2
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  refine ⟨D.U ∩ ⋂ g : StableMap.Iso α α, D.centre.act g 0 ⁻¹' V,
    D.isOpen_U.inter (isOpen_iInter_of_finite fun g => hVo.preimage (D.centre.act g 0).continuous),
    ⟨D.zero_mem_U, mem_iInter.2 fun g => by rw [mem_preimage, map_zero]; exact h0V⟩,
    inter_subset_left, fun g v hv => ⟨D.invariant_U g v hv.1, mem_iInter.2 fun g' => ?_⟩, ρ.ε, hρ,
    fun v hv z => ?_⟩
  · have h4 : D.centre.act (g' * g) 0 v ∈ V := mem_iInter.1 hv.2 (g' * g)
    have h5 : D.centre.act (g' * g) 0 v = D.centre.act g' 0 (D.centre.act g 0 v) :=
      D.centre.push_trans D.centre D.centre g.φ g.comm g'.φ g'.comm v
    rwa [h5] at h4
  · have h4 : D.centre.act (1 : StableMap.Iso α α) 0 v ∈ V := mem_iInter.1 hv.2 1
    have h5 : D.centre.act (1 : StableMap.Iso α α) 0 v = v := D.centre.push_refl v
    rw [h5] at h4
    exact hV v h4 z

/-! ## 3. The strong bundle `K̂ → O` -/

/-- The complex structure `J ∘ u` along `u`. -/
def JJ : ComplexAlong (E := E) α.u := ComplexAlong.of J D.centre.smooth

/-- The space `F` of the `(0,1)`-forms along `u`, with the levels `H^{2+n,δ_n}`. -/
abbrev Fu : ScBanach := D.centre.forms (D.JJ J)

/-- **The form along `u` of an element of `F`.** -/
def formOf : D.Fu J 0 →ₗ[ℝ] Form E α.dom := D.centre.form (D.JJ J)

lemma isForm_formOf (w : D.Fu J 0) : IsForm (D.JJ J) (D.formOf J w) := D.centre.isForm_form w

variable (o : NodeOrder α.dom) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The total space `K̂` of the strong bundle `K̂ → O`** (`HolAtlas.formStrongBundle`). -/
def hatTotal : Set (D.ParSp 0 × D.Fu J 0) :=
  p1bgK (O := D.params o hβ) (Φ := p1btFam (HolAtlas.formSplicing (D.JJ J) o hβ D.centre.smooth
      (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J)) D.centre.sep D.deep le_rfl)
    (HolAtlas.mem_formSplicing_V D.deep D.centre.smooth _ D.centre.sep) (HolAtlas.neckRadius_pos D.σ)
    (HolAtlas.formSplicing_proj_zero D.deep D.centre.smooth _ D.centre.sep))

/-- **The strong bundle `K̂ → O`**, over the set `O` of the parameters of the good family. -/
def hatBundle (o₀ : ↥(D.params o hβ)) :=
  HolAtlas.formStrongBundle (JJ := D.JJ J) (o := o) (hβ := hβ) (hδ := D.centre.pos) α.continuous
    α.matching D.constr_dense D.deep D.constr_pt_mem D.centre.smooth
    (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J)) D.centre.sep D.isOpen_parOpen o₀

variable {J o hβ}

/-- The projections `ρ_a` on the elements of `F` and on the forms. -/
lemma hatProj_eq_iff {a : α.dom.nodes → ℂ} (ha : ‖a‖ < HolAtlas.neckRadius D.σ) (w : D.Fu J 0) :
    hatProj δ D.centre.pos.le D.centre.mono o hβ a w.1 = w.1 ↔
      D.A.projForm (D.JJ J) β a (D.formOf J w) = D.formOf J w := by
  have h1 := HolAtlas.isFormRep_projForm (JJ := D.JJ J) (o := o) (hβ := hβ) D.deep
    (HolAtlas.smallFor_of_lt ha) (D.centre.isFormRep_form w)
  constructor
  · intro h
    have h2 : D.A.formProj δ D.centre.pos.le D.centre.mono o hβ a w.1 = w.1 := h
    rw [h2] at h1
    exact (HolAtlas.toForm_eq (JJ := D.JJ J) (δ := δ) (h0 := D.centre.pos.le)
      (hmono := D.centre.mono) D.centre.smooth D.centre.sep (HolAtlas.isForm_projForm (hβ := hβ)
        D.deep (HolAtlas.smallFor_of_lt ha) D.centre.smooth D.centre.sep (D.isForm_formOf J w))
        h1).symm
  · intro h
    have h' : D.A.projForm (D.JJ J) β a (D.centre.form (D.JJ J) w) = D.centre.form (D.JJ J) w := h
    rw [h'] at h1
    exact h1.unique (D.centre.isFormRep_form w)

/-- **`K̂ = {(a, v, η, ξ) | (a, v, η) ∈ O, ρ_a ξ = ξ}`.** -/
theorem mem_hatTotal_iff {x : D.ParSp 0 × D.Fu J 0} : x ∈ D.hatTotal J o hβ ↔
    x.1 ∈ D.params o hβ ∧ D.A.projForm (D.JJ J) β x.1.1 (D.formOf J x.2) = D.formOf J x.2 := by
  refine (HolAtlas.mem_formStrongBundle_iff (JJ := D.JJ J) (o := o) (hβ := hβ) (hδ := D.centre.pos)
    α.continuous α.matching D.constr_dense D.deep D.constr_pt_mem D.centre.smooth
    (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J)) D.centre.sep x).trans ?_
  exact and_congr_right fun h => D.hatProj_eq_iff ((D.mem_params_iff o hβ).1 h).2.1 x.2

variable {D}

lemma smallFor_gl (q : D.params o hβ) : HolAtlas.SmallFor D.σ (gl q).1 :=
  HolAtlas.smallFor_of_lt (par_lt q)

/-- **The elements of level `i` of the fibre of `K̂` over `q`**: the `ξ` of class `(2 + i, δ_i)` with
`ρ_a ξ = ξ`. -/
def hatFibre (J : AlmostComplexStructure E Q) (q : D.params o hβ) (i : ℕ) :
    Submodule ℝ (D.Fu J 0) :=
  ((HolAtlas.fixedFormLevel hβ D.deep (smallFor_gl q) (D.JJ J)
    D.isGluingData.disjointNecks (2 + i) (D.centre.nonneg i) D.centre.smooth).map
      (Submodule.subtype _)).comap (D.formOf J)

lemma mem_hatFibre {q : D.params o hβ} {i : ℕ} {w : D.Fu J 0} : w ∈ hatFibre J q i ↔
    D.A.projForm (D.JJ J) β q.1.1 (D.formOf J w) = D.formOf J w ∧
      FormClass α.u (2 + i) (δ i) (D.formOf J w) := by
  constructor
  · rintro ⟨ξ, h1, h2⟩
    have h2' : ξ.1 = D.formOf J w := h2
    rw [← h2']
    exact ⟨ξ.2.2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨D.formOf J w, D.isForm_formOf J w, h1⟩, h2, rfl⟩

/-- These are the elements `ξ` of `F` of level `i` with `(q, ξ) ∈ K̂`. -/
theorem mem_hatFibre_iff {q : D.params o hβ} {i : ℕ} {w : D.Fu J 0} : w ∈ hatFibre J q i ↔
    (q.1, w) ∈ D.hatTotal J o hβ ∧ w ∈ range ((D.Fu J).toBase i) := by
  rw [mem_hatFibre, D.mem_hatTotal_iff, D.centre.mem_forms_level]
  exact ⟨fun h => ⟨⟨q.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

lemma mem_hatFibre_zero {q : D.params o hβ} {w : D.Fu J 0} : w ∈ hatFibre J q 0 ↔
    (q.1, w) ∈ D.hatTotal J o hβ :=
  mem_hatFibre_iff.trans (and_iff_left (D.centre.mem_forms_level.2 (D.centre.formClass_form w)))

/-- The fibre of `K̂` over `q` as a space of forms along `u`. -/
def hatFibreForms (J : AlmostComplexStructure E Q) (q : D.params o hβ) (i : ℕ) : hatFibre J q i ≃ₗ[ℝ]
    HolAtlas.fixedFormLevel hβ D.deep (smallFor_gl q) (D.JJ J)
      D.isGluingData.disjointNecks (2 + i) (D.centre.nonneg i) D.centre.smooth :=
  LinearEquiv.ofBijective
    { toFun := fun w => ⟨⟨D.formOf J w.1, D.isForm_formOf J w.1, (mem_hatFibre.1 w.2).1⟩,
        (mem_hatFibre.1 w.2).2⟩
      map_add' := fun w w' => Subtype.ext (Subtype.ext (map_add (D.formOf J) w.1 w'.1))
      map_smul' := fun c w => Subtype.ext (Subtype.ext (map_smul (D.formOf J) c w.1)) }
    ⟨fun w w' h => Subtype.ext (D.centre.form_injective
      (congrArg (fun ξ => ξ.1.1) h : D.formOf J w.1 = D.formOf J w'.1)), fun ξ => by
      have h1 : FormClass α.u (2 + i) (δ i) ξ.1.1 := ξ.2
      obtain ⟨w, hw⟩ := D.centre.exists_form_eq ξ.1.2.1 (formClass_mono h1 (Nat.le_add_right 2 i)
        (D.centre.nonneg 0) (D.centre.mono.monotone (Nat.zero_le i)))
      have hw' : D.formOf J w = ξ.1.1 := hw
      exact ⟨⟨w, mem_hatFibre.2 (by rw [hw']; exact ⟨ξ.1.2.2, h1⟩)⟩, Subtype.ext (Subtype.ext hw)⟩⟩

/-! ## 4. The forms `Ξ(q, ξ)` -/

variable (hT : SmallDiskStructure.TorusConstituents α.dom)

/-- **The form `Ξ(a, v, η, ξ)` of (3.9)** along the map of `α_{(a, v, η)}`. -/
def liftForm (q : D.params o hβ) (w : D.Fu J 0) : Form E (fam hT q).dom :=
  SmallDiskStructure.liftedForm (a := gl q) J D.L D.isGluingData hβ D.centre.smooth (agreesOn_str q)
    (D.secOf q.1) (D.formOf J w)

lemma glueCharts_flat (x : nodalPts α.dom) : IsFlatOver D.g (D.A.neckQ x) 4 := by
  rw [D.neckQ_eq]; exact D.flat _ (mem_image_of_mem _ (Or.inl x.2))

/-- Along the vectors `⊕_a η`, `(a, v, η) ∈ O`, the maps `Γ` are invertible. -/
lemma glueSection_mem_transportUnits (hU : D.IsShort J) (q : D.params o hβ)
    (z : D.𝒟.Glued (gl q).toPlumbing) :
    (⟨D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u z,
      D.𝒟.glueSection (E := E) D.A β (gl q) (D.secOf q.1) z⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈
        transportUnits D.L J := by
  obtain ⟨ε, h1, h2⟩ := hU
  exact h1 _ (SmallDiskStructure.metricNorm_glueSection_lt D.isGluingData hβ D.centre.smooth
    (D.isContSection_sec _) (D.isMatching_sec _) (D.ψ_eq ▸ small_secOf q) glueCharts_flat
    (h2 _ (sec_mem_U q)) z)

/-- The sections of the parameters of level `n` are of class `(3 + n, δ_n)`. -/
lemma secClass_secOf_toBase {n : ℕ} (p : D.ParSp n) :
    SecClass (3 + n) (δ n) α.u (D.secOf (D.ParSp.toBase n p)) := by
  have e : D.secOf (D.ParSp.toBase n p) = D.sec (D.Eu.toBase n p.2.2) := by
    rw [secOf, ScBanach.prod_toBase, ScBanach.prod_toBase]
  rw [e]
  refine D.centre.mem_sections_level.1 ?_
  refine ((D.A.blocks δ D.centre.pos.le D.centre.mono).ofSubspace_mem_range_toBase_iff
    (HolAtlas.sectionsDense D.centre.sep D.centre.regular D.centre.lt D.centre.pos.le
      D.centre.mono)).2 ?_
  exact ((D.A.blocks δ D.centre.pos.le D.centre.mono).ofSubspace_mem_range_toBase_iff
    D.constr_dense).1 ⟨p.2.2, rfl⟩

/-- **The map of `α_q` is of class `(3 + n, δ_n)`** if `q` is of level `n`. -/
theorem mapClass_fam (q : D.params o hβ) {n : ℕ}
    (hq : SecClass (3 + n) (δ n) α.u (D.secOf q.1)) :
    MapClass (E := E) (3 + n) (δ n) (fam hT q).u :=
  SmallDiskStructure.mapClass_gluedMap (agreesOn_str q) hβ
    (SmallDiskStructure.glueCharts_expMap (small_secOf q)) (longNecks_toPlumbing _)
    (Nat.le_add_right 3 n) (mapClass_expMap (Nat.le_add_right 3 n) (D.centre.regular.cls n) hq
      (inDomain_secOf q))

/-- The fibre of bi-level `(n, i)`, `i ≤ n + 1`, over `α_q` for `q` of level `n`: the `(0,1)`-forms of
class `(2 + i, δ_i)` along a map of class `(3 + n, δ_n)`. -/
def famFibre (J : AlmostComplexStructure E Q) (q : D.params o hβ) {n i : ℕ} (hi : i ≤ n + 1)
    (hq : SecClass (3 + n) (δ n) α.u (D.secOf q.1)) : Submodule ℝ (Form E (fam hT q).dom) :=
  (fam hT q).fibreAt J (Nat.le_add_right 3 n)
    ((mapClass_fam hT q hq).mono le_rfl le_rfl (D.centre.nonneg n)) (Nat.le_add_right 2 i)
    (by omega) (D.centre.nonneg i)

/-- **The lifted family is fibrewise a linear bijection, on all levels**: for `q ∈ O` of level `n` and
`i ≤ n + 1` the map `ξ ↦ Ξ(q, ξ)` is a linear bijection from the elements of level `i` of the fibre of
`K̂` over `q` onto the `(0,1)`-forms of class `(2 + i, δ_i)` along the map of `α_q`. -/
def liftFibreEquiv (hU : D.IsShort J) (q : D.params o hβ) {n i : ℕ} (hi : i ≤ n + 1)
    (hq : SecClass (3 + n) (δ n) α.u (D.secOf q.1)) :
    hatFibre J q i ≃ₗ[ℝ] famFibre hT J q hi hq :=
  (hatFibreForms J q i).trans
    (SmallDiskStructure.liftEquiv (a := gl q) D.isGluingData hβ D.centre.smooth D.deep
      (smallFor_gl q) (agreesOn_str q) D.centre.sep
      (shiftJ_injective_of_orient (D.orient _ (D.family.v_mem (base q)))) (Nat.le_add_right 3 n)
      (Nat.le_add_right 2 i) (by omega) (D.centre.nonneg i) (D.centre.nonneg n) hq
      ⟨D.isContSection_sec _, D.isMatching_sec _, projSec_secOf q⟩
      (glueSection_mem_transportUnits hU q)
      ((mapClass_fam hT q hq).mono le_rfl le_rfl (D.centre.nonneg n)) (fam_u_eq hT q))

theorem liftFibreEquiv_apply (hU : D.IsShort J) (q : D.params o hβ) {n i : ℕ} (hi : i ≤ n + 1)
    (hq : SecClass (3 + n) (δ n) α.u (D.secOf q.1)) (w : hatFibre J q i) :
    (liftFibreEquiv hT hU q hi hq w).1 = liftForm hT q w.1 := rfl

/-- **The bijection from the fibre of `K̂` over `q` onto the fibre of `W` over `α_q`.** -/
def liftFibre (hU : D.IsShort J) (q : D.params o hβ) :
    hatFibre J q 0 ≃ₗ[ℝ] (fam hT q).fibre J D.centre.pos.le :=
  liftFibreEquiv hT hU q (n := 0) (i := 0) (Nat.zero_le _) (D.centre.secClass_sec _)

theorem liftFibre_apply (hU : D.IsShort J) (q : D.params o hβ) (w : hatFibre J q 0) :
    (liftFibre hT hU q w).1 = liftForm hT q w.1 := rfl

/-! ## 5. The action of `G` -/

section Action

variable (g : StableMap.Iso α α)

lemma map_symm (g : StableMap.Iso α α) (z : α.dom.S) : α.u (g.φ.symm.φ z) = α.u z := by
  rw [← g.comm]; exact congrArg α.u (g.φ.apply_symm_apply z)

/-- `ξ ∘ Tg⁻¹` is of the class of `ξ`. -/
lemma formClass_pushForm {k : ℕ} {ε : ℝ} {ξ : Form E α.dom} (h : FormClass α.u k ε ξ) :
    FormClass α.u k ε (pushForm g.φ ξ) := by
  have h1 := h.comp_iso g.φ.symm
  rwa [show (fun z => α.u (g.φ.symm.φ z)) = α.u from funext (map_symm g)] at h1

variable (D) in
/-- `ξ ∘ Tg⁻¹` is a continuous `(0,1)`-form along `u`. -/
lemma isForm_pushForm (w : D.Fu J 0) : IsForm (D.JJ J) (pushForm g.φ (D.formOf J w)) := by
  have hK : IsComplexAlong 3 α.u (D.JJ J).J :=
    .of J le_rfl (mapClass_zero D.centre.pos.le α)
  have h1 : D.formOf J w ∈ formsAlong hK le_rfl (by norm_num) D.centre.pos.le :=
    (mem_formsAlong_iff_isForm hK _ _ _).2 ⟨D.isForm_formOf J w, D.centre.formClass_form w⟩
  exact ((mem_formsAlong_iff_isForm hK _ _ _).1 (pullbackForm_mem_formsAlong g.φ.symm hK hK
    (map_symm g) (fun z => congrArg J.J (map_symm g z)) _ _ _ h1)).1

variable (D J) in
lemma exists_actF : ∃ S : ScOperator (D.Fu J) (D.Fu J),
    ∀ w, D.formOf J (S 0 w) = pushForm g.φ (D.formOf J w) := by
  let Φ : D.Fu J 0 →ₗ[ℝ] Form E α.dom :=
    { toFun := fun w => pushForm g.φ (D.formOf J w)
      map_add' := fun w w' => by rw [map_add]; rfl
      map_smul' := fun c w => by rw [map_smul]; rfl }
  exact D.centre.exists_opForms Φ
    (fun y => (D.centre.continuous_form (JJ := D.JJ J) (g.φ.symm.φ y)).clm_comp continuous_const)
    (fun w => D.isForm_pushForm g w)
    fun n w => formClass_pushForm g (D.centre.formClass_toBase (JJ := D.JJ J) w)

variable (D J) in
/-- **The sc-operator `ξ ↦ ξ ∘ Tg⁻¹` of `F`.** -/
def actF : ScOperator (D.Fu J) (D.Fu J) := (D.exists_actF J g).choose

lemma formOf_actF (w : D.Fu J 0) : D.formOf J (D.actF J g 0 w) = pushForm g.φ (D.formOf J w) :=
  (D.exists_actF J g).choose_spec w

lemma twisted_gl {q q' : D.params o hβ} (h : q' = g • q) :
    Twisted g.φ (rot g.φ D.𝒟 D.𝒟) (gl q).1 (gl q').1 := by
  subst h; exact twisted_mapN g.φ D.𝒟 D.𝒟 _

/-- **`K̂` is invariant under `G`.** -/
theorem act_mem_hatTotal {x : D.ParSp 0 × D.Fu J 0} (hx : x ∈ D.hatTotal J o hβ) :
    (D.act g x.1, D.actF J g 0 x.2) ∈ D.hatTotal J o hβ := by
  obtain ⟨h1, h2⟩ := D.mem_hatTotal_iff.1 hx
  refine D.mem_hatTotal_iff.2 ⟨D.act_mem_params o hβ g h1, ?_⟩
  have ha := HolAtlas.smallFor_of_lt ((D.mem_params_iff o hβ).1 h1).2.1
  have h3 := (D.neckMap g).projForm_pushForm (twisted_mapN g.φ D.𝒟 D.𝒟 x.1.1) hβ D.deep D.deep ha ha
    (JJ := D.JJ J) (JJ' := D.JJ J) (fun z => congrArg J.J (g.comm z)) (D.formOf J x.2)
  rw [h2] at h3
  rw [formOf_actF]
  exact h3

lemma actF_one (w : D.Fu J 0) : D.actF J 1 0 w = w :=
  D.centre.form_injective (JJ := D.JJ J) ((formOf_actF 1 w).trans (pullbackForm_refl _))

lemma actF_mul (f g : StableMap.Iso α α) (w : D.Fu J 0) :
    D.actF J (f * g) 0 w = D.actF J f 0 (D.actF J g 0 w) := by
  refine D.centre.form_injective (JJ := D.JJ J) ?_
  refine (formOf_actF (f * g) w).trans (Eq.trans ?_ (formOf_actF f _).symm)
  rw [formOf_actF]
  exact pullbackForm_trans f.φ.symm g.φ.symm _

/-- **The action `g ∗ (a, v, η, ξ) = (g ∗ a, g ∗ v, η ∘ g⁻¹, ξ ∘ Tg⁻¹)` of `G` on `K̂`.** -/
instance instMulActionHatTotal : MulAction (StableMap.Iso α α) (D.hatTotal J o hβ) where
  smul g x := ⟨(D.act g x.1.1, D.actF J g 0 x.1.2), act_mem_hatTotal g x.2⟩
  one_smul x := Subtype.ext (Prod.ext (D.act_one x.1.1) (actF_one x.1.2))
  mul_smul f g x := Subtype.ext (Prod.ext (D.act_mul f g x.1.1) (actF_mul f g x.1.2))

lemma smul_hat_val (x : D.hatTotal J o hβ) :
    (g • x).1 = (D.act g x.1.1, D.actF J g 0 x.1.2) := rfl

/-- **`G` acts on `(N ⊕ E ⊕ E_u) ◁ F` by strong bundle maps** (Definition 2.6.1 of the book): the action
`(q, ξ) ↦ (g ∗ q, ξ ∘ Tg⁻¹)` is linear in `ξ`, preserves the double filtration, and is sc-smooth for
both the levels `(n, n)` and `(n, n + 1)`.  Its restriction to `K̂` is the action of `G`. -/
theorem isStrongBundleMap_act : IsStrongBundleMap (E := D.ParSp) (F := D.Fu J) (E' := D.ParSp)
    (F' := D.Fu J) univ univ fun x => (D.act g x.1, D.actF J g 0 x.2) where
  mapsTo _ _ := ⟨mem_univ _, mem_univ _⟩
  fst_independent _ _ _ _ := rfl
  fiber_linear _ _ := ⟨map_add (D.actF J g 0), map_smul (D.actF J g 0)⟩
  preserves_filtration n k _ u _ hu w hw := by
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨w', rfl⟩ := hw
    exact ⟨⟨_, (D.actOp g).toBase_comm n u'⟩, ⟨_, (D.actF J g).toBase_comm k w'⟩⟩
  isScSmooth_zero := by
    have hU : IsScDomain (D.ParSp.prod (D.Fu J)) (univ ×ˢ univ) := by
      rw [univ_prod_univ]; exact isScDomain_univ _
    exact ((((D.actOp g).comp (D.ParSp.prodFstOp (D.Fu J))).isScSmooth hU).scPair hU
      (((D.actF J g).comp (D.ParSp.prodSndOp (D.Fu J))).isScSmooth hU)).congr hU fun _ _ => rfl
  isScSmooth_one := by
    have hU : IsScDomain (D.ParSp.prod (D.Fu J).shift) (univ ×ˢ univ) := by
      rw [univ_prod_univ]; exact isScDomain_univ _
    let S : ScOperator (D.Fu J).shift (D.Fu J).shift :=
      ⟨fun n => D.actF J g (n + 1), fun n w => (D.actF J g).incl_comm (n + 1) w⟩
    refine IsScSmooth.congr hU ?_ ((((D.actOp g).comp
      (D.ParSp.prodFstOp (D.Fu J).shift)).isScSmooth hU).scPair hU
        ((S.comp (D.ParSp.prodSndOp (D.Fu J).shift)).isScSmooth hU))
    intro x _
    refine Prod.ext rfl ?_
    change D.actF J g 1 x.2 =
      Function.invFun ((D.Fu J).toBase 1) (D.actF J g 0 ((D.Fu J).toBase 1 x.2))
    rw [← (D.actF J g).toBase_comm 1, Function.leftInverse_invFun ((D.Fu J).toBase_injective 1)]

/-- **`Ξ(g ∗ (a, v, η, ξ)) ∘ Tg_a = Ξ(a, v, η, ξ)`** (p. 94), for the isomorphism
`g_a : α_q → α_{g ∗ q}`. -/
theorem pullbackForm_liftForm {q q' : D.params o hβ} (h : q' = g • q) (w : D.Fu J 0) :
    (famIso hT g h).φ.pullbackForm (liftForm hT q' (D.actF J g 0 w)) = liftForm hT q w := by
  have h1 := SmallDiskStructure.pullbackForm_liftedForm (a := gl q) (a' := gl q') (J := J) (L := D.L)
    D.isGluingData D.isGluingData hβ (D.mapsDisks g) (D.neckMap g) (transports_gl g h)
    (twisted_gl g h) D.centre.smooth D.centre.smooth D.centre.sep D.centre.sep (agreesOn_str q)
    (agreesOn_str q') (isHolo_str g h) (D.isContSection_sec _) (D.isMatching_sec _)
    (D.isContSection_sec _) (D.isMatching_sec _) (secOf_smul_apply g h) (D.isForm_formOf J w)
    (D.isForm_pushForm g w)
  have h2 : liftForm hT q' (D.actF J g 0 w) = SmallDiskStructure.liftedForm (a := gl q') J D.L
      D.isGluingData hβ D.centre.smooth (agreesOn_str q') (D.secOf q'.1)
        (pushForm g.φ (D.formOf J w)) := by rw [liftForm, formOf_actF]
  rw [h2]
  exact h1

end Action

/-! ## 6. The map `K̂ → W` -/

/-- The parameter `q` of a point `(q, ξ)` of `K̂`. -/
def par (x : D.hatTotal J o hβ) : D.params o hβ := ⟨x.1.1, (D.mem_hatTotal_iff.1 x.2).1⟩

/-- The element `ξ` of a point `(q, ξ)` of `K̂`. -/
def vec (x : D.hatTotal J o hβ) : hatFibre J (par x) 0 := ⟨x.1.2, mem_hatFibre_zero.2 x.2⟩

/-- **The lifted family** (p. 94): `(a, v, η, ξ) ↦ (S_a, j(a, v), M_a, D_a, ⊕_a exp_u(η),
Ξ(a, v, η, ξ))`. -/
def liftTuple (hU : D.IsShort J) (x : D.hatTotal J o hβ) : FormedMap om m J D.centre.pos.le :=
  ⟨fam hT (par x), liftFibre hT hU (par x) (vec x)⟩

/-- **The map `K̂ → W`.** -/
def lift (hU : D.IsShort J) (x : D.hatTotal J o hβ) : BundleW om m J D.centre.pos.le :=
  BundleW.mk (liftTuple hT hU x)

/-- **The map `K̂ → W` covers the map `O → Z`, `q ↦ [α_q]`.** -/
theorem proj_lift (hU : D.IsShort J) (x : D.hatTotal J o hβ) :
    (lift hT hU x).proj = Quotient.mk (isoSetoid om m (δ 0)) (fam hT (par x)) := rfl

/-- **The map `K̂ → W` is invariant under `G`**; the tuples of `x` and of `g ∗ x` are isomorphic by
`g_a`. -/
theorem lift_smul (hU : D.IsShort J) (g : StableMap.Iso α α) (x : D.hatTotal J o hβ) :
    lift hT hU (g • x) = lift hT hU x :=
  (Quotient.sound ⟨famIso hT g (rfl : par (g • x) = g • par x),
    pullbackForm_liftForm hT g rfl x.1.2⟩ :
      BundleW.mk (liftTuple hT hU x) = BundleW.mk (liftTuple hT hU (g • x))).symm

/-- **Every point of `W` over the class of `α_q`** is the image of a point of `K̂` over `q`. -/
theorem exists_lift_eq (hU : D.IsShort J) (q : D.params o hβ) {y : BundleW om m J D.centre.pos.le}
    (hy : y.proj = Quotient.mk (isoSetoid om m (δ 0)) (fam hT q)) :
    ∃ x : D.hatTotal J o hβ, par x = q ∧ lift hT hU x = y := by
  obtain ⟨ξ, rfl⟩ := BundleW.exists_of_proj_eq hy
  obtain ⟨w, rfl⟩ := (liftFibre hT hU q).surjective ξ
  exact ⟨⟨(q.1, w.1), mem_hatFibre_zero.1 w.2⟩, rfl, rfl⟩

/-- Two points of `K̂` have the same image if and only if there is an isomorphism `Φ : α_q → α_{q'}`
with `Ξ(q', ξ') ∘ TΦ = Ξ(q, ξ)`. -/
theorem lift_eq_iff (hU : D.IsShort J) {x x' : D.hatTotal J o hβ} :
    lift hT hU x = lift hT hU x' ↔ ∃ Φ : StableMap.Iso (fam hT (par x)) (fam hT (par x')),
      Φ.φ.pullbackForm (liftForm hT (par x') x'.1.2) = liftForm hT (par x) x.1.2 := Quotient.eq

/-- **The isomorphisms which come from `G`**: if an isomorphism `Φ` of the tuples of `x` and `x'` is on
the domains the canonical isomorphism `g_a` of an element `g ∈ G`, then `x' = g ∗ x`. -/
theorem eq_smul_of_tuple_iso (hU : D.IsShort J) (g : StableMap.Iso α α) {x x' : D.hatTotal J o hβ}
    (hb : D.surfPar (par x').1 = D.family.act (D.incl g) (D.surfPar (par x).1))
    (Φ : StableMap.Iso (fam hT (par x)) (fam hT (par x')))
    (hΦ : ∀ p ∈ D.𝒟.dom (gl (par x)).toPlumbing,
      Φ.φ.φ (pr hT (par x) p) = pr hT (par x') (g.φ.φ p))
    (hξ : Φ.φ.pullbackForm (liftForm hT (par x') x'.1.2) = liftForm hT (par x) x.1.2) :
    x' = g • x := by
  have h1 : par x' = g • par x := eq_smul_of_iso hT g hb Φ hΦ
  have h2 : Φ.φ = (famIso hT g h1).φ := NodalSurface.Iso.ext (iso_eq_famIso hT g h1 Φ hΦ)
  have h3 := pullbackForm_liftForm hT g h1 x.1.2
  rw [← h2, ← hξ] at h3
  have h4 := Φ.φ.pullbackForm_injective h3
  have hw : D.actF J g 0 x.1.2 ∈ hatFibre J (par x') 0 := by
    rw [h1]; exact mem_hatFibre_zero.2 (g • x).2
  have h5 : (⟨_, hw⟩ : hatFibre J (par x') 0) = vec x' :=
    (liftFibre hT hU (par x')).injective (Subtype.ext h4)
  exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h5).symm)

end GoodData

/-- **Good data with short sections exist** for every stable map with a smooth map into a closed
manifold, under the hypotheses of Lemma 3.7 (Proposition 2.7 and Theorem 2.13 of the memoir). -/
theorem exists_goodData_isShort [CompactSpace Q] [T2Space Q] (h27 : Prop_2_7 Unit)
    (h213 : Theorem_2_13 Unit .exponential) (α : StableMap om m 3 (δ 0))
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) (J : AlmostComplexStructure E Q) :
    ∃ D : GoodData α, D.IsShort J :=
  let ⟨D⟩ := exists_goodData h27 h213 α hu h0 hmono hlt
  let ⟨_, _, _, _, _, h⟩ := D.exists_isShort J
  ⟨_, h⟩

end GWMemoir.General
