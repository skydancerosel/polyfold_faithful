import GWMemoir.General.LiftedBundleData

/-!
# The transition between two lifted families on the fibres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 95–98, Proposition 3.39.

Let `q ↦ α_q` and `q' ↦ α'_{q'}` be good uniformizing families with the lifted families
`(q, ξ) ↦ Ξ(q, ξ)` and `(q', ξ') ↦ Ξ'(q', ξ')`, and `Φ : α_q → α'_{q'}` an isomorphism.

* **`GoodData.continuous_liftForm`**: the values of `Ξ(q, ξ)` depend continuously on `ξ ∈ F`.
* **`GoodData.fibreMap`**: the topological linear isomorphism `ξ ↦ ξ'` from the fibre of `K̂` over `q`
  onto the fibre of `K̂'` over `q'`; **`GoodData.pullbackForm_fibreMap`**: `ξ'` is the solution of
  `Ξ'(q', ξ') ∘ TΦ = Ξ(q, ξ)`, `ρ_{a'} ξ' = ξ'`; `GoodData.eq_fibreMap`: it is the only one.
* **`GoodData.fibreMap_mem_level`**: for `q`, `q'` of level `n` and `i ≤ n + 1` the map preserves the
  elements of level `i`: the transition preserves the double filtration.
* `GoodData.fibreMap_trans`, `GoodData.fibreMap_famIso`: composition, and the isomorphisms which come
  from the automorphism group.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Continuity of the values -/

lemma continuous_antiExt {m : ℕ} (X : NodalSurface m) (κ : OpenPartialHomeomorph X.S ℂ) (y : X.S)
    (c : ℂ) (K : E →L[ℝ] E) : Continuous fun e => antiExt X κ y c K e :=
  ((((ContinuousLinearMap.smulRightL ℝ ℂ E) Complex.reCLM).continuous).sub
    (((ContinuousLinearMap.smulRightL ℝ ℂ E) Complex.imCLM).continuous.comp K.continuous)).clm_comp
      continuous_const

namespace SmallDiskStructure

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {𝒟 : SmallDiskStructure X}
  {A : HolAtlas (E := E) X u} {β : ℝ → ℝ} {a : GluingPar X}
  {JW : ComplexAlong (E := E) (X := 𝒟.glue a X.j agreesOn_j)
    (𝒟.gluedMap a.toPlumbing β A.neckQ u)}

/-- The values of `⊕̂_a ξ` depend continuously on the values of `ξ`. -/
lemma continuous_glueForm {Y : Type*} [TopologicalSpace Y] {Ψ : Y → Form E X}
    (hΨ : ∀ y, Continuous fun w => Ψ w y) (z : 𝒟.Glued a.toPlumbing) :
    Continuous fun w => glueForm JW (Ψ w) z := by
  have hv : ∀ x p, Continuous fun w => A.formVal (Ψ w) x p := fun x p =>
    (HolAtlas.rd _ _).continuous.comp ((hΨ _).clm_apply continuous_const)
  refine Continuous.clm_comp ?_ continuous_const
  unfold preForm
  split_ifs with h
  · refine (continuous_antiExt _ _ _ _ _).comp ((HolAtlas.rdInv _ _).continuous.comp ?_)
    simp only [HolAtlas.hatTotalGlue, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact ((hv _ _).const_smul _).add ((hv _ _).neg.const_smul _)
    · exact continuous_const
  · simp only [HolAtlas.hatTotalGlue, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact hΨ _
    · exact continuous_const

end SmallDiskStructure

variable {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α α' α'' : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom)
  {D' : GoodData α'} {o' : NodeOrder α'.dom} {β' : ℝ → ℝ} {hβ' : IsCutoff β'}
  (hT' : SmallDiskStructure.TorusConstituents α'.dom)
  {D'' : GoodData α''} {o'' : NodeOrder α''.dom} {β'' : ℝ → ℝ} {hβ'' : IsCutoff β''}
  (hT'' : SmallDiskStructure.TorusConstituents α''.dom)
  {J : AlmostComplexStructure E Q}

/-- **The values of the form `Ξ(q, ξ)` depend continuously on `ξ ∈ F`.** -/
theorem continuous_liftForm (q : D.params o hβ) (z : (fam hT q).dom.S) :
    Continuous fun w : D.Fu J 0 => liftForm hT q w z :=
  continuous_const.clm_comp ((SmallDiskStructure.continuous_glueForm
    (fun y => D.centre.continuous_form (JJ := D.JJ J) y) z).clm_comp continuous_const)

/-! ## 2. The transition on the fibres -/

variable (hU : D.IsShort J) (hU' : D'.IsShort J) (hU'' : D''.IsShort J)

lemma isClosed_hatFibre (q : D.params o hβ) : IsClosed (hatFibre J q 0 : Set (D.Fu J 0)) := by
  have hc : ∀ y, Continuous fun w : D.Fu J 0 => D.formOf J w y := fun y =>
    D.centre.continuous_form (JJ := D.JJ J) y
  have e : (hatFibre J q 0 : Set (D.Fu J 0)) = {w | hatProj δ D.centre.pos.le D.centre.mono o hβ
      q.1.1 w.1 = w.1} := by
    ext w
    refine Iff.trans ?_ (D.hatProj_eq_iff (par_lt q) w).symm
    exact (mem_hatFibre).trans (and_iff_left (D.centre.formClass_form w))
  rw [e]
  exact isClosed_eq ((hatProj δ D.centre.pos.le D.centre.mono o hβ q.1.1).continuous.comp
    continuous_subtype_val) continuous_subtype_val

instance completeSpace_hatFibre (q : D.params o hβ) : CompleteSpace (hatFibre J q 0) :=
  (isClosed_hatFibre q).completeSpace_coe

variable {q : D.params o hβ} {q' : D'.params o' hβ'} {q'' : D''.params o'' hβ''}
  (Φ : StableMap.Iso (fam hT q) (fam hT' q'))

/-- The algebraic part of `fibreMap`. -/
def fibreMapₗ : hatFibre J q 0 ≃ₗ[ℝ] hatFibre J q' 0 :=
  (liftFibre hT hU q).trans
    ((Φ.fibreEquiv J D.centre.pos.le).symm.trans (liftFibre hT' hU' q').symm)

lemma pullbackForm_fibreMapₗ (w : hatFibre J q 0) :
    Φ.φ.pullbackForm (liftForm hT' q' (fibreMapₗ hT hT' hU hU' Φ w).1) = liftForm hT q w.1 := by
  have h1 : liftFibre hT' hU' q' (fibreMapₗ hT hT' hU hU' Φ w) =
      (Φ.fibreEquiv J D.centre.pos.le).symm (liftFibre hT hU q w) :=
    (liftFibre hT' hU' q').apply_symm_apply _
  have h2 := (Φ.fibreEquiv J D.centre.pos.le).apply_symm_apply (liftFibre hT hU q w)
  rw [← h1] at h2
  exact congrArg Subtype.val h2

include hU' in
/-- **Uniqueness** (p. 96): `ξ' ∈ F'` is determined by `ρ_{a'} ξ' = ξ'` and `Ξ'(q', ξ') ∘ TΦ`. -/
theorem eq_of_pullbackForm_liftForm {w₁ w₂ : D'.Fu J 0} (h₁ : w₁ ∈ hatFibre J q' 0)
    (h₂ : w₂ ∈ hatFibre J q' 0)
    (h : Φ.φ.pullbackForm (liftForm hT' q' w₁) = Φ.φ.pullbackForm (liftForm hT' q' w₂)) :
    w₁ = w₂ :=
  congrArg Subtype.val ((liftFibre hT' hU' q').injective (a₁ := ⟨w₁, h₁⟩) (a₂ := ⟨w₂, h₂⟩)
    (Subtype.ext (Φ.φ.pullbackForm_injective h)))

lemma continuous_fibreMapₗ : Continuous (fibreMapₗ hT hT' hU hU' Φ).toLinearMap := by
  refine LinearMap.continuous_of_isClosed_graph _ ?_
  have e : ((fibreMapₗ hT hT' hU hU' Φ).toLinearMap.graph :
      Set (hatFibre J q 0 × hatFibre J q' 0)) =
      ⋂ z, {p | Φ.φ.pullbackForm (liftForm hT' q' p.2.1) z = liftForm hT q p.1.1 z} := by
    ext p
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_iInter, mem_setOf_eq]
    constructor
    · intro h z
      rw [h]
      exact congrFun (pullbackForm_fibreMapₗ hT hT' hU hU' Φ p.1) z
    · intro h
      refine Subtype.ext (eq_of_pullbackForm_liftForm hT hT' hU' Φ p.2.2 (Subtype.mem _) ?_)
      exact (funext h).trans (pullbackForm_fibreMapₗ hT hT' hU hU' Φ p.1).symm
  rw [e]
  refine isClosed_iInter fun z => isClosed_eq ?_ ?_
  · exact ((continuous_liftForm hT' q' _).comp
      (continuous_subtype_val.comp continuous_snd)).clm_comp continuous_const
  · exact (continuous_liftForm hT q z).comp (continuous_subtype_val.comp continuous_fst)

/-- **The transition on the fibres** (p. 95): for an isomorphism `Φ : α_q → α'_{q'}` the topological
linear isomorphism `ξ ↦ ξ'` from the fibre of `K̂` over `q` onto the fibre of `K̂'` over `q'` with
`Ξ'(q', ξ') ∘ TΦ = Ξ(q, ξ)`. -/
def fibreMap : hatFibre J q 0 ≃L[ℝ] hatFibre J q' 0 :=
  (fibreMapₗ hT hT' hU hU' Φ).toContinuousLinearEquivOfContinuous
    (continuous_fibreMapₗ hT hT' hU hU' Φ)

/-- **`Ξ'(q', ξ') ∘ TΦ = Ξ(q, ξ)`.** -/
theorem pullbackForm_fibreMap (w : hatFibre J q 0) :
    Φ.φ.pullbackForm (liftForm hT' q' (fibreMap hT hT' hU hU' Φ w).1) = liftForm hT q w.1 :=
  pullbackForm_fibreMapₗ hT hT' hU hU' Φ w

/-- **`ξ'` is the only solution** with `ρ_{a'} ξ' = ξ'`. -/
theorem eq_fibreMap {w : hatFibre J q 0} {w' : D'.Fu J 0} (h' : w' ∈ hatFibre J q' 0)
    (h : Φ.φ.pullbackForm (liftForm hT' q' w') = liftForm hT q w.1) :
    w' = (fibreMap hT hT' hU hU' Φ w).1 :=
  eq_of_pullbackForm_liftForm hT hT' hU' Φ h' (Subtype.mem _)
    (h.trans (pullbackForm_fibreMap hT hT' hU hU' Φ w).symm)

/-- **The transition preserves the double filtration**: if `q` and `q'` are of level `n` and
`i ≤ n + 1`, the solution `ξ'` is of level `i` if `ξ` is. -/
theorem fibreMap_mem_level {n i : ℕ} (hi : i ≤ n + 1)
    (hq : SecClass (3 + n) (δ n) α.u (D.secOf q.1))
    (hq' : SecClass (3 + n) (δ n) α'.u (D'.secOf q'.1)) {w : hatFibre J q 0}
    (hw : w.1 ∈ hatFibre J q i) : (fibreMap hT hT' hU hU' Φ w).1 ∈ hatFibre J q' i := by
  let P : famFibre hT' J q' hi hq' ≃ₗ[ℝ] famFibre hT J q hi hq :=
    pullbackEquiv Φ.φ (.of J (Nat.le_add_right 3 n)
        ((mapClass_fam hT q hq).mono le_rfl le_rfl (D.centre.nonneg n)))
      (.of J (Nat.le_add_right 3 n)
        ((mapClass_fam hT' q' hq').mono le_rfl le_rfl (D'.centre.nonneg n))) Φ.comm
      (fun z => congrArg J.J (Φ.comm z)) (Nat.le_add_right 2 i) (by omega) (D.centre.nonneg i)
  let x := (liftFibreEquiv hT' hU' q' hi hq').symm (P.symm (liftFibreEquiv hT hU q hi hq ⟨w.1, hw⟩))
  have h1 : (liftFibreEquiv hT' hU' q' hi hq' x) =
      P.symm (liftFibreEquiv hT hU q hi hq ⟨w.1, hw⟩) :=
    (liftFibreEquiv hT' hU' q' hi hq').apply_symm_apply _
  have h2 := P.apply_symm_apply (liftFibreEquiv hT hU q hi hq ⟨w.1, hw⟩)
  rw [← h1] at h2
  have h3 : Φ.φ.pullbackForm (liftForm hT' q' x.1) = liftForm hT q w.1 := congrArg Subtype.val h2
  have h4 : x.1 ∈ hatFibre J q' 0 := mem_hatFibre_zero.2 (mem_hatFibre_iff.1 x.2).1
  rw [← eq_fibreMap hT hT' hU hU' Φ h4 h3]
  exact x.2

/-- **Composition**: `(Φ' ∘ Φ)_* = Φ'_* ∘ Φ_*`. -/
theorem fibreMap_trans (Φ' : StableMap.Iso (fam hT' q') (fam hT'' q'')) (w : hatFibre J q 0) :
    fibreMap hT hT'' hU hU'' (Φ.trans Φ') w =
      fibreMap hT' hT'' hU' hU'' Φ' (fibreMap hT hT' hU hU' Φ w) := by
  refine Subtype.ext (eq_fibreMap hT hT'' hU hU'' (Φ.trans Φ') (Subtype.mem _) ?_).symm
  refine (_root_.GWMemoir.General.pullbackForm_trans Φ.φ Φ'.φ _).trans ?_
  rw [pullbackForm_fibreMap, pullbackForm_fibreMap]

/-- **The isomorphisms which come from the automorphism group**: `(g_a)_* ξ = ξ ∘ Tg⁻¹`. -/
theorem fibreMap_famIso (g : StableMap.Iso α α) {q₁ : D.params o hβ} (h : q₁ = g • q)
    (w : hatFibre J q 0) :
    (fibreMap hT hT hU hU (famIso hT g h) w).1 = D.actF J g 0 w.1 := by
  refine (eq_fibreMap hT hT hU hU (famIso hT g h) ?_ (pullbackForm_liftForm hT g h w.1)).symm
  subst h
  exact mem_hatFibre_zero.2 (act_mem_hatTotal (x := (q.1, w.1)) g (mem_hatFibre_zero.1 w.2))

end GoodData

end GWMemoir.General
