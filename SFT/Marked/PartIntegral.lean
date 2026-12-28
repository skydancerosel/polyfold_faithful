import SFT.Marked.SheetIntegrable
import SFT.Marked.WordForms

/-!
# The integrals of the forms near a point, read in a chart

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§8.2 and 9.5.

* `exists_chartRep`: a family of alternating forms on the tangent spaces, read in a chart, as a family of alternating forms on the chart space.
* `exists_measurable_chart`: a Borel set in the domain of a chart is the preimage of a Borel set.
* **`partInteg M o α x₀ K`**: the integral of the form `α` of degree `n` over the part in `K` of the oriented submanifold `M ∋ x₀` of dimension `n`. For `n = 0`, when `x₀` is an isolated point of `M`, it is the value of `α` at `x₀` with the sign of `x₀`, if `x₀ ∈ K`.
* **`exists_floor_chart`**: finitely many submanifolds through `x₀` are sheets in a chart, and `partInteg` is the integral over the image sheets, for all sets `K` near `x₀` and all forms. The dimension `0` is included.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid

noncomputable section

universe u

namespace SFT

section Chart

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {k : ℕ}

/-- The family `η` of alternating forms on the chart space reads the family `α` in the chart `φ`. -/
def IsChartRep {φ : MChart X} (hφ : P.IsChart φ) (α : FormFam P k) (η : φ.model.E 0 → (φ.model.E 0) [⋀^Fin k]→ₗ[ℝ] ℝ) : Prop :=
  ∀ y : P.Level 1, P.levelVal 1 y ∈ φ.source → ∀ v : Fin k → P.tangentFiber y, η (φ (P.levelVal 1 y)) (fun i => chartVec hφ (v i).1) = α y v

/-- **Each family of alternating forms can be read in a chart.** -/
theorem exists_chartRep {φ : MChart X} (hφ : P.IsChart φ) (α : FormFam P k) : ∃ η, IsChartRep hφ α η := by
  classical
  have h1 : ∀ (y : P.Level 1) (hy : P.levelVal 1 y ∈ φ.source), ∃ g : φ.model.E 0 →ₗ[ℝ] P.tangentFiber y, g ∘ₗ fiberCoord hφ hy = LinearMap.id := fun y hy =>
    LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 fun a b hab => Subtype.ext (chartVec_injOn hφ hy (congrArg (P.levelVal 1) a.2) (congrArg (P.levelVal 1) b.2) hab))
  choose g hg using h1
  refine ⟨fun z => if h : ∃ y : P.Level 1, P.levelVal 1 y ∈ φ.source ∧ φ (P.levelVal 1 y) = z then (α h.choose).compLinearMap (g h.choose h.choose_spec.1) else 0, fun y hy v => ?_⟩
  have h2 : ∃ y' : P.Level 1, P.levelVal 1 y' ∈ φ.source ∧ φ (P.levelVal 1 y') = φ (P.levelVal 1 y) := ⟨y, hy, rfl⟩
  have h3 : h2.choose = y := P.levelVal_injective 1 (φ.toPartialEquiv.injOn h2.choose_spec.1 hy h2.choose_spec.2)
  simp only [dif_pos h2]
  have h4 : ∀ (y' : P.Level 1) (hy' : P.levelVal 1 y' ∈ φ.source), y' = y → (α y').compLinearMap (g y' hy') (fun i => chartVec hφ (v i).1) = α y v := by
    rintro y' hy' rfl
    refine congrArg (α y') (funext fun i => ?_)
    exact LinearMap.congr_fun (hg y' hy') (v i)
  exact h4 _ h2.choose_spec.1 h3

/-- **A Borel set in the domain of a chart is the preimage of a Borel set.** -/
theorem exists_measurable_chart (φ : MChart X) [MeasurableSpace (φ.model.E 0)] [BorelSpace (φ.model.E 0)] {K : Set X} (hK : MeasurableSet[borel X] K) (hKs : K ⊆ φ.source) :
    ∃ B : Set (φ.model.E 0), MeasurableSet B ∧ K = φ.source ∩ φ ⁻¹' B := by
  let f : φ.source → φ.model.E 0 := fun x => φ x
  have hf : IsInducing f := by
    refine ⟨le_antisymm ?_ ?_⟩
    · exact continuous_iff_le_induced.1 (continuousOn_iff_continuous_restrict.1 φ.continuousOn_toFun)
    · intro U hU
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      obtain ⟨W, hW, hWe⟩ := continuousOn_iff'.1 φ.continuousOn_invFun V hV
      refine isOpen_induced_iff.2 ⟨W, hW, ext fun x => ?_⟩
      have h1 := φ.mapsTo_model x x.2
      have h2 := φ.symm_apply_apply x.2
      constructor
      · intro hx
        have h3 : φ x ∈ φ.symm ⁻¹' V ∩ φ.model.O := hWe ▸ ⟨hx, h1⟩
        change (x : X) ∈ V
        rw [← h2]; exact h3.1
      · intro hx
        have h3 : φ x ∈ W ∩ φ.model.O := hWe ▸ ⟨show φ.symm (φ x) ∈ V from h2.symm ▸ hx, h1⟩
        exact h3.1
  have h1 : MeasurableSet[borel φ.source] ((↑) ⁻¹' K : Set φ.source) := by
    have h2 : @Measurable _ _ (borel φ.source) (borel X) ((↑) : φ.source → X) := @Continuous.borel_measurable _ _ _ _ _ continuous_subtype_val
    exact h2 hK
  have h3 : borel φ.source = MeasurableSpace.comap f (borel (φ.model.E 0)) := by
    rw [← borel_comap, ← hf.eq_induced]
  rw [h3] at h1
  obtain ⟨B, hB, hBe⟩ := h1
  refine ⟨B, by rwa [BorelSpace.measurable_eq (α := φ.model.E 0)], ext fun x => ⟨fun hx => ⟨hKs hx, ?_⟩, fun hx => ?_⟩⟩
  · exact (hBe.superset (show (⟨x, hKs hx⟩ : φ.source) ∈ _ from hx))
  · exact (hBe.subset (show (⟨x, hx.1⟩ : φ.source) ∈ _ from hx.2))

end Chart

section Part

variable {A : EP.{u}} {n : ℕ}

open Classical in
/-- **The integral of `α` over the part in `K` of the oriented submanifold `M ∋ x₀`** of dimension `n`. In dimension `0` the point `x₀` counts with its sign. -/
def partInteg (M : Set A.Obj) (o : A.X.PObj.SubmanifoldOrientation M n) (α : A.X.epForms n) (x₀ : A.X.PObj.Level 1) (K : Set A.Obj) : ℝ :=
  if n = 0 then if A.X.PObj.levelVal 1 x₀ ∈ K then (if (o.frames (A.X.PObj.levelVal 1 x₀)).Nonempty then 1 else -1) * α.1 x₀ (fun _ => 0) else 0
  else (A.epFormsInftyEval n).msInteg (A.epFormsInftyOf n 0 α) M o.tangent (K ∩ M)

/-- The value of the form on tangent vectors of a submanifold. -/
theorem ev_epFormsInftyOf (hn : 0 < n) (α : A.X.epForms n) {N : Set A.Obj} (hN : A.X.PObj.IsSmoothSubmanifold N) (y : A.X.PObj.Level 1) (hy : A.X.PObj.levelVal 1 y ∈ N) (v : Fin n → A.X.PObj.tangentFiber y)
    (hv : ∀ i, (v i).1 ∈ A.X.PObj.submanifoldTangent N (A.X.PObj.levelVal 1 y)) : (A.epFormsInftyEval n).ev (A.epFormsInftyOf n 0 α) (fun i => (v i).1) = α.1 y v :=
  (A.epFormsInftyEval_of_zero n α hN hy hv).trans (evalFamily_eq hn α.1 v)

/-- The tangent vectors of a frame as elements of the tangent space at the point of level `1`. -/
theorem exists_level_frame {N : Set A.Obj} (hN : A.X.PObj.IsSmoothSubmanifold N) {a : A.Obj} (ha : a ∈ N) {v : Fin n → A.X.PObj.TangentSpace} (hv : ∀ i, v i ∈ A.X.PObj.submanifoldTangent N a) :
    ∃ (y : A.X.PObj.Level 1) (w : Fin n → A.X.PObj.tangentFiber y), A.X.PObj.levelVal 1 y = a ∧ ∀ i, (w i).1 = v i := by
  have h1 : a ∈ A.X.PObj.levelSet 1 := A.X.PObj.smoothSet_subset_levelSet 1 (hN.subset_smoothSet ha)
  exact ⟨A.X.PObj.levelMk 1 a h1, fun i => ⟨v i, A.X.PObj.levelVal_injective 1 (hv i).1⟩, rfl, fun _ => rfl⟩

/-- In dimension `0` a submanifold in one graph chart is a point. -/
theorem eq_of_graphChart_zero {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {N : Set X} (c : P.GraphChart 0 N) {a b : X} (ha : a ∈ N) (hb : b ∈ N) : a = b := by
  rw [← c.q_coord' ha, Subsingleton.elim (c.coord a) (c.coord b), c.q_coord' hb]

/-- The integral over a sheet depends only on the points of the sheet in the set. -/
theorem Sheet.integ_congr_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (S : Sheet E m) (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {K K' : Set E} (h : ∀ y ∈ S.carrier, y ∈ K ↔ y ∈ K') : S.integ η K = S.integ η K' := by
  have h1 : S.par K = S.par K' := ext fun u => and_congr_right fun hu => h _ (mem_image_of_mem _ hu)
  unfold Sheet.integ
  rw [h1]

set_option maxHeartbeats 800000 in
/-- **The submanifolds through `x₀` in a chart.** Near `x₀` they are sheets in the chart `ψ`, the forms are integrable over them, and `partInteg` is the integral over the image sheets. -/
theorem exists_floor_chart {κ : Type*} [Finite κ] {M : κ → Set A.Obj} (hM : ∀ j, A.X.PObj.IsSubmanifoldOfDim (M j) n) (hMm : 0 < n → ∀ j, M j ∈ (A.epFormsInftyEval n).msheets) (o : ∀ j, A.X.PObj.SubmanifoldOrientation (M j) n)
    {x₀ : A.X.PObj.Level 1} (hx : ∀ j, A.X.PObj.levelVal 1 x₀ ∈ M j) {ψ : MChart A.Obj} (hψ : A.X.PObj.IsChart ψ) (hxψ : A.X.PObj.levelVal 1 x₀ ∈ ψ.source) [MeasurableSpace (ψ.model.E 0)] [BorelSpace (ψ.model.E 0)] :
    ∃ (V : Set A.Obj) (hV : IsOpen V) (c : ∀ j, A.X.PObj.GraphChart n (M j ∩ V)) (h : ∀ j, IsSheetMap (c j) ψ (chartVec hψ)), A.X.PObj.levelVal 1 x₀ ∈ V ∧ V ⊆ ψ.source ∧ ∀ (α : A.X.epForms n) (η : ψ.model.E 0 → (ψ.model.E 0) [⋀^Fin n]→ₗ[ℝ] ℝ), IsChartRep hψ α.1 η →
      (∀ j (B : Set (ψ.model.E 0)), IntegrableOn (((h j).imageSheet ((o j).restrict hV).tangent).dens η) (((h j).imageSheet ((o j).restrict hV).tangent).par B)) ∧
      ∀ j (K : Set A.Obj) (B : Set (ψ.model.E 0)), MeasurableSet[borel A.Obj] K → K ⊆ V → K = ψ.source ∩ ψ ⁻¹' B → partInteg (M j) (o j) α x₀ K = ((h j).imageSheet ((o j).restrict hV).tangent).integ η B := by
  classical
  obtain ⟨V₀, hV₀, hxV₀, hVψ, h0⟩ := exists_sheets_chart hM hψ hxψ
  choose c₀ h₀ using fun j => h0 j (hx j)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨V₀, hV₀, c₀, h₀, hxV₀, hVψ, fun α η hη => ⟨fun j B => ?_, fun j K B _ hKV hK => ?_⟩⟩
    · have : IsFiniteMeasure (volume : Measure (Par 0)) := by rw [volume_euclideanSpace_eq_dirac]; infer_instance
      exact (Integrable.of_finite (μ := (volume : Measure (Par 0)))).integrableOn
    · have hxN : A.X.PObj.levelVal 1 x₀ ∈ M j ∩ V₀ := ⟨hx j, hxV₀⟩
      have h1 : (0 : Par 0) = (c₀ j).coord (A.X.PObj.levelVal 1 x₀) := Subsingleton.elim _ _
      rw [Sheet.integ_dim_zero, partInteg, if_pos rfl]
      have h2 : ((h₀ j).imageSheet ((o j).restrict hV₀).tangent).φ 0 = ψ (A.X.PObj.levelVal 1 x₀) := by rw [h1]; exact (h₀ j).φ_imageSheet _ hxN
      refine if_congr ?_ ?_ rfl
      · constructor
        · intro hx1
          refine ⟨h1 ▸ (c₀ j).coord_mem_dom hxN, ?_⟩
          change _ ∈ B
          rw [h2]; exact (hK.subset hx1).2
        · intro hx1
          have h3 : ((h₀ j).imageSheet ((o j).restrict hV₀).tangent).φ 0 ∈ B := hx1.2
          rw [h2] at h3
          exact hK.superset ⟨hxψ, h3⟩
      · rw [h2]
        refine congrArg₂ (· * ·) ?_ ?_
        · change _ = (c₀ j).frameSgn ((o j).restrict hV₀).tangent ((c₀ j).q 0)
          rw [h1, (c₀ j).q_coord' hxN, (c₀ j).frameSgn_tangent]
          refine if_congr ⟨fun ⟨v, hv⟩ => ?_, fun hv => ⟨_, hv⟩⟩ rfl rfl
          rw [Subsingleton.elim ((c₀ j).tvec (A.X.PObj.levelVal 1 x₀)) v]; exact hv
        · refine (hη x₀ hxψ fun _ => 0).symm.trans (congrArg (η _) (Subsingleton.elim _ _))
  · choose U hU hxU hint using fun j => exists_restrict_integrable (A.epFormsInftyEval n) (h₀ j).dim (c₀ j) ⟨hx j, hxV₀⟩
    have hO : IsOpen (V₀ ∩ ⋂ j, U j) := hV₀.inter (isOpen_iInter_of_finite hU)
    have h1 : ∀ j, ∃ c : A.X.PObj.GraphChart n (M j ∩ (V₀ ∩ ⋂ j, U j)), IsSheetMap c ψ (chartVec hψ) ∧ ∀ ω, IntegrableOn (fun u => (A.epFormsInftyEval n).ev ω (c.tvec (c.q u))) c.dom volume := fun j => by
      have he : M j ∩ (V₀ ∩ ⋂ i, U i) = M j ∩ V₀ ∩ ⋂ i, U i := (inter_assoc _ _ _).symm
      rw [he]
      refine ⟨(c₀ j).restrict (isOpen_iInter_of_finite hU), (h₀ j).restrict _, fun ω => (hint j ω).mono_set ?_⟩
      exact image_mono (inter_subset_inter_right _ (iInter_subset _ j))
    choose c h hi using h1
    refine ⟨_, hO, c, h, ⟨hxV₀, mem_iInter.2 hxU⟩, inter_subset_left.trans hVψ, fun α η hη => ?_⟩
    have key : ∀ j, ∀ a ∈ M j ∩ (V₀ ∩ ⋂ j, U j), (A.epFormsInftyEval n).ev (A.epFormsInftyOf n 0 α) ((c j).tvec a) = η (ψ a) fun i => chartVec hψ ((c j).tvec a i) := fun j a ha => by
      obtain ⟨y, w, rfl, hw⟩ := exists_level_frame (h j).dim.1 ha fun i => (c j).tvec_mem ha i
      have h2 : (c j).tvec (A.X.PObj.levelVal 1 y) = fun i => (w i).1 := funext fun i => (hw i).symm
      have h3 : ∀ i, (w i).1 ∈ A.X.PObj.submanifoldTangent (M j ∩ (V₀ ∩ ⋂ j, U j)) (A.X.PObj.levelVal 1 y) := fun i => by rw [hw i]; exact (c j).tvec_mem ha i
      rw [h2, ev_epFormsInftyOf hn α (h j).dim.1 y ha w h3]
      exact (hη y (hVψ ha.2.1) w).symm
    refine ⟨fun j B => integrableOn_dens_imageSheet (h j) _ hn (hi j) (key j) B, fun j K B mK hKV hK => ?_⟩
    rw [partInteg, if_neg hn.ne', msInteg_eq_integ_chart hn (hMm hn j) (o j) hO (h j) ⟨(h j).dim, c j, hi j⟩ (key j) (A := K ∩ M j) (fun z hz => ⟨hz.2, hKV hz.1⟩)
      (SheetNullSets.isMeasIn_inter_iff.2 (SheetNullSets.isMeasIn_of_borel mK))]
    refine Sheet.integ_congr_set _ _ fun z hz => ?_
    rw [(h j).carrier_imageSheet] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    constructor
    · rintro ⟨b, hb, hba⟩
      have h2 : ψ b ∈ B := (hK.subset hb.1).2
      exact hba ▸ h2
    · exact fun h2 => ⟨a, ⟨hK.superset ⟨hVψ ha.2.1, h2⟩, ha.1⟩, rfl⟩

end Part

end SFT
