import SFT.Perturbation.InductionStatements
import SFT.Perturbation.VisibleLimitsFinal
import SFT.Perturbation.EndBlindBuildings
import SFT.Perturbation.ProductPositionPairs
import SFT.Perturbation.ScaledPairs
import SFT.Perturbation.GermGluing

/-!
# Tools for the induction step

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, 5.4.

* `exists_over_eq`, `exists_pullΛ`: open saturated sets of objects and functors on `W` over such sets come from the space of buildings and from the pairs (building, form);
* **`mem_scaledPairs_iff`**: the solutions `∂̄x = t e`, `Λ(x, e) > 0` in the model `W → X` and in terms of buildings;
* `isOpen_floors_le`: the number of floors is upper semicontinuous;
* **`mem_prodSols_zero`**: a holomorphic building is a product of solutions with `t = 0`;
* `piece_lt`, `EarlierGood.isGood_piece`, `floors_lt_height`: for products of solutions the classes of the pieces are before `a`, and the number of floors is at most the height of `a`;
* **`HasNeckRep.exists_EBSet`**, **`endBlind_of_hasNeckRep`** (D1.9): (EB) near a compact set of solutions, from the statement `visibleLimitsNear` on visible limits, if `Λ` has at every point of the set one section structure which does not see the large depths;
* `hasNeckRep_of_interior`: this holds at the points with one floor of a connected class for the multisections of `ebClass`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Sets of objects and functors -/

theorem g_eq_iff (R : CRRep δ) {x y : R.S.A.Obj} : R.g x = R.g y ↔ R.S.A.X.π x = R.S.A.X.π y := R.S.γ.injective.eq_iff

theorem surjective_g (R : CRRep δ) : Function.Surjective R.g := fun z => by
  obtain ⟨x, hx⟩ := R.S.A.X.surjective_π (R.S.γ.symm z)
  exact ⟨x, (congrArg R.S.γ hx).trans (R.S.γ.apply_symm_apply z)⟩

theorem isOpen_image_g (R : CRRep δ) {O : Set R.S.A.Obj} (hO : IsOpen O) : IsOpen (R.g '' O) := by
  have h := R.S.γ.isOpenMap _ (R.S.A.X.proposition_7_1_8 O hO)
  rwa [image_image] at h

theorem continuous_g (R : CRRep δ) : Continuous R.g := R.S.γ.continuous.comp R.S.A.X.continuous_π

/-- Open saturated sets of objects are the preimages of open sets of buildings. -/
theorem exists_over_eq (R : CRRep δ) {O : Set R.S.A.Obj} (hO : IsOpen O) (hs : R.S.A.X.IsSaturated O) : ∃ V : Set (BldSpace δ), IsOpen V ∧ R.over V = O := by
  refine ⟨R.g '' O, isOpen_image_g R hO, Subset.antisymm ?_ fun x hx => mem_image_of_mem _ hx⟩
  rintro x ⟨y, hy, h⟩
  obtain ⟨φ, rfl, rfl⟩ := R.S.A.X.π_eq_π_iff.1 ((g_eq_iff R).1 h)
  exact R.S.A.X.isSaturated_iff.1 hs φ hy

theorem over_subset_iff (R : CRRep δ) {V V' : Set (BldSpace δ)} : R.over V ⊆ R.over V' ↔ V ⊆ V' := by
  refine ⟨fun h z hz => ?_, fun h x hx => h hx⟩
  obtain ⟨x, rfl⟩ := surjective_g R z
  exact h hz

/-- **A functor over `V` on the vectors comes from a function of the pairs (building, form).** -/
theorem exists_pullΛ (R : CRRep δ) {V : Set (BldSpace δ)} {Λ₀ : R.S.A.W → ℚ≥0} (h : IsWFunctorOn R.S.A (R.over V) Λ₀) : ∃ Λ : FormSpace δ → ℚ≥0, ∀ w, R.S.A.P w ∈ R.over V → pullΛ R Λ w = Λ₀ w := by
  have hs : Function.Surjective fun w : R.S.A.W => R.S.Γ (R.S.A.E.toEpGroupoid.π w) := R.S.Γ.surjective.comp R.S.A.E.toEpGroupoid.surjective_π
  refine ⟨fun z => Λ₀ (hs z).choose, fun w hw => ?_⟩
  have h1 : R.S.A.E.toEpGroupoid.π w = R.S.A.E.toEpGroupoid.π (hs (R.S.Γ (R.S.A.E.toEpGroupoid.π w))).choose := (R.S.Γ.injective (hs (R.S.Γ (R.S.A.E.toEpGroupoid.π w))).choose_spec).symm
  obtain ⟨q, h2, h3⟩ := R.S.A.E.toEpGroupoid.π_eq_π_iff.1 h1
  change Λ₀ (hs (R.S.Γ (R.S.A.E.toEpGroupoid.π w))).choose = Λ₀ w
  rw [← h3, ← h2]
  have h4 : R.S.A.P (R.S.A.E.toEpGroupoid.src q) ∈ R.over V := by rw [h2]; exact hw
  have h5 : R.g (R.S.A.P (R.S.A.E.toEpGroupoid.tgt q)) = R.g (R.S.A.P (R.S.A.E.toEpGroupoid.src q)) := by
    rw [← formBase_Γ, ← formBase_Γ, R.S.A.E.toEpGroupoid.π_eq_π_iff.2 ⟨q, rfl, rfl⟩]
  exact h q h4 (show R.g _ ∈ V from h5 ▸ h4)

theorem eqNear_pullΛ (R : CRRep δ) {Λ Λ' : FormSpace δ → ℚ≥0} {V : Set (BldSpace δ)} (hV : IsOpen V) (h : ∀ w, formBase w ∈ V → Λ w = Λ' w) {x : R.S.A.Obj} (hx : R.g x ∈ V) : EqNear (pullΛ R Λ) (pullΛ R Λ') x :=
  ⟨R.over V, R.isOpen_over hV, hx, fun w hw => h _ (by rw [formBase_Γ]; exact hw)⟩

/-- Equality over `V`, in the two languages. -/
theorem eq_of_pullΛ_eq (R : CRRep δ) {Λ Λ' : FormSpace δ → ℚ≥0} {V : Set (BldSpace δ)} (h : ∀ w, R.S.A.P w ∈ R.over V → pullΛ R Λ w = pullΛ R Λ' w) (w : FormSpace δ) (hw : formBase w ∈ V) : Λ w = Λ' w := by
  obtain ⟨u, rfl⟩ := (R.S.Γ.surjective.comp R.S.A.E.toEpGroupoid.surjective_π) w
  exact h u (by change R.g _ ∈ V; rw [← formBase_Γ]; exact hw)

/-- If the germs agree at `x`, the functions agree over a neighbourhood of the class of `x`. -/
theorem exists_eq_of_eqNear (R : CRRep δ) {Λ Λ' : FormSpace δ → ℚ≥0} {x : R.S.A.Obj} (h : EqNear (pullΛ R Λ) (pullΛ R Λ') x) : ∃ V : Set (BldSpace δ), IsOpen V ∧ R.g x ∈ V ∧ ∀ w, formBase w ∈ V → Λ w = Λ' w := by
  obtain ⟨O, hO, hx, he⟩ := h
  refine ⟨R.g '' O, isOpen_image_g R hO, mem_image_of_mem _ hx, eq_of_pullΛ_eq R ?_⟩
  rintro w ⟨y, hy, h1⟩
  obtain ⟨φ, h2, h3⟩ := R.S.A.X.π_eq_π_iff.1 ((g_eq_iff R).1 h1).symm
  let u : R.S.A.P ⁻¹' {R.S.A.X.src φ} := ⟨w, h2.symm⟩
  have h4 : R.S.A.E.toEpGroupoid.π (R.S.A.E.μ ⟨(φ, w), h2.symm⟩) = R.S.A.E.toEpGroupoid.π w := EpStrongBundle.π_μ _ _
  have h5 := he (R.S.A.E.μ ⟨(φ, w), h2.symm⟩) (by rw [R.S.A.E.P_μ]; change R.S.A.X.tgt φ ∈ O; rw [h3]; exact hy)
  rwa [pullΛ, pullΛ, h4] at h5

/-! ## 2. Buildings and objects -/

/-- The class of the building over an object of a trivialization. -/
theorem buildingClass_bld {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) {y : R.S.A.Obj} (hy : y ∈ T.V) : buildingClass δ (T.bld y) = R.g y := by
  have h0 : R.S.A.P ((0 : R.S.A.P ⁻¹' {y}) : R.S.A.W) = y := (0 : R.S.A.P ⁻¹' {y}).2
  have h := congrArg formBase (ChartTriv.π_form hy (0 : R.S.A.P ⁻¹' {y}))
  rw [formBase_Γ, h0] at h
  rw [h]
  exact buildingClass_eq_iff _ |>.2 ⟨Building.Iso.refl _⟩

/-- Every form on the building over `x` is, up to an automorphism of the building, the form of a vector over `x`. -/
theorem exists_vec {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (e : (T.bld x).mu δ 0) : ∃ (w : R.S.A.P ⁻¹' {x}) (f : (T.bld x).Iso (T.bld x)), f.act 0 (T.form x w) = e := by
  obtain ⟨w₀, h₀⟩ := (R.S.Γ.surjective.comp R.S.A.E.toEpGroupoid.surjective_π) ((formsFunctor δ).groupoid.π (Building.pair (T.bld x) (ChartData.name (T.pt x).1) e))
  replace h₀ : R.S.Γ (R.S.A.E.toEpGroupoid.π w₀) = _ := h₀
  have h1 : R.g (R.S.A.P w₀) = R.g x := by
    rw [← formBase_Γ, h₀, ← buildingClass_bld T T.mem]
    exact ((buildingClass_eq_iff _).2 ⟨Building.Iso.refl _⟩).symm
  obtain ⟨φ, h2, h3⟩ := R.S.A.X.π_eq_π_iff.1 ((g_eq_iff R).1 h1)
  have h4 : R.S.A.E.toEpGroupoid.π (R.S.A.E.μ ⟨(φ, w₀), h2.symm⟩) = R.S.A.E.toEpGroupoid.π w₀ := EpStrongBundle.π_μ _ _
  let w : R.S.A.P ⁻¹' {x} := ⟨R.S.A.E.μ ⟨(φ, w₀), h2.symm⟩, (R.S.A.E.P_μ _).trans h3⟩
  have h5 := ChartTriv.π_form T.mem w
  rw [show (w : R.S.A.W) = R.S.A.E.μ ⟨(φ, w₀), h2.symm⟩ from rfl, h4, h₀] at h5
  obtain ⟨f, hf⟩ := Building.exists_iso_of_π_pair h5.symm
  exact ⟨w, f, hf⟩

/-- **The solutions `∂̄x = t e`, `Λ(x, e) > 0`** in the model and in terms of buildings. -/
theorem exists_form_iff {R : CRRep δ} (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (Λ : FormSpace δ → ℚ≥0) {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α = R.g x) (t : ℝ) :
    (∃ e : R.S.A.P ⁻¹' {x}, 0 < pullΛ R Λ e ∧ R.F x = ((t • e : R.S.A.P ⁻¹' {x}) : R.S.A.W)) ↔ ∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = t • e := by
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  have hs : R.S.A.P (R.F x) = x := R.hF.1.1 x
  have hc := ChartTriv.form_section hR T.mem hs
  have hπ : ∀ w : R.S.A.P ⁻¹' {x}, pullΛ R Λ w = Λ (formClass (T.bld x) (Building.Forms.up _ (T.form x w))) := fun w => by
    rw [pullΛ, ChartTriv.π_form T.mem w]
    exact congrArg Λ ((Building.π_pair_act (Building.Iso.refl _) _ none _).trans (by rw [Building.Iso.act_refl]; rfl))
  -- the statement for the building of the trivialization
  have key : (∃ e : R.S.A.P ⁻¹' {x}, 0 < pullΛ R Λ e ∧ R.F x = ((t • e : R.S.A.P ⁻¹' {x}) : R.S.A.W)) ↔ ∃ e : (T.bld x).Forms, 0 < Λ (formClass (T.bld x) e) ∧ (T.bld x).cr = t • e := by
    constructor
    · rintro ⟨w, h1, h2⟩
      refine ⟨_, hπ w ▸ h1, ?_⟩
      have h3 : (⟨R.F x, hs⟩ : R.S.A.P ⁻¹' {x}) = t • w := Subtype.ext h2
      rw [h3, map_smul] at hc
      exact ULift.ext _ _ hc.symm
    · rintro ⟨e, h1, h2⟩
      obtain ⟨w, f, hf⟩ := exists_vec T e.down
      have h3 : formClass (T.bld x) (Building.Forms.up _ (T.form x w)) = formClass (T.bld x) e := by
        rw [← formClass_iso f]
        exact congrArg _ (ULift.ext _ _ hf)
      refine ⟨w, by rw [hπ, h3]; exact h1, congrArg Subtype.val (ChartTriv.form_injective T.mem (?_ : T.form x ⟨R.F x, hs⟩ = T.form x (t • w)))⟩
      rw [hc, map_smul]
      refine (f.act 0).injective ((Building.act_crSection f).trans ?_)
      rw [map_smul, hf]
      exact congrArg ULift.down h2
  rw [key]
  obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hα.symm)
  constructor
  · rintro ⟨e, h1, h2⟩
    exact ⟨f.actCLE e, by rwa [formClass_iso], by rw [← Building.actCLE_cr f, h2, map_smul]⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨f.symm.actCLE e, by rwa [formClass_iso], by rw [← Building.actCLE_cr f.symm, h2, map_smul]⟩

/-! ## 3. The number of floors, and products of solutions -/

/-- **The number of floors is upper semicontinuous.** -/
theorem isOpen_floors_le (m : ℕ) : IsOpen {z : BldSpace δ | floors δ z ≤ m} := isOpen_iff_mem_nhds.2 fun z hz => by
  obtain ⟨α, rfl⟩ := (buildingsData δ).gct.toGroupoidStr.surjective_π z
  filter_upwards [eventually_profile α] with z' h
  obtain ⟨β, rfl⟩ := (buildingsData δ).gct.toGroupoidStr.surjective_π z'
  exact (h β rfl).1.trans hz

theorem exists_buildingClass (z : BldSpace δ) : ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z := by
  obtain ⟨⟨α, m⟩, rfl⟩ := (buildingsData δ).gct.toGroupoidStr.surjective_π z
  exact ⟨α, (buildingClass_eq_iff m).2 ⟨Building.Iso.refl _⟩⟩

theorem floors_buildingClass (α : Building H 3 (δ.δ 0).δ) : floors δ (buildingClass δ α) = α.data.top := rfl

theorem mem_classSet_iff {a : BClass H} {α : Building H 3 (δ.δ 0).δ} : buildingClass δ α ∈ classSet δ a ↔ α.cls = a := π_mem_classSet (α, none)

/-- An object lies in the boundary if and only if its building has at least two floors. -/
theorem mem_boundary_iff (R : CRRep δ) {x : R.S.A.Obj} : x ∈ R.S.A.X.PObj.boundary ↔ 1 ≤ floors δ (R.g x) := by
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  rw [(T.rep T.mem).mem_boundary_iff, ← buildingClass_bld T T.mem]
  exact Iff.rfl

variable {R : CRRep δ} {ρ : EndStraightening H} {𝒟 : BClass H → ClassData δ} {a : BClass H}

theorem EarlierGood.notMem_empty (h : EarlierGood R ρ 𝒟 a) {b : BClass H} (hb : ((𝒟 b).U).Nonempty) : b ∉ emptyClasses δ := fun hb' => by
  rw [h.1 b hb'] at hb
  exact hb.elim fun _ h => h

/-- The classes of the pieces come before `a`, if they have holomorphic buildings and `α` has at least two floors for connected `a`. -/
theorem piece_lt (hc : ModuliCompact δ) {α : Building H 3 (δ.δ 0).δ} (hα : α.cls = a) (ht : a.IsConn → 1 ≤ α.data.top) (h : ∀ p : α.floorPieces, (α.piece p).cls ∉ emptyClasses δ) (p : α.floorPieces) : (α.piece p).cls.Lt δ a := by
  have hf : α.cls.height δ < ⊤ := by rw [Building.height_cls]; exact hc.maxHeight_lt_top _
  rcases α.cls_piece hf h p with h1 | ⟨h1, h2, -⟩
  · exact hα ▸ h1
  · exact absurd (ht (hα ▸ h1)) (by rw [h2]; exact Nat.not_succ_le_zero 0)

/-- **The conditions for the pieces of a product of solutions**: their classes have holomorphic buildings and come before `a`, so the data of the pieces satisfy (I1)–(I6). -/
theorem EarlierGood.isGood_piece (hc : ModuliCompact δ) (h : EarlierGood R ρ 𝒟 a) {p : Building H 3 (δ.δ 0).δ} {t : ℝ} (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a) (b : p.floorPieces) :
    (p.piece b).cls ∉ emptyClasses δ ∧ (p.piece b).cls.Lt δ a ∧ IsGood R ρ 𝒟 (p.piece b).cls := by
  obtain ⟨h1, h2, -, h4⟩ := mem_prodSols.1 hp
  have h5 : ∀ b : p.floorPieces, (p.piece b).cls ∉ emptyClasses δ := fun b => h.notMem_empty ⟨_, (h4 b).1⟩
  have h6 := piece_lt hc h1 h2 h5 b
  exact ⟨h5 b, h6, h.2 _ (h5 b) h6⟩

/-- **The number of floors** of a building whose pieces have classes with holomorphic buildings is at most the height of its class. -/
theorem floors_lt_height {α : Building H 3 (δ.δ 0).δ} (hα : α.cls = a) (h : ∀ p : α.floorPieces, (α.piece p).cls ∉ emptyClasses δ) : ((α.data.top + 1 : ℕ) : ℕ∞) ≤ a.height δ := by
  have h1 : ∀ p : α.floorPieces, maxHeight δ (α.piece p).inv ≠ 0 := fun p => by rw [← Building.height_cls]; exact h p
  have h2 := Building.sum_maxHeight_le h1
  rw [← hα, Building.height_cls]
  refine le_trans ?_ h2
  have h3 : ∀ i : Fin (α.data.top + 1), ∃ p : α.floorPieces, Building.pieceFloor p = i := fun i => by
    obtain ⟨x, hx, hx'⟩ := α.isBuilding.nontrivial i (Nat.lt_succ_iff.1 i.2)
    obtain ⟨c, hc⟩ := Building.exists_pieceSet hx'
    exact ⟨c, (Building.floor_of_mem_pieceSet hc).symm.trans hx⟩
  choose f hf using h3
  have h4 : Function.Injective f := fun i j hij => Fin.ext (by rw [← hf i, ← hf j, hij])
  have h5 := Fintype.card_le_of_injective f h4
  rw [Fintype.card_fin] at h5
  calc ((α.data.top + 1 : ℕ) : ℕ∞) ≤ (Fintype.card α.floorPieces : ℕ∞) := by exact_mod_cast h5
    _ = ∑ _p : α.floorPieces, (1 : ℕ∞) := by simp
    _ ≤ ∑ p : α.floorPieces, maxHeight δ (α.piece p).inv := Finset.sum_le_sum fun p _ => Order.one_le_iff_ne_zero.2 (h1 p)

/-- **Holomorphic buildings are products of solutions** with `t = 0`. -/
theorem mem_prodSols_zero (hc : ModuliCompact δ) (h : EarlierGood R ρ 𝒟 a) {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (ha : α.cls = a) (ht : a.IsConn → 1 ≤ α.data.top) : (buildingClass δ α, (0 : ℝ)) ∈ prodSols 𝒟 a := by
  have h1 : ∀ p : α.floorPieces, (α.piece p).IsHolomorphic := fun p => by
    rw [← Building.cr_eq_zero_iff, ← Building.resForm_cr, Building.cr_eq_zero_iff.2 hα]
    exact Building.Forms.ext_eval fun y v => by rw [Building.resForm_eval]; rfl
  refine mem_prodSols.2 ⟨ha, ht, hα.cylHolomorphic, fun p => ?_⟩
  have h2 := h.2 _ (h1 p).cls_notMem (piece_lt hc ha ht (fun p => (h1 p).cls_notMem) p)
  have h3 := h2.hol _ (h1 p) rfl
  refine ClassData.mem_sols.2 ⟨h3, ⟨le_rfl, zero_le_one⟩, ?_⟩
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ (α.piece p))
  obtain ⟨e, he⟩ := ((ebClass R).hasRepNear (h2.multi.2 x (h2.sub (by rw [hx]; exact h3)))).exists_pos
  obtain ⟨β, e', h4⟩ := exists_formClass (R.S.Γ (R.S.A.E.toEpGroupoid.π (e : R.S.A.W)))
  have h5 : buildingClass δ β = buildingClass δ (α.piece p) := by
    rw [← hx, ← formBase_formClass β e', h4, formBase_Γ, show R.S.A.P (e : R.S.A.W) = x from e.2]
  obtain ⟨f⟩ := buildingClass_eq.1 h5
  refine ⟨f.actCLE e', by rw [formClass_iso, h4]; exact he, ?_⟩
  rw [zero_smul]
  exact Building.cr_eq_zero_iff.2 (h1 p)

/-! ## 4. The collar formula and the neck condition depend on the germ -/

/-- The collar formula near `p` depends only on `Λ` near `p`. -/
theorem IsCollar.congr {p : Building H 3 (δ.δ 0).δ} {Λ Λ' : FormSpace δ → ℚ≥0} (h : IsCollar ρ 𝒟 p Λ) {V : Set (BldSpace δ)} (hV : IsOpen V) (hp : buildingClass δ p ∈ V) (he : ∀ w, formBase w ∈ V → Λ' w = Λ w) : IsCollar ρ 𝒟 p Λ' := by
  intro X Xb Φ Φb hX hXb
  obtain ⟨ε, h1, h2⟩ := ChartData.exists_ball_class hX hV (by rwa [← buildingClass_eq.2 ⟨Φ⟩])
  filter_upwards [h X Xb Φ Φb hX hXb] with σ hσ U hU 𝒩
  filter_upwards [hσ U hU 𝒩] with L hL
  filter_upwards [hL, Metric.ball_mem_nhds _ h1] with x h3 h4 hx
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, hU', D, hD, hN, hG⟩ := h3 hx
  refine ⟨α, Ψ₀, q, hq, β, Ψ, hU', D, hD, hN, fun e => ?_⟩
  rw [he _ (by rw [formBase_formClass, buildingClass_eq.2 ⟨Ψ₀⟩]; exact h2 x hx h4)]
  exact hG e

theorem IsNeckBlind.mono {x : R.S.A.Obj} {T : ChartTriv R x} {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} {L : ℝ} {O O' : Set R.S.A.Obj} {s : R.S.A.Obj → R.S.A.W} (h : IsNeckBlind T d L O s) (hO : O' ⊆ O) : IsNeckBlind T d L O' s :=
  ⟨fun y hy => h.vanish y (hO hy), fun y hy y' hy' => h.same y (hO hy) y' (hO hy')⟩

/-- The neck condition at `z` depends only on `Λ` near `z`. -/
theorem HasNeckRep.congr {z : BldSpace δ} {Λ Λ' : FormSpace δ → ℚ≥0} (h : HasNeckRep R Λ z) {V : Set (BldSpace δ)} (hV : IsOpen V) (hz : z ∈ V) (he : ∀ w, formBase w ∈ V → Λ' w = Λ w) : HasNeckRep R Λ' z := by
  obtain ⟨x, T, d, L, O, rfl, hcen, h1, h2, h3, h4, k, s, σ, h5, h6⟩ := h
  have hO := h2.inter (R.isOpen_over hV)
  refine ⟨x, T, d, L, O ∩ R.over V, rfl, hcen, h1, hO, ⟨h3, hz⟩, inter_subset_left.trans h4, k, s, σ, ?_, fun j => (h6 j).mono inter_subset_left⟩
  have h7 := h5.mono hO inter_subset_left
  exact ⟨h7.1, h7.2.1, h7.2.2.1, fun w hw => (he _ (by rw [formBase_Γ]; exact hw.2)).trans (h7.2.2.2 w hw)⟩

/-! ## 5. The condition (EB) near a compact set -/

/-- A trivialization restricted to a smaller open set. -/
def ChartTriv.restrict {x : R.S.A.Obj} (T : ChartTriv R x) {O : Set R.S.A.Obj} (hO : IsOpen O) (hs : O ⊆ T.V) (hx : x ∈ O) : ChartTriv R x :=
  { T with
    V := O
    V' := T.V' ∩ T.ψinv ⁻¹' O
    iso := T.iso.restrict hO hs
    mem := hx
    orbit := fun w hw => T.orbit w (hs hw) }

theorem ChartTriv.form_restrict {x : R.S.A.Obj} (T : ChartTriv R x) {O : Set R.S.A.Obj} (hO : IsOpen O) (hs : O ⊆ T.V) (hx : x ∈ O) {y : R.S.A.Obj} (hy : y ∈ O) (w : R.S.A.P ⁻¹' {y}) : (T.restrict hO hs hx).form y w = T.form y w :=
  ((T.restrict hO hs hx).form_apply hy w (ChartTriv.proj_Φ (hs hy) w)).trans (T.form_apply (hs hy) w (ChartTriv.proj_Φ (hs hy) w)).symm

/-- The class of the building at a point of the chart. -/
theorem g_ψinv {x : R.S.A.Obj} (T : ChartTriv R x) {P : T.i.X.Space} (hP : P ∈ T.V') : R.g (T.ψinv P) = buildingClass δ (ChartData.glued P.down.1 P.down.2) :=
  (buildingClass_bld T (T.iso.base.mapsTo_inv hP)).symm.trans (congrArg (fun P : T.i.X.Space => buildingClass δ (ChartData.glued P.down.1 P.down.2)) (T.iso.base.right_inv P hP))

/-- **One of the sets of (EB)** around a point with the neck condition: the statement on visible limits gives the smaller set `M`, inside a ball of the chart. -/
theorem HasNeckRep.exists_EBSet {z : BldSpace δ} {Λ : FormSpace δ → ℚ≥0} {Up : Set (BldSpace δ)} (h : HasNeckRep R Λ z) (hUp : IsOpen Up) (hz : z ∈ Up) (ha : Up ⊆ classSet δ a) : ∃ C : EBSet R Λ Up a, R.g C.x = z := by
  obtain ⟨x, T, d, L, O, rfl, hcen, h1, h2, h3, h4, k, s, σ, h5, h6⟩ := h
  let G : Set (BldSpace δ) := Up ∩ {z' | floors δ z' ≤ floors δ (R.g x)}
  have hG : IsOpen G := hUp.inter (isOpen_floors_le _)
  have hO : IsOpen (O ∩ R.over G) := h2.inter (R.isOpen_over hG)
  have hx : x ∈ O ∩ R.over G := ⟨h3, hz, le_refl (floors δ (R.g x))⟩
  have hOT : O ∩ R.over G ⊆ T.V := inter_subset_left.trans h4
  let T' := T.restrict hO hOT hx
  let V : Set (BldSpace δ) := R.g '' (O ∩ R.over G)
  have hV : IsOpen V := isOpen_image_g R hO
  have hVG : V ⊆ G := by rintro _ ⟨y, hy, rfl⟩; exact hy.2
  obtain ⟨α, hα⟩ := exists_buildingClass (R.g x)
  obtain ⟨M, m1, m2, -, m4⟩ := visibleLimitsNear (δ := δ) α V hV (by rw [hα]; exact mem_image_of_mem _ hx)
  have hαa : α.cls = a := mem_classSet_iff.1 (by rw [hα]; exact ha hz)
  have hsub : T'.V ∩ R.over V ⊆ O := fun y hy => hy.1.1
  have hTV : IsOpen (T'.V ∩ R.over V) := hO.inter (R.isOpen_over hV)
  -- the ball
  have hV' : IsOpen (T.V' ∩ T.ψinv ⁻¹' (O ∩ R.over G)) := T.iso.base.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage T.iso.base.isScSmoothOn_inv.isOpen hO
  have hc : T.i.X.centerPt ∈ T.V' ∩ T.ψinv ⁻¹' (O ∩ R.over G) := by
    rw [← hcen]
    exact ⟨T.iso.base.mapsTo T.mem, by rw [mem_preimage, T.iso.base.left_inv x T.mem]; exact hx⟩
  obtain ⟨ε, hε, b1⟩ := Metric.isOpen_iff.1 (hV'.preimage continuous_uliftUp) (⟨T.i.X.center, T.i.X.center_mem⟩ : T.i.X.O) hc
  obtain ⟨r, hr, b2, b3⟩ := T.i.X.retr.exists_ball T.i.X.center_mem hε
  have hO₂ : IsOpen ((O ∩ R.over G) ∩ T.ψ ⁻¹' {P : T.i.X.Space | P.down.1 ∈ Metric.ball T.i.X.center (r / 2)}) :=
    (T.iso.base.isScSmoothOn.continuousOn.mono hOT).isOpen_inter_preimage hO (Metric.isOpen_ball.preimage (continuous_subtype_val.comp Homeomorph.ulift.continuous))
  have hx₂ : x ∈ (O ∩ R.over G) ∩ T.ψ ⁻¹' {P : T.i.X.Space | P.down.1 ∈ Metric.ball T.i.X.center (r / 2)} :=
    ⟨hx, by rw [mem_preimage, hcen]; change T.i.X.center ∈ Metric.ball T.i.X.center (r / 2); exact Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨M₂, n1, n2, n3, n4⟩ : ∃ M₂ : Set (BldSpace δ), IsOpen M₂ ∧ R.g x ∈ M₂ ∧ M₂ ⊆ V ∧ ∀ c ∈ M₂, ∃ y ∈ O ∩ R.over G, R.g y = c ∧ (T.pt y).1 ∈ Metric.closedBall T.i.X.center (r / 2) :=
    ⟨_, isOpen_image_g R hO₂, mem_image_of_mem _ hx₂, image_mono inter_subset_left, fun c ⟨y, hy, h⟩ => ⟨y, hy.1, h, Metric.ball_subset_closedBall hy.2⟩⟩
  have hball : ∀ z ∈ Metric.closedBall T.i.X.center (r / 2), (∀ m, 0 ≤ z.1.1 m) → z ∈ T.i.X.retr.U ∧ ∀ h : T.i.X.retr z ∈ T.i.X.O, (ULift.up ⟨_, h⟩ : T.i.X.Space) ∈ T.V' ∩ T.ψinv ⁻¹' (O ∩ R.over G) ∧ buildingClass δ (ChartData.glued (T.i.X.retr z) h) ∈ V := fun z hz h0 => by
    have hzr : z ∈ Metric.ball T.i.X.center r := Metric.closedBall_subset_ball (half_lt_self hr) hz
    have hzU : z ∈ T.i.X.retr.U := b2 z hzr h0
    refine ⟨hzU, fun hO => ?_⟩
    have b4 : (ULift.up ⟨_, hO⟩ : T.i.X.Space) ∈ T.V' ∩ T.ψinv ⁻¹' (O ∩ R.over G) := b1 (show (⟨_, hO⟩ : T.i.X.O) ∈ Metric.ball _ ε from b3 z hzU hzr)
    refine ⟨b4, ?_⟩
    rw [← g_ψinv T (P := ULift.up ⟨_, hO⟩) b4.1]
    exact mem_image_of_mem _ b4.2
  let C : EBSet R Λ Up a :=
    { x := x, T := T', d := d, isDisc := h1, L := L, M := M ∩ M₂, V := V, isOpen_M := IsOpen.inter m1 n1, isOpen_V := hV, mem := ⟨hα ▸ m2, n2⟩, sub := inter_subset_right.trans n3, sub_Up := hVG.trans inter_subset_left, chart := fun _ h => h, visible := ?_, rep := ?_, interior := ?_,
      ball := ⟨r / 2, hball, fun c hc => n4 c hc.2⟩ }
  · exact ⟨C, rfl⟩
  · intro c y hc hy hya
    refine m4 c y (fun i => (hc i).1) hy ?_
    rw [← Building.inv_cls, ← Building.inv_cls, hya, hαa]
  · refine ⟨k, s, σ, h5.mono hTV hsub, fun j => ⟨fun y hy w hw => ?_, fun y hy y' hy' hag w w' hw hw' => ?_⟩⟩
    · rw [show T'.form y w = T.form y w from T.form_restrict _ _ _ hy.1 w]
      exact (h6 j).vanish y (hsub hy) w hw
    · rw [show T'.form y w = T.form y w from T.form_restrict _ _ _ hy.1 w, show T'.form y' w' = T.form y' w' from T.form_restrict _ _ _ hy'.1 w']
      exact (h6 j).same y (hsub hy) y' (hsub hy') hag w w' hw hw'
  · exact fun h0 z hz => Nat.le_zero.1 ((hVG hz).2.trans h0.le)

/-- **Uniform end-blindness by shrinking** (D1.9): if `K` is a compact set in the open set `U⁺` of buildings of the class `a`, and `Λ` satisfies the neck condition at all points of `K`, then there is an open `U₁`, `K ⊆ U₁ ⊆ U⁺`, which is covered by finitely many of the sets of (EB) around points of `K`. -/
theorem endBlind_of_hasNeckRep {Λ : FormSpace δ → ℚ≥0} {Up K : Set (BldSpace δ)} (hUp : IsOpen Up) (ha : Up ⊆ classSet δ a) (hK : IsCompact K) (hKU : K ⊆ Up) (h : ∀ z ∈ K, HasNeckRep R Λ z) :
    ∃ U₁ : Set (BldSpace δ), IsOpen U₁ ∧ K ⊆ U₁ ∧ U₁ ⊆ Up ∧ ∃ (k : ℕ) (C : Fin k → EBSet R Λ Up a), (∀ j, R.g (C j).x ∈ K) ∧ U₁ ⊆ ⋃ j, (C j).M := by
  choose C hC using fun z : K => (h z z.2).exists_EBSet hUp (hKU z.2) ha
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K => (C z).M) (fun z => (C z).isOpen_M) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, by have := (C ⟨z, hz⟩).mem; rwa [hC] at this⟩
  refine ⟨⋃ z ∈ s, (C z).M, isOpen_biUnion fun z _ => (C z).isOpen_M, hs, iUnion₂_subset fun z _ => (C z).sub.trans (C z).sub_Up, s.card, fun j => C (s.equivFin.symm j).1, fun j => by rw [hC]; exact Subtype.coe_prop _, ?_⟩
  refine iUnion₂_subset fun z hz => ?_
  refine subset_iUnion_of_subset (s.equivFin ⟨z, hz⟩) ?_
  exact (congrArg (fun z : s => (C z.1).M) (s.equivFin.symm_apply_apply ⟨z, hz⟩)).ge

/-- **At the points with one floor of a connected class** a multisection of `ebClass` satisfies the neck condition: there are no interfaces and no trivial cylinders. -/
theorem hasNeckRep_of_interior {Λ : FormSpace δ → ℚ≥0} {U : Set (BldSpace δ)} (h : (ebClass R).IsOver (R.over U) (pullΛ R Λ)) {z : BldSpace δ} (hz : z ∈ U) (hza : z ∈ classSet δ a) (hca : a.IsConn) (h0 : floors δ z = 0) : HasNeckRep R Λ z := by
  obtain ⟨α, rfl⟩ := exists_buildingClass z
  obtain ⟨y, T, hy, hT⟩ := exists_triv_center (a := R) α
  have hy' : R.g y = buildingClass δ α := by
    obtain ⟨f⟩ : Nonempty (Building.Iso (T.bld y) α) := ((T.rep T.mem).π_eq_iff hy).1 rfl
    rw [← buildingClass_bld T T.mem, buildingClass_eq.2 ⟨f⟩]
  obtain ⟨L, V, k, s, σ, h1, h2, h3, h4, h5⟩ := (h.2 y (show R.g y ∈ U by rw [hy']; exact hz)).2 T T.i.X.𝓕.𝔅.chart T.i.X.isDiscs_chart
  have hcl : (⟨_, _, T.i.X.hB⟩ : Building H 3 (δ.δ 0).δ).cls = a ∧ T.i.X.B.top = 0 := by
    obtain ⟨Φ, -⟩ := T.i.X.exists_isoCenter
    have h6 : ∀ q : T.i.X.Space, q = T.i.X.centerPt → buildingClass δ (ChartData.glued q.down.1 q.down.2) = buildingClass δ (⟨_, _, T.i.X.hB⟩ : Building H 3 (δ.δ 0).δ) := by
      rintro _ rfl
      exact buildingClass_eq.2 ⟨Φ.symm⟩
    rw [← hy', ← buildingClass_bld T T.mem, h6 _ hT] at h0 hza
    exact ⟨mem_classSet_iff.1 hza, h0⟩
  have ht : T.i.X.B.top = 0 := hcl.2
  have htriv : {y | T.i.X.B.IsTrivialCyl y} = ∅ :=
    eq_empty_of_forall_notMem fun y => Building.not_isTrivialCyl_of_isConn (α := (⟨_, _, T.i.X.hB⟩ : Building H 3 (δ.δ 0).δ)) (by rw [hcl.1]; exact hca) ht y
  have hn : ∀ z z', ¬ T.i.X.B.IsIface z z' := fun z z' hi => by
    have h6 := T.i.X.hB.floor_le z'
    rw [hi.2, ht] at h6
    exact Nat.not_succ_le_zero _ h6
  have hp : T.i.X.B.punct = T.i.X.B.neg ∪ T.i.X.B.pos := by
    ext z
    constructor
    · rintro ((hz | ⟨z', hz⟩) | (hz | ⟨z', hz⟩))
      · exact Or.inr hz
      · exact absurd hz (hn _ _)
      · exact Or.inl hz
      · exact absurd hz (hn _ _)
    · rintro (hz | hz)
      · exact Or.inr (Or.inl hz)
      · exact Or.inl (Or.inl hz)
  refine ⟨y, T, T.i.X.𝓕.𝔅.chart, L, V, hy', hT, fun z hz => T.i.X.isDiscs_chart z (by rwa [hp] at hz), h1, h2, h3, k, s, σ, h4, fun j => ⟨fun y' hy' w hw => ?_, fun y' hy' y'' hy'' hag w w' hw hw' => ?_⟩⟩
  · rw [hp, htriv, union_empty]
    exact (h5 j).vanish y' hy' w hw
  · refine (h5 j).same y' hy' y'' hy'' ?_ w w' hw hw'
    unfold ChartData.AgreesToDepthNeck at hag
    rwa [hp] at hag

end SFT
