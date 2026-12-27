import SFT.Perturbation.InductionCollar
import SFT.Perturbation.DataKeys
import SFT.Perturbation.VisibleLimits
import SFT.Perturbation.EndBlindClass
import SFT.Perturbation.ExtensionBuildings

/-!
# The data of a class and the induction hypothesis

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18; blueprint for the consistent perturbations, 4.2 and 5.3.

* **`ClassData δ`**: the data of a class: open sets `U ⊆ U⁺` of the space of stable buildings, a functor `Λ`, and a field of discs `d` (used for connected classes only). `ClassData.empty`: the data of the classes without holomorphic buildings.
* **`ClassData.sols`**: the set `𝒦̂` of the pairs `(x, t)`, `x ∈ U`, `t ∈ [0, 1]`, with `∂̄x = t e`, `Λ(x, e) > 0`.
* **`prodSols 𝒟 a`**: the set `𝒫̂_a` of the pairs `(p, t)`, `p` of the class `a`, whose trivial cylinders are holomorphic and whose pieces `b` have `(b, t) ∈ 𝒦̂_b`; for connected `a` only buildings with at least two floors are taken.
* **`EndBlind`**: the condition (EB): `U` is covered by finitely many sets `M_j ⊆ V_j ⊆ U⁺`, such that visible limits of sequences in `M_j` lie in `V_j`, over each `V_j` there is one section structure which does not see the large depths, and the buildings of `M_j` belong to a ball of the chart.
* **`IsGood R ρ 𝒟 a`**: the conditions (I1)–(I6) for the data `𝒟 a`, formed with the data of the pieces. `R` is a representative of the section `∂̄_J̃`.
The index `a` of the data is a key (`DataKeys δ K`): the class of the building, with the connected pieces as parts, for a consistent perturbation; for buildings with a marked sphere the key also says on which side of the sphere the part lies. In the descriptions above "class" stands for the key.
* `isGood_empty`: the conditions hold for the empty data and a class without holomorphic buildings.
* **`IsGood.congr`**: the conditions for `a` read only the data of `a`, of the classes before `a`, and of the classes without holomorphic buildings.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q]

variable (δ : WeightSequence J)

/-- The space `|𝒮|` of stable buildings. -/
abbrev BldSpace : Type 1 := (buildingsData δ).gct.toGroupoidStr.OrbitSpace

/-- The representatives `(F, W → X)` of the sections of the strong bundle `|ℰ_J| → |𝒮|`. -/
abbrev CRRep : Type 2 := SectionRep (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions)

variable {δ}

/-- **The function `Λ` on `|ℰ_J|` read in the model `W → X`.** -/
def pullΛ (R : CRRep δ) (Λ : FormSpace δ → ℚ≥0) (w : R.S.A.W) : ℚ≥0 := Λ (R.S.Γ (R.S.A.E.toEpGroupoid.π w))

theorem isWFunctorOn_pullΛ (R : CRRep δ) (Λ : FormSpace δ → ℚ≥0) (V : Set R.S.A.Obj) : IsWFunctorOn R.S.A V (pullΛ R Λ) := fun q _ _ => by
  rw [pullΛ, pullΛ, EpStrongBundle.π_μ]

/-! ## 1. The data of a class -/

variable (δ) in
/-- **The data of a class**: open sets `U ⊆ U⁺`, a functor `Λ` on the pairs of a building and a form, and a field of discs. The conditions are in `IsGood`. -/
structure ClassData where
  U : Set (BldSpace δ)
  Up : Set (BldSpace δ)
  Λ : FormSpace δ → ℚ≥0
  d : DiscFam δ

/-- The data of the classes without holomorphic buildings: `U` is empty. -/
def ClassData.empty : ClassData δ := ⟨∅, ∅, fun _ => 0, fun _ _ => Classical.arbitrary _⟩

instance : Inhabited (ClassData δ) := ⟨ClassData.empty⟩

/-- **The set `𝒦̂`** of the solutions `(x, t)` in `U`: `t ∈ [0, 1]`, `∂̄x = t e`, `Λ(x, e) > 0`. -/
def ClassData.sols (D : ClassData δ) : Set (BldSpace δ × ℝ) :=
  {q | q.1 ∈ D.U ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ (α : Building H 3 (δ.δ 0).δ) (e : α.Forms), buildingClass δ α = q.1 ∧ 0 < D.Λ (formClass α e) ∧ α.cr = q.2 • e}

theorem ClassData.sols_empty : (ClassData.empty : ClassData δ).sols = ∅ := eq_empty_of_forall_notMem fun _ h => h.1

theorem buildingClass_eq {α β : Building H 3 (δ.δ 0).δ} : buildingClass δ α = buildingClass δ β ↔ Nonempty (Building.Iso α β) := buildingClass_eq_iff none

/-- Membership in `𝒦̂` for a given building. -/
theorem ClassData.mem_sols {D : ClassData δ} {α : Building H 3 (δ.δ 0).δ} {t : ℝ} :
    (buildingClass δ α, t) ∈ D.sols ↔ buildingClass δ α ∈ D.U ∧ t ∈ Icc (0 : ℝ) 1 ∧ ∃ e : α.Forms, 0 < D.Λ (formClass α e) ∧ α.cr = t • e := by
  refine ⟨fun ⟨h1, h2, β, e, h3, h4, h5⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, e, h3, h4⟩ => ⟨h1, h2, α, e, rfl, h3, h4⟩⟩
  obtain ⟨f⟩ := buildingClass_eq.1 h3
  refine ⟨f.actCLE e, by rwa [formClass_iso], ?_⟩
  change β.cr = t • e at h5
  rw [← Building.actCLE_cr f, h5, map_smul]

/-- For `t = 1`: the solutions. -/
theorem ClassData.mem_sols_one {D : ClassData δ} {α : Building H 3 (δ.δ 0).δ} : (buildingClass δ α, (1 : ℝ)) ∈ D.sols ↔ buildingClass δ α ∈ D.U ∧ 0 < D.Λ (formClass α α.cr) := by
  rw [mem_sols]
  refine and_congr_right fun _ => ⟨fun ⟨_, e, h1, h2⟩ => ?_, fun h => ⟨⟨zero_le_one, le_rfl⟩, _, h, (one_smul _ _).symm⟩⟩
  rw [one_smul] at h2
  rwa [h2]

/-! ## 2. Products of solutions -/

variable {K : Type} [DataKeys δ K]

/-- **The set `𝒫̂_a` of the products of solutions**: `p` has the class `a`, its trivial cylinders are holomorphic, and `(b, t) ∈ 𝒦̂_b` for every piece `b`, with the same `t`. For connected `a` only `p` with at least two floors is taken. -/
def prodSols (𝒟 : K → ClassData δ) (a : K) : Set (BldSpace δ × ℝ) :=
  {q | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = q.1 ∧ DataKeys.Mem a α ∧ (DataKeys.free (δ := δ) a → 1 ≤ α.data.top) ∧ α.CylHolomorphic ∧ letI := DataKeys.part a α; ∀ p : α.floorPieces, (buildingClass δ (α.piece p), q.2) ∈ (𝒟 (DataKeys.key a α p)).sols}

theorem cls_eq_of_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : β.cls = α.cls := Building.cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt

/-- Membership in `𝒫̂_a` for a given building. -/
theorem mem_prodSols {𝒟 : K → ClassData δ} {a : K} {α : Building H 3 (δ.δ 0).δ} {t : ℝ} :
    (buildingClass δ α, t) ∈ prodSols 𝒟 a ↔ DataKeys.Mem a α ∧ (DataKeys.free (δ := δ) a → 1 ≤ α.data.top) ∧ α.CylHolomorphic ∧ letI := DataKeys.part a α; ∀ p : α.floorPieces, (buildingClass δ (α.piece p), t) ∈ (𝒟 (DataKeys.key a α p)).sols := by
  refine ⟨fun ⟨β, h1, h2, h3, h4, h5⟩ => ?_, fun h => ⟨α, rfl, h⟩⟩
  obtain ⟨f⟩ := buildingClass_eq.1 h1
  refine ⟨h2.iso f, fun h => f.top ▸ h3 h, h4.iso f, fun p => ?_⟩
  obtain ⟨q, ⟨g⟩, hk⟩ := DataKeys.exists_iso_part h2 f p
  have h6 := h5 q
  rwa [buildingClass_eq.2 ⟨g⟩, ← hk] at h6

/-! ## 3. The condition (EB) -/

/-- **The section `s` does not see the depth `> L` in the discs `d` at the punctures of the centre**, at the free punctures and in the necks at the interfaces: it vanishes at the points all representatives of which have depth `> L - 1` or lie on trivial cylinders of the centre, and it has the same values at two points with the same domain which agree to depth `L`. -/
structure IsNeckBlind {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ) (L : ℝ) (O : Set R.S.A.Obj) (s : R.S.A.Obj → R.S.A.W) : Prop where
  vanish : ∀ y ∈ O, ∀ w : R.S.A.P ⁻¹' {y}, w.1 = s y → ChartData.VanishesOn (discPart d T.i.X.B.punct (L - 1) ∪ {y | T.i.X.B.IsTrivialCyl y}) (T.form y w)
  same : ∀ y ∈ O, ∀ y' ∈ O, ChartData.AgreesToDepthNeck d L (T.pt y) (T.pt y') → ∀ (w : R.S.A.P ⁻¹' {y}) (w' : R.S.A.P ⁻¹' {y'}), w.1 = s y → w'.1 = s y' → ChartData.SameForm (T.form y w) (T.form y' w')

theorem isNeckBlind_fiberZero {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ) (L : ℝ) (O : Set R.S.A.Obj) : IsNeckBlind T d L O (fiberZero R.S.A.P) := by
  have key : ∀ (y) (w : R.S.A.P ⁻¹' {y}), w.1 = fiberZero R.S.A.P y → T.form y w = 0 := fun y w hw => by
    rw [show w = 0 from Subtype.ext hw, map_zero]
  refine ⟨fun y _ w hw => ?_, fun y _ y' _ _ w w' hw hw' => ?_⟩
  · rw [key y w hw]; exact .zero _
  · rw [key y w hw, key y' w' hw']; exact .zero

/-- **One of the sets of (EB)**, for the class `a` and the functor `Λ` over `U⁺`: a trivialization `T` near `x`, discs `d` at the punctures of the centre, a depth `L`, and open sets `M ⊆ V ⊆ U⁺`, `x ∈ M`, `V` covered by the chart; the buildings of `M` belong to a ball of the chart. -/
structure EBSet (R : CRRep δ) (Λ : FormSpace δ → ℚ≥0) (Up : Set (BldSpace δ)) (a : K) where
  x : R.S.A.Obj
  T : ChartTriv R x
  d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ
  isDisc : ∀ z ∈ T.i.X.B.punct, T.i.X.Srf.IsHolChart (d z) z
  L : ℝ
  M : Set (BldSpace δ)
  V : Set (BldSpace δ)
  isOpen_M : IsOpen M
  isOpen_V : IsOpen V
  mem : R.g x ∈ M
  sub : M ⊆ V
  sub_Up : V ⊆ Up
  chart : ∀ z ∈ V, ∃ y ∈ T.V, R.g y = z
  /-- **(EB0)**: visible limits in the class `a` of sequences in `M` lie in `V`. -/
  visible : ∀ (c : ℕ → Building H 3 (δ.δ 0).δ) (y : Building H 3 (δ.δ 0).δ), (∀ i, buildingClass δ (c i) ∈ M) → VisibleLim c y → DataKeys.Mem a y → buildingClass δ y ∈ V
  /-- **(EB1)**: one section structure over `V`, which does not see the depth `> L`. -/
  rep : ∃ (k : ℕ) (s : Fin k → R.S.A.Obj → R.S.A.W) (σ : Fin k → ℚ≥0), IsLocalRepOn R.S.A (pullΛ R Λ) (T.V ∩ R.over V) s σ ∧ ∀ j, IsNeckBlind T d L (T.V ∩ R.over V) (s j)
  /-- **(EB2)**: if `x` has one floor, then so have all buildings of `V`. -/
  interior : floors δ (R.g x) = 0 → ∀ z ∈ V, floors δ z = 0
  /-- **The buildings of `M` belong to a ball of the chart** around the centre; and for the points `z` of this ball with nonnegative gluing parameters the retraction is defined, and `retr(z)`, if it lies in the chart, lies in the domain of the trivialization, over `V`. -/
  ball : ∃ r : ℝ, (∀ z ∈ Metric.closedBall T.i.X.center r, (∀ m, 0 ≤ z.1.1 m) → z ∈ T.i.X.retr.U ∧ ∀ h : T.i.X.retr z ∈ T.i.X.O, (ULift.up ⟨_, h⟩ : T.i.X.Space) ∈ T.V' ∧ buildingClass δ (ChartData.glued (T.i.X.retr z) h) ∈ V) ∧
    ∀ c ∈ M, ∃ y ∈ T.V, R.g y = c ∧ (T.pt y).1 ∈ Metric.closedBall T.i.X.center r

/-- **The condition (EB)** for `(U, U⁺, Λ)` and the set `𝒦` of solutions, in the class `a`: finitely many sets `M_j` as in `EBSet`, with `x_j ∈ 𝒦`, cover `U`. -/
def EndBlind (R : CRRep δ) (D : ClassData δ) (a : K) : Prop :=
  ∃ (k : ℕ) (C : Fin k → EBSet R D.Λ D.Up a), (∀ j, R.g (C j).x ∈ Prod.fst '' D.sols) ∧ D.U ⊆ ⋃ j, (C j).M

/-! ## 4. The induction hypothesis -/

/-- **The conditions (I1)–(I6)** for the data `𝒟 a` of the class `a`. The sets `𝒫̂_a`, the collar formula, the fields of discs near the products and the product formula are formed with the data of the classes of the pieces. -/
structure IsGood (R : CRRep δ) (ρ : EndStraightening H) (𝒟 : K → ClassData δ) (a : K) : Prop where
  isOpen_U : IsOpen (𝒟 a).U
  isOpen_Up : IsOpen (𝒟 a).Up
  sub : (𝒟 a).U ⊆ (𝒟 a).Up
  sub_class : (𝒟 a).Up ⊆ DataKeys.memSet a
  /-- `Λ_a` is an end-blind sc⁺-multisection over `U⁺`. -/
  multi : (ebClass R).IsOver (R.over (𝒟 a).Up) (pullΛ R (𝒟 a).Λ)
  /-- (I1): the holomorphic buildings of the class lie in `U`. -/
  hol : ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → DataKeys.Mem a α → buildingClass δ α ∈ (𝒟 a).U
  /-- (I1): the number of the floors in `U` is at most the height of the class. -/
  height : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ (𝒟 a).U → ((α.data.top + 1 : ℕ) : ℕ∞) ≤ DataKeys.ht (δ := δ) a
  /-- (I1): general position at the solutions. -/
  generalPos : ∀ x, R.g x ∈ (𝒟 a).U → 0 < pullΛ R (𝒟 a).Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R (𝒟 a).Λ) x
  /-- (I2) -/
  compact : IsCompact (𝒟 a).sols
  /-- (I3) for connected classes: the solutions with at least two floors are the products of solutions. -/
  sols_conn : DataKeys.free (δ := δ) a → (𝒟 a).sols ∩ {q | 1 ≤ floors δ q.1} = prodSols 𝒟 a
  /-- (I3) for the other classes: the solutions are the products of solutions. -/
  sols_not : ¬ DataKeys.free (δ := δ) a → (𝒟 a).sols = prodSols 𝒟 a
  /-- (I3): near the products of solutions `Λ_a` is given by the collar formula. -/
  collar : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → letI := DataKeys.part a p; IsCollarAt ρ p (fun b => (𝒟 (DataKeys.key a p b)).d) (fun b => (𝒟 (DataKeys.key a p b)).Λ) (𝒟 a).Λ
  /-- (I4) -/
  blind : DataKeys.free (δ := δ) a → EndBlind R (𝒟 a) a
  /-- (I6): `d_a` is a field of discs near the solutions. -/
  disc : DataKeys.free (δ := δ) a → ∃ V, IsDiscField V (𝒟 a).d ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' (𝒟 a).sols → α ∈ V
  /-- (I6): `d_a` is coherent near the products of solutions. -/
  coherent : DataKeys.free (δ := δ) a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → letI := DataKeys.part a p; IsCoherentAt ρ p (fun b => (𝒟 (DataKeys.key a p b)).d) (𝒟 a).d
  /-- (I5): the product formula. -/
  product : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ (𝒟 a).U → (DataKeys.free (δ := δ) a → 1 ≤ α.data.top) → letI := DataKeys.part a α; (∀ p : α.floorPieces, buildingClass δ (α.piece p) ∈ (𝒟 (DataKeys.key a α p)).U) →
    ∀ e : α.Forms, IsProductAt ((𝒟 a).Λ (formClass α e)) (fun p => (𝒟 (DataKeys.key a α p)).Λ) e

/-- **The conditions can be met**: the empty data satisfy them for the classes without holomorphic buildings. -/
theorem isGood_empty (R : CRRep δ) (ρ : EndStraightening H) {a : K} (ha : DataKeys.IsEmpty (δ := δ) a) : IsGood R ρ (fun _ => ClassData.empty) a := by
  have hP : prodSols (fun _ => (ClassData.empty : ClassData δ)) a = ∅ := eq_empty_of_forall_notMem fun _ ⟨α, _, _, _, _, h⟩ => by
    letI := DataKeys.part a α
    exact (h (Classical.arbitrary _)).1
  constructor
  case isOpen_U => exact isOpen_empty
  case isOpen_Up => exact isOpen_empty
  case sub => exact subset_rfl
  case sub_class => exact empty_subset _
  case multi => exact ⟨isWFunctorOn_pullΛ R _ _, fun _ h => h.elim⟩
  case hol => exact fun α h h' => absurd ha (DataKeys.not_isEmpty a α h' h)
  case height => exact fun _ h => h.elim
  case generalPos => exact fun _ h => h.elim
  case compact => rw [ClassData.sols_empty]; exact isCompact_empty
  case sols_conn => intro _; rw [hP, ClassData.sols_empty, empty_inter]
  case sols_not => intro _; rw [hP, ClassData.sols_empty]
  case collar => intro _ _ h; rw [hP] at h; exact h.elim
  case blind => exact fun _ => ⟨0, fun j => j.elim0, fun j => j.elim0, empty_subset _⟩
  case disc => exact fun _ => ⟨∅, ⟨IsLevelOpen.of_exists (fun _ _ _ h => h.elim) fun _ h => h.elim, fun _ _ _ h => h.elim, fun _ h => h.elim⟩, fun _ h => by rw [ClassData.sols_empty, image_empty] at h; exact h.elim⟩
  case coherent => intro _ _ _ h; rw [hP] at h; exact h.elim
  case product => exact fun _ h => h.elim

/-! ## 5. The conditions read earlier data only -/

section Congr

variable {𝒟 𝒟' : K → ClassData δ} {a : K}

/-- If all pieces of `α` have classes with non-empty sets `U`, then two families of data, which agree at the class of `α` and before it, agree at the classes of the pieces. -/
theorem data_piece_eq (hc : ModuliCompact δ) (h0 : ∀ b, DataKeys.IsEmpty (δ := δ) b → 𝒟 b = ClassData.empty) (he : 𝒟 a = 𝒟' a) (hlt : ∀ b, DataKeys.Lt δ b a → 𝒟 b = 𝒟' b)
    {α : Building H 3 (δ.δ 0).δ} (hα : DataKeys.Mem a α) (h : ∀ p, ((𝒟 (DataKeys.key a α p)).U).Nonempty) (p : (DataKeys.part a α).idx) : 𝒟 (DataKeys.key a α p) = 𝒟' (DataKeys.key a α p) := by
  have h1 : ∀ p, ¬ DataKeys.IsEmpty (δ := δ) (DataKeys.key a α p) := fun p hp => by
    obtain ⟨z, hz⟩ := h p
    rw [h0 _ hp] at hz
    exact hz
  rcases DataKeys.key_lt a α hα (DataKeys.ht_lt_top hc a) h1 p with h2 | ⟨-, -, h2⟩
  · exact hlt _ h2
  · rw [h2]; exact he

theorem prodSols_subset (hc : ModuliCompact δ) (h0 : ∀ b, DataKeys.IsEmpty (δ := δ) b → 𝒟 b = ClassData.empty) (he : 𝒟 a = 𝒟' a) (hlt : ∀ b, DataKeys.Lt δ b a → 𝒟 b = 𝒟' b) : prodSols 𝒟 a ⊆ prodSols 𝒟' a := by
  rintro q ⟨α, h1, h2, h3, h4, h5⟩
  exact ⟨α, h1, h2, h3, h4, fun p => data_piece_eq hc h0 he hlt h2 (fun p => ⟨_, (h5 p).1⟩) p ▸ h5 p⟩

/-- **The conditions for `a` depend only on the data of `a` and of the classes before `a`**, if the classes without holomorphic buildings have the empty data. -/
theorem IsGood.congr {R : CRRep δ} {ρ : EndStraightening H} (hc : ModuliCompact δ) (h0 : ∀ b, DataKeys.IsEmpty (δ := δ) b → 𝒟 b = ClassData.empty) (h0' : ∀ b, DataKeys.IsEmpty (δ := δ) b → 𝒟' b = ClassData.empty)
    (he : 𝒟 a = 𝒟' a) (hlt : ∀ b, DataKeys.Lt δ b a → 𝒟 b = 𝒟' b) (h : IsGood R ρ 𝒟 a) : IsGood R ρ 𝒟' a := by
  have hP : prodSols 𝒟 a = prodSols 𝒟' a := (prodSols_subset hc h0 he hlt).antisymm (prodSols_subset hc h0' he.symm fun b hb => (hlt b hb).symm)
  have hp : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → (fun b => 𝒟 (DataKeys.key a p b)) = fun b => 𝒟' (DataKeys.key a p b) := fun p t hp => by
    obtain ⟨h1, -, -, h2⟩ := mem_prodSols.1 hp
    exact funext fun b => data_piece_eq hc h0 he hlt h1 (fun b => ⟨_, (h2 b).1⟩) b
  constructor
  case isOpen_U => exact he ▸ h.isOpen_U
  case isOpen_Up => exact he ▸ h.isOpen_Up
  case sub => exact he ▸ h.sub
  case sub_class => exact he ▸ h.sub_class
  case multi => exact he ▸ h.multi
  case hol => exact he ▸ h.hol
  case height => exact he ▸ h.height
  case generalPos => exact he ▸ h.generalPos
  case compact => exact he ▸ h.compact
  case sols_conn => rw [← hP, ← he]; exact h.sols_conn
  case sols_not => rw [← hP, ← he]; exact h.sols_not
  case collar =>
    intro p t hpt
    rw [← hP] at hpt
    have h1 := h.collar p t hpt
    have h2 := hp p t hpt
    have e1 : (fun b => (𝒟 (DataKeys.key a p b)).d) = fun b => (𝒟' (DataKeys.key a p b)).d := congrArg (fun F : (DataKeys.part a p).idx → ClassData δ => fun b => (F b).d) h2
    have e2 : (fun b => (𝒟 (DataKeys.key a p b)).Λ) = fun b => (𝒟' (DataKeys.key a p b)).Λ := congrArg (fun F : (DataKeys.part a p).idx → ClassData δ => fun b => (F b).Λ) h2
    rwa [e1, e2, he] at h1
  case blind => exact he ▸ h.blind
  case disc => exact he ▸ h.disc
  case coherent =>
    intro hc' p t hpt
    rw [← hP] at hpt
    have h1 := h.coherent hc' p t hpt
    have e1 : (fun b => (𝒟 (DataKeys.key a p b)).d) = fun b => (𝒟' (DataKeys.key a p b)).d := congrArg (fun F : (DataKeys.part a p).idx → ClassData δ => fun b => (F b).d) (hp p t hpt)
    rwa [e1, he] at h1
  case product =>
    intro α h1 h2 h3 e
    rw [← he] at h1 ⊢
    have h4 : DataKeys.Mem a α := (DataKeys.mem_memSet a α).1 (h.sub_class (h.sub h1))
    have h5 := data_piece_eq hc h0' he.symm (fun b hb => (hlt b hb).symm) h4 fun p => ⟨_, h3 p⟩
    have h6 : (fun p => (𝒟' (DataKeys.key a α p)).Λ) = fun p => (𝒟 (DataKeys.key a α p)).Λ := funext fun p => by rw [h5 p]
    rw [h6]
    exact h.product α h1 h2 (fun p => h5 p ▸ h3 p) e

end Congr

end SFT
