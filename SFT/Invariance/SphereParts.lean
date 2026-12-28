import SFT.Invariance.SphereClass
import SFT.Invariance.MarkedLaws
import SFT.Invariance.GivenData
import SFT.Perturbation.DiscField
import SFT.Perturbation.InductionZero

/-!
# The connected parts of a building with a marked sphere, each together with the sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 16 and 18.

Let `α` be a building with one floor and a marked sphere `c`, so `α = b₁ ⊔ … ⊔ b_k ⊔ c` with connected `b_i`. The parts `b_i ⊔ c` have the sphere in common.

* `Building.sphereIdx`: the connected part `c`; `Building.connSet_sphereIdx`: it is the component of the marked points of the sphere.
* **`Building.comp`**: the building `b_i ⊔ c`; `Building.comp_isMarked`.
* **`IsBlockProduct 𝒟 D`**: on the buildings of `D.U` with one floor, whose parts `b_i ⊔ c` belong to the sets `U` of their keys, the value of `D.Λ` is the product of the values at the parts if the form is `0` on `c`, and it is `0` otherwise (`IsBlockProductFor` for one building).
* **`IsBlockDiscs 𝒟 D V`**: on the buildings of `V` with one floor, whose parts belong to the sets `U` of their keys, the discs of `D` at the free punctures of `b_i` are the discs of the data of `b_i ⊔ c` (`IsBlockDiscsFor` for one building). The set `V` is there because the discs of a class are natural under isomorphisms only near its solutions.
* `isBlockProductFor_of_one`, `isBlockDiscsFor_of_one`: with one component besides `c` both statements hold for `D = 𝒟 (block, [α])` (for data `D` at the key `a = (block, [α])` itself take the family `Function.update 𝒟 a D`); `isBlockProductFor_of_none`: without other components the product formula holds for every multisection which does not perturb on the marked sphere; for the discs there is no condition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.SBLocalization Polyfold.GroupoidalCategory StrongBundle

noncomputable section

namespace SFT

open NodedSurface ChartData SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ}

/-! ## 1. The parts `b_i ⊔ c` -/

/-- **A part which contains the marked sphere has a marked sphere**, if there is no trivial cylinder in it. -/
theorem IsMarked.part {W : Set α.dom.S} {l m : ℕ} (h : α.IsMarked) (hp : α.data.IsPart W l m) (hW : α.data.sphereMark ⊆ W) (ht : ∀ x ∈ W, ¬ α.data.IsTrivialCyl x) : (Building.part hp).IsMarked := by
  have hB := α.isBuilding
  have hC := (Building.part hp).isBuilding
  have hA := agree_part hp
  set ι : (Building.part hp).dom.S → α.dom.S := partIncl hp with hι
  have hr : range ι = W := α.dom.range_incl hp.clopen
  have hsub : ∀ y, y ∈ α.data.sphereMark → y ∈ range ι := fun y hy => hr.superset (hW hy)
  obtain ⟨x, hx, -, hsp, hc, hi⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  refine ⟨?_, ?_, fun c P hcP => ?_⟩
  · have h1 : ι '' (Building.part hp).data.sphereMark = α.data.sphereMark := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hA.sphereMark z).2 hz
      · intro hy
        obtain ⟨z, rfl⟩ := hsub y hy
        exact ⟨z, (hA.sphereMark z).1 hy, rfl⟩
    rw [← ncard_image_of_injective _ hA.emb.injective, h1]; exact h.marks
  · obtain ⟨y₀, rfl⟩ := hsub x hx
    have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
    have hCo : IsClopen (connectedComponent (ι y₀)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hCr : connectedComponent (ι y₀) ⊆ range ι := by
      rw [hr]; exact component_subset hp.clopen (hW hx)
    have h1 : (Building.part hp).connSet ((Building.part hp).dom.pieceOf y₀) = ι ⁻¹' connectedComponent (ι y₀) := by
      refine Subset.antisymm (fun y hy => ?_) ?_
      · refine NodedSurface.mem_of_pieceOf_eq (hCo.preimage hA.emb.continuous) (fun a b hab ha => ?_) (show (Building.part hp).dom.pieceOf y₀ = (Building.part hp).dom.pieceOf y from (hy : _ = _).symm) mem_connectedComponent
        have h2 : ι a ∈ connectedComponent (ι y₀) := ha
        rw [← hc] at h2
        change ι b ∈ connectedComponent (ι y₀)
        rw [← hc]
        exact (α.dom.pieceOf_eq ((hA.nodes a b).2 hab)).symm.trans h2
      · exact (isPreconnected_connectedComponent.preimage_of_isOpenMap hA.emb.injective hA.emb.emb.isOpenMap hCr).subset_isClopen ((Building.part hp).isClopen_connSet _) ⟨y₀, mem_connectedComponent, rfl⟩
    have h3 : ∀ y ∈ ι ⁻¹' connectedComponent (ι y₀), y ∉ (Building.part hp).data.punct := fun y hy h4 => by
      have h5 : ι y ∈ α.data.punct := h4.imp (hA.pos y).2 (hA.neg y).2
      have h6 : ι y ∈ α.data.special ∩ connectedComponent (ι y₀) := by
        refine ⟨?_, hy⟩
        rcases h5 with (h5 | ⟨w, h5⟩) | (h5 | ⟨w, h5⟩)
        exacts [Or.inl (Or.inr h5), Or.inr h5.mem_nodalPts.1, Or.inl (Or.inl (Or.inl h5)), Or.inr h5.mem_nodalPts.2]
      rw [hsp] at h6
      exact notMem_punct_of_mark h6.1 h5
    refine ⟨(Building.part hp).dom.pieceOf y₀, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change (Building.part hp).data.partInv _ = _
      rw [h1, hA.partInv_eq hB hC le_rfl (δ.δ 0).pos hCo hCr, ← hc]
      exact congrArg (fun t => t.1) hi
    · change labels ((Building.part hp).data.neg ∩ _) _ = _
      rw [h1, show (Building.part hp).data.neg ∩ ι ⁻¹' connectedComponent (ι y₀) = ∅ from eq_empty_of_forall_notMem fun y hy => h3 y hy.2 (Or.inr (Or.inl hy.1))]
      exact labels_empty _
    · change labels ((Building.part hp).data.pos ∩ _) _ = _
      rw [h1, show (Building.part hp).data.pos ∩ ι ⁻¹' connectedComponent (ι y₀) = ∅ from eq_empty_of_forall_notMem fun y hy => h3 y hy.2 (Or.inl (Or.inl hy.1))]
      exact labels_empty _
  · obtain ⟨y, rfl⟩ := (Building.part hp).exists_pieceOf c
    have h1 : (Building.part hp).data.partInv ((Building.part hp).connSet ((Building.part hp).dom.pieceOf y)) = 0 := congrArg (fun t => t.1) hcP
    have h2 := hC.one_le_of_partArea_eq_zero le_rfl (δ.δ 0).pos ((Building.part hp).isClopen_connSet _) (congrArg (fun t => t.1) h1) (x := y) rfl (fun h3 => ht _ (α.dom.incl_mem hp.clopen y) ((isTrivialCyl_part hp y).1 h3))
    rw [show (Building.part hp).data.partEuler _ = 0 from congrArg (fun t => t.2.1) h1, show (Building.part hp).data.partMarks _ = 0 from congrArg (fun t => t.2.2) h1] at h2
    omega

/-- If a part is everything and begins on the lowest floor, then the inclusion is an isomorphism. -/
theorem exists_iso_part {W : Set α.dom.S} {m : ℕ} (hp : α.data.IsPart W 0 m) (hW : W = univ) : ∃ f : Iso (Building.part hp) α, ∀ y, f.φ.φ y = partIncl hp y := by
  have hr : (fun y => (Iso.refl α).φ.φ (partIncl hp y)) '' univ = range fun x : α.dom.S => x := by
    rw [image_univ]
    exact ((α.dom.range_incl hp.clopen).trans hW).trans range_id.symm
  exact ⟨isoOfAgree (agree_part hp) (BuildingData.Agree.refl α.data) (Iso.refl α) hr, isoOfAgree_apply (agree_part hp) (BuildingData.Agree.refl α.data) (Iso.refl α) hr⟩

/-- **The marked sphere** as a connected part. -/
def sphereIdx (h : α.IsMarked) : α.dom.PieceIdx := h.sphere.choose

theorem connInv_sphereIdx (h : α.IsMarked) : α.connInv (sphereIdx h) = sphereInv := h.sphere.choose_spec

/-- The points of `sphereMark` lie on the marked sphere. -/
theorem mark_subset_sphereIdx (h : α.IsMarked) : α.data.sphereMark ⊆ α.connSet (sphereIdx h) := by
  have h1 : (α.data.sphereMark ∩ α.connSet (sphereIdx h)).ncard = 3 := by
    refine Eq.trans (congrArg ncard (Set.ext fun x => and_congr_left fun hx => ?_)) (congrArg (fun t => t.1.2.2) (connInv_sphereIdx h) : (α.data.mark ∩ α.connSet (sphereIdx h)).ncard = 3)
    exact (mem_sphereMark_iff le_rfl (δ.δ 0).pos).trans (and_iff_left (by rw [show α.dom.pieceOf x = sphereIdx h from hx]; exact connInv_sphereIdx h))
  have h2 : α.data.sphereMark ∩ α.connSet (sphereIdx h) = α.data.sphereMark := eq_of_subset_of_ncard_le inter_subset_left (by rw [h.marks, h1]) (α.isBuilding.finite_mark.subset BuildingData.sphereMark_subset)
  exact h2 ▸ inter_subset_right

/-- The connected part of a point of `sphereMark` is the marked sphere. -/
theorem pieceOf_eq_sphereIdx (h : α.IsMarked) {x : α.dom.S} (hx : x ∈ α.data.sphereMark) : α.dom.pieceOf x = sphereIdx h := mark_subset_sphereIdx h hx

/-- **The marked sphere is the component of every point of `sphereMark`.** -/
theorem connSet_sphereIdx (h : α.IsMarked) {x : α.dom.S} (hx : x ∈ α.data.sphereMark) : α.connSet (sphereIdx h) = connectedComponent x := by
  obtain ⟨x₀, hx₀, -, hsp, hc, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have h0 : x ∈ connectedComponent x₀ := (hsp.symm ▸ hx : x ∈ α.data.special ∩ connectedComponent x₀).2
  rw [← connectedComponent_eq h0, ← hc, pieceOf_eq_sphereIdx h hx₀]

/-- The form `e` is `0` on the components of the points of `sphereMark` if and only if it is `0` on the marked sphere. -/
theorem sphereZero_iff_connSet [HasProperEmbedding E Q] (h : α.IsMarked) {e : α.Forms} : SphereZero e ↔ ∀ y ∈ α.connSet (sphereIdx h), e.down.1 y = 0 := by
  rw [sphereZero_iff]
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  exact ⟨fun h1 y hy => h1 x hx y (connSet_sphereIdx h hx ▸ hy), fun h1 x hx y hy => h1 y (connSet_sphereIdx h hx ▸ hy)⟩

/-- **The connected part `i` together with the marked sphere.** -/
def withSphere (h : α.IsMarked) (i : α.dom.PieceIdx) : Set α.dom.S := α.connSet i ∪ α.connSet (sphereIdx h)

theorem isPart_withSphere (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx) : α.data.IsPart (withSphere h i) 0 0 := by
  have hf : ∀ y, α.data.floor y = 0 := fun y => Nat.le_zero.1 ((α.isBuilding.floor_le y).trans ht.le)
  refine ⟨(α.isClopen_connSet i).union (α.isClopen_connSet _), fun x y hxy hx => ?_, le_rfl, fun _ _ => Nat.zero_le _, fun x _ => (hf x).le, fun z _ _ _ => hf z, fun z _ _ _ => hf z, fun j _ hj => ?_⟩
  · have h1 : α.dom.pieceOf x = α.dom.pieceOf y := α.dom.pieceOf_eq hxy.1
    exact hx.imp (fun h2 => h1.symm.trans h2) fun h2 => h1.symm.trans h2
  · obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
    exact ⟨x, Or.inr (mark_subset_sphereIdx h hx), (hf x).trans (Nat.le_zero.1 hj).symm, h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x⟩

/-- **The building `b_i ⊔ c`.** For `i = c` it is the marked sphere. -/
abbrev comp (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx) : Building H 3 (δ.δ 0).δ := part (isPart_withSphere h ht i)

/-- The inclusion of `b_i ⊔ c`. -/
abbrev compIncl (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx) : (comp h ht i).dom.S → α.dom.S := partIncl (isPart_withSphere h ht i)

/-- The restriction of a form to `b_i ⊔ c`. -/
abbrev resComp [HasProperEmbedding E Q] (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx) (e : α.Forms) : (comp h ht i).Forms := resPart (isPart_withSphere h ht i) e

variable (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx)

theorem range_compIncl : range (compIncl h ht i) = withSphere h i := α.dom.range_incl (isPart_withSphere h ht i).clopen

theorem top_comp : (comp h ht i).data.top = 0 := Nat.sub_self _

/-- **The building `b_i ⊔ c` has a marked sphere.** -/
theorem comp_isMarked : (comp h ht i).IsMarked := h.part _ ((mark_subset_sphereIdx h).trans subset_union_right) fun x _ => h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x


/-! ## 2. The two statements on the data of a block -/

section Data

variable [HasProperEmbedding E Q]

instance (X : NodedSurface) : Finite X.PieceIdx := inferInstance

/-- The connected parts are finitely many. -/
local instance pieceIdxFintype (X : NodedSurface) : Fintype X.PieceIdx := Fintype.ofFinite _

open Classical in
/-- **The product formula for the parts `b_i ⊔ c`** at one building `α` with one floor: `Λ(α, e) = ∏_i Λ_i(b_i ⊔ c, e|_i)` if `e = 0` on `c`, and `Λ(α, e) = 0` otherwise. `Λ_i` belongs to the key of `b_i ⊔ c`. -/
def IsBlockProductFor (𝒟 : Position × BClass H → ClassData δ) (Λ : FormSpace δ → ℚ≥0) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) : Prop :=
  ∀ e : α.Forms, Λ (formClass α e) = if SphereZero e then ∏ i : {i : α.dom.PieceIdx // i ≠ sphereIdx h}, (𝒟 (.block, (comp h ht i.1).cls)).Λ (formClass (comp h ht i.1) (resComp h ht i.1 e)) else 0

/-- The parts `b_i ⊔ c` belong to the sets `U` of their keys. -/
def PartsMem (𝒟 : Position × BClass H → ClassData δ) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) : Prop :=
  ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).U

/-- **The value at a block is the product over its components**, for the buildings of `D.U` with one floor, whose parts `b_i ⊔ c` belong to the sets `U` of their keys. -/
def IsBlockProduct (𝒟 : Position × BClass H → ClassData δ) (D : ClassData δ) : Prop :=
  ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ D.U → PartsMem 𝒟 h ht → IsBlockProductFor 𝒟 D.Λ h ht

/-- **A class of coordinates at `x` is mapped by `ι` to a class at `ι(x)`.** -/
def DiscAlong {X Y : NodedSurface} (ι : X.S → Y.S) (x : X.S) (d : Perturbation.DiscAt X x) (d' : Perturbation.DiscAt Y (ι x)) : Prop :=
  ∃ (h : CoordAt X x) (h' : CoordAt Y (ι x)), d = Perturbation.DiscAt.mk h ∧ d' = Perturbation.DiscAt.mk h' ∧ ∀ᶠ y in 𝓝 x, h'.1 (ι y) = h.1 y

/-- **The discs `d` of one building `α` with one floor are those of the parts `b_i ⊔ c`**, at all free punctures. -/
def IsBlockDiscsFor (𝒟 : Position × BClass H → ClassData δ) (d : DiscFam δ) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) : Prop :=
  ∀ i, i ≠ sphereIdx h → ∀ x ∈ (comp h ht i).data.neg ∪ (comp h ht i).data.pos, DiscAlong (compIncl h ht i) x ((𝒟 (.block, (comp h ht i).cls)).d (comp h ht i) x) (d α (compIncl h ht i x))

/-- **The discs at the ends of a block are those of its components**, for the buildings of `V` with one floor, whose parts `b_i ⊔ c` belong to the sets `U` of their keys. -/
def IsBlockDiscs (𝒟 : Position × BClass H → ClassData δ) (D : ClassData δ) (V : Set (Building H 3 (δ.δ 0).δ)) : Prop :=
  ∀ α ∈ V, ∀ (h : α.IsMarked) (ht : α.data.top = 0), PartsMem 𝒟 h ht → IsBlockDiscsFor 𝒟 D.d h ht

/-- **The invariant on the discs**: there is a set `V` with the discs of `D` as a field of discs, which contains all solutions with one floor, such that on `V` the discs at the ends of a block are those of its components. -/
def HasBlockDiscs (𝒟 : Position × BClass H → ClassData δ) (D : ClassData δ) : Prop :=
  ∃ V, IsDiscField V D.d ∧ (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' D.sols → α.data.top = 0 → α ∈ V) ∧ IsBlockDiscs 𝒟 D V

theorem IsBlockDiscs.mono {𝒟 : Position × BClass H → ClassData δ} {D : ClassData δ} {V V' : Set (Building H 3 (δ.δ 0).δ)} (h : IsBlockDiscs 𝒟 D V) (hV : V' ⊆ V) : IsBlockDiscs 𝒟 D V' := fun α hα => h α (hV hα)

/-- **The set `V` may be replaced** by every smaller open set which still contains the solutions with one floor. -/
theorem HasBlockDiscs.exists_subset {𝒟 : Position × BClass H → ClassData δ} {D : ClassData δ} (h : HasBlockDiscs 𝒟 D) {W : Set (Building H 3 (δ.δ 0).δ)} (hW : IsLevelOpen W) (hs : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' D.sols → α.data.top = 0 → α ∈ W) :
    ∃ V ⊆ W, IsDiscField V D.d ∧ (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' D.sols → α.data.top = 0 → α ∈ V) ∧ IsBlockDiscs 𝒟 D V := by
  obtain ⟨V, h1, h2, h3⟩ := h
  exact ⟨V ∩ W, inter_subset_right, h1.mono (⟨fun α β f hα => ⟨h1.invariant α β f hα.1, hW.invariant α β f hα.2⟩, fun X hX => by filter_upwards [h1.near X hX.1, hW.near X hX.2] with p h4 h5 hp; exact ⟨h4 hp, h5 hp⟩⟩) inter_subset_left, fun α hα ht => ⟨h2 α hα ht, hs α hα ht⟩, h3.mono inter_subset_left⟩

/-- **A form is `0` on the marked sphere if and only if its restriction to a part is**, if the part contains the marked points of the sphere. -/
theorem sphereZero_resPart {α : Building H 3 (δ.δ 0).δ} {W : Set α.dom.S} {l m : ℕ} (hp : α.data.IsPart W l m) (hW : α.data.sphereMark ⊆ W) (e : α.Forms) : SphereZero (resPart hp e) ↔ SphereZero e := by
  have hA := agree_part hp
  have hr : range (partIncl hp) = W := α.dom.range_incl hp.clopen
  have hv : ∀ y, (resPart hp e).down.1 y = 0 ↔ e.down.1 (partIncl hp y) = 0 := fun y =>
    ⟨fun h1 => ContinuousLinearMap.ext fun v => (resPart_eval hp e y v).symm.trans (congrArg (fun L : E2 →L[ℝ] ℝ × E => L v) h1), fun h1 => ContinuousLinearMap.ext fun v => (resPart_eval hp e y v).trans (congrArg (fun L : E2 →L[ℝ] ℝ × E => L v) h1)⟩
  rw [sphereZero_iff, sphereZero_iff]
  constructor
  · intro h1 x hx y hy
    obtain ⟨x, rfl⟩ := hr.superset (hW hx)
    have hCr : connectedComponent (partIncl hp x) ⊆ range (partIncl hp) := by rw [hr]; exact component_subset hp.clopen (hW hx)
    obtain ⟨y, rfl⟩ := hCr hy
    refine (hv y).1 (h1 x ((hA.sphereMark x).1 hx) y ?_)
    exact (isPreconnected_connectedComponent.preimage_of_isOpenMap hA.emb.injective hA.emb.emb.isOpenMap hCr).subset_connectedComponent mem_connectedComponent hy
  · exact fun h1 x hx y hy => (hv y).2 (h1 _ ((hA.sphereMark x).2 hx) _ (hA.emb.continuous.image_connectedComponent_subset x (mem_image_of_mem _ hy)))

/-! ## 3. One component besides the sphere, and none -/

variable {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) {𝒟 : Position × BClass H → ClassData δ}

/-- If there is one component besides the sphere, then `b₁ ⊔ c` is everything. -/
theorem withSphere_eq_univ {i₀ : α.dom.PieceIdx} (hi : ∀ i, i = i₀ ∨ i = sphereIdx h) : withSphere h i₀ = univ := eq_univ_of_forall fun x => hi (α.dom.pieceOf x)

/-- **One component besides the sphere: the product formula is the identity** for `D = 𝒟 (block, [α])`, if `D` does not perturb on the marked sphere. -/
theorem isBlockProductFor_of_one {i₀ : α.dom.PieceIdx} (h0 : i₀ ≠ sphereIdx h) (hi : ∀ i, i = i₀ ∨ i = sphereIdx h) (hv : (𝒟 (.block, α.cls)).SphereVanish) (hα : buildingClass δ α ∈ (𝒟 (.block, α.cls)).Up) :
    IsBlockProductFor 𝒟 (𝒟 (.block, α.cls)).Λ h ht := fun e => by
  obtain ⟨⟨f⟩, h2⟩ := formClass_part (isPart_withSphere h ht i₀) (withSphere_eq_univ h hi) e
  have hu : Subsingleton {i : α.dom.PieceIdx // i ≠ sphereIdx h} := ⟨fun j k => Subtype.ext (((hi j.1).resolve_right j.2).trans ((hi k.1).resolve_right k.2).symm)⟩
  classical
  split_ifs with hz
  · refine Eq.trans ?_ (Finset.prod_eq_single ⟨i₀, h0⟩ (fun j _ hj => absurd (Subsingleton.elim _ _) hj) fun h3 => absurd (Finset.mem_univ _) h3).symm
    change _ = (𝒟 (.block, (comp h ht i₀).cls)).Λ (formClass (comp h ht i₀) (resComp h ht i₀ e))
    rw [h2, ← cls_eq_of_iso f]
  · by_contra h3
    exact hz (hv α hα e (pos_iff_ne_zero.2 h3))

/-- **No component besides the sphere**: the product formula, whose right side is `1` for `e = 0` and `0` otherwise, holds for every multisection which does not perturb on the marked sphere. -/
theorem isBlockProductFor_of_none (hi : ∀ i, i = sphereIdx h) {R : CRRep δ} {D : ClassData δ} (hD : (ebClass R).IsOver (R.over D.Up) (pullΛ R D.Λ)) (hv : D.SphereVanish) (hα : buildingClass δ α ∈ D.Up) : IsBlockProductFor 𝒟 D.Λ h ht := fun e => by
  have hE : IsEmpty {i : α.dom.PieceIdx // i ≠ sphereIdx h} := ⟨fun j => j.2 (hi j.1)⟩
  have h0 : ∀ e : α.Forms, SphereZero e ↔ e = 0 := fun e => by
    refine ⟨fun h1 => Building.Forms.ext_eval fun x v => ?_, fun h1 => h1 ▸ sphereZero_zero⟩
    exact congrArg (fun L : E2 →L[ℝ] _ => L v) ((sphereZero_iff_connSet h).1 h1 x (hi (α.dom.pieceOf x)))
  split_ifs with hz
  · classical
    rw [Finset.prod_eq_one fun j _ => hE.elim j, (h0 e).1 hz]
    obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
    obtain ⟨T⟩ := ChartTriv.nonempty R x
    obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
    obtain ⟨O, k, s, σ, -, hxO, hσ, hs, h1, hr⟩ := (ebClass R).hasRepNear (hD.2 x (show R.g x ∈ D.Up by rw [hx]; exact hα))
    -- all sections have the value `0` at `x`
    have key : ∀ w : R.S.A.P ⁻¹' {x}, 0 < pullΛ R D.Λ w → w = 0 := fun w hw => by
      rw [pullΛ_form T.mem, ← formClass_iso f] at hw
      have h2 : f.actCLE (Forms.up _ (T.form x w)) = 0 := (h0 _).1 (hv α hα _ hw)
      have h3 : Forms.up _ (T.form x w) = 0 := f.actCLE.injective (h2.trans (map_zero _).symm)
      exact (form_eq_zero_iff T w).1 h3
    have h2 : ∀ j, s j x = (0 : R.S.A.P ⁻¹' {x}).1 := fun j => by
      have h3 : R.S.A.P (s j x) = x := (hs j).1 x hxO
      refine congrArg Subtype.val (key ⟨s j x, h3⟩ ?_)
      change 0 < pullΛ R D.Λ (s j x)
      rw [hr _ (by rw [h3]; exact hxO), h3]
      exact (hσ j).trans_le ((le_of_eq (if_pos rfl).symm).trans (Finset.single_le_sum (f := fun i => if s j x = s i x then σ i else 0) (fun _ _ => zero_le) (Finset.mem_univ j)))
    have h3 : R.S.A.P (0 : R.S.A.P ⁻¹' {x}).1 = x := (0 : R.S.A.P ⁻¹' {x}).2
    have h4 : pullΛ R D.Λ (0 : R.S.A.P ⁻¹' {x}).1 = 1 := by
      rw [hr _ (by rw [h3]; exact hxO), h3, ← h1]
      exact Finset.sum_congr rfl fun j _ => if_pos (h2 j).symm
    rw [pullΛ_form T.mem, map_zero, ← formClass_iso f] at h4
    exact (congrArg (fun e => D.Λ (formClass α e)) (map_zero f.actCLE)).symm.trans h4
  · by_contra h3
    exact hz (hv α hα e (pos_iff_ne_zero.2 h3))

/-- **One component besides the sphere: the discs of `b₁ ⊔ c` are those of `α`**, if the discs are natural on a set which contains `α`. -/
theorem isBlockDiscsFor_of_one {i₀ : α.dom.PieceIdx} (hi : ∀ i, i = i₀ ∨ i = sphereIdx h) {V : Set (Building H 3 (δ.δ 0).δ)} (hV : Natural V (𝒟 (.block, α.cls)).d) (hα : α ∈ V) : IsBlockDiscsFor 𝒟 (𝒟 (.block, α.cls)).d h ht := fun i h1 x hx => by
  obtain rfl := (hi i).resolve_right h1
  obtain ⟨f, hf⟩ := exists_iso_part (isPart_withSphere h ht i) (withSphere_eq_univ h hi)
  rw [← cls_eq_of_iso f]
  set d := (𝒟 (.block, α.cls)).d
  have hz : f.φ.φ x ∈ α.data.neg ∪ α.data.pos := hx.imp (fun h => f.neg ▸ mem_image_of_mem _ h) fun h => f.pos ▸ mem_image_of_mem _ h
  have hN := hV α _ f.symm hα _ hz
  have e1 : f.symm.φ.φ (f.φ.φ x) = x := f.φ.φ.symm_apply_apply x
  have key : ∀ (x' : (comp h ht i).dom.S), x' = x → ∀ z, z = compIncl h ht i x → ∀ D' : Perturbation.DiscAt α.dom z, (∃ h₁ : CoordAt (comp h ht i).dom x', d _ x' = Perturbation.DiscAt.mk h₁ ∧ ∃ h₂ : CoordAt α.dom z, D' = Perturbation.DiscAt.mk h₂ ∧ ∀ y, h₂.1 (f.φ.φ y) = h₁.1 y) →
      D' = d α z → DiscAlong (compIncl h ht i) x (d (comp h ht i) x) (d α (compIncl h ht i x)) := by
    rintro _ rfl _ rfl D' ⟨h₁, a, h₂, b, c⟩ rfl
    exact ⟨h₁, h₂, a, b, Eventually.of_forall fun y => (congrArg h₂.1 (hf y).symm).trans (c y)⟩
  obtain ⟨h₁, a⟩ := Quotient.exists_rep (d (comp h ht i) (f.symm.φ.φ (f.φ.φ x)))
  refine key _ e1 _ (hf x) _ ⟨h₁, a.symm, CoordAt.pull f.symm.φ h₁, (congrArg (Perturbation.DiscAt.pull f.symm.φ) a.symm).trans (Perturbation.DiscAt.pull_mk _ _), fun y => ?_⟩ hN
  exact congrArg h₁.1 (f.φ.φ.symm_apply_apply y)

/-- No component besides the sphere: there is no condition on the discs. -/
theorem isBlockDiscsFor_of_none (hi : ∀ i, i = sphereIdx h) (d : DiscFam δ) : IsBlockDiscsFor 𝒟 d h ht := fun i h1 => absurd (hi i) h1

end Data

end Building

end SFT
