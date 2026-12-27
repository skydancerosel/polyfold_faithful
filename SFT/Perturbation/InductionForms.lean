import SFT.Perturbation.InductionClasses
import SFT.Building.StackCut
import SFT.Building.CRSection
import SFT.Building.BuildingConvergeFamily

/-!
# Forms on the pieces of a building, and functions of the pairs (building, form)

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18; blueprint for the consistent perturbations, 1.2 and 5.3.

* **`EndSystem.along_pull`**: the forms along `u` of class `(ℓ + m, w_m)` are pulled back by open holomorphic embeddings.
* **`Building.resForm p`**: the restriction `μ(α) → μ(α_p)` of the forms to a piece `α_p`; `resForm_cr`: the restriction of `½ (T ũ + J̃ T ũ j)` is the form of the piece.
* `FormSpace δ`: the isomorphism classes `[α, e]` of the pairs of a building and a form; `formClass`. A functor `Λ` on these pairs is a function `Λ : FormSpace δ → ℚ≥0`.
* `Building.exists_iso_piece`: isomorphisms map pieces to pieces; `Building.pieceIso`: a connected building with one floor is its only piece.
* `Building.CylHolomorphic`: the trivial cylinders of `α` are holomorphic; `VanishesOnCyl e`: `e = 0` on the trivial cylinders.
* **`IsProductAt Λ Λ' α e`**: the product formula `Λ(α, e) = ∏_p Λ'_p(α_p, e|_p)`, and `0` if `e ≠ 0` on a trivial cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}

/-! ## 1. Forms and embeddings -/

section Pull

variable {X Y : NodedSurface} {ι : Y.S → X.S}

theorem NodedSurface.IsEmb.exists_push_vec (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) {y : Y.S} {φ : OpenPartialHomeomorph Y.S ℂ} (hφ : Y.IsHolChart φ y) :
    ∃ φ' : OpenPartialHomeomorph X.S ℂ, X.IsHolChart φ' (ι y) ∧ (∀ z ∈ φ.source, ι z ∈ φ'.source) ∧ (∀ w, φ'.symm w = ι (φ.symm w)) ∧ (∀ z, φ z = φ' (ι z)) ∧ φ'.target = φ.target ∧
      ∀ z ∈ φ.source, ∀ c, tm Y X ι z (Y.vec φ z c) = X.vec φ' (ι z) c := by
  obtain ⟨φ', h1, h2, h3, h4⟩ := h.exists_push hφ
  have h5 : ∀ z ∈ φ.source, ι z ∈ φ'.source := fun z hz => by
    have h6 := φ'.map_target (h3.symm ▸ φ.map_source hz)
    rwa [h4, φ.left_inv hz] at h6
  refine ⟨φ', h1, h5, h4, h2, h3, fun z hz c => ?_⟩
  have h6 := h.dφ_eq h2 (h1.2.2 _ (h5 z hz)).1 (Y.vec φ z c)
  rw [hφ.dφ_vec hz] at h6
  exact (h1.vec_dφ (h5 z hz) _).symm.trans (congrArg _ h6.symm)

variable {W : EndSystem X} {W' : EndSystem Y} {J : Q → ℝ × E →L[ℝ] ℝ × E} {u : X.S → Q} {u' : Y.S → Q} {ℓ m : ℕ}

/-- **Forms are pulled back by open holomorphic embeddings.** -/
theorem EndSystem.along_pull (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) (hp : ∀ y, ι y ∈ W.pts ↔ y ∈ W'.pts) (hw : ∀ y ∈ W'.pts, W.w m (ι y) = W'.w m y) (hu : ∀ y ∉ W'.pts, u' y = u (ι y))
    {e : X.S → E2 →L[ℝ] ℝ × E} (he : e ∈ W.along J u ℓ m) : (fun y => e (ι y) ∘L tm Y X ι y) ∈ W'.along J u' ℓ m := by
  refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun c f hf => ⟨fun y hy φ hφ => ?_, fun y hy φ x hφ hs v => ?_⟩⟩
  · change e (ι y) (tm Y X ι y (Y.j.J y v)) = -J (u' y) (e (ι y) (tm Y X ι y v))
    rw [h.holo, he.1.anti _ fun h' => hy ((hp y).1 h'), hu y hy]
  · refine Eq.trans (congrArg (fun L => L ∘L tm Y X ι y) (he.1.zero _ ((hp y).2 hy))) (ContinuousLinearMap.zero_comp _)
  · obtain ⟨φ', h1, h2, h3, h4, -, h5⟩ := h.exists_push_vec hφ
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W') y).and (nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ.1)))
    rw [← hw y hy]
    refine ((he.2 c f hf).1 _ ((hp y).2 hy) φ' h1).congr (s₁ := s) fun p hpp => ?_
    obtain ⟨-, h6, h7⟩ := hs p hpp
    have h8 : X.polar φ' p = ι (Y.polar φ p) := h3 _
    rw [h8, hu _ h6]
    refine congrArg (fun v => dTest c f (u (ι (Y.polar φ p))) (e (ι (Y.polar φ p)) v)) ?_
    rw [NodedSurface.ds, NodedSurface.ds, ← h4]
    exact (h5 _ h7 _).symm
  · obtain ⟨φ', h1, h2, h3, h4, -, h5⟩ := h.exists_push_vec hφ
    have h6 := h.hloc_iff.2 ((he.2 c f hf).2 (ι y) (fun h' => hy ((hp y).1 h')) φ' _ h1 (h2 y hs) v)
    refine NodedSurface.hloc_congr h6 ?_
    filter_upwards [φ.open_source.mem_nhds hs, EndSystem.eventually_notMem hy] with z hz hz'
    rw [hu _ hz']
    exact congrArg (fun v => dTest c f (u (ι z)) (e (ι z) v)) (h5 _ hz v).symm

end Pull

variable {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

/-! ## 2. The pieces -/

section Pieces

variable (α : Building H 3 (δ.δ 0).δ)

/-- The inclusion of the piece `α_p`. -/
abbrev pieceIncl [α.Partition] (p : α.floorPieces) : (α.piece p).dom.S → α.dom.S := α.dom.incl (isPart_pieceSet p).clopen

theorem agree_piece [α.Partition] (p : α.floorPieces) : BuildingData.Agree (α.pieceIncl p) (α.piece p).data α.data (pieceFloor p) := (isPart_pieceSet p).agree

variable {α} {β : Building H 3 (δ.δ 0).δ}

theorem isTrivialCyl_iso (f : Iso α β) (x : α.dom.S) : β.data.IsTrivialCyl (f.φ.φ x) ↔ α.data.IsTrivialCyl x := by
  rw [← BuildingData.isTrivialCyl_pull]
  exact f.rel.isTrivialCyl (funext fun x => f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x) x

/-- **Isomorphisms map pieces to pieces.** -/
theorem exists_iso_piece (f : Iso α β) (q : β.floorPieces) : ∃ p : α.floorPieces, Nonempty (Iso (α.piece p) (β.piece q)) := by
  have hn : ∀ x y, s(f.φ.φ x, f.φ.φ y) ∈ β.data.inner.nodes ↔ s(x, y) ∈ α.data.inner.nodes := fun x y => by
    rw [BuildingData.mem_inner_nodes, BuildingData.mem_inner_nodes, BuildingData.IsNode, BuildingData.IsNode, f.φ.mem_nodes_iff, f.floor, f.floor]
  have key : ∀ {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) (_ : ∀ x y, s(f.φ.φ x, f.φ.φ y) ∈ β.data.inner.nodes ↔ s(x, y) ∈ α.data.inner.nodes) (x y : α.dom.S),
      α.data.inner.pieceOf x = α.data.inner.pieceOf y → β.data.inner.pieceOf (f.φ.φ x) = β.data.inner.pieceOf (f.φ.φ y) := fun {α β} f hn x y hxy => by
    have h1 : IsClopen (f.φ.φ ⁻¹' {z | β.data.inner.pieceOf z = β.data.inner.pieceOf (f.φ.φ x)}) := (β.data.inner.isClopen_piece _).preimage f.φ.φ.continuous
    exact (NodedSurface.mem_of_pieceOf_eq (X := α.data.inner) h1 (fun a b hab ha => (β.data.inner.pieceOf_eq ((hn a b).2 hab)).symm.trans ha) hxy rfl).symm
  obtain ⟨x, hx⟩ := f.φ.surjective (pieceBase q)
  have hx0 : ¬ α.data.IsTrivialCyl x := fun h => pieceBase_not q (hx ▸ (isTrivialCyl_iso f x).2 h)
  let p : α.floorPieces := ⟨α.data.inner.pieceOf x, α.mem_floorPieces.2 ⟨x, rfl, hx0⟩⟩
  have hp : α.data.inner.pieceOf (pieceBase p) = α.data.inner.pieceOf x := pieceBase_mem p
  have hs : ∀ y, f.φ.φ y ∈ pieceSet q ↔ y ∈ pieceSet p := fun y => by
    change β.data.inner.pieceOf _ = β.data.inner.pieceOf (pieceBase q) ↔ α.data.inner.pieceOf y = α.data.inner.pieceOf (pieceBase p)
    rw [hp, ← hx]
    refine ⟨fun h => ?_, key f hn y x⟩
    have h1 := key f.symm (fun a b => by
      obtain ⟨a, rfl⟩ := f.φ.surjective a
      obtain ⟨b, rfl⟩ := f.φ.surjective b
      have e : ∀ z, f.symm.φ.φ (f.φ.φ z) = z := fun z => f.φ.symm_φ_apply z
      rw [e, e, hn]) _ _ h
    have e : ∀ z, f.symm.φ.φ (f.φ.φ z) = z := fun z => f.φ.symm_φ_apply z
    rwa [e, e] at h1
  have hfl : pieceFloor q = pieceFloor p := by
    rw [pieceFloor, ← hx, f.floor]
    exact floor_of_mem_pieceSet (hp.symm : _ = _)
  refine ⟨p, ⟨isoOfAgree (α.agree_piece p) (hfl ▸ β.agree_piece q) f ?_⟩⟩
  have h1 : range (β.pieceIncl q) = pieceSet q := β.dom.range_incl _
  have h2 : range (α.pieceIncl p) = pieceSet p := α.dom.range_incl _
  rw [h1, image_univ, range_comp' f.φ.φ, h2]
  ext y
  obtain ⟨y, rfl⟩ := f.φ.surjective y
  rw [hs, f.φ.injective.mem_set_image]

/-- For a connected building with one floor the only piece is the whole building. -/
theorem range_pieceIncl (hc : α.cls.IsConn) (ht : α.data.top = 0) (p : α.floorPieces) : range (α.pieceIncl p) = univ :=
  (α.dom.range_incl _).trans (pieceSet_eq_univ hc ht p)

/-- **A connected building with one floor is isomorphic to its only piece**, by the inclusion. -/
theorem exists_pieceIso (hc : α.cls.IsConn) (ht : α.data.top = 0) (p : α.floorPieces) : ∃ f : Iso (α.piece p) α, ∀ y, f.φ.φ y = α.pieceIncl p y := by
  have h0 : pieceFloor p = 0 := Nat.le_zero.1 ((α.isBuilding.floor_le _).trans ht.le)
  have hr : (fun y => (Iso.refl α).φ.φ (α.pieceIncl p y)) '' univ = range fun x : α.dom.S => x := by
    rw [image_univ]
    exact (range_pieceIncl hc ht p).trans range_id.symm
  have hA := α.agree_piece p
  rw [h0] at hA
  exact ⟨isoOfAgree hA (BuildingData.Agree.refl α.data) (Iso.refl α) hr, fun y => isoOfAgree_apply hA (BuildingData.Agree.refl α.data) (Iso.refl α) hr y⟩

end Pieces

/-! ## 3. Restriction of forms to the pieces -/

variable [HasProperEmbedding E Q]

/-- **The restriction of forms to the piece `α_p`.** -/
def resForm (α : Building H 3 (δ.δ 0).δ) [α.Partition] (p : α.floorPieces) (e : α.Forms) : (α.piece p).Forms :=
  Forms.up _ ⟨fun y => e.down.1 (α.pieceIncl p y) ∘L tm _ _ (α.pieceIncl p) y, by
    have hA := α.agree_piece p
    have hp : ∀ y, α.pieceIncl p y ∈ (α.ends δ).pts ↔ y ∈ ((α.piece p).ends δ).pts := fun y => by
      by_contra hne
      rw [mem_pts_ends, mem_pts_ends] at hne
      by_cases h1 : y ∈ (α.piece p).data.punct ∨ y ∈ (α.piece p).dom.nodalPts
      · refine hne (iff_of_true ?_ h1)
        by_contra h2
        exact (not_or.2 (hA.notMem_of (not_or.1 h2).1 (not_or.1 h2).2)) h1
      · exact hne (iff_of_false (not_or.2 (hA.mem_nodalPts α.isBuilding (not_or.1 h1).1 (not_or.1 h1).2)) h1)
    exact EndSystem.along_pull hA.emb hp (fun y _ => congrArg (δ.δ 0).δ (hA.orbit y).symm) (fun y _ => hA.u y) e.down.2⟩

variable {α : Building H 3 (δ.δ 0).δ}

theorem resForm_eval [α.Partition] (p : α.floorPieces) (e : α.Forms) (y : (α.piece p).dom.S) (v : E2) : (α.resForm p e).eval y v = e.eval (α.pieceIncl p y) v := by
  exact congrArg (fun L : E2 →L[ℝ] E2 => e.eval (α.pieceIncl p y) (L v)) (NodedSurface.tm_incl α.dom (isPart_pieceSet p).clopen y)

theorem resForm_smul [α.Partition] (p : α.floorPieces) (r : ℝ) (e : α.Forms) : α.resForm p (r • e) = r • α.resForm p e := Forms.ext_eval fun y v => by
  rw [resForm_eval]
  exact (congrArg (r • ·) (resForm_eval p e y v)).symm

variable (α) in
/-- **The form `½ (T ũ + J̃ T ũ j) ∈ μ(α)`.** -/
def cr : α.Forms := crFamily δ (α, none)

theorem cr_eval (y : α.dom.S) (v : E2) : α.cr.eval y v = α.crSection δ y v := rfl

theorem actCLE_cr {β : Building H 3 (δ.δ 0).δ} (f : Iso α β) : f.actCLE α.cr = β.cr := ULift.ext _ _ (Building.act_crSection f)

theorem cr_eq_zero_iff : α.cr = 0 ↔ α.IsHolomorphic := (crFamily_eq_zero_iff _).trans crSection_eq_zero_iff

/-- **The Cauchy–Riemann form of a piece is the restriction.** -/
theorem resForm_cr [α.Partition] (p : α.floorPieces) : α.resForm p α.cr = (α.piece p).cr := Forms.ext_eval fun y v => by
  have hA := α.agree_piece p
  rw [resForm_eval, cr_eval, cr_eval]
  by_cases h1 : y ∈ (α.piece p).data.punct ∨ y ∈ (α.piece p).dom.nodalPts
  · have h2 : α.pieceIncl p y ∈ α.data.punct ∨ α.pieceIncl p y ∈ α.dom.nodalPts := by
      by_contra h2
      exact (not_or.2 (hA.notMem_of (not_or.1 h2).1 (not_or.1 h2).2)) h1
    rw [crSection, crSection, crForm_of_mem (mem_pts_ends.2 h1), crForm_of_mem (mem_pts_ends.2 h2)]
  · obtain ⟨h1, h2⟩ := not_or.1 h1
    obtain ⟨h3, h4⟩ := hA.mem_nodalPts α.isBuilding h1 h2
    have ht : ∀ v, tm _ _ (α.pieceIncl p) y v = v := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl α.dom (isPart_pieceSet p).clopen y)
    have h5 : ∀ v, (α.piece p).dom.tmap (α.piece p).data.a (α.piece p).data.u y v = α.dom.tmap α.data.a α.data.u (α.pieceIncl p y) v := fun v => by
      rw [hA.tmap_eq α.isBuilding le_rfl h3 h4, ht]
    have h6 : (α.piece p).dom.j.J y v = α.dom.j.J (α.pieceIncl p y) v := by
      have := hA.emb.holo y v
      rwa [ht, ht] at this
    rw [crSection_apply h3 h4, crSection_apply h1 h2, h5, h5, h6, hA.u y]

/-! ## 4. Trivial cylinders -/

variable (α) in
/-- **All trivial cylinders of `α` are holomorphic.** -/
def CylHolomorphic : Prop := ∀ x, α.data.IsTrivialCyl x → α.crSection δ x = 0

/-- The form vanishes on the trivial cylinders. -/
def VanishesOnCyl (e : α.Forms) : Prop := ∀ x, α.data.IsTrivialCyl x → e.down.1 x = 0

theorem IsHolomorphic.cylHolomorphic (h : α.IsHolomorphic) : α.CylHolomorphic := fun x _ => by rw [crSection_eq_zero_iff.2 h]; rfl

theorem VanishesOnCyl.iso {β : Building H 3 (δ.δ 0).δ} (f : Iso α β) {e : α.Forms} (h : VanishesOnCyl e) : VanishesOnCyl (f.actCLE e) := fun y hy => by
  obtain ⟨x, rfl⟩ := f.φ.surjective y
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← f.φ.D_apply_symm x v]
  refine (f.act_apply_φ e.down x _).trans ?_
  rw [h x ((isTrivialCyl_iso f x).1 hy)]; rfl

theorem CylHolomorphic.iso {β : Building H 3 (δ.δ 0).δ} (f : Iso α β) (h : α.CylHolomorphic) : β.CylHolomorphic := by
  have h1 : VanishesOnCyl α.cr := h
  have h2 := h1.iso f
  rwa [actCLE_cr] at h2

/-- The pieces have no trivial cylinders. -/
theorem not_isTrivialCyl_piece [α.Partition] (p : α.floorPieces) (y : (α.piece p).dom.S) : ¬ (α.piece p).data.IsTrivialCyl y := fun h =>
  not_isTrivialCyl_of_mem_pieceSet (α.dom.incl_mem (isPart_pieceSet p).clopen y) (((α.agree_piece p).isTrivialCyl_iff α.isBuilding.floor_node y).1 h)

theorem not_isTrivialCyl_of_isConn (hc : α.cls.IsConn) (ht : α.data.top = 0) (x : α.dom.S) : ¬ α.data.IsTrivialCyl x := by
  obtain ⟨x₀, -, h0⟩ := α.isBuilding.nontrivial 0 (Nat.zero_le _)
  let p : α.floorPieces := ⟨α.data.inner.pieceOf x₀, α.mem_floorPieces.2 ⟨x₀, rfl, h0⟩⟩
  exact not_isTrivialCyl_of_mem_pieceSet (pieceSet_eq_univ hc ht p ▸ mem_univ x)

/-- There are pieces. -/
instance [α.Partition] : Nonempty α.floorPieces := by
  obtain ⟨x₀, -, h0⟩ := α.isBuilding.nontrivial 0 (Nat.zero_le _)
  exact ⟨(exists_pieceSet h0).choose⟩

theorem subsingleton_floorPieces (hc : α.cls.IsConn) (ht : α.data.top = 0) (p q : α.floorPieces) : p = q := by
  by_contra h
  have h1 := pieceSet_disjoint h
  rw [pieceSet_eq_univ hc ht p, pieceSet_eq_univ hc ht q] at h1
  exact disjoint_left.1 h1 (mem_univ (pieceBase p)) (mem_univ _)

end Building

/-! ## 5. Functions of the pairs (building, form) -/

variable [HasProperEmbedding E Q]

variable (δ) in
/-- **The isomorphism classes `[α, e]`** of the pairs of a stable building and a form `e ∈ μ(α)`. It is the set `|ℰ_J|`. -/
abbrev FormSpace : Type 1 := (formsFunctor δ).groupoid.OrbitSpace

/-- The class `[α, e]`. -/
def formClass (α : Building H 3 (δ.δ 0).δ) (e : α.Forms) : FormSpace δ := (formsFunctor δ).groupoid.π ((formsFunctor δ).objMk (α, none) e)

/-- **A function on `|ℰ_J|` is a functor**: isomorphic pairs have the same class. -/
theorem formClass_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (e : α.Forms) : formClass β (f.actCLE e) = formClass α e := by
  refine Eq.symm ((GroupoidStr.π_eq_π_iff _).2 ⟨⟨(((⟨α, β, f⟩, none, none) : (buildings δ).Mor), (formsFunctor δ).objMk (α, none) e), rfl⟩, rfl, ?_⟩)
  exact (formsFunctor δ).act_objMk (((⟨α, β, f⟩, none, none) : (buildings δ).Mor)) e

theorem formClass_cr_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : formClass β β.cr = formClass α α.cr := by
  rw [← Building.actCLE_cr f]; exact formClass_iso f _

/-- Every class is the class of a pair. -/
theorem exists_formClass (w : FormSpace δ) : ∃ (α : Building H 3 (δ.δ 0).δ) (e : α.Forms), formClass α e = w := by
  obtain ⟨⟨⟨α, m⟩, e⟩, rfl⟩ := Quotient.exists_rep w
  refine ⟨α, e, ?_⟩
  refine Eq.trans ((GroupoidStr.π_eq_π_iff _).2 ⟨⟨(((⟨α, α, Building.Iso.refl α⟩, none, m) : (buildings δ).Mor), (formsFunctor δ).objMk (α, none) e), rfl⟩, rfl, ?_⟩) rfl
  refine ((formsFunctor δ).act_objMk (((⟨α, α, Building.Iso.refl α⟩, none, m) : (buildings δ).Mor)) e).trans ?_
  exact congrArg ((formsFunctor δ).objMk (α, m)) (Building.Iso.actCLE_refl e)

/-- The class `[α_p, e|_p]` of a piece of a connected building with one floor is `[α, e]`. -/
theorem formClass_piece {α : Building H 3 (δ.δ 0).δ} (hc : α.cls.IsConn) (ht : α.data.top = 0) (p : α.floorPieces) (e : α.Forms) : formClass (α.piece p) (α.resForm p e) = formClass α e := by
  obtain ⟨f, hf⟩ := Building.exists_pieceIso hc ht p
  rw [← formClass_iso f]
  congr 1
  refine Building.Forms.ext_eval fun x v => ?_
  obtain ⟨y, rfl⟩ := f.φ.surjective x
  rw [← f.φ.D_apply_symm y v]
  refine (f.act_apply_φ _ y _).trans ?_
  have h1 : f.φ.φ = α.pieceIncl p := funext hf
  have h3 : ∀ g : (α.piece p).dom.S → α.dom.S, g = α.pieceIncl p → tm (α.piece p).dom α.dom g y = tm (α.piece p).dom α.dom (α.pieceIncl p) y := by rintro _ rfl; rfl
  have h2 : f.φ.D y = tm (α.piece p).dom α.dom (α.pieceIncl p) y := h3 _ h1
  change e.down.1 (α.pieceIncl p y) (tm (α.piece p).dom α.dom (α.pieceIncl p) y _) = e.down.1 _ _
  rw [hf, h2]

open Classical in
/-- **The product formula** at `(α, e)` for the value `x` and the values `Λ_p` on the pieces: `x = ∏_p Λ_p(α_p, e|_p)` if `e = 0` on the trivial cylinders, and `x = 0` otherwise. -/
def IsProductAt {α : Building H 3 (δ.δ 0).δ} [α.Partition] (x : ℚ≥0) (Λ : α.floorPieces → FormSpace δ → ℚ≥0) (e : α.Forms) : Prop :=
  x = if Building.VanishesOnCyl e then ∏ p : α.floorPieces, Λ p (formClass (α.piece p) (α.resForm p e)) else 0

/-- The product formula holds for a connected building with one floor. -/
theorem isProductAt_of_isConn {α : Building H 3 (δ.δ 0).δ} (hc : α.cls.IsConn) (ht : α.data.top = 0) {x : ℚ≥0} {Λ : α.floorPieces → FormSpace δ → ℚ≥0} {e : α.Forms} (h : ∀ p, Λ p (formClass α e) = x) :
    IsProductAt x Λ e := by
  classical
  have h0 : Building.VanishesOnCyl e := fun x hx => absurd hx (Building.not_isTrivialCyl_of_isConn hc ht x)
  rw [IsProductAt, if_pos h0]
  let p₀ : α.floorPieces := Classical.arbitrary _
  rw [Finset.prod_eq_single p₀ (fun p _ hp => absurd (Building.subsingleton_floorPieces hc ht p p₀) hp) fun h => absurd (Finset.mem_univ _) h, formClass_piece hc ht, h]

end SFT
