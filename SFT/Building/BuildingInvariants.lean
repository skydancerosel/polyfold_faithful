import SFT.Building.PreUniformizer
import GWMemoir.General.GenusInvariance

/-!
# The degeneracy index and the locally constant functions on the space of buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorems 3.2, 3.4; blueprint for the stable buildings, 13.5, 13.6.

* **`ChartData.degIndex_eq`**: `d(p) = #{m | r_m = 0} = height(Ψ(p)) - 1` in every chart; `degIndex_buildingUniformizers`. The field `top` of a building is its height minus one.
* `NodedSurface.genera`: the arithmetic genera of the connected pieces of a noded surface, with multiplicities; the pieces are the components of the surface in which the points of every nodal pair are
  identified, so of the smoothed surface. `genera_iso`, **`genera_glued`**: invariant under isomorphisms and gluing.
* `Building.type`: the arithmetic genera of the pieces (with the interface pairs as nodal pairs), the number of marked points, and the periodic orbits at the free negative and positive punctures, with
  multiplicities. **`Building.type_iso`**: invariant under isomorphisms. **`ChartData.type_glued`**: constant on `O`.
* `floors`, `buildingType`: the height minus one and the type as functions on the orbit space, and their values in the charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

/-! ## 1. The arithmetic genera of the pieces -/

namespace NodedSurface

open Classical in
/-- **The arithmetic genera of the pieces** `S_c` of a noded surface; the number of the pieces is the cardinality. -/
def genera (X : NodedSurface) : Multiset ℤ := (@Finset.univ X.PieceIdx (Fintype.ofFinite _)).val.map fun c => (X.piece c).arithGenus

/-- Isomorphic disjoint unions have the same genera. -/
theorem map_arithGenus_eq {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} (g : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y')) :
    (Finset.univ : Finset I).val.map (fun c => (Y c).arithGenus) = (Finset.univ : Finset I').val.map fun c => (Y' c).arithGenus := by
  obtain ⟨f, e, -⟩ := g.exists_pieces
  rw [← Finset.map_univ_equiv f, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => arithGenus_iso (e c)

/-- The genera, from any presentation as a disjoint union of connected pieces. -/
theorem genera_eq {I : Type} [Fintype I] {Y : I → NodalSurface 0} {X : NodedSurface} (g : (NodedSurface.sigma Y).Iso X) : X.genera = (Finset.univ : Finset I).val.map fun c => (Y c).arithGenus := by
  let := Fintype.ofFinite X.PieceIdx
  exact map_arithGenus_eq (X.pieceIso.trans g.symm)

/-- **The genera are invariant under isomorphisms.** -/
theorem genera_iso {X X' : NodedSurface} (g : X.Iso X') : X'.genera = X.genera := by
  let := Fintype.ofFinite X.PieceIdx
  exact genera_eq (X.pieceIso.trans g)

/-- **The genera do not change under gluing.** -/
theorem genera_glued {I : Type} [Fintype I] {Y : I → NodalSurface 0} (𝒟 : MultiDisks Y) (a : MultiPar Y) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) :
    (MultiDisks.glued 𝒟 a hk).genera = (NodedSurface.sigma Y).genera := by
  rw [genera_eq (NodedSurface.Iso.refl (NodedSurface.sigma Y)), genera_eq (Y := fun c => (𝒟 c).glueC (a c) (k c) (hk c)) (NodedSurface.Iso.refl _)]
  exact Multiset.map_congr rfl fun c _ => SmallDiskStructure.arithGenus_gluedC _ _ _ _

end NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n}

/-! ## 2. The type of a building -/

/-- The labels of a finite set of points, with multiplicities. -/
def labels {S L : Type*} (A : Set S) (f : S → L) : Multiset L := (open Classical in if h : A.Finite then h.toFinset.val else 0).map f

theorem labels_image {S S' L : Type*} {A : Set S} {g : S → S'} (hg : InjOn g A) {f : S → L} {f' : S' → L} (h : ∀ x ∈ A, f' (g x) = f x) : labels (g '' A) f' = labels A f := by
  classical
  by_cases hA : A.Finite
  · rw [labels, labels, dif_pos hA, dif_pos (hA.image g)]
    have h1 : (hA.image g).toFinset = hA.toFinset.image g := by ext; simp
    rw [h1, Finset.image_val_of_injOn (by simpa using hg), Multiset.map_map]
    exact Multiset.map_congr rfl fun x hx => h x (hA.mem_toFinset.1 hx)
  · rw [labels, labels, dif_neg hA, dif_neg fun h1 => hA (h1.of_finite_image hg)]
    rfl

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {α α' : Building H k δ}

/-- **The type of a building**: the arithmetic genera of the pieces of the domain, the number of the marked points, the periodic orbits at `Γ⁻₀` and at `Γ⁺_k`. -/
def type (α : Building H k δ) : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H) :=
  (α.dom.genera, α.data.mark.ncard, labels α.data.neg α.data.orbit, labels α.data.pos α.data.orbit)

/-- **The type is invariant under isomorphisms.** -/
theorem type_iso [T2Space Q] (f : Building.Iso α α') (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) : α'.type = α.type := by
  have hi : Injective f.φ.φ := f.φ.injective
  refine Prod.ext (NodedSurface.genera_iso f.φ) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change α'.data.mark.ncard = α.data.mark.ncard
    rw [← f.mark, ncard_image_of_injective _ hi]
  · change labels α'.data.neg _ = _
    rw [← f.neg]
    exact labels_image hi.injOn fun x _ => f.orbit hk hδ hδ' x
  · change labels α'.data.pos _ = _
    rw [← f.pos]
    exact labels_image hi.injOn fun x _ => f.orbit hk hδ hδ' x

end Building

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-! ## 3. The degeneracy index and the type in a chart -/

/-- **The height of `Ψ(p)`** is `1 + #{m | r_m = 0}`. -/
theorem glued_top {p : X.Sp 0} (hp : p ∈ X.O) : (glued p hp).data.top = (Finset.univ.filter fun m => p.1.1 m = 0).card := floorIndex_last (n := X.B.top) (r := p.1.1)

/-- **`d(p) = height(Ψ(p)) - 1`** (13.5). -/
theorem degIndex_eq (x : X.Space) : X.polyfold.degIndex x = (glued x.down.1 x.down.2).data.top := (X.polyfold_isTame.2 x).trans (glued_top x.down.2).symm

/-- **The type of `Ψ(p)` does not depend on `p`** (13.6): it is the type of the building at the centre. -/
theorem type_glued {p : X.Sp 0} (hp : p ∈ X.O) : (glued p hp).type = (bld X.hB).type := by
  have h0 := mem_glueDom hp
  have hS := isShape_withAngles X.𝓕.𝔅 (hB := X.hB) p.1.2.2
  have hc := X.𝓕.𝔅.free_subset_core (gluePar p.1)
  have hi := MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (X.𝓕.agrees_parO p)
  have ho : ∀ y ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1), (glued p hp).data.orbit (pr p y) = X.B.orbit y := fun y hy =>
    hS.glue_orbit (X.𝓕.agrees_parO p) hc (MultiDisks.core_subset_dom hy)
  refine Prod.ext (NodedSurface.genera_glued _ _ _) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact (hi.mono fun y hy => hc (Or.inl (Or.inr hy))).ncard_image
  · exact labels_image (hi.mono fun y hy => hc (Or.inl (Or.inl hy))) fun y hy => ho y (hc (Or.inl (Or.inl hy)))
  · exact labels_image (hi.mono fun y hy => hc (Or.inr hy)) fun y hy => ho y (hc (Or.inr hy))

end ChartData

/-! ## 4. Functions on the orbit space -/

variable (δ) in
/-- **The height minus one**, as a function on the orbit space. -/
def floors : (buildings δ).toGroupoidStr.OrbitSpace → ℕ := Quotient.lift (fun a : (buildings δ).Obj => a.1.data.top) fun a b h =>
  let ⟨f⟩ := (namedBuildings_isomorphic_iff _ _ _ a b).1 h; f.top.symm

@[simp] theorem floors_π (a : (buildings δ).Obj) : floors δ ((buildings δ).π a) = a.1.data.top := rfl

variable (δ) in
/-- **The type** as a function on the orbit space. -/
def buildingType : (buildings δ).toGroupoidStr.OrbitSpace → Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H) :=
  Quotient.lift (fun a : (buildings δ).Obj => a.1.type) fun a b h =>
    let ⟨f⟩ := (namedBuildings_isomorphic_iff _ _ _ a b).1 h; (Building.type_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm

@[simp] theorem buildingType_π (a : (buildings δ).Obj) : buildingType δ ((buildings δ).π a) = a.1.type := rfl

variable {𝒞 : ChartData δ → Prop}

/-- **The parameter spaces are tame.** -/
theorem isTame_buildingUniformizers (Ψ : (buildingUniformizers δ 𝒞).Unif) : Ψ.1.P.IsTame := by
  obtain ⟨_, a, -, X, hX, -, rfl⟩ := Ψ
  exact X.polyfold_isTame.1

/-- **`d(q) = height(Ψ(q)) - 1`** for every uniformizer of the construction. -/
theorem degIndex_buildingUniformizers (Ψ : (buildingUniformizers δ 𝒞).Unif) (q : Ψ.1.O) : Ψ.1.P.degIndex q = floors δ ((buildings δ).π (Ψ.1.obj q)) := by
  obtain ⟨_, a, -, X, hX, -, rfl⟩ := Ψ
  exact ChartData.degIndex_eq q

/-- **The type is constant on the parameter spaces.** -/
theorem buildingType_eq (Ψ : (buildingUniformizers δ 𝒞).Unif) (q q' : Ψ.1.O) : buildingType δ ((buildings δ).π (Ψ.1.obj q)) = buildingType δ ((buildings δ).π (Ψ.1.obj q')) := by
  obtain ⟨_, a, -, X, hX, -, rfl⟩ := Ψ
  exact (ChartData.type_glued (X := X) q.down.2).trans (ChartData.type_glued (X := X) q'.down.2).symm

end SFT
