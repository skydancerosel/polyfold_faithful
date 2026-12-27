import SFT.Building.FacesTopology
import SFT.Building.FacesInvariants
import SFT.Building.BuildingTheorem
import Polyfold.Chapter17.PolyfoldFaces

/-!
# The space of stable buildings is face-structured

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3, Theorem 3.12; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definition 17.3.7.

A face is the closure of a connected component of `{d = 1}`, where `d([α]) = height(α) - 1` is the degeneracy index. A tame polyfold structure is face-structured if every point `z` lies in exactly `d(z)` faces.

* **`buildings_faceStructured`**: over a closed manifold, the polyfold of the stable buildings is face-structured.
* **`exists_faces_interfaces`**: the faces through `[α]` correspond to the interfaces of `α`: they are `θ_0, …, θ_{d-1}`, all different, and every building `β` of height two with `[β] ∈ θ_m` has the same invariants
  (`ω`-area, Euler characteristic, number of marked points) of the lower and of the upper floor as the floors `≤ m` and `> m` of `α`.
* **`exists_invariants_face`**: a face `θ` determines the invariants of the two sides: for every building `β` with `[β] ∈ θ`, exactly one interface of `β` has the invariants of `θ`.
* `exists_face_ellipsoid`: an example, the ellipsoid `S³` with an irrational parameter: a stable building of height two lies in exactly one face.

The invariants are constant on the components of `{d = 1}`, and different for different interfaces of one building (`BuildingData.IsBuilding.cut_injective`). The proof does not use intersections of faces; two faces of a
face-structured polyfold need not meet in one face.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The invariants of an interface on the orbit space -/

variable (δ) in
/-- **The invariants of the floors below and above the interface `m`**, as a function on the orbit space. -/
def cutAt (m : ℕ) : (buildings δ).toGroupoidStr.OrbitSpace → (ℝ × ℤ × ℕ) × (ℝ × ℤ × ℕ) := Quotient.lift (fun a : (buildings δ).Obj => a.1.data.cut m) fun a b h =>
  let ⟨f⟩ := (namedBuildings_isomorphic_iff _ _ _ a b).1 h; (Building.cut_iso f le_rfl (δ.δ 0).pos m).symm

@[simp] theorem cutAt_π (m : ℕ) (a : (buildings δ).Obj) : cutAt δ m ((buildings δ).π a) = a.1.data.cut m := rfl

variable [CompactSpace Q]

/-- **Charts for the invariants**: every class `z` is the centre of a uniformizer given by a full chart near whose centre the areas of the parts are constant. -/
theorem exists_areaChart (a : (buildings δ).Obj) : ∃ (X : ChartData δ) (hX : X.IsFull), X.AreaNear ∧ (buildings δ).π (ChartData.obj X.centerPt) = (buildings δ).π a ∧
    ∃ Ψ : (buildingUniformizers δ fun _ => True).Unif, Ψ.1 = X.uniformizer hX := by
  obtain ⟨X, hX, ⟨e⟩, -, hA⟩ := Building.exists_full_chartData_area δ a.1
  obtain ⟨f, -⟩ := X.exists_isoCenter
  exact ⟨X, hX, hA, (namedBuildings_π_eq_iff _ _ _ _ _).2 ⟨f.symm.trans e⟩, ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩, rfl⟩

/-- The invariants at an interface in a chart near the centre: if `r_m = 0`, then `Ψ(p)` has at the interface arising from `m` the invariants of the centre. -/
theorem ChartData.AreaNear.eventually_cutAt {X : ChartData δ} (hA : X.AreaNear) : ∀ᶠ x : X.Space in 𝓝 X.centerPt, ∀ m : Fin X.B.top, x.down.1.1.1 m = 0 →
    cutAt δ (floorIndex x.down.1.1.1 m) ((buildings δ).π (ChartData.obj x)) = cutAt δ m ((buildings δ).π (ChartData.obj X.centerPt)) := by
  have hc : Tendsto (fun x : X.Space => x.down.1) (𝓝 X.centerPt) (𝓝 X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto X.centerPt
  obtain ⟨f, -⟩ := X.exists_isoCenter
  have h1 : ∀ m, cutAt δ m ((buildings δ).π (ChartData.obj X.centerPt)) = X.B.cut m := fun m => Building.cut_iso f.symm le_rfl (δ.δ 0).pos m |>.symm
  filter_upwards [hc.eventually hA] with x hx m hm
  rw [h1]
  exact ChartData.cut_glued x.down.2 (hx x.down.2) hm

/-- **The faces through `[α]`**, for the natural topology and the height minus one: one for each interface of `α`, and distinguished by the invariants of the interfaces. -/
theorem exists_faces_aux (a : (buildings δ).Obj) :
    letI := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
    ∃ θ : Fin a.1.data.top → Set (buildings δ).toGroupoidStr.OrbitSpace, Injective θ ∧ range θ = {θ | TameBoundary.IsFaceIn (floors δ) univ θ ∧ (buildings δ).π a ∈ θ} ∧
      ∀ m, ∀ w ∈ θ m, floors δ w = 1 → cutAt δ 0 w = a.1.data.cut m := by
  let D := buildingsData δ
  let _ := orbitTop D.compatible D.cover
  -- the invariants are locally constant on `{d = 1}`
  have hI : ∀ w, floors δ w = 1 → ∀ᶠ w' in 𝓝 w, floors δ w' = 1 → cutAt δ 0 w' = cutAt δ 0 w := by
    intro w hw
    obtain ⟨b, rfl⟩ := (buildings δ).toGroupoidStr.surjective_π w
    obtain ⟨X, hX, hA, hb, Ψ, hΨ⟩ := exists_areaChart b
    obtain ⟨Ψ, hΨ'⟩ := Ψ
    obtain rfl : Ψ = X.uniformizer hX := hΨ
    have ho := isOrbitChart_orbitTop D.compatible D.cover ⟨X.uniformizer hX, hΨ'⟩
    change floors δ ((buildings δ).π b) = 1 at hw
    change ∀ᶠ w' in 𝓝 ((buildings δ).π b), floors δ w' = 1 → cutAt δ 0 w' = cutAt δ 0 ((buildings δ).π b)
    have h0 : X.B.top = 1 := by
      obtain ⟨f, -⟩ := X.exists_isoCenter
      rw [← hb] at hw
      exact f.top.symm.trans hw |> fun h => h
    rw [← hb]
    refine (ho.isOpenMap.nhds_le X.centerPt) ?_
    rw [mem_map]
    filter_upwards [hA.eventually_cutAt] with x hx h1
    have h2 : (Finset.univ.filter fun m => x.down.1.1.1 m = 0).card = 1 := (ChartData.glued_top x.down.2).symm.trans h1
    obtain ⟨m, hm⟩ := Finset.card_pos.1 (h2 ▸ Nat.one_pos)
    have h3 : (m : ℕ) = 0 := by have := m.2; omega
    have h4 := hx m (Finset.mem_filter.1 hm).2
    rwa [h3, floorIndex_zero] at h4
  obtain ⟨X, hX, hA, ha, Ψ, hΨ⟩ := exists_areaChart a
  obtain ⟨Ψ, hΨ'⟩ := Ψ
  obtain rfl : Ψ = X.uniformizer hX := hΨ
  have ho := isOrbitChart_orbitTop D.compatible D.cover ⟨X.uniformizer hX, hΨ'⟩
  let f : X.Space → (buildings δ).toGroupoidStr.OrbitSpace := fun x => (buildings δ).π (ChartData.obj x)
  have hfc : Continuous f := ho.continuous
  have hfo : IsOpenMap f := ho.isOpenMap
  have hd : (fun x => floors δ (f x)) = X.polyfold.degIndex := funext fun x => (ChartData.degIndex_eq x).symm
  obtain ⟨L⟩ : Nonempty (TameBoundary.LocalPieces (fun x => floors δ (f x)) X.centerPt univ) := by
    rw [hd]
    exact (X.polyfold.isCornerIndex_degIndex X.polyfold_isTame.1).exists_localPieces univ_mem
  have ht : floors δ (f X.centerPt) = a.1.data.top := congrArg (floors δ) ha
  have hXt : X.B.top = a.1.data.top := by
    obtain ⟨g, -⟩ := X.exists_isoCenter
    exact g.top.symm.trans ht |> fun h => h
  have hcut : ∀ m, cutAt δ m (f X.centerPt) = a.1.data.cut m := fun m => congrArg (cutAt δ m) ha
  have hinj : Injective fun m : Fin (floors δ (f X.centerPt)) => a.1.data.cut m := fun m m' h =>
    Fin.ext (congrArg (Fin.val (n := a.1.data.top)) (a.1.isBuilding.cut_injective le_rfl (δ.δ 0).pos (a₁ := ⟨m, m.2.trans_eq ht⟩) (a₂ := ⟨m', m'.2.trans_eq ht⟩) h))
  -- the values at the interfaces of `α` occur near the centre
  have hn : ∀ m : Fin (floors δ (f X.centerPt)), ∀ W ∈ 𝓝 X.centerPt, ∃ y ∈ W, floors δ (f y) = 1 ∧ cutAt δ 0 (f y) = a.1.data.cut m := by
    intro m W hW
    let m' : Fin X.B.top := ⟨m, m.2.trans_eq (ht.trans hXt.symm)⟩
    have h1 : ∃ V ∈ 𝓝 X.center, ∀ x : X.Space, x.down.1 ∈ V → x ∈ W ∧ ∀ m : Fin X.B.top, x.down.1.1.1 m = 0 →
        cutAt δ (floorIndex x.down.1.1.1 m) (f x) = cutAt δ m (f X.centerPt) := by
      have h2 := inter_mem hW hA.eventually_cutAt
      have h3 : IsInducing fun x : X.Space => x.down.1 := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
      rw [h3.nhds_eq_comap, mem_comap] at h2
      obtain ⟨V, hV, h4⟩ := h2
      exact ⟨V, hV, fun x hx => h4 hx⟩
    obtain ⟨V, hV, h2⟩ := h1
    obtain ⟨p, hp, hpV, hm, hl⟩ := X.exists_zero_mem m' hV
    obtain ⟨h3, h4⟩ := h2 (ULift.up ⟨p, hp⟩) hpV
    refine ⟨_, h3, (ChartData.glued_top hp).trans (Finset.card_eq_one.2 ⟨m', ?_⟩), ?_⟩
    · ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by_contra fun h' => (hl l h').ne' h, fun h => h ▸ hm⟩
    · have h5 := h4 m' hm
      have h6 : floorIndex p.1.1 m' = 0 := (floorIndex_eq_iff (r := p.1.1) (Nat.zero_le _)).2 (fun l _ hlm => (hl l (Fin.ne_of_lt hlm)).ne') |>.symm.trans (floorIndex_zero _)
      rw [show floorIndex (ULift.up ⟨p, hp⟩ : X.Space).down.1.1.1 m' = 0 from h6] at h5
      exact h5.trans (hcut _)
  obtain ⟨θ, h1, h2, h3⟩ := exists_faces hfc hfo L hI hinj hn
  replace h2 : range θ = {θ | TameBoundary.IsFaceIn (floors δ) univ θ ∧ (buildings δ).π a ∈ θ} := h2.trans (congrArg (fun z => {θ | TameBoundary.IsFaceIn (floors δ) univ θ ∧ z ∈ θ}) ha)
  refine ⟨fun m => θ (Fin.cast ht.symm m), h1.comp (Fin.cast_injective _), ?_, fun m => h3 (Fin.cast ht.symm m)⟩
  rw [← h2]
  exact (finCongr ht.symm).surjective.range_comp θ

/-! ## 2. The theorem -/

/-- The degeneracy index of the polyfold is the height minus one. -/
theorem degIndexVia_buildings (c : (buildingsData δ).construction.CoveringFamily) : (buildingsData δ).construction.degIndexVia c = floors δ := by
  funext z
  obtain ⟨_, ⟨i, rfl⟩, hz⟩ := (c.cover ▸ mem_univ z : z ∈ ⋃ i, (c.Ψ i).1.footprint)
  obtain ⟨q, rfl⟩ := (c.Ψ i).1.mem_footprint_iff.1 hz
  exact ((buildingsData δ).construction.degIndexVia_π_obj c i q).trans
    (degIndex_buildingUniformizers (BasicConstruction.toUnif (buildingsData δ).metrizable_natTop (c.Ψ i)) q)

theorem isFaceVia_buildings_iff (c : (buildingsData δ).construction.CoveringFamily) (θ : Set (buildings δ).toGroupoidStr.OrbitSpace) :
    (buildingsData δ).construction.IsFaceVia c θ ↔ @TameBoundary.IsFaceIn _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (floors δ) univ θ := by
  rw [(buildingsData δ).construction.isFaceVia_iff_isFaceIn c θ, degIndexVia_buildings c]
  exact Iff.rfl

/-- **The faces through a building are its interfaces.** The faces through `[α]` are `θ_0, …, θ_{d-1}`, `d = height(α) - 1`, and they are all different. If `β` is a building of height two and `[β] ∈ θ_m`, then the lower
floor of `β` has the same `ω`-area, Euler characteristic and number of marked points as the floors `≤ m` of `α`, and the upper floor as the floors `> m`. -/
theorem exists_faces_interfaces (c : (buildingsData δ).construction.CoveringFamily) (a : (buildings δ).Obj) :
    ∃ θ : Fin a.1.data.top → Set (buildings δ).toGroupoidStr.OrbitSpace, Injective θ ∧
      range θ = {θ | (buildingsData δ).construction.IsFaceVia c θ ∧ (buildings δ).π a ∈ θ} ∧
      ∀ m, ∀ b : (buildings δ).Obj, (buildings δ).π b ∈ θ m → b.1.data.top = 1 → b.1.data.cut 0 = a.1.data.cut m := by
  obtain ⟨θ, h1, h2, h3⟩ := exists_faces_aux a
  refine ⟨θ, h1, h2.trans ?_, fun m b hb h => h3 m _ hb h⟩
  ext θ'
  exact and_congr_left fun _ => (isFaceVia_buildings_iff c θ').symm

variable (δ) in
/-- **The space of stable buildings over a closed manifold is face-structured** (Theorem 3.12 of the Lectures): the polyfold structure is tame, and every class `z` lies in exactly `d(z)` faces, where a face is the closure
of a connected component of `{d = 1}`, and `d` is the height minus one. The notion does not depend on the covering family `c` (`isFaceStructuredVia_congr`). -/
theorem buildings_faceStructured (c : (buildingsData δ).construction.CoveringFamily) : (buildingsData δ).construction.IsFaceStructuredVia c := by
  refine ⟨(buildings_tame (buildingsData δ)).1, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := (buildings δ).toGroupoidStr.surjective_π z
  obtain ⟨θ, h1, h2, -⟩ := exists_faces_interfaces c a
  rw [degIndexVia_buildings c]
  exact (congrArg encard h2).symm.trans (TameBoundary.encard_range_of_injective_fin h1)

/-- **A face determines the invariants of the two sides**: there is a value `v` such that every building `β` of height two with `[β] ∈ θ` has the invariants `v` at its interface, and every building `β` with `[β] ∈ θ`
has the invariants `v` at exactly one of its interfaces. The value is unique. -/
theorem exists_invariants_face (c : (buildingsData δ).construction.CoveringFamily) {θ : Set (buildings δ).toGroupoidStr.OrbitSpace} (hθ : (buildingsData δ).construction.IsFaceVia c θ) :
    ∃! v : (ℝ × ℤ × ℕ) × (ℝ × ℤ × ℕ), ∀ b : (buildings δ).Obj, (buildings δ).π b ∈ θ → ∃! m : Fin b.1.data.top, b.1.data.cut m = v := by
  let _ := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  obtain ⟨w, -, hw, h0⟩ := (isFaceVia_buildings_iff c θ).1 hθ
  obtain ⟨a, rfl⟩ := (buildings δ).toGroupoidStr.surjective_π w
  have ha : a.1.data.top = 1 := hw
  have haθ : (buildings δ).π a ∈ θ := by
    rw [h0]
    simp only [TameBoundary.faceAt, univ_inter]
    exact subset_closure (mem_connectedComponentIn hw)
  refine ⟨a.1.data.cut 0, fun b hb => ?_, fun v hv => ?_⟩
  · obtain ⟨η, -, h2, h3⟩ := exists_faces_interfaces c b
    obtain ⟨m, rfl⟩ : θ ∈ range η := h2 ▸ ⟨hθ, hb⟩
    exact ⟨m, (h3 m a haθ ha).symm, fun m' h => b.1.isBuilding.cut_injective le_rfl (δ.δ 0).pos (h.trans (h3 m a haθ ha))⟩
  · obtain ⟨m, hm, -⟩ := hv a haθ
    have : (m : ℕ) = 0 := by have := m.2; omega
    rw [← hm, this]

/-! ## 3. Covering families and an example -/

variable (δ) in
/-- There is a covering family: one uniformizer for each class of buildings. -/
theorem nonempty_coveringFamily : Nonempty (buildingsData δ).construction.CoveringFamily := by
  let D := buildingsData δ
  choose Ψ q h using exists_unif_eq D.cover
  exact ⟨⟨(buildings δ).toGroupoidStr.OrbitSpace, fun z => BasicConstruction.ofUnif D.metrizable_natTop (Ψ z), eq_univ_of_forall fun z =>
    mem_iUnion.2 ⟨z, (BasicConstruction.ofUnif D.metrizable_natTop (Ψ z)).1.mem_footprint_iff.2 ⟨q z, h z⟩⟩⟩⟩

open Ellipsoid in
/-- **The theorem applies to the ellipsoid `S³`** with an irrational parameter: there are a weight sequence, a covering family, and a stable building of height two; its class lies in exactly one face. -/
theorem exists_face_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (c : (buildingsData δ).construction.CoveringFamily) (a : (buildings δ).Obj), a.1.data.top = 1 ∧
      (buildingsData δ).construction.IsFaceStructuredVia c ∧ {θ | (buildingsData δ).construction.IsFaceVia c θ ∧ (buildings δ).π a ∈ θ}.encard = 1 := by
  obtain ⟨δ, X, hX, -, h1, -⟩ := exists_uniformizer_ellipsoid hb hirr
  obtain ⟨c⟩ := nonempty_coveringFamily δ
  have htop : (ChartData.obj X.centerPt).1.data.top = 1 := (ChartData.degIndex_eq X.centerPt).symm.trans h1
  have h2 := buildings_faceStructured δ c
  refine ⟨δ, c, ChartData.obj X.centerPt, htop, h2, ?_⟩
  have h3 := h2.2 ((buildings δ).π (ChartData.obj X.centerPt))
  rw [degIndexVia_buildings c, floors_π, htop] at h3
  exact h3

end SFT
