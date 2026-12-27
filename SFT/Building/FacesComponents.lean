import SFT.Building.PartTransitionNat
import SFT.Building.Faces
import Polyfold.Chapter2.LocConnected

/-!
# The two sides of a face lie in components of the space of buildings

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3, Theorem 3.12; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (2021), Definition 17.3.7.

A face `θ` of the space `Z` of stable buildings is the closure of a component of `{d = 1}`. A building `β` of height two is cut at its interface into its lower and its upper floor, two buildings of height one.

* `ChartData.HasPartTransition.eventually_component`: near the centre of a chart the class of a part of `Ψ(p)`, whose floors are separated from the others, lies in the component of the class of the part of the centre.
* **`exists_faces_components`**: the faces through `[α]` are `θ_0, …, θ_{d-1}`, one for each interface of `α`; if `β` has height two and `[β] ∈ θ_m`, then the classes of the lower and of the upper floor of `β` lie in the components of the classes of the floors `≤ m` and `> m` of `α`.
* **`component_lower_face`**, **`component_upper_face`**: for two buildings `β`, `β'` of height two in one face, the classes of the lower floors lie in one component of `Z`, and so do the classes of the upper floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-! ## 1. Components of the orbit space -/

/-- The connected component of a point of the space of stable buildings. -/
def bComp (z : (buildings δ).toGroupoidStr.OrbitSpace) : Set (buildings δ).toGroupoidStr.OrbitSpace :=
  letI := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  connectedComponent z

/-- **Near the centre of a full chart all classes lie in the component of the centre.** -/
theorem ChartData.IsFull.eventually_bComp {X : ChartData δ} (hX : X.IsFull) :
    ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, bComp (buildingClass δ (ChartData.glued p hp)) = bComp (buildingClass δ (bld X.hB)) := by
  let D := buildingsData δ
  let _ := orbitTop D.compatible D.cover
  have ho := isOrbitChart_orbitTop D.compatible D.cover ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have hf : Continuous fun x : X.Space => (buildings δ).π (ChartData.obj x) := ho.continuous
  have := X.polyfold.locallyConnectedSpace
  obtain ⟨Φ, -⟩ := X.exists_isoCenter
  have h1 : IsOpen (connectedComponent X.centerPt) := isOpen_connectedComponent
  have h2 : IsInducing fun x : X.Space => x.down.1 := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  have h3 : connectedComponent X.centerPt ∈ 𝓝 X.centerPt := h1.mem_nhds mem_connectedComponent
  rw [h2.nhds_eq_comap, mem_comap] at h3
  obtain ⟨V, hV, h4⟩ := h3
  have h5 : buildingClass δ (bld X.hB) = (buildings δ).π (ChartData.obj X.centerPt) := (buildingClass_eq_iff _).2 ⟨Φ⟩
  filter_upwards [hV] with p hpV hp
  have h6 : (ULift.up ⟨p, hp⟩ : X.Space) ∈ connectedComponent X.centerPt := h4 hpV
  have h7 : buildingClass δ (ChartData.glued p hp) = (buildings δ).π (ChartData.obj (ULift.up ⟨p, hp⟩ : X.Space)) := (buildingClass_eq_iff _).2 ⟨Building.Iso.refl _⟩
  rw [h5, h7]
  refine (connectedComponent_eq ?_).symm
  exact ((isPreconnected_connectedComponent.image _ hf.continuousOn).subset_connectedComponent ⟨_, mem_connectedComponent, rfl⟩) ⟨_, h6, rfl⟩

/-- **The part of a glued building near the centre** lies in the component of the part of the centre. -/
theorem ChartData.HasPartTransition.eventually_component {X : ChartData δ} (hP : X.HasPartTransition) {W : Set (NodedSurface.sigma X.Y).S} {l h : ℕ} (hW : (bld X.hB).data.IsPart W l h) :
    ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, p ∈ X.uncut l h → ∃ hWp : (glued p hp).data.IsPart (X.partSet W p) (floorIndex p.1.1 l) (floorIndex p.1.1 h),
      bComp (buildingClass δ ((glued p hp).restrict le_rfl (δ.δ 0).pos hWp)) = bComp (buildingClass δ ((bld X.hB).restrict le_rfl (δ.δ 0).pos hW)) := by
  obtain ⟨X', -, ⟨Φ⟩, -, hX', -⟩ := Building.exists_part_chartData δ ((bld X.hB).restrict le_rfl (δ.δ 0).pos hW) Neck.isCutoff_stdCutoff
  obtain ⟨f, h1, h2, h3⟩ := hP hW X' Φ.symm
  have h4 := h2.eventually (h1 ▸ hX'.eventually_bComp)
  filter_upwards [h3, eventually_nhdsWithin_iff.1 h4] with p a1 a2 hp hpu
  obtain ⟨hp', hWp, ⟨Ψ⟩⟩ := a1 hp hpu
  refine ⟨hWp, ?_⟩
  have h5 : buildingClass δ ((glued p hp).restrict le_rfl (δ.δ 0).pos hWp) = buildingClass δ (X'.glued (f p) hp') := (buildingClass_eq_iff none).2 ⟨Ψ⟩
  have h6 : buildingClass δ (bld X'.hB) = buildingClass δ ((bld X.hB).restrict le_rfl (δ.δ 0).pos hW) := (buildingClass_eq_iff none).2 ⟨Φ⟩
  rw [h5, a2 hpu hp', h6]

/-! ## 2. The two sides of an interface -/

variable (δ) in
/-- **The floors `≤ m`** of a building. -/
def Building.lowerB (α : Building H 3 (δ.δ 0).δ) (m : ℕ) (h : m < α.data.top) : Building H 3 (δ.δ 0).δ := α.restrict le_rfl (δ.δ 0).pos (α.isBuilding.isPart_lower h.le)

variable (δ) in
/-- **The floors `> m`** of a building. -/
def Building.upperB (α : Building H 3 (δ.δ 0).δ) (m : ℕ) (h : m < α.data.top) : Building H 3 (δ.δ 0).δ := α.restrict le_rfl (δ.δ 0).pos (α.isBuilding.isPart_upper h)

open Classical in
/-- The components of the classes of the floors `≤ m` and `> m`. -/
def Building.sides (α : Building H 3 (δ.δ 0).δ) (m : ℕ) : Option (Set (buildings δ).toGroupoidStr.OrbitSpace × Set (buildings δ).toGroupoidStr.OrbitSpace) :=
  if h : m < α.data.top then some (bComp (buildingClass δ (α.lowerB δ m h)), bComp (buildingClass δ (α.upperB δ m h))) else none

theorem Building.sides_of_lt {α : Building H 3 (δ.δ 0).δ} {m : ℕ} (h : m < α.data.top) :
    α.sides m = some (bComp (buildingClass δ (α.lowerB δ m h)), bComp (buildingClass δ (α.upperB δ m h))) := dif_pos h

theorem Building.sides_iso {α α' : Building H 3 (δ.δ 0).δ} (f : Building.Iso α α') (m : ℕ) : α.sides m = α'.sides m := by
  by_cases h : m < α.data.top
  · have h' : m < α'.data.top := f.top ▸ h
    have h1 : buildingClass δ (α.lowerB δ m h) = buildingClass δ (α'.lowerB δ m h') := (buildingClass_eq_iff none).2
      ⟨(Building.lowerFunctor le_rfl (δ.δ 0).pos m).map (X := ⟨α, h⟩) (Y := ⟨α', h'⟩) ⟨f⟩⟩
    have h2 : buildingClass δ (α.upperB δ m h) = buildingClass δ (α'.upperB δ m h') := (buildingClass_eq_iff none).2
      ⟨(Building.upperFunctor le_rfl (δ.δ 0).pos m).map (X := ⟨α, h⟩) (Y := ⟨α', h'⟩) ⟨f⟩⟩
    rw [Building.sides_of_lt h, Building.sides_of_lt h', h1, h2]
  · rw [Building.sides, Building.sides, dif_neg h, dif_neg fun h' : m < α'.data.top => h ((show α'.data.top = α.data.top from f.top) ▸ h')]

variable (δ) in
/-- These components, as a function on the orbit space. -/
def sidesAt (m : ℕ) : (buildings δ).toGroupoidStr.OrbitSpace → Option (Set (buildings δ).toGroupoidStr.OrbitSpace × Set (buildings δ).toGroupoidStr.OrbitSpace) :=
  Quotient.lift (fun a : (buildings δ).Obj => a.1.sides m) fun a b h =>
    let ⟨f⟩ := (namedBuildings_isomorphic_iff _ _ _ a b).1 h; Building.sides_iso f m

@[simp] theorem sidesAt_π (m : ℕ) (a : (buildings δ).Obj) : sidesAt δ m ((buildings δ).π a) = a.1.sides m := rfl

theorem restrict_congr (α : Building H 3 (δ.δ 0).δ) {W W' : Set α.dom.S} {l l' h h' : ℕ} (hW : α.data.IsPart W l h) (hW' : α.data.IsPart W' l' h') (e1 : W = W') (e2 : l = l') (e3 : h = h') :
    α.restrict le_rfl (δ.δ 0).pos hW = α.restrict le_rfl (δ.δ 0).pos hW' := by subst e1 e2 e3; rfl

/-- **The two sides of an interface with `r_m = 0`** of a glued building near the centre lie in the components of the two sides of the interface `m` of the centre. -/
theorem ChartData.HasPartTransition.eventually_sides {X : ChartData δ} (hP : X.HasPartTransition) :
    ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, ∀ m : Fin X.B.top, p.1.1 m = 0 → (glued p hp).sides (floorIndex p.1.1 m) = (bld X.hB).sides m := by
  have h1 := eventually_all.2 fun m : Fin X.B.top => (hP.eventually_component ((bld X.hB).isBuilding.isPart_lower m.2.le)).and (hP.eventually_component ((bld X.hB).isBuilding.isPart_upper m.2))
  filter_upwards [h1] with p a1 hp m hm
  obtain ⟨b1, b2⟩ := a1 m
  obtain ⟨c1, d1⟩ := b1 hp ⟨ChartData.r_nonneg hp, fun q hq => by
    rcases hq with hq | hq
    · omega
    · rwa [Fin.ext hq]⟩
  obtain ⟨c2, d2⟩ := b2 hp ⟨ChartData.r_nonneg hp, fun q hq => by
    rcases hq with hq | hq
    · rwa [Fin.ext (Nat.succ_injective hq)]
    · exact absurd hq q.2.ne⟩
  have hs := floorIndex_succ_of_eq hm
  have htp : (glued p hp).data.top = floorIndex p.1.1 X.B.top := rfl
  have hlt : floorIndex p.1.1 m < (glued p hp).data.top := by
    have := floorIndex_mono p.1.1 (show (m : ℕ) + 1 ≤ X.B.top from m.2)
    omega
  have hfl : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), (glued p hp).data.floor (pr p y) = floorIndex p.1.1 (X.B.floor y) := fun y hy => glueBuilding_floor _ (mem_glueDom hp) hy
  have key : ∀ i : ℕ, floorIndex p.1.1 i ≤ floorIndex p.1.1 m ↔ i ≤ m := fun i => by
    refine ⟨fun h => ?_, fun h => floorIndex_mono _ h⟩
    by_contra h2
    have := floorIndex_mono p.1.1 (show (m : ℕ) + 1 ≤ i by omega)
    omega
  have e1 : X.partSet {x | X.B.floor x ≤ m} p = {ζ | (glued p hp).data.floor ζ ≤ floorIndex p.1.1 m} := by
    ext ζ
    constructor
    · rintro ⟨y, ⟨h2, h3⟩, rfl⟩
      exact (hfl y h3).trans_le ((key _).2 h2)
    · intro h2
      obtain ⟨y, hy, rfl⟩ := exists_pr p ζ
      exact ⟨y, ⟨(key _).1 ((hfl y hy).symm.trans_le h2), hy⟩, rfl⟩
  have e2 : X.partSet {x | (m : ℕ) < X.B.floor x} p = {ζ | floorIndex p.1.1 m < (glued p hp).data.floor ζ} := by
    ext ζ
    constructor
    · rintro ⟨y, ⟨h2, h3⟩, rfl⟩
      exact (lt_of_not_ge fun h => absurd ((key _).1 h) (not_le.2 h2)).trans_eq (hfl y h3).symm
    · intro h2
      obtain ⟨y, hy, rfl⟩ := exists_pr p ζ
      exact ⟨y, ⟨lt_of_not_ge fun h => absurd ((hfl y hy).trans_le ((key _).2 h)) (not_le.2 h2), hy⟩, rfl⟩
  rw [Building.sides_of_lt hlt, Building.sides_of_lt (α := bld X.hB) m.2]
  refine congrArg some (Prod.ext ?_ ?_)
  · refine Eq.trans (congrArg (fun α => bComp (buildingClass δ α)) ?_) d1
    exact restrict_congr _ _ c1 e1.symm (floorIndex_zero _).symm rfl
  · refine Eq.trans (congrArg (fun α => bComp (buildingClass δ α)) ?_) d2
    exact restrict_congr _ _ c2 e2.symm hs.symm htp

/-! ## 3. The faces through a building -/

/-- **Charts for the invariants and the components**: every class is the centre of a uniformizer given by a full chart with a natural family, which has the transition property for all parts, and near whose centre the areas of the parts are constant. -/
theorem exists_sidesChart (a : (buildings δ).Obj) : ∃ (X : ChartData δ) (hX : X.IsFull), X.AreaNear ∧ X.HasPartTransition ∧ (buildings δ).π (ChartData.obj X.centerPt) = (buildings δ).π a ∧
    ∃ Ψ : (buildingUniformizers δ fun _ => True).Unif, Ψ.1 = X.uniformizer hX := by
  classical
  obtain ⟨V, hV, hall⟩ := exists_part_nhds (H := H) δ
  choose V₂ hV₂ har using fun {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) => exists_integral_model hB
  obtain ⟨X, -, ⟨e⟩, -, ⟨ρ, hρ⟩, h4⟩ := Building.exists_nat_chartData_discs δ (@fun I _ Y B hB z => V hB z ∩ V₂ hB z) (@fun I _ Y B hB z => inter_mem (hV hB z) (hV₂ hB z)) a.1 Neck.isCutoff_stdCutoff
  have hA : X.AreaNear := (har X.hB X.𝓕 (fun z hz => (h4 z hz).trans inter_subset_right) X.L X.R X.hβ X.h₀).mono fun p hp hpO => hp (ChartData.r_nonneg hpO) (ChartData.mem_O_iff.1 hpO).1.2.2.2.1
  obtain ⟨U, a1, a2, a3, a4, -, -, h5⟩ := X.exists_isFull univ_mem
  have hT : (X.withU U a1 a2 a3 a4).HasPartTransition := hall (X.withU U a1 a2 a3 a4) ⟨ρ, hρ⟩ fun z hz => (h4 z hz).trans inter_subset_left
  obtain ⟨f, -⟩ := (X.withU U a1 a2 a3 a4).exists_isoCenter
  exact ⟨X.withU U a1 a2 a3 a4, h5, hA.withU a1 a2 a3 a4, hT, (namedBuildings_π_eq_iff _ _ _ _ _).2 ⟨f.symm.trans e⟩, ⟨(X.withU U a1 a2 a3 a4).uniformizer h5, _, ChartData.uniformizer_isAt h5 (X.withU U a1 a2 a3 a4).centerPt, _, h5, trivial, rfl⟩, rfl⟩

/-- **The faces through a building and the components of the two sides.** The faces through `[α]` are `θ_0, …, θ_{d-1}`, `d = height(α) - 1`, all different. If `β` is a building of height two and `[β] ∈ θ_m`, then the lower and the upper floor of `β` have the invariants of the floors `≤ m` and `> m` of `α`,
and their classes lie in the components of the classes of these. -/
theorem exists_faces_components (c : (buildingsData δ).construction.CoveringFamily) (a : (buildings δ).Obj) :
    ∃ θ : Fin a.1.data.top → Set (buildings δ).toGroupoidStr.OrbitSpace, Injective θ ∧ range θ = {θ | (buildingsData δ).construction.IsFaceVia c θ ∧ (buildings δ).π a ∈ θ} ∧
      ∀ m, ∀ b : (buildings δ).Obj, (buildings δ).π b ∈ θ m → b.1.data.top = 1 → b.1.data.cut 0 = a.1.data.cut m ∧ b.1.sides 0 = a.1.sides m := by
  let D := buildingsData δ
  let _ := orbitTop D.compatible D.cover
  let G : ℕ → (buildings δ).toGroupoidStr.OrbitSpace → ((ℝ × ℤ × ℕ) × (ℝ × ℤ × ℕ)) × Option (Set (buildings δ).toGroupoidStr.OrbitSpace × Set (buildings δ).toGroupoidStr.OrbitSpace) := fun m w => (cutAt δ m w, sidesAt δ m w)
  -- the values at the interfaces with `r_m = 0` near the centre of a chart
  have hG : ∀ X : ChartData δ, X.AreaNear → X.HasPartTransition → ∀ᶠ x : X.Space in 𝓝 X.centerPt, ∀ m : Fin X.B.top, x.down.1.1.1 m = 0 →
      G (floorIndex x.down.1.1.1 m) ((buildings δ).π (ChartData.obj x)) = G m ((buildings δ).π (ChartData.obj X.centerPt)) := fun X hA hP => by
    have hc : Tendsto (fun x : X.Space => x.down.1) (𝓝 X.centerPt) (𝓝 X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto X.centerPt
    obtain ⟨f, -⟩ := X.exists_isoCenter
    filter_upwards [hA.eventually_cutAt, hc.eventually hP.eventually_sides] with x h1 h2 m hm
    exact Prod.ext (h1 m hm) ((h2 x.down.2 m hm).trans (Building.sides_iso f m))
  -- they are locally constant on `{d = 1}`
  have hI : ∀ w, floors δ w = 1 → ∀ᶠ w' in 𝓝 w, floors δ w' = 1 → G 0 w' = G 0 w := by
    intro w hw
    obtain ⟨b, rfl⟩ := (buildings δ).toGroupoidStr.surjective_π w
    obtain ⟨X, hX, hA, hP, hb, Ψ, hΨ⟩ := exists_sidesChart b
    obtain ⟨Ψ, hΨ'⟩ := Ψ
    obtain rfl : Ψ = X.uniformizer hX := hΨ
    have ho := isOrbitChart_orbitTop D.compatible D.cover ⟨X.uniformizer hX, hΨ'⟩
    change floors δ ((buildings δ).π b) = 1 at hw
    change ∀ᶠ w' in 𝓝 ((buildings δ).π b), floors δ w' = 1 → G 0 w' = G 0 ((buildings δ).π b)
    have h0 : X.B.top = 1 := by
      obtain ⟨f, -⟩ := X.exists_isoCenter
      rw [← hb] at hw
      exact f.top.symm.trans hw |> fun h => h
    rw [← hb]
    refine (ho.isOpenMap.nhds_le X.centerPt) ?_
    rw [mem_map]
    filter_upwards [hG X hA hP] with x hx h1
    have h2 : (Finset.univ.filter fun m => x.down.1.1.1 m = 0).card = 1 := (ChartData.glued_top x.down.2).symm.trans h1
    obtain ⟨m, hm⟩ := Finset.card_pos.1 (h2 ▸ Nat.one_pos)
    have h3 : (m : ℕ) = 0 := by have := m.2; omega
    have h4 := hx m (Finset.mem_filter.1 hm).2
    rwa [h3, floorIndex_zero] at h4
  obtain ⟨X, hX, hA, hP, ha, Ψ, hΨ⟩ := exists_sidesChart a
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
  have hcut : ∀ m, G m (f X.centerPt) = (a.1.data.cut m, a.1.sides m) := fun m => congrArg (G m) ha
  have hinj : Injective fun m : Fin (floors δ (f X.centerPt)) => ((a.1.data.cut m, a.1.sides m) : ((ℝ × ℤ × ℕ) × (ℝ × ℤ × ℕ)) × _) := fun m m' h =>
    Fin.ext (congrArg (Fin.val (n := a.1.data.top)) (a.1.isBuilding.cut_injective le_rfl (δ.δ 0).pos (a₁ := ⟨m, m.2.trans_eq ht⟩) (a₂ := ⟨m', m'.2.trans_eq ht⟩) (congrArg Prod.fst h)))
  -- the values at the interfaces of `α` occur near the centre
  have hn : ∀ m : Fin (floors δ (f X.centerPt)), ∀ W ∈ 𝓝 X.centerPt, ∃ y ∈ W, floors δ (f y) = 1 ∧ G 0 (f y) = (a.1.data.cut m, a.1.sides m) := by
    intro m W hW
    let m' : Fin X.B.top := ⟨m, m.2.trans_eq (ht.trans hXt.symm)⟩
    obtain ⟨V, hV, h2⟩ : ∃ V ∈ 𝓝 X.center, ∀ x : X.Space, x.down.1 ∈ V → x ∈ W ∧ ∀ m : Fin X.B.top, x.down.1.1.1 m = 0 → G (floorIndex x.down.1.1.1 m) (f x) = G m (f X.centerPt) := by
      have h2 := inter_mem hW (hG X hA hP)
      have h3 : IsInducing fun x : X.Space => x.down.1 := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
      rw [h3.nhds_eq_comap, mem_comap] at h2
      obtain ⟨V, hV, h4⟩ := h2
      exact ⟨V, hV, fun x hx => h4 hx⟩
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
  refine ⟨fun m => θ (Fin.cast ht.symm m), h1.comp (Fin.cast_injective _), ?_, fun m b hb hb1 => ?_⟩
  · refine ((finCongr ht.symm).surjective.range_comp θ).trans (h2.trans ?_)
    ext θ'
    exact and_congr_left fun _ => (isFaceVia_buildings_iff c θ').symm
  · have h4 := h3 (Fin.cast ht.symm m) _ hb hb1
    exact ⟨congrArg Prod.fst h4, congrArg Prod.snd h4⟩

/-! ## 4. The two sides of a face -/

/-- **A face determines the components of the two sides**: there is a pair of components `(K', K'')` such that every building `β` of height two with `[β] ∈ θ` has its lower floor in `K'` and its upper floor in `K''`. The pair is unique. -/
theorem exists_components_face (c : (buildingsData δ).construction.CoveringFamily) {θ : Set (buildings δ).toGroupoidStr.OrbitSpace} (hθ : (buildingsData δ).construction.IsFaceVia c θ) :
    ∃! K : Set (buildings δ).toGroupoidStr.OrbitSpace × Set (buildings δ).toGroupoidStr.OrbitSpace, ∀ b : (buildings δ).Obj, (buildings δ).π b ∈ θ → ∀ h : b.1.data.top = 1,
      bComp (buildingClass δ (b.1.lowerB δ 0 (h ▸ Nat.one_pos))) = K.1 ∧ bComp (buildingClass δ (b.1.upperB δ 0 (h ▸ Nat.one_pos))) = K.2 := by
  let _ := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  obtain ⟨w, -, hw, h0⟩ := (isFaceVia_buildings_iff c θ).1 hθ
  obtain ⟨a, rfl⟩ := (buildings δ).toGroupoidStr.surjective_π w
  have ha : a.1.data.top = 1 := hw
  have haθ : (buildings δ).π a ∈ θ := by
    rw [h0]
    simp only [TameBoundary.faceAt, univ_inter]
    exact subset_closure (mem_connectedComponentIn hw)
  obtain ⟨η, -, h2, h3⟩ := exists_faces_components c a
  obtain ⟨m, rfl⟩ : θ ∈ range η := h2 ▸ ⟨hθ, haθ⟩
  have hm : (m : ℕ) = 0 := by have := m.2; omega
  refine ⟨(bComp (buildingClass δ (a.1.lowerB δ 0 (ha ▸ Nat.one_pos))), bComp (buildingClass δ (a.1.upperB δ 0 (ha ▸ Nat.one_pos)))), fun b hb h => ?_, fun K hK => ?_⟩
  · have h4 := (h3 m b hb h).2
    rw [hm, Building.sides_of_lt (h ▸ Nat.one_pos), Building.sides_of_lt (ha ▸ Nat.one_pos)] at h4
    have h5 := Option.some.inj h4
    exact ⟨congrArg Prod.fst h5, congrArg Prod.snd h5⟩
  · exact (Prod.ext (hK a haθ ha).1 (hK a haθ ha).2).symm

/-- **The lower floors of the buildings of height two in a face lie in one component** of the space of stable buildings. -/
theorem component_lower_face (c : (buildingsData δ).construction.CoveringFamily) {θ : Set (buildings δ).toGroupoidStr.OrbitSpace} (hθ : (buildingsData δ).construction.IsFaceVia c θ) (b b' : (buildings δ).Obj)
    (hb : (buildings δ).π b ∈ θ) (hb' : (buildings δ).π b' ∈ θ) (h : b.1.data.top = 1) (h' : b'.1.data.top = 1) :
    bComp (buildingClass δ (b.1.lowerB δ 0 (h ▸ Nat.one_pos))) = bComp (buildingClass δ (b'.1.lowerB δ 0 (h' ▸ Nat.one_pos))) :=
  let ⟨_, hK, _⟩ := exists_components_face c hθ
  (hK b hb h).1.trans (hK b' hb' h').1.symm

/-- **The upper floors** as well. -/
theorem component_upper_face (c : (buildingsData δ).construction.CoveringFamily) {θ : Set (buildings δ).toGroupoidStr.OrbitSpace} (hθ : (buildingsData δ).construction.IsFaceVia c θ) (b b' : (buildings δ).Obj)
    (hb : (buildings δ).π b ∈ θ) (hb' : (buildings δ).π b' ∈ θ) (h : b.1.data.top = 1) (h' : b'.1.data.top = 1) :
    bComp (buildingClass δ (b.1.upperB δ 0 (h ▸ Nat.one_pos))) = bComp (buildingClass δ (b'.1.upperB δ 0 (h' ▸ Nat.one_pos))) :=
  let ⟨_, hK, _⟩ := exists_components_face c hθ
  (hK b hb h).2.trans (hK b' hb' h').2.symm

end SFT
