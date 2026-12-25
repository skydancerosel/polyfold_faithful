import SFT.Building.BuildingChangeJ
import SFT.Building.Fullness
import SFT.Building.OrbitsCountable
import GWMemoir.General.StableCurvesTopology
import GWMemoir.General.TopologyStrata

/-!
# Countably many charts contain every stable building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.2; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.34 and the second countability in
§3.5; blueprint for the stable buildings, 13.3. `Q` is a closed manifold. The number of floors, the genera, and the numbers of punctures and marked points are arbitrary.

* `BuildingFrame`, `exists_buildingFrame`: every building is isomorphic to one on a finite family `Y` of nodal surfaces, with additional points for which the pieces are stable and with a uniformizing family of the
  pieces. The classes of the pieces form a point `centre` of a product of the spaces of stable noded surfaces with labels, and the frame gives an open neighbourhood `nbhd`.
* `BuildingFrame.exists_iso_of_mem`: a building whose pieces have classes in `nbhd` and have as many nodal pairs as those of the frame lives on `(Y, j(v))`. The product of the spaces of stable surfaces is second
  countable, so countably many frames suffice.
* **`BuildingFrame.countable_types`**: the floors and the orbits of the buildings over one frame form a countable set, since the set of orbits is countable.
* **`exists_countable_family`**: the buildings of one type over one frame are the buildings `Ψ(0, 0, ũ, v)` for one uniformizing family; the parameters form a subset of a second countable space, so it is Lindelöf.
* **`exists_countable_charts`**, `exists_countable_full_charts` (13.3): every family of charts with a centre at every building contains countably many charts whose images contain every building.

**The hypothesis `ChartData.HasNearbyUnglued`.** Let `Ψ(p₀)`, `p₀ = (0, 0, ũ₀, v₀)`, be isomorphic to a member of a chart `X'`. The condition is that the same holds for all buildings `Ψ(0, 0, ũ, v)` with `(ũ, v)`
near `(ũ₀, v₀)`. This is part of the construction of the transition maps (blueprint 11.1, 12.1) for parameters without gluing. It is a hypothesis of the theorems on `𝒞` here, not proved in this file.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The hypothesis on nearby buildings, and second countability -/

/-- **Unglued buildings near a building in the image of a chart are in the image.** `𝓕` is a uniformizing family of the domain of a building `B`, and `p₀ = (0, 0, ũ₀, v₀)`. If `Ψ(p₀)` is isomorphic to
a member of `X'`, then so are the buildings `Ψ(p)`, `p = (0, 0, ũ, v)`, for all `p` near `p₀`. -/
def ChartData.HasNearbyUnglued (X' : ChartData δ) : Prop :=
  ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F₀) {N : ℕ}
    (L : BaseLoops B N) {p₀ : (𝓕.PSp N hB) 0}, p₀.1.1 = 0 → p₀.1.2.1 = 0 → (∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) →
    ∀ hb : (glueBuilding X'.β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).IsBuilding 3 (δ.δ 0).δ,
    (∀ ζ ∉ (glueBuilding X'.β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).punct, (glueMap X'.β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1 ζ).2 ∈ range L.emb) →
    ∀ {p₀' : X'.Sp 0} (hp' : p₀' ∈ X'.O), Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued p₀' hp')) →
    ∀ᶠ p : (𝓕.PSp N hB) 0 in 𝓝 p₀, p.1.1 = 0 → p.1.2.1 = 0 → ∀ hb : (glueBuilding X'.β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding X'.β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap X'.β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) →
      ∃ (p' : X'.Sp 0) (hp' : p' ∈ X'.O), Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued p' hp'))

theorem BuildingFamily.secondCountable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) {P F₀ : Set (NodedSurface.sigma Y).S}
    (𝓕 : BuildingFamily B P F₀) (N : ℕ) : SecondCountableTopology ((𝓕.PSp N hB) 0) := by
  have := (𝓕.PSp N hB).separableSpace_zero
  exact UniformSpace.secondCountable_of_separable _

theorem ChartData.secondCountable (X : ChartData δ) : SecondCountableTopology (X.Sp 0) := X.𝓕.secondCountable X.hB X.N

/-! ## 2. The unglued buildings over one family -/

section Family

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}

theorem BuildingFamily.famPar_unglued (𝓕 : BuildingFamily B P F₀) {N : ℕ} (v : (ZSp δ hB N) 0) (w : 𝓕.DefPar) (c : I) :
    𝓕.famPar (N := N) (hB := hB) (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v), w) c = (0, w c) := Prod.ext (funext fun _ => glPar_zero v _) rfl

/-- `j(v) = j` near the special points. -/
theorem agreesNear_special (𝓕 : BuildingFamily B P F₀) (o : ∀ c, (𝓕.T.F c).O) {D : BuildingData H (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (o c).1.2)}
    (hs : D.neg = B.neg ∧ D.mark = B.mark ∧ D.pos = B.pos) : ∀ x ∈ D.special, AgreesNear (Y := Y) (fun c => (𝓕.S.G c).𝔡.j (o c).1.2) x := fun x hx => by
  obtain ⟨U, hUo, hUZ, hUj⟩ := (𝓕.S.G x.1).𝔡.constant
  have h2 : x.2 ∈ U := hUZ (by
    rcases hx with ((hx | hx) | hx) | hx
    · exact Or.inl (mem_marks_markedPieces.2 (Or.inl (Or.inl (Or.inl (hs.1.subset hx)))))
    · exact Or.inl (mem_marks_markedPieces.2 (Or.inl (Or.inl (Or.inr (hs.2.1.subset hx)))))
    · exact Or.inl (mem_marks_markedPieces.2 (Or.inl (Or.inr (hs.2.2.subset hx))))
    · exact Or.inr (mem_nodalPts_sigma.1 hx))
  have h3 : Sigma.mk x.1 '' U ∈ 𝓝 x := (isOpenMap_sigmaMk (σ := fun c => (Y c).S) (i := x.1) U hUo).mem_nhds ⟨x.2, h2, rfl⟩
  filter_upwards [h3]
  rintro _ ⟨y, hy, rfl⟩
  exact hUj _ ((𝓕.T.F x.1).v_mem (o x.1)) y hy

/-- **Countably many charts contain all buildings on `(Y, j(v))` of the type of `B`**, `v` in the parameter set of the family. -/
theorem exists_countable_family (hB : B.IsBuilding 3 (δ.δ 0).δ) (𝓕 : BuildingFamily B P F₀) {N : ℕ} (L : BaseLoops B N) {β : ℝ → ℝ} (hβ : IsCutoff β) {𝒞 : ChartData δ → Prop}
    (h𝒞 : ∀ α : Building H 3 (δ.δ 0).δ, ∃ X, 𝒞 X ∧ X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α)) (hN : ∀ X, 𝒞 X → X.HasNearbyUnglued) :
    ∃ 𝒮 : Set (ChartData δ), 𝒮.Countable ∧ (∀ X ∈ 𝒮, 𝒞 X) ∧ ∀ o : ∀ c, (𝓕.T.F c).O, (∀ c, (o c).1.1 = 0) → (∀ c, PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (o c).1.2)) →
      ∀ (D : BuildingData H (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (o c).1.2)) (hD : D.IsBuilding 3 (δ.δ 0).δ), D.toJ.SameType B →
        ∃ X ∈ 𝒮, ∃ (p : X.Sp 0) (hp : p ∈ X.O), Nonempty (Building.Iso (X.glued p hp) ⟨_, _, hD⟩) := by
  have := 𝓕.secondCountable hB N
  -- the unglued points
  let A : Set ((𝓕.PSp N hB) 0) := {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ (∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) ∧ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ ∧
    ∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb}
  have h1 : ∀ p₀ : (𝓕.PSp N hB) 0, ∃ X : ChartData δ, 𝒞 X ∧ (p₀ ∈ A → ∀ᶠ p in 𝓝 p₀, p ∈ A → ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
      ∃ (p' : X.Sp 0) (hp' : p' ∈ X.O), Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X.glued p' hp'))) := fun p₀ => by
    by_cases h : p₀ ∈ A
    · obtain ⟨X, hX, rfl, ⟨e⟩⟩ := h𝒞 ⟨_, _, h.2.2.2.1⟩
      obtain ⟨f, -⟩ := X.exists_isoCenter
      refine ⟨X, hX, fun _ => (hN X hX 𝓕 L h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 X.center_mem ⟨e.symm.trans f⟩).mono fun p hp hpA hb => hp hpA.1 hpA.2.1 hb hpA.2.2.2.2⟩
    · obtain ⟨X, hX, -⟩ := h𝒞 ⟨_, _, hB⟩
      exact ⟨X, hX, fun h' => absurd h' h⟩
  choose X hX hXA using h1
  obtain ⟨t, htA, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := A) (f := fun p₀ => {p | p ∈ A → ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
      ∃ (p' : (X p₀).Sp 0) (hp' : p' ∈ (X p₀).O), Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ((X p₀).glued p' hp'))}) fun p₀ hp₀ => mem_nhdsWithin_of_mem_nhds (hXA p₀ hp₀)
  refine ⟨X '' t, htc.image X, ?_, fun o ho ho' D hD hs => ?_⟩
  · rintro _ ⟨p, -, rfl⟩; exact hX p
  have hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn ((𝓕.S.G c).𝔡.j (o c).1.2) := 𝓕.agrees_nodal o
  have hD' : D.toJ.IsBuilding 3 (δ.δ 0).δ := hD.toJ (fun o => ((δ.δ 0).pos o).le) ho' (agreesNear_special 𝓕 o ⟨hs.neg, hs.mark, hs.pos⟩)
  obtain ⟨v, hv⟩ := exists_glueBuilding_iso 𝓕.𝔅 L hB hk hD hD' hs
  obtain ⟨hv1, hb, ⟨e⟩⟩ := hv hβ
  let p : (𝓕.PSp N hB) 0 := (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v), fun c => (o c).1.2)
  have hp : ∀ c, 𝓕.famPar p c = (o c).1 := fun c => (𝓕.famPar_unglued v (fun c => (o c).1.2) c).trans (Prod.ext (ho c).symm rfl)
  have hpo : 𝓕.parO p = o := funext fun c => Subtype.ext ((optO_val _ (by rw [hp c]; exact (o c).2)).trans (hp c))
  have key : ∀ o' : 𝓕.T.Par, o' = o → (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o') p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_nodal o') p.1 ζ).2 ∈ range L.emb) ∧
      ∃ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hD⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb⟩) := by
    rintro _ rfl; exact ⟨hv1, hb, ⟨e⟩⟩
  obtain ⟨k1, k2, ⟨e'⟩⟩ := key _ hpo
  have hpA : p ∈ A := ⟨rfl, rfl, fun c => by rw [hp c]; exact (o c).2, k2, k1⟩
  obtain ⟨p₀, hp₀, h2⟩ := mem_iUnion₂.1 (ht hpA)
  obtain ⟨p', hp', ⟨g⟩⟩ := h2 hpA k2
  exact ⟨_, mem_image_of_mem X hp₀, p', hp', ⟨(e'.trans g).symm⟩⟩

end Family

/-! ## 3. Frames: a building with stabilizing points and a uniformizing family -/

instance : Finite PointLabel := Finite.of_surjective (fun i : Fin 4 => (![.neg, .mark, .pos, .extra] : Fin 4 → PointLabel) i) fun l => by
  cases l
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

variable (δ) in
/-- A building on `m` nodal surfaces, with additional points `P` for which the pieces are stable, and a uniformizing family. -/
structure BuildingFrame (m : ℕ) : Type 1 where
  Y : Fin m → NodalSurface 0
  B : BuildingData H (NodedSurface.sigma Y)
  hB : B.IsBuilding 3 (δ.δ 0).δ
  P : Set (NodedSurface.sigma Y).S
  𝓕 : BuildingFamily B P ∅

/-- **Every building has a frame.** -/
theorem exists_buildingFrame (α : Building H 3 (δ.δ 0).δ) : ∃ (m : ℕ) (Fr : BuildingFrame δ m), Nonempty (Building.Iso (bld Fr.hB) α) := by
  obtain ⟨I, hI, Y', ⟨e⟩⟩ := α.dom.exists_iso_sigma
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin I
  let Y : Fin m → NodalSurface 0 := fun i => Y' (f.symm i)
  let g : (NodedSurface.sigma Y).Iso α.dom := (NodedSurface.sigmaIso f.symm fun i => NodalSurface.Iso.refl (Y' (f.symm i))).trans e
  have hB : (α.data.pull g).IsBuilding 3 (δ.δ 0).δ := α.isBuilding.pull g le_rfl (δ.δ 0).pos
  obtain ⟨P, hP, hst⟩ := hB.exists_stabilizing le_rfl (δ.δ 0).pos (F := (α.data.pull g).special) hB.finite_special
  obtain ⟨𝓕⟩ := exists_buildingFamily hB P.finite_toSet (disjoint_left.2 fun z hz => (hP z hz).1)
    (hasStableComponents_sigma (subset_union_right.trans subset_union_left) hst) finite_empty
  exact ⟨m, ⟨Y, _, hB, P, 𝓕⟩, ⟨α.transportIso le_rfl (δ.δ 0).pos _ g⟩⟩

namespace BuildingFrame

variable {m : ℕ} (Fr : BuildingFrame δ m)

/-- The family on the piece `c`. -/
abbrev F (c : Fin m) : LocalFamily (markedPieces Fr.B Fr.P c) := Fr.𝓕.T.F c

/-- The map of the parameters to the classes of the members. -/
def cl (c : Fin m) (o : (Fr.F c).O) : Moduli PointLabel := (Fr.F c).cls .exponential (Fr.𝓕.T.isUniformizing c).adm (Fr.𝓕.T.isUniformizing c).stable o

/-- The parameters near `0` for which `j(v)` has the orientation of `j`. -/
def good (c : Fin m) : Set (Fr.F c).O := interior {o | PreservesOrientation (Fr.Y c) ((Fr.F c).𝔡.j o.1.2)}

theorem zero_mem_good (c : Fin m) : (0 : (Fr.F c).O) ∈ Fr.good c := by
  refine mem_interior_iff_mem_nhds.2 ?_
  have h1 := eventually_preservesOrientation (X := Fr.Y c) ((Fr.F c).𝔡.smooth 0 (Fr.F c).𝔡.zero_mem) (Fr.F c).𝔡.j_zero
  exact ((continuous_snd.comp continuous_subtype_val).tendsto (0 : (Fr.F c).O)).eventually h1

/-- **The classes of the pieces near those of the frame.** -/
def nbhd : Set (Fin m → Moduli PointLabel) := {q | ∀ c, q c ∈ Fr.cl c '' Fr.good c}

/-- The classes of the pieces. -/
def centre (c : Fin m) : Moduli PointLabel := Fr.cl c 0

theorem isOpen_nbhd : IsOpen Fr.nbhd := by
  have h1 : Fr.nbhd = Set.pi univ fun c => Fr.cl c '' Fr.good c := by ext q; simp [nbhd]
  rw [h1]
  exact isOpen_set_pi finite_univ fun c _ => (Fr.𝓕.T.isUniformizing c).isOpenMap _ isOpen_interior

theorem centre_mem : Fr.centre ∈ Fr.nbhd := fun c => ⟨0, Fr.zero_mem_good c, rfl⟩

/-- The numbers of the nodal pairs. -/
def nodeCount (c : Fin m) : ℕ := (Fr.Y c).nodes.ncard

/-- The complex structure of the parameters `o`. -/
abbrev K (o : ∀ c, (Fr.F c).O) (c : Fin m) : AlmostComplexStructure E2 (Fr.Y c).S := (Fr.𝓕.S.G c).𝔡.j (o c).1.2

/-- A frame near `Fr` with as many nodal pairs is a building on `(Y, j(v))`. -/
theorem exists_iso_of_mem {Fr Fr' : BuildingFrame δ m} (h : Fr'.centre ∈ Fr.nbhd) (hc : Fr'.nodeCount = Fr.nodeCount) :
    ∃ o : ∀ c, (Fr.F c).O, (∀ c, (o c).1.1 = 0) ∧ (∀ c, PreservesOrientation (Fr.Y c) (Fr.K o c)) ∧
      ∃ g : NodedSurface.Iso (MultiDisks.withK (Fr.K o)) (NodedSurface.sigma Fr'.Y), ∀ l, g.φ ⁻¹' labelled Fr'.B Fr'.P l = labelled Fr.B Fr.P l := by
  choose o ho1 ho2 using h
  have h1 : ∀ c, Nonempty (MarkedSurface.Iso ((Fr.F c).surf .exponential (o c)) (markedPieces Fr'.B Fr'.P c)) := fun c => by
    obtain ⟨f⟩ := Moduli.mk_eq_iff.1 (ho2 c)
    exact ⟨f.trans ((Fr'.F c).isoZero .exponential).symm⟩
  let f := fun c => (h1 c).some
  have h0 : ∀ c, (o c).1.1 = 0 := fun c => (Fr.F c).eq_zero_of_ncard .exponential (o c) ((f c).ncard_nodes.symm.trans (congrFun hc c))
  let g : ∀ c, MarkedSurface.Iso ((markedPieces Fr.B Fr.P c).withJ (Fr.K o c)) (markedPieces Fr'.B Fr'.P c) := fun c => ((Fr.F c).isoStratum .exponential (o c) (h0 c)).trans (f c)
  refine ⟨o, h0, fun c => interior_subset (ho1 c), NodedSurface.sigmaIso (Equiv.refl _) fun c => (g c).1, fun l => ?_⟩
  ext ⟨c, x⟩
  have h2 := (g c).2 l
  change (⟨c, (g c).φ x⟩ : (NodedSurface.sigma Fr'.Y).S) ∈ labelled Fr'.B Fr'.P l ↔ (⟨c, x⟩ : (NodedSurface.sigma Fr.Y).S) ∈ labelled Fr.B Fr.P l
  change (g c).φ x ∈ (markedPieces Fr'.B Fr'.P c).P l ↔ x ∈ ((markedPieces Fr.B Fr.P c).withJ (Fr.K o c)).P l
  rw [← h2]
  exact (g c).φ.injective.mem_set_image

/-! ## 4. The types of the buildings over a frame -/

/-- Floors, orbits and the top floor. -/
abbrev TypeData : Type := ((NodedSurface.sigma Fr.Y).S → ℕ) × ((NodedSurface.sigma Fr.Y).S → OrbitsStar H) × ℕ

/-- `D`, a building on `(Y, j(v))`, has the punctures and marked points of the frame, and the floors and orbits `t`. -/
structure HasType (t : Fr.TypeData) (o : ∀ c, (Fr.F c).O) (D : BuildingData H (MultiDisks.withK (Fr.K o))) : Prop where
  isBuilding : D.IsBuilding 3 (δ.δ 0).δ
  neg : D.neg = Fr.B.neg
  mark : D.mark = Fr.B.mark
  pos : D.pos = Fr.B.pos
  floor : D.floor = t.1
  orbit : D.orbit = t.2.1
  top : D.top = t.2.2

/-- The types which occur, with parameters `(0, v)` for which `j(v)` has the orientation of `j`. -/
def types : Set Fr.TypeData := {t | ∃ o : ∀ c, (Fr.F c).O, (∀ c, PreservesOrientation (Fr.Y c) (Fr.K o c)) ∧ ∃ D, Fr.HasType t o D}

/-- **Countably many types occur**, if there are countably many orbits. -/
theorem countable_types [Countable (OrbitsStar H)] : Fr.types.Countable := by
  have : Finite (ConnectedComponents (NodedSurface.sigma Fr.Y).S) := finite_of_compact_of_discrete
  have : Finite Fr.B.special := Fr.hB.finite_special.to_subtype
  let Φ : Fr.TypeData → (ConnectedComponents (NodedSurface.sigma Fr.Y).S → ℕ) × (Fr.B.special → OrbitsStar H) × ℕ := fun t => (fun C => t.1 (Quot.out C), fun z => t.2.1 z, t.2.2)
  have key : ∀ t ∈ Fr.types, IsLocallyConstant t.1 ∧ ∀ x ∉ Fr.B.special, t.2.1 x = none := by
    rintro t ⟨o, -, D, hD⟩
    refine ⟨hD.floor ▸ hD.isBuilding.floor_const, fun x hx => ?_⟩
    rw [← hD.orbit]
    refine (hD.isBuilding.orbit_none x).2 fun h => hx ?_
    have h1 : D.special = Fr.B.special := by
      change D.neg ∪ D.mark ∪ D.pos ∪ _ = _
      rw [hD.neg, hD.mark, hD.pos]; rfl
    exact h1 ▸ BuildingData.punct_subset_special h
  refine (mapsTo_univ Φ Fr.types).countable_of_injOn (fun t ht t' ht' h => ?_) countable_univ
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p => p.2.1) h
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (congrArg (fun p => p.2.2) h))
  · have h3 : Quot.out (x : ConnectedComponents (NodedSurface.sigma Fr.Y).S) ∈ connectedComponent x := ConnectedComponents.coe_eq_coe'.1 (Quot.out_eq _)
    have h4 := fun {t : Fr.TypeData} (ht : t ∈ Fr.types) => (key t ht).1.apply_eq_of_isPreconnected isPreconnected_connectedComponent h3 mem_connectedComponent
    exact (h4 ht).symm.trans ((congrFun h1 (x : ConnectedComponents (NodedSurface.sigma Fr.Y).S)).trans (h4 ht'))
  · by_cases hx : x ∈ Fr.B.special
    · exact congrFun h2 ⟨x, hx⟩
    · rw [(key t ht).2 x hx, (key t' ht').2 x hx]

/-- **Countably many charts contain all buildings of one type over a frame.** -/
theorem exists_countable_type [CompactSpace Q] {β : ℝ → ℝ} (hβ : IsCutoff β) {𝒞 : ChartData δ → Prop} (h𝒞 : ∀ α : Building H 3 (δ.δ 0).δ, ∃ X, 𝒞 X ∧ X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α))
    (hN : ∀ X, 𝒞 X → X.HasNearbyUnglued) (t : Fr.TypeData) : ∃ 𝒮 : Set (ChartData δ), 𝒮.Countable ∧ (∀ X ∈ 𝒮, 𝒞 X) ∧ ∀ o : ∀ c, (Fr.F c).O, (∀ c, (o c).1.1 = 0) →
      (∀ c, PreservesOrientation (Fr.Y c) (Fr.K o c)) → ∀ (D : BuildingData H (MultiDisks.withK (Fr.K o))) (hD : Fr.HasType t o D),
        ∃ X ∈ 𝒮, ∃ (p : X.Sp 0) (hp : p ∈ X.O), Nonempty (Building.Iso (X.glued p hp) ⟨_, _, hD.isBuilding⟩) := by
  by_cases ht : t ∈ Fr.types
  swap
  · exact ⟨∅, countable_empty, fun _ h => h.elim, fun o _ ho D hD => (ht ⟨o, ho, D, hD⟩).elim⟩
  obtain ⟨o₀, ho₀, D₀, h₀⟩ := ht
  -- the building on `(Y, j)` with the type `t`
  let B₀ : BuildingData H (NodedSurface.sigma Fr.Y) := { D₀.toJ with neg := Fr.B.neg, mark := Fr.B.mark, pos := Fr.B.pos }
  have e : D₀.toJ = B₀ := by
    have h1 := h₀.neg; have h2 := h₀.mark; have h3 := h₀.pos
    simp only [B₀, ← h1, ← h2, ← h3]; rfl
  have hB₀ : B₀.IsBuilding 3 (δ.δ 0).δ := by
    rw [← e]
    exact h₀.isBuilding.toJ (fun o => ((δ.δ 0).pos o).le) ho₀ (agreesNear_special Fr.𝓕 o₀ ⟨h₀.neg, h₀.mark, h₀.pos⟩)
  have hsp : B₀.punct ∪ (NodedSurface.sigma Fr.Y).nodalPts ⊆ Fr.B.punct ∪ (NodedSurface.sigma Fr.Y).nodalPts := by
    rintro x (((hx | ⟨z, hz⟩) | (hx | ⟨z, hz⟩)) | hx)
    exacts [Or.inl (Or.inl (Or.inl hx)), Or.inr hz.mem_nodalPts.1, Or.inl (Or.inr (Or.inl hx)), Or.inr hz.mem_nodalPts.2, Or.inr hx]
  let 𝔅₀ : BuildingDisks B₀ := ⟨Fr.𝓕.𝔅.𝒟, Fr.𝓕.𝔅.free, Fr.𝓕.𝔅.free_hol, Fr.𝓕.𝔅.free_target, Fr.𝓕.𝔅.free_disjoint, Fr.𝓕.𝔅.free_nodal, Fr.𝓕.𝔅.free_mark, Fr.𝓕.𝔅.node_mark⟩
  let 𝓕₀ : BuildingFamily B₀ Fr.P ∅ := ⟨Fr.𝓕.S, Fr.𝓕.T, 𝔅₀, Fr.𝓕.complex, Fr.𝓕.discs, Fr.𝓕.free_agrees, fun x hx => Fr.𝓕.off x (hsp hx)⟩
  obtain ⟨N, ⟨L⟩⟩ := exists_baseLoops_compact hB₀
  obtain ⟨𝒮, h1, h2, h3⟩ := exists_countable_family hB₀ 𝓕₀ L hβ h𝒞 hN
  refine ⟨𝒮, h1, h2, fun o ho ho' D hD => h3 o ho ho' D hD.isBuilding ?_⟩
  exact ⟨hD.neg, hD.mark, hD.pos, hD.top.trans h₀.top.symm, hD.floor.trans h₀.floor.symm, hD.orbit.trans h₀.orbit.symm⟩

end BuildingFrame

/-! ## 5. The countable cover -/

/-- **A family of charts with a centre at every building contains countably many charts whose images contain every building.** -/
theorem exists_countable_charts [CompactSpace Q] {β : ℝ → ℝ} (hβ : IsCutoff β) {𝒞 : ChartData δ → Prop} (h𝒞 : ∀ α : Building H 3 (δ.δ 0).δ, ∃ X, 𝒞 X ∧ X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α))
    (hN : ∀ X, 𝒞 X → X.HasNearbyUnglued) : ∃ 𝒮 : Set (ChartData δ), 𝒮.Countable ∧ (∀ X ∈ 𝒮, 𝒞 X) ∧
      ∀ α : Building H 3 (δ.δ 0).δ, ∃ X ∈ 𝒮, ∃ (p : X.Sp 0) (hp : p ∈ X.O), Nonempty (Building.Iso (X.glued p hp) α) := by
  have : SecondCountableTopology Q := ChartedSpace.secondCountable_of_sigmaCompact E Q
  have hnd : H.IsNondegenerate := fun P hP => ((δ.δ 0).admissible ⟨P, hP⟩).isNondegenerate hP
  have := countable_orbitsStar hnd
  have := secondCountable_moduli PointLabel
  -- countably many frames
  have h1 : ∀ (m : ℕ) (ν : Fin m → ℕ), ∃ T : Set (BuildingFrame δ m), T.Countable ∧ (∀ Fr ∈ T, Fr.nodeCount = ν) ∧ ∀ Fr : BuildingFrame δ m, Fr.nodeCount = ν → ∃ Fr₀ ∈ T, Fr.centre ∈ Fr₀.nbhd := fun m ν => by
    obtain ⟨T, hT, hT'⟩ := TopologicalSpace.isOpen_iUnion_countable (fun Fr : {Fr : BuildingFrame δ m // Fr.nodeCount = ν} => Fr.1.nbhd) fun Fr => Fr.1.isOpen_nbhd
    refine ⟨Subtype.val '' T, hT.image _, ?_, fun Fr hFr => ?_⟩
    · rintro _ ⟨Fr, -, rfl⟩; exact Fr.2
    · obtain ⟨Fr₀, h2, h3⟩ := mem_iUnion₂.1 (hT'.symm.subset (mem_iUnion.2 ⟨⟨Fr, hFr⟩, Fr.centre_mem⟩))
      exact ⟨Fr₀.1, mem_image_of_mem _ h2, h3⟩
  choose T hTc hTν hT using h1
  choose 𝒮 hS1 hS2 hS3 using fun (m : ℕ) (Fr : BuildingFrame δ m) (t : Fr.TypeData) => Fr.exists_countable_type hβ h𝒞 hN t
  refine ⟨⋃ (m : ℕ) (ν : Fin m → ℕ), ⋃ Fr ∈ T m ν, ⋃ t ∈ Fr.types, 𝒮 m Fr t, countable_iUnion fun m => countable_iUnion fun ν => (hTc m ν).biUnion fun Fr _ => Fr.countable_types.biUnion fun t _ => hS1 m Fr t,
    fun X hX => ?_, fun α => ?_⟩
  · simp only [mem_iUnion] at hX
    obtain ⟨m, ν, Fr, -, t, -, h⟩ := hX
    exact hS2 m Fr t X h
  · obtain ⟨m, Fr', ⟨a⟩⟩ := exists_buildingFrame α
    obtain ⟨Fr, hFr, hmem⟩ := hT m Fr'.nodeCount Fr' rfl
    obtain ⟨o, ho, ho', g, hg⟩ := Fr.exists_iso_of_mem hmem (hTν _ _ Fr hFr).symm
    have hD : (Fr'.B.pull g).IsBuilding 3 (δ.δ 0).δ := Fr'.hB.pull g le_rfl (δ.δ 0).pos
    let t : Fr.TypeData := ((Fr'.B.pull g).floor, (Fr'.B.pull g).orbit, (Fr'.B.pull g).top)
    have ht : Fr.HasType t o (Fr'.B.pull g) := ⟨hD, hg .neg, hg .mark, hg .pos, rfl, rfl, rfl⟩
    obtain ⟨X, hX, p, hp, ⟨f⟩⟩ := hS3 m Fr t o ho ho' _ ht
    refine ⟨X, ?_, p, hp, ⟨(f.trans ((bld Fr'.hB).transportIso le_rfl (δ.δ 0).pos _ g)).trans a⟩⟩
    simp only [mem_iUnion]
    exact ⟨m, _, Fr, hFr, t, ⟨o, ho', _, ht⟩, hX⟩

/-- **Countably many full charts contain every building** (13.3), if every full chart has the property `HasNearbyUnglued`. The levels `0` of their spaces are second countable
(`ChartData.secondCountable`). -/
theorem exists_countable_full_charts [CompactSpace Q] (hN : ∀ X : ChartData δ, X.IsFull → X.HasNearbyUnglued) : ∃ 𝒮 : Set (ChartData δ), 𝒮.Countable ∧ (∀ X ∈ 𝒮, X.IsFull) ∧
    ∀ α : Building H 3 (δ.δ 0).δ, ∃ X ∈ 𝒮, ∃ (p : X.Sp 0) (hp : p ∈ X.O), Nonempty (Building.Iso (X.glued p hp) α) :=
  exists_countable_charts Neck.isCutoff_stdCutoff (𝒞 := ChartData.IsFull) (fun α => by
    obtain ⟨X, h1, h2, -, h3⟩ := α.exists_full_chartData δ Neck.isCutoff_stdCutoff
    exact ⟨X, h3, h1, h2⟩) hN

/-! ## 6. An example -/

/-- The type of the building of the frame occurs, with `v = 0`. -/
theorem BuildingFrame.types_nonempty {m : ℕ} (Fr : BuildingFrame δ m) : Fr.types.Nonempty := by
  have h1 : (0 : ∀ c, (Fr.F c).O) = fun _ => 0 := rfl
  have h2 : ∀ k : ∀ c, AlmostComplexStructure E2 (Fr.Y c).S, k = (fun c => (Fr.Y c).j) → ∃ D : BuildingData H (MultiDisks.withK k), D.IsBuilding 3 (δ.δ 0).δ ∧
      D.neg = Fr.B.neg ∧ D.mark = Fr.B.mark ∧ D.pos = Fr.B.pos ∧ D.floor = Fr.B.floor ∧ D.orbit = Fr.B.orbit ∧ D.top = Fr.B.top := by
    rintro _ rfl; exact ⟨Fr.B, Fr.hB, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨D, d1, d2, d3, d4, d5, d6, d7⟩ := h2 (Fr.K fun _ => 0) (funext fun c => (Fr.F c).𝔡.j_zero)
  exact ⟨(Fr.B.floor, Fr.B.orbit, Fr.B.top), fun _ => 0, fun c => interior_subset (Fr.zero_mem_good c), D, d1, d2, d3, d4, d5, d6, d7⟩

open Ellipsoid in
/-- **An example**: over the ellipsoid `S³` with an irrational parameter there is a frame of a building of height two, and the types over it form a countable set which is not empty. -/
theorem exists_buildingFrame_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (m : ℕ) (Fr : BuildingFrame δ m), Fr.B.top = 1 ∧ Fr.types.Nonempty ∧ Fr.types.Countable := by
  obtain ⟨δ, α, -, -, -, -, htop, -, -⟩ := exists_building_transversal hb hirr
  obtain ⟨m, Fr, ⟨e⟩⟩ := exists_buildingFrame α
  have := countable_orbitsStar (isNondegenerate_ell hb hirr)
  exact ⟨δ, m, Fr, e.symm.top.trans htop, Fr.types_nonempty, Fr.countable_types⟩

end SFT
