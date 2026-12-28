import SFT.MarkedInvariance.PartsMulti
import SFT.MarkedInvariance.UnionCutMaps

/-!
# The cut maps for all components of a building in one system of charts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.2 and 11.1.

Let `α` be a building with one floor and a marked sphere `c`. For each component `i ≠ c` it is the union of `α_i ⊔ c` and of the rest.

* `UnionSetup.reindex`: compatible charts for some of the parts.
* `Building.partPairs_eq`: the pairs of `α` are `([α_i ⊔ c], [rest])`, `i ≠ c`.
* **`exists_componentCuts`**: there are cut maps for all components `i` such that for all `y` near `x` the pairs of the building over `y` are the classes of the two cut maps, with multiplicities.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open NodedSurface ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-! ## 1. Compatible charts for some of the parts -/

namespace UnionSetup

variable {x : R.S.A.X.PObj.Level 1} {𝒦 𝒦' : Type}

/-- **Compatible charts for the parts `φ k`**, if these parts cover the building. -/
def reindex (F : UnionSetup R x 𝒦) (φ : 𝒦' → 𝒦) (hφ : ∀ z, ∃ k y, F.e (φ k) y = z) : UnionSetup R x 𝒦' where
  I := F.I
  finI := F.finI
  Y := F.Y
  B := F.B
  hB := F.hB
  top := F.top
  level := F.level
  I₁ k := F.I₁ (φ k)
  fin₁ k := F.fin₁ (φ k)
  Y₁ k := F.Y₁ (φ k)
  C k := F.C (φ k)
  hC k := F.hC (φ k)
  e k := F.e (φ k)
  cover := hφ
  N := F.N
  L := F.L
  R := F.R
  D := F.D
  ρ := F.ρ
  nat := F.nat
  𝔮 k := F.𝔮 (φ k)
  β := F.β
  hβ := F.hβ
  S := F.S
  full := F.full
  cond := F.cond
  K := F.K
  S' k := F.S' (φ k)
  full' k := F.full' (φ k)
  cond' k := F.cond' (φ k)
  K' k := F.K' (φ k)
  t := F.t
  xb k := F.xb (φ k)
  tb k := F.tb (φ k)

theorem GermDom.reindex {F : UnionSetup R x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) (φ : 𝒦' → 𝒦) (hφ : ∀ z, ∃ k y, F.e (φ k) y = z) : (F.reindex φ hφ).GermDom U where
  isOpen := G.isOpen
  zero_mem := G.zero_mem
  var := G.var
  varb k := G.varb (φ k)
  mem := G.mem
  memb u hu k := G.memb u hu (φ k)
  good u hu k := G.good u hu (φ k)

theorem forget_sub (F : UnionSetup R x 𝒦) (p q : F.X.Sp 0) : F.X.forget 0 p - F.X.forget 0 q = F.coordOf (p - q) := rfl

theorem coord_eq {F : UnionSetup R x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) (y : R.S.A.Obj) : (F.germ G).coord (F.cutOp G) y = F.coord y := by
  have hc : (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 = F.X.center := congrArg Subtype.val F.pt_center
  exact (F.forget_sub (F.T.pt y).1 (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1).trans (congrArg (fun q => F.coordOf ((F.T.pt y).1 - q)) hc)

/-- The class of the cut map of some of the parts. -/
theorem g_cut_reindex {F : UnionSetup R x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) (φ : 𝒦' → 𝒦) (hφ : ∀ z, ∃ k y, F.e (φ k) y = z) (k : 𝒦') (y : R.S.A.Obj) :
    R.g (((F.reindex φ hφ).germ (G.reindex φ hφ)).cut ((F.reindex φ hφ).cutOp (G.reindex φ hφ)) k y) = cutClass G (φ k) y :=
  congrArg (fun u => R.g ((F.germ G).ptb (φ k) u)) (coord_eq G y)

end UnionSetup

/-! ## 2. The components of a building with a marked sphere -/

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

theorem spheres_eq (h : α.IsMarked) : α.spheres = {sphereIdx h} := by
  ext i
  constructor
  · intro hi
    exact ((isMarked_iff_existsUnique le_rfl (δ.δ 0).pos).1 h).1.unique hi (connInv_sphereIdx h)
  · rintro rfl
    exact connInv_sphereIdx h

theorem spheres_nonempty (h : α.IsMarked) : α.spheres.Nonempty := ⟨sphereIdx h, connInv_sphereIdx h⟩

theorem mem_nonSpheres_iff (h : α.IsMarked) {i : α.dom.PieceIdx} : i ∈ α.nonSpheres ↔ i ≠ sphereIdx h := by
  rw [mem_nonSpheres, spheres_eq h, mem_singleton_iff]

/-- **The splitting by one component** `i ≠ c`. -/
theorem isSplit_comp (h : α.IsMarked) (h0 : α.data.top = 0) (i : α.dom.PieceIdx) (hi : i ≠ sphereIdx h) : α.IsSplit h (withSphere h i) (α.connSet i)ᶜ :=
  ⟨isPart_withSphere h h0 i, isPart_rest h h0 i hi, (union_comm _ _).trans (rest_union_comp h i hi).1, (inter_comm _ _).trans (rest_union_comp h i hi).2⟩

theorem preimage_compIdx (h : α.IsMarked) (i : α.dom.PieceIdx) : α.dom.pieceOf ⁻¹' insert i α.spheres = withSphere h i := by
  rw [spheres_eq h]; rfl

theorem preimage_restIdx (h : α.IsMarked) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) : α.dom.pieceOf ⁻¹' (restIdx (spheres_nonempty h) i).1 = (α.connSet i)ᶜ := by
  rw [restIdx_val _ (mem_nonSpheres.1 ((mem_nonSpheres_iff h).2 hi))]; rfl

theorem preimage_spheres (h : α.IsMarked) : α.dom.pieceOf ⁻¹' α.spheres = α.connSet (sphereIdx h) := by
  rw [spheres_eq h]; rfl

/-- The class of a part depends on the set only. -/
theorem buildingClass_part_congr {W W' : Set α.dom.S} (hW : W = W') (hp : α.data.IsPart W 0 0) (hp' : α.data.IsPart W' 0 0) : buildingClass δ (part hp) = buildingClass δ (part hp') := by
  subst hW; rfl

theorem pieceClass_comp (h : α.IsMarked) (h0 : α.data.top = 0) (i : α.dom.PieceIdx) : α.pieceClass (insert i α.spheres) = buildingClass δ (comp h h0 i) := by
  have hp : α.data.IsPart (α.dom.pieceOf ⁻¹' insert i α.spheres) 0 0 := (preimage_compIdx h i).symm ▸ isPart_withSphere h h0 i
  exact (pieceClass_eq hp).trans (buildingClass_part_congr (preimage_compIdx h i) _ _)

theorem pieceClass_rest (h : α.IsMarked) (h0 : α.data.top = 0) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) : α.pieceClass {i}ᶜ = buildingClass δ (rest h h0 i hi) :=
  pieceClass_eq (isPart_rest h h0 i hi)

/-- **The pairs of a building with a marked sphere** are the classes of `α_i ⊔ c` and of the rest, `i ≠ c`. -/
theorem partPairs_eq (h : α.IsMarked) (h0 : α.data.top = 0) : α.partPairs = α.nonSpheres.attach.val.map fun i => ((buildingClass δ (comp h h0 i.1) : BldSpace δ), (buildingClass δ (rest h h0 i.1 ((mem_nonSpheres_iff h).1 i.2)) : BldSpace δ)) := by
  have e : α.partPairs = α.nonSpheres.attach.val.map fun i => (α.pieceClass (insert i.1 α.spheres), α.pieceClass {i.1}ᶜ) := (Multiset.attach_map_val' α.nonSpheres.val fun i => (α.pieceClass (insert i α.spheres), α.pieceClass {i}ᶜ)).symm
  rw [e]
  exact Multiset.map_congr rfl fun i _ => Prod.ext (pieceClass_comp h h0 i.1) (pieceClass_rest h h0 ((mem_nonSpheres_iff h).1 i.2))

/-- The three parts which belong to a component, as indices of `exists_pieces_setup`. -/
def cutIdx (h : α.IsMarked) (i : α.dom.PieceIdx) : Fin 3 → {D : Set α.dom.PieceIdx // D.Nonempty}
  | 0 => compIdx α i
  | 1 => restIdx (spheres_nonempty h) i
  | 2 => ⟨α.spheres, spheres_nonempty h⟩

theorem preimage_cutIdx (h : α.IsMarked) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) : ∀ k, α.dom.pieceOf ⁻¹' (cutIdx h i k).1 = commonParts (withSphere h i) (α.connSet i)ᶜ k
  | 0 => preimage_compIdx h i
  | 1 => preimage_restIdx h hi
  | 2 => (preimage_spheres h).trans ((inter_comm _ _).trans (rest_union_comp h i hi).2).symm

end Building

/-! ## 3. The cut maps -/

set_option maxHeartbeats 1600000 in
-- the types of the charts are large
/-- **The cut maps for all components, in one system of charts.** For all `y` near `x` the pairs of the building over `y` are, with multiplicities, the classes of `cutAt 0 y` and `cutAt 1 y`, one pair for each component `i ≠ c` of `α`. -/
theorem exists_componentCuts {x : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {α : Building H 3 (δ.δ 0).δ} (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (h : α.IsMarked) (h0 : α.data.top = 0) :
    ∃ f : ∀ i (hi : i ≠ sphereIdx h), UnionCuts R (isSplit_comp h h0 i hi) x, ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ →
      γ.partPairs = α.nonSpheres.attach.val.map fun i => (R.g ((f i.1 ((mem_nonSpheres_iff h).1 i.2)).cutAt 0 y), R.g ((f i.1 ((mem_nonSpheres_iff h).1 i.2)).cutAt 1 y)) := by
  have hcyl : ∀ z, ¬ α.data.IsTrivialCyl z := h.not_isTrivialCyl le_rfl (δ.δ 0).pos h0
  have K := exists_pairs_setup hx hα h0 hcyl (spheres_nonempty h)
  obtain ⟨F, K⟩ := K
  obtain ⟨U, K⟩ := K
  obtain ⟨G, K⟩ := K
  obtain ⟨g, K⟩ := K
  obtain ⟨h1, h2, hev⟩ := K
  have hr : ∀ i (hi : i ≠ sphereIdx h) k, g.φ.φ '' range (F.e (cutIdx h i k)) = commonParts (withSphere h i) (α.connSet i)ᶜ k := fun i hi k => (h1 _).trans (preimage_cutIdx h hi k)
  have hcov : ∀ i (hi : i ≠ sphereIdx h) z, ∃ k y, F.e (cutIdx h i k) y = z := fun i hi z => by
    have h3 : g.φ.φ z ∈ withSphere h i ∪ (α.connSet i)ᶜ := (isSplit_comp h h0 i hi).union.superset (mem_univ _)
    rcases h3 with h3 | h3
    · obtain ⟨_, ⟨y, rfl⟩, e⟩ := (hr i hi 0).superset h3
      exact ⟨0, y, g.φ.φ.injective e⟩
    · obtain ⟨_, ⟨y, rfl⟩, e⟩ := (hr i hi 1).superset h3
      exact ⟨1, y, g.φ.φ.injective e⟩
  have hxb : ∀ i (hi : i ≠ sphereIdx h) k {W : Set α.dom.S} (hp : α.data.IsPart W 0 0), commonParts (withSphere h i) (α.connSet i)ᶜ k = W → R.g (R.S.A.X.PObj.levelVal 1 (F.xb (cutIdx h i k))) = buildingClass δ (Building.part hp) := fun i hi k W hp hW =>
    (h2 (cutIdx h i k)).trans (buildingClass_part_congr ((preimage_cutIdx h hi k).trans hW) _ hp)
  refine ⟨fun i hi => ⟨F.reindex (cutIdx h i) (hcov i hi), U, G.reindex (cutIdx h i) (hcov i hi), g, hr i hi, h0, hxb i hi 0 _ rfl, hxb i hi 1 _ rfl, hxb i hi 2 _ rfl⟩, ?_⟩
  filter_upwards [hev] with y ⟨hy, h3⟩ γ hγ
  obtain ⟨e⟩ := buildingClass_eq.1 (hγ.symm.trans (buildingClass_bld F.T hy).symm)
  rw [partPairs_iso e, h3]
  refine (Multiset.attach_map_val' α.nonSpheres.val fun i => (UnionSetup.cutClass G (compIdx α i) y, UnionSetup.cutClass G (restIdx (spheres_nonempty h) i) y)).symm.trans ?_
  refine Multiset.map_congr rfl fun i _ => Prod.ext ?_ ?_
  · exact (UnionSetup.g_cut_reindex G (cutIdx h i.1) (hcov i.1 ((mem_nonSpheres_iff h).1 i.2)) 0 y).symm
  · exact (UnionSetup.g_cut_reindex G (cutIdx h i.1) (hcov i.1 ((mem_nonSpheres_iff h).1 i.2)) 1 y).symm

end SFT
