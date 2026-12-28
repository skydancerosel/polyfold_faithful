import SFT.Invariance.UnionForms

/-!
# Compatible charts at a building with one floor and at all unions of its connected parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9.2, 9.3 and 11.2, §18.3.

Let `B` be a building with one floor and without trivial cylinders on the surface `⨆ Y_c`, `c ∈ I`, so that the connected parts of `B` are the surfaces `Y_c`.

* `PreChart.IndexPart D T`: the restriction of the data `D` at `B` to the union of the parts `Y_c`, `c ∈ T`.
* **`exists_indexParts`**: there are data `D` at `B` which have restrictions to the unions for all nonempty sets `T ⊆ I`, together with the domains of the charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

variable [T2Space Q] {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-- **The restriction of the data `D` to the union of the parts `c ∈ T`.** -/
structure PreChart.IndexPart {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} (D : PreChart δ B hB L R) (T : Set I) where
  I₁ : Type
  fin : Fintype I₁
  Y₁ : I₁ → NodalSurface 0
  C : BuildingData H (NodedSurface.sigma Y₁)
  hC : C.IsBuilding 3 (δ.δ 0).δ
  e : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S
  𝔮 : D.Part hC e
  range : range e = {x | x.1 ∈ T}

attribute [instance] PreChart.IndexPart.fin

/-- The union of the parts `c ∈ T` is a part of a building with one floor and without trivial cylinders. -/
theorem isPart_index (hB : B.IsBuilding 3 (δ.δ 0).δ) (h0 : B.top = 0) (hcyl : ∀ x, ¬ B.IsTrivialCyl x) {T : Set I} (hT : T.Nonempty) : B.IsPart {x | x.1 ∈ T} 0 0 := by
  have hf : ∀ y, B.floor y = 0 := fun y => Nat.le_zero.1 ((hB.floor_le y).trans h0.le)
  have hc : IsClopen {x : (NodedSurface.sigma Y).S | x.1 ∈ T} := by
    have h1 : {x : (NodedSurface.sigma Y).S | x.1 ∈ T} = ⋃ c ∈ T, {x | x.1 = c} := by ext x; simp
    rw [h1]
    exact T.toFinite.isClopen_biUnion fun c _ => NodedSurface.isClopen_fst c
  refine ⟨hc, fun x y hxy hx => ?_, le_rfl, fun _ _ => Nat.zero_le _, fun x _ => (hf x).le, fun z _ _ _ => hf z, fun z _ _ _ => hf z, fun j _ hj => ?_⟩
  · change y.1 ∈ T
    rw [← NodedSurface.fst_eq_of_mem_nodes hxy.1]; exact hx
  · obtain ⟨c, hc⟩ := hT
    obtain ⟨z⟩ := (Y c).connected.toNonempty
    obtain ⟨z, -⟩ := Quot.exists_rep z
    exact ⟨⟨c, z⟩, hc, (hf _).trans (Nat.le_zero.1 hj).symm, hcyl _⟩

/-- **Compatible charts at a building with one floor and at all unions of its connected parts.** -/
theorem exists_indexParts [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (h0 : B.top = 0) (hcyl : ∀ x, ¬ B.IsTrivialCyl x) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R), Nonempty (D.Dom hβ) ∧ (∀ S : D.Dom hβ, (D.chart S).AreaNear) ∧ ∀ T : Set I, T.Nonempty → ∃ P : D.IndexPart T, Nonempty (P.𝔮.D'.Dom hβ) := by
  obtain ⟨𝔓, h𝔓⟩ := exists_pieceSystem hB fun f c => exists_iso_piece_apply f c
  have hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y' := fun b y y' => by
    obtain ⟨g, -⟩ := h𝔓 b
    exact (Building.pieceOf_iso g.φ y y').1 (pieceOf_pieceBuilding le_rfl (δ.δ 0).pos b _ _)
  have hfst : ∀ b y y', (𝔓.e b y).1 = (𝔓.e b y').1 := fun b y y' =>
    (NodedSurface.mem_of_pieceOf_eq (X := NodedSurface.sigma (𝔓.Y' b)) (U := 𝔓.e b ⁻¹' {x | x.1 = (𝔓.e b y).1}) ((NodedSurface.isClopen_fst _).preimage (𝔓.agree b).emb.emb.continuous)
      (fun a c hac ha => (NodedSurface.fst_eq_of_mem_nodes (((𝔓.agree b).nodes a c).2 hac)).symm.trans ha) (hconn b y y') rfl).symm
  have hU : ∀ T : {T : Set I // T.Nonempty}, ∃ W : 𝔓.Union, range W.e = {x | x.1 ∈ T.1} := fun ⟨T, hT⟩ => by
    have hp := isPart_index hB h0 hcyl hT
    obtain ⟨I₁, hI, Y₁, φ, hC, hR, hq⟩ := exists_sigma_part hB hp
    have hr : range (fun z => (NodedSurface.sigma Y).incl hp.clopen (φ.φ z)) = {x | x.1 ∈ T} := (φ.φ.surjective.range_comp _).trans ((NodedSurface.sigma Y).range_incl hp.clopen)
    have hA := hp.agree.pullIso φ
    refine ⟨{
      I₁ := I₁
      fin := hI
      Y₁ := Y₁
      C := _
      hC := hC
      e := _
      hR := hR
      i := ⟨0, Nat.succ_pos _⟩
      agree := hA
      part := by rw [hr]; exact hp
      top := Nat.sub_self _
      not_cyl := fun y => ⟨fun h => hcyl _ ((hA.isTrivialCyl_iff hB.floor_node y).1 h), hcyl _⟩
      pair := hq
      sat := fun b y z h => ?_ }, hr⟩
    rintro _ ⟨y', rfl⟩
    refine hr.superset ?_
    change (𝔓.e b y').1 ∈ T
    rw [hfst b y' y, h]
    exact hr.subset ⟨z, rfl⟩
  choose W hW using hU
  obtain ⟨N, L, R, D, ρ, 𝔮, -, h1, h3, h2⟩ := 𝔓.exists_unionParts hconn W hβ
  exact ⟨N, L, R, D, h1, h3, fun T hT => ⟨⟨_, _, _, _, _, _, 𝔮 ⟨T, hT⟩, hW ⟨T, hT⟩⟩, h2 ⟨T, hT⟩⟩⟩

end SFT
