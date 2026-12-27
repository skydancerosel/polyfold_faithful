import SFT.Perturbation.SameShapeRatio
import SFT.Perturbation.InductionForms
import SFT.Perturbation.JoinedBuildings
import SFT.Building.FacesArea
import SFT.Building.BuildingTheorem

/-!
# An example of a decomposition near the identity

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.3, D1.4.

The conditions `IsNearDec` can be satisfied. Let `p` be a connected building with one floor and without free punctures. It has one piece, which is `p` itself, and there are no ends. The decomposition of `p` into this piece, with the identity as gluing map, satisfies `IsNearDec` at the centre of every chart with the areas of the centre, for all large `σ` and all large `L`: **`exists_isNearDec_closed`**. Such charts exist for every building; **`exists_isNearDec`** is the statement without a given chart. The constant spheres with three marked points are such buildings: **`exists_isNearDec_const`** is a concrete example for every closed `Q ≠ ∅`.

The example says nothing about the conditions `ratio` and `thin` at ends, since there are none.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]

variable {p : Building H 3 (δ.δ 0).δ}

/-- **`IsNearDec` holds for the decomposition into one piece**, at a connected building with one floor and without free punctures. -/
theorem exists_isNearDec_closed (ρ : EndStraightening H) (hc : p.cls.IsConn) (ht : p.data.top = 0) (h0 : p.data.neg ∪ p.data.pos = ∅) (db : p.floorPieces → DiscFam δ) {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (hX : X.AreaNear)
    (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) :
    ∀ᶠ σ in atTop, ∃ ε₀ : ℝ, ∀ᶠ L in atTop, ∃ D : Decomposition ρ L db (fun _ => p) p, ∃ Ψ : ∀ b, Building.Iso p ((Xb b).glued (Xb b).center (Xb b).center_mem), ∀ N, IsNearDec Φ Φb σ ε₀ D Φ Ψ N := by
  have hsub := Building.subsingleton_floorPieces hc ht
  let b₀ : p.floorPieces := Classical.arbitrary _
  choose f hf using fun b => Building.exists_pieceIso hc ht b
  let Ψ : ∀ b, Building.Iso p ((Xb b).glued (Xb b).center (Xb b).center_mem) := fun b => (f b).symm.trans (Φb b)
  have hE : IsEmpty (chartEnds Xb) := ⟨fun e => by
    have h1 : (Xb e.1.1).pr (Xb e.1.1).center e.1.2 ∈ ((Xb e.1.1).glued (Xb e.1.1).center (Xb e.1.1).center_mem).data.neg ∪ ((Xb e.1.1).glued (Xb e.1.1).center (Xb e.1.1).center_mem).data.pos := by
      rw [free_glued]; exact ⟨_, e.2, rfl⟩
    have h2 := ((Ψ e.1.1).symm.mem_free _).2 h1
    rw [h0] at h2; exact h2⟩
  have hexp : ∀ c : ℝ, Tendsto (fun L : ℝ => Real.exp (-2 * Real.pi * (L + c))) atTop (𝓝 0) := fun c =>
    Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ c tendsto_id).const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  let ε : p.floorPieces ≃ Unit := ⟨fun _ => (), fun _ => b₀, fun b => hsub b₀ b, fun _ => rfl⟩
  filter_upwards [exists_nearCentre hX Φ Φb, eventually_ge_atTop 0] with σ ⟨ε₀, h1⟩ hσ
  refine ⟨ε₀, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (hexp 4).eventually_lt_const (show (0 : ℝ) < 1 / 25000 by norm_num), (hexp 1).eventually_lt_const (show (0 : ℝ) < 1 / 2000 by norm_num)] with L l1 l2 l3
  have key : ∀ d : p.floorPieces → DiscFam δ, (fun b => d (id b)) = db → ∃ D : Decomposition ρ L db (fun _ => p) p, ∀ N, D.IsExact N := by
    rintro d rfl
    have e : (fun _ : p.floorPieces => d b₀) = d := funext fun b => congrArg d (hsub b₀ b)
    have := ((Decomposition.single_isExact ρ L (d b₀) p h0))
    rw [← e]
    exact ⟨(Decomposition.single ρ L (d b₀) p h0).reindex ε, fun N => (Decomposition.reindex_isExact ε (this fun _ => N b₀)).mono fun b z _ => by rw [← hsub b₀ b]⟩
  obtain ⟨D, hD⟩ := key db rfl
  exact ⟨D, Ψ, fun N => ⟨h1.self_of_nhds X.center_mem, hσ, l1, l2, l3, fun e => hE.elim e, hD N, ⟨fun _ _ e => hE.elim e, fun _ _ _ _ e => hE.elim e, fun _ _ e => hE.elim e⟩⟩⟩

/-- **The conditions `IsNearDec` can be satisfied**: at every connected building with one floor and without free punctures, in suitable charts. -/
theorem exists_isNearDec (ρ : EndStraightening H) (hc : p.cls.IsConn) (ht : p.data.top = 0) (h0 : p.data.neg ∪ p.data.pos = ∅) (db : p.floorPieces → DiscFam δ) :
    ∃ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (σ ε₀ L : ℝ) (D : Decomposition ρ L db (fun _ => p) p)
      (Ψ : ∀ b, Building.Iso p ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull ∧ (∀ b, (Xb b).IsFull) ∧ ∀ N, IsNearDec Φ Φb σ ε₀ D Φ Ψ N := by
  obtain ⟨X, hX, ⟨g⟩, -, hA⟩ := p.exists_full_chartData_area δ
  obtain ⟨Φc, -⟩ := X.exists_isoCenter
  choose Xb hXb gb _ _ using fun b => (p.piece b).exists_full_chartData_area δ
  choose Φcb _ using fun b => (Xb b).exists_isoCenter
  let Φ := g.symm.trans Φc
  let Φb := fun b => (gb b).some.symm.trans (Φcb b)
  obtain ⟨σ, ε₀, h⟩ := (exists_isNearDec_closed ρ hc ht h0 db hA Φ Φb).exists
  obtain ⟨L, D, Ψ, hD⟩ := h.exists
  exact ⟨X, Xb, Φ, Φb, σ, ε₀, L, D, Ψ, hX, hXb, hD⟩

/-- **A concrete example**: a constant sphere with three marked points, for every closed `Q ≠ ∅`, every straightening and every field of discs. -/
theorem exists_isNearDec_const [Nonempty Q] (δ : WeightSequence J) (ρ : EndStraightening H) (d : DiscFam δ) :
    ∃ (p : Building H 3 (δ.δ 0).δ) (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (σ ε₀ L : ℝ)
      (D : Decomposition ρ L (fun _ => d) (fun _ => p) p) (Ψ : ∀ b, Building.Iso p ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull ∧ (∀ b, (Xb b).IsFull) ∧ ∀ N, IsNearDec Φ Φb σ ε₀ D Φ Ψ N := by
  have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    simpa only [zetaS_symm_apply] using congrArg zetaS h
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq S2 3
  let q₀ : Q := Classical.arbitrary Q
  let p : Building H 3 (δ.δ 0).δ := ⟨spheres Unit, constData H q₀ P, isBuilding_const q₀ (by rw [ncard_coe_finset, hP])⟩
  have hc : p.cls.IsConn := Building.isConn_iff.2 fun x y => by
    obtain ⟨⟨⟩, a, rfl⟩ := sp_surj x
    obtain ⟨⟨⟩, b, rfl⟩ := sp_surj y
    have h1 : IsClopen (p.dom.pieceOf ⁻¹' {p.dom.pieceOf (sp () b)}) := p.dom.isClopen_piece _
    have h2 := h1.connectedComponent_subset (x := (sp () b : (spheres Unit).S)) rfl
    rw [component_sp] at h2
    exact h2 (mem_range_self a)
  exact ⟨p, exists_isNearDec ρ hc rfl (union_empty _) fun _ => d⟩

end SFT
