import SFT.Perturbation.SameShapeRatio
import SFT.Perturbation.InductionForms
import SFT.Perturbation.CollarExistsInput
import SFT.Perturbation.CollarExistsSame
import SFT.Perturbation.DiscField
import SFT.Building.PlaneExample
import SFT.Building.FacesArea

/-!
# Decompositions near the identity with free punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.3, D1.4.

Let `p` be a connected building with one floor and without trivial cylinders, with any number of free punctures, and `X` a chart at `p`. A straightened member of `X` (`HasStraightMembers`) gives a decomposition of a member `Ψ(x)` into one piece, whose ends are the free punctures; no end is paired.

* **`exists_isNearDec_ends`**: for large `σ`, large `L` and all `x` near the centre this decomposition satisfies `IsNearDec`. The conditions `ratio` and `thin` are about all free punctures here.

* **`exists_isNearDec_plane`**: the plane in the symplectization of the ellipsoid, with one positive puncture, is such a building `p`; the chart and the field of discs exist there.
* **`NearDecompositionId.exists_isNearDec`**: for a building `p` with any number of floors the decompositions of `NearDecompositionId` satisfy `IsNearDec`, for large `σ`, large `L` and all `x` near the centre. Here the ends at the interfaces are paired.

The straightened members are a hypothesis of the first two statements, and no end is paired there. The third statement has `NearDecompositionId` as a hypothesis; an example with a paired end is not given here.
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

/-- **`IsNearDec` holds for decompositions into one piece with free punctures**: at a connected building `p` with one floor and without trivial cylinders, for the members `Ψ(x)` near the centre of a chart `X` at `p` which has straightened members. The piece is a member `Ψ(q)` with `q ∈ U`. The chart at the piece is `X` too. -/
theorem exists_isNearDec_ends {X : ChartData δ} (hA : X.AreaNear) (hc : p.cls.IsConn) (hp : p.IsPlain) (Φ : Building.Iso p (X.glued X.center X.center_mem)) {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField V d) (hV : p ∈ V)
    (hS : HasStraightMembers X d) :
    ∃ Φb : ∀ b : p.floorPieces, Building.Iso (p.piece b) (X.glued X.center X.center_mem), ∀ᶠ σ in atTop, ∃ ε₀ : ℝ, ∀ U ∈ 𝓝 X.center, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∃ q ∈ U, ∃ (hq : q ∈ X.O) (D : Decomposition stdRho L (fun _ : p.floorPieces => d) (fun _ => X.glued q hq) (X.glued x hx)),
        IsNearDec (Xb := fun _ => X) (q := fun _ => q) (hq := fun _ => hq) Φ Φb σ ε₀ D (Building.Iso.refl _) (fun _ => Building.Iso.refl _) fun _ => normDiscs X d σ q hq := by
  classical
  have hsub := Building.subsingleton_floorPieces hc hp.top
  let b₀ : p.floorPieces := Classical.arbitrary _
  choose f hf using fun b => Building.exists_pieceIso hc hp.top b
  let Φb : ∀ b : p.floorPieces, Building.Iso (p.piece b) (X.glued X.center X.center_mem) := fun b => (f b).trans Φ
  have hV' : X.glued X.center X.center_mem ∈ V := hd.invariant _ _ ⟨Φ⟩ hV
  let ε : p.floorPieces ≃ Unit := ⟨fun _ => (), fun _ => b₀, fun b => hsub b₀ b, fun _ => rfl⟩
  have hexp : ∀ c : ℝ, Tendsto (fun L : ℝ => Real.exp (-2 * Real.pi * (L + c))) atTop (𝓝 0) := fun c =>
    Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ c tendsto_id).const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  -- a point of the piece belongs to the same point of the building
  have hrel : ∀ (b : p.floorPieces) (y : (NodedSurface.sigma X.Y).S), pieceRel (Xb := fun _ => X) Φ Φb b y y := fun b y => by
    change X.pr X.center y = Φ.φ.φ (p.pieceIncl b ((f b).φ.symm.φ (Φ.φ.symm.φ (X.pr X.center y))))
    rw [← hf b, show (f b).φ.φ ((f b).φ.symm.φ (Φ.φ.symm.φ (X.pr X.center y))) = Φ.φ.symm.φ (X.pr X.center y) from (f b).φ.φ_symm_apply _]
    exact (Φ.φ.φ_symm_apply _).symm
  refine ⟨Φb, ?_⟩
  filter_upwards [exists_nearCentre (Xb := fun _ => X) hA Φ Φb, eventually_isRatio X hd hV', hS V hd hV' (hp.iso Φ), eventually_ge_atTop 0] with σ ⟨ε₀, h1⟩ h2 h3 hσ
  obtain ⟨𝒩, hthin⟩ := exists_thin (ρ := stdRho) (Xb := fun _ => X) (Φ := Φ) (Φb := Φb) hσ
  refine ⟨ε₀, fun U hU => ?_⟩
  have hK : ∀ᶠ q : X.Sp 0 in 𝓝 X.center, ∀ b i, 𝒩.C b i ⊆ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1) :=
    eventually_all.2 fun b => eventually_all.2 fun i => (eventually_injOn_pr ⟨𝒩.compact b i, 𝒩.off b i⟩).mono fun _ h => h.1
  filter_upwards [h3 0 _ (inter_mem hU (inter_mem h2 hK)), eventually_gt_atTop 0, (hexp 4).eventually_lt_const (show (0 : ℝ) < 1 / 25000 by norm_num), (hexp 1).eventually_lt_const (show (0 : ℝ) < 1 / 2000 by norm_num)] with L h4 l1 l2 l3
  filter_upwards [h4, h1, hthin] with x h4 k1 k2 hx
  obtain ⟨q, hq, ⟨hqU, hqr, hqK⟩, -, D, hD, hΘ⟩ := h4 hx
  let D' : Decomposition stdRho L (fun _ : p.floorPieces => d) (fun _ => X.glued q hq) (X.glued x hx) := D.reindex ε
  have hD' : D'.IsExact fun _ => normDiscs X d σ q hq := Decomposition.reindex_isExact ε hD
  have hpull : D'.IsExact fun b => pullDiscs (Building.Iso.refl (X.glued q hq)) (normDiscs X d σ q hq) := hD'.mono fun b z _ h hh => ⟨h, hh, .of_forall fun _ => rfl⟩
  have hr : D'.HasRatio (Xb := fun _ => X) (q := fun _ => q) (hq := fun _ => hq) (fun _ => Building.Iso.refl _) σ := fun e _ hw => Decomposition.exists_ratio_end (Xb := fun _ => X) (q := fun _ => q) (hq := fun _ => hq) hpull (fun _ => hqr) e hw
  refine ⟨q, hqU, hq, D', ⟨k1 hx, hσ, l1, l2, l3, hr, hD', k2 hx L _ (Building.Iso.refl _) (fun _ => q) (fun _ => hq) _ (fun _ => Building.Iso.refl _) _ D' fun b i y hy => ?_⟩⟩
  exact ⟨y, 𝒩.mem b i y hy y (hrel b y), hΘ y (hqK b i hy)⟩

/-- **The decompositions near the identity satisfy `IsNearDec`**, at a building with any number of floors. -/
theorem NearDecompositionId.exists_isNearDec {db : p.floorPieces → DiscFam δ} {G : ∀ {L : ℝ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition stdRho L db β α → Prop} (h : NearDecompositionId stdRho p db G)
    {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (hA : X.AreaNear) (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull)
    (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) :
    ∀ᶠ σ in atTop, ∃ ε₀ : ℝ, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∃ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α),
        (∀ b, q b ∈ U b) ∧ IsNearDec Φ Φb σ ε₀ D Ψ₀ Ψ (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ G D := by
  have hV' : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  have hexp : ∀ c : ℝ, Tendsto (fun L : ℝ => Real.exp (-2 * Real.pi * (L + c))) atTop (𝓝 0) := fun c =>
    Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ c tendsto_id).const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  filter_upwards [h X Xb Φ Φb hX hXb, exists_nearCentre hA Φ Φb, eventually_all.2 fun b => eventually_isRatio (Xb b) (hd b) (hV' b), eventually_ge_atTop 0] with σ h ⟨ε₀, h2⟩ h3 hσ
  obtain ⟨𝒩, hthin⟩ := exists_thin (ρ := stdRho) (Φ := Φ) (Φb := Φb) hσ
  refine ⟨ε₀, fun U hU => ?_⟩
  filter_upwards [h (fun b => U b ∩ {q | ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q}) (fun b => inter_mem (hU b) (h3 b)) 𝒩, eventually_gt_atTop 0,
    (hexp 4).eventually_lt_const (show (0 : ℝ) < 1 / 25000 by norm_num), (hexp 1).eventually_lt_const (show (0 : ℝ) < 1 / 2000 by norm_num)] with L h hL l2 l3
  filter_upwards [h, h2, hthin] with x h k1 k2 hx
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, a3, a4⟩ := h hx
  exact ⟨α, Ψ₀, q, hq, β, Ψ, D, fun b => (a1 b).1, ⟨k1 hx, hσ, hL, l2, l3, fun e _ hw => Decomposition.exists_ratio_end a2 (fun b => (a1 b).2) e hw, a2, k2 hx L α Ψ₀ q hq β Ψ db D a3⟩, a4⟩

open Ellipsoid in
/-- **An example with a free puncture**: the plane over the ellipsoid `S³` with an irrational parameter. There are a chart and a field of discs which satisfy the hypotheses of `exists_isNearDec_ends`, and `IsNearDec` holds for a decomposition with one end, if the charts have straightened members. -/
theorem exists_isNearDec_plane {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) (hS : ∀ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (d : DiscFam δ), HasStraightMembers X d) :
    ∃ (δ : WeightSequence (ellCJ hb)) (p : Building (ellSH hb) 3 (δ.δ 0).δ) (X : ChartData δ) (V : Set (Building (ellSH hb) 3 (δ.δ 0).δ)) (d : DiscFam δ) (Φ : Building.Iso p (X.glued X.center X.center_mem))
      (Φb : ∀ b : p.floorPieces, Building.Iso (p.piece b) (X.glued X.center X.center_mem)) (σ ε₀ L : ℝ) (q : X.Sp 0) (hq : q ∈ X.O)
      (D : Decomposition stdRho L (fun _ : p.floorPieces => d) (fun _ => X.glued q hq) (X.glued X.center X.center_mem)),
      p.data.pos.Nonempty ∧ X.IsFull ∧ IsDiscField V d ∧ p ∈ V ∧
        IsNearDec (Xb := fun _ => X) (q := fun _ => q) (hq := fun _ => hq) Φ Φb σ ε₀ D (Building.Iso.refl _) (fun _ => Building.Iso.refl _) fun _ => normDiscs X d σ q hq := by
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let p : Building (ellSH hb) 3 (δ.δ 0).δ := ⟨spheres Unit, planeData hb, isBuilding_plane hb le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt⟩
  have hc : p.cls.IsConn := Building.isConn_iff.2 fun x y => by
    have h1 : IsClopen (p.dom.pieceOf ⁻¹' {p.dom.pieceOf y}) := p.dom.isClopen_piece _
    have h2 := h1.connectedComponent_subset (x := y) rfl
    rw [show connectedComponent y = univ from component_plane y] at h2
    exact h2 (mem_univ x)
  obtain ⟨X, hX, ⟨g⟩, -, hA⟩ := p.exists_full_chartData_area δ
  obtain ⟨Φc, -⟩ := X.exists_isoCenter
  obtain ⟨d, hd⟩ := exists_isDiscField_members hX
  let Φ : Building.Iso p (X.glued X.center X.center_mem) := g.symm.trans Φc
  have hV : p ∈ members X := hd.invariant _ _ ⟨Φ.symm⟩ (glued_mem_members X.center_mem)
  obtain ⟨Φb, h⟩ := exists_isNearDec_ends hA hc ⟨rfl, not_isTrivialCyl_plane hb⟩ Φ hd hV (hS δ X d)
  obtain ⟨σ, ε₀, h⟩ := h.exists
  obtain ⟨L, h⟩ := (h univ univ_mem).exists
  obtain ⟨q, -, hq, D, hD⟩ := h.self_of_nhds X.center_mem
  exact ⟨δ, p, X, members X, d, Φ, Φb, σ, ε₀, L, q, hq, D, singleton_nonempty _, hX, hd, hV, hD⟩

end SFT
