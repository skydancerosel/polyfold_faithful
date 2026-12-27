import SFT.Perturbation.SameShapePoints
import SFT.Perturbation.UniqueSurfacesShape

/-!
# Two decompositions near the identity have the same shape

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

* `Decomposition.hasRatio`: the ratio of the coordinates of an exact decomposition to those of the charts, from `RatioDiscs`.
* `IsNearDec.sameShape`: two decompositions near the identity have the same shape.
* `ShapeOfRatioArea`: the statement `ShapeOfRatio` for charts `X` in which the parts of the buildings near the centre have the areas of the parts of the centre (`ChartData.AreaNear`). This condition is an additional hypothesis; charts which satisfy it exist at every building
  (`Building.exists_full_chartData_area`).
* **`shapeOfRatioArea`**: this statement holds.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric Relation
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}

section

variable {ρ : EndStraightening H} {L σ ε₀ : ℝ} {db : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {x : X.Sp 0} {hx : x ∈ X.O} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}
  {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))}

/-- **The ratio of the coordinates** of an exact decomposition to those of the charts. -/
theorem Decomposition.hasRatio {D : Decomposition ρ L db β α} {N : ∀ b, ∀ y : ((Xb b).glued (q b) (hq b)).dom.S, Set (CoordAt ((Xb b).glued (q b) (hq b)).dom y)} (hD : D.IsExact (fun b => pullDiscs (Ψ b) (N b))) (hr : ∀ b, RatioDiscs (Xb b) σ (q b) (hq b) (N b)) :
    D.HasRatio Ψ σ := by
  rintro ⟨⟨b, z⟩, hz⟩ w hw
  have hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos := hz
  set e : chartEnds Xb := ⟨⟨b, z⟩, hz⟩ with he
  obtain ⟨h1, h', h2, h3⟩ := hD.coord _ (endAt_mem Ψ e)
  have h1 : (β b).dom.IsHolChart (D.φ (endAt Ψ e)) (pieceAt Ψ b z).2 := h1
  obtain ⟨φ', a1, a2, a3, a4⟩ := h1.push_iso (Ψ b).φ
  have hy : (Ψ b).φ.φ (pieceAt Ψ b z).2 = (Xb b).pr (q b) z := apply_pieceAt Ψ b z
  have a1' : ((Xb b).glued (q b) (hq b)).dom.IsHolChart φ' ((Xb b).pr (q b) z) := hy ▸ a1
  have h2 : h' ∈ N b ((Ψ b).φ.φ (pieceAt Ψ b z).2) := h2
  have h3 : ∀ᶠ y in 𝓝 (pieceAt Ψ b z).2, D.φ (endAt Ψ e) y = h'.1 ((Ψ b).φ.φ y) := h3
  have h4 : ∀ᶠ y in 𝓝 ((Xb b).pr (q b) z), φ' y = h'.1 y := by
    have t : Tendsto (Ψ b).φ.symm.φ (𝓝 ((Xb b).pr (q b) z)) (𝓝 (pieceAt Ψ b z).2) := (Ψ b).φ.symm.φ.continuous.continuousAt
    filter_upwards [t.eventually h3] with y hy
    have e1 : (Ψ b).φ.φ ((Ψ b).φ.symm.φ y) = y := (Ψ b).φ.φ_symm_apply y
    rw [e1] at hy
    exact (congrArg φ' e1).symm.trans ((a2 _).trans hy)
  have hN : ∃ h ∈ N b ((Xb b).pr (q b) z), ∀ᶠ y in 𝓝 ((Xb b).pr (q b) z), φ' y = h.1 y := by
    have key : ∀ x' : ((Xb b).glued (q b) (hq b)).dom.S, x' = (Xb b).pr (q b) z → ∀ h' : CoordAt ((Xb b).glued (q b) (hq b)).dom x', h' ∈ N b x' → (∀ᶠ y in 𝓝 ((Xb b).pr (q b) z), φ' y = h'.1 y) →
        ∃ h ∈ N b ((Xb b).pr (q b) z), ∀ᶠ y in 𝓝 ((Xb b).pr (q b) z), φ' y = h.1 y := by
      rintro _ rfl h' b1 h4
      exact ⟨h', b1, h4⟩
    exact key _ hy h' h2 h4
  have ht : ball (0 : ℂ) 1 ⊆ φ'.target := fun w hw => by
    rw [a3]; exact mem_target_of_isDiscs D.discs (endAt_mem Ψ e) (mem_ball_zero_iff.1 hw)
  obtain ⟨ζ, c1, c2, c3, c4⟩ := hr b z hz φ' a1' hN ht w (mem_ball_zero_iff.2 hw)
  refine ⟨ζ, c1, ?_, c3, c4⟩
  have c5 : (D.φ (endAt Ψ e)).symm w = (Ψ b).φ.symm.φ ((Xb b).pr (q b) (((Xb b).𝓕.𝔅.free z hz).symm ζ)) := by
    rw [← c2, a4]; exact ((Ψ b).φ.symm_φ_apply _).symm
  exact congrArg (Sigma.mk b) c5

variable [CompactSpace Q] {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} {D : Decomposition ρ L db β α} {Ψ₀ : Building.Iso α (X.glued x hx)}
  {L' : ℝ} {db' : p.floorPieces → DiscFam δ} {β' : p.floorPieces → Building H 3 (δ.δ 0).δ} {α' : Building H 3 (δ.δ 0).δ} {q' : ∀ b, (Xb b).Sp 0} {hq' : ∀ b, q' b ∈ (Xb b).O}
  {D' : Decomposition ρ L' db' β' α'} {Ψ₀' : Building.Iso α' (X.glued x hx)} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))} {N' : ∀ b, ∀ y : (β' b).dom.S, Set (CoordAt (β' b).dom y)}

/-- **Two decompositions near the identity have the same shape**, if the marked and the additional points have the same images. -/
theorem IsNearDec.sameShape (hρ : IsStraightening ρ) (h : IsNearDec Φ Φb σ ε₀ D Ψ₀ Ψ N) (h' : IsNearDec Φ Φb σ ε₀ D' Ψ₀' Ψ' N') (hP : HasPoints D Ψ₀ Ψ) (hP' : HasPoints D' Ψ₀' Ψ')
    (hp : ∀ b, ∀ z ∈ (Xb b).B.mark ∪ (Xb b).P, Ψ₀'.φ.φ (D'.Θ (pieceAt Ψ' b z)) = Ψ₀.φ.φ (D.Θ (pieceAt Ψ b z))) : D.SameShape D' (Ψ₀.trans Ψ₀'.symm) Ψ Ψ' := by
  have key : ∀ {t : α.dom.S} {t' : α'.dom.S}, Ψ₀'.φ.φ t' = Ψ₀.φ.φ t → t' = (Ψ₀.trans Ψ₀'.symm).φ.φ t := fun {t t'} h1 => by
    change t' = Ψ₀'.φ.symm.φ (Ψ₀.φ.φ t)
    rw [← h1]; exact (Ψ₀'.φ.symm_φ_apply t').symm
  exact
  { image := fun y => by rw [h.mem_R_iff hP, h'.mem_R_iff hP', Building.isTrivialCyl_iso]
    zero := fun e he hA => h.zero h' hρ ⟨e, he⟩ hA
    center := fun e he hA => key (h.center h' ⟨e, he⟩ fun h1 => h1.2 (hA h1.1))
    points := fun b z hz => key (hp b z hz) }

end

variable [HasProperEmbedding E Q] [CompactSpace Q]

/-- **Two exact decompositions near the centre and near the identity have the same shape**, a statement: `ShapeOfRatio`, with the additional hypothesis that the parts of the buildings near the centre of `X` have the areas of the parts of the centre. -/
def ShapeOfRatioArea (p : Building H 3 (δ.δ 0).δ) [p.Partition] : Prop :=
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → X.AreaNear → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ : ℝ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ L' ≥ L₀, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b)))
        (N : ∀ b, ∀ y : ((Xb b).glued (q b) (hq b)).dom.S, Set (CoordAt ((Xb b).glued (q b) (hq b)).dom y)) (d : p.floorPieces → DiscFam δ) (D : Decomposition stdRho L d β α)
        (α' : Building H 3 (δ.δ 0).δ) (Ψ₀' : Building.Iso α' (X.glued x hx)) (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b)))
        (N' : ∀ b, ∀ y : ((Xb b).glued (q' b) (hq' b)).dom.S, Set (CoordAt ((Xb b).glued (q' b) (hq' b)).dom y)) (d' : p.floorPieces → DiscFam δ) (D' : Decomposition stdRho L' d' β' α'),
        (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) → (∀ b, RatioDiscs (Xb b) σ (q b) (hq b) (N b)) → (∀ b, RatioDiscs (Xb b) σ (q' b) (hq' b) (N' b)) →
        D.IsExact (fun b => pullDiscs (Ψ b) (N b)) → D'.IsExact (fun b => pullDiscs (Ψ' b) (N' b)) →
        D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → D'.IsNearId Φ Φb 𝒩 Ψ₀' Ψ' → D.IsAdapted Φb Ψ ∧ D'.IsAdapted Φb Ψ' ∧ D.SameShape D' (Ψ₀.trans Ψ₀'.symm) Ψ Ψ'

/-- **The shape of two decompositions**: near the centre and near the identity two exact decompositions with coordinates of bounded ratio have the same shape. -/
theorem shapeOfRatioArea (p : Building H 3 (δ.δ 0).δ) [p.Partition] : ShapeOfRatioArea p := by
  intro X Xb Φ Φb _ hA _
  filter_upwards [exists_nearCentre hA Φ Φb, eventually_ge_atTop 0] with σ ⟨ε₀, h1⟩ hσ
  obtain ⟨𝒩₁, h2⟩ := exists_thin (Φ := Φ) (Φb := Φb) (ρ := stdRho) hσ
  obtain ⟨U₂, hU₂, 𝒩₂, h3⟩ := exists_points (ρ := stdRho) Φ Φb
  obtain ⟨𝒩₃, h4⟩ := exists_markTest (ρ := stdRho) Φ Φb
  obtain ⟨U₄, hU₄, 𝒩₄, h5⟩ := exists_pointTest (ρ := stdRho) Φ Φb
  have hL : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (-2 * Real.pi * (L + 4)) < 1 / 25000 ∧ Real.exp (-2 * Real.pi * (L + 1)) < 1 / 2000 := by
    have a1 : ∀ c : ℝ, Tendsto (fun L : ℝ => Real.exp (-2 * Real.pi * (L + c))) atTop (𝓝 0) := fun c =>
      Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ c tendsto_id).const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
    exact (eventually_gt_atTop 0).and (((a1 4).eventually_lt_const (by norm_num)).and ((a1 1).eventually_lt_const (by norm_num)))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hL
  refine ⟨fun b => U₂ b ∩ U₄ b, fun b => inter_mem (hU₂ b) (hU₄ b), (𝒩₁.union 𝒩₂).union (𝒩₃.union 𝒩₄), L₀, fun L hLL L' hLL' => ?_⟩
  obtain ⟨l1, l2, l3⟩ := hL₀ L hLL
  obtain ⟨l1', l2', l3'⟩ := hL₀ L' hLL'
  filter_upwards [h1, h2, h3, h4, h5] with x k1 k2 k3 k4 k5 hx α Ψ₀ q hq β Ψ N d D α' Ψ₀' q' hq' β' Ψ' N' d' D' hqU hqU' hN hN' hD hD' hI hI'
  have hr := Decomposition.hasRatio hD hN
  have hr' := Decomposition.hasRatio hD' hN'
  have n : IsNearDec Φ Φb σ ε₀ D Ψ₀ Ψ (fun b => pullDiscs (Ψ b) (N b)) := ⟨k1 hx, hσ, l1, l2, l3, hr, hD, k2 hx L α Ψ₀ q hq β Ψ d D hI.left.left⟩
  have n' : IsNearDec Φ Φb σ ε₀ D' Ψ₀' Ψ' (fun b => pullDiscs (Ψ' b) (N' b)) := ⟨k1 hx, hσ, l1', l2', l3', hr', hD', k2 hx L' α' Ψ₀' q' hq' β' Ψ' d' D' hI'.left.left⟩
  have hρ : IsStraightening (stdRho : EndStraightening H) := isStraightening_stdRho
  refine ⟨n.isAdapted hρ, n'.isAdapted hρ, n.sameShape hρ n' (k3 hx L α Ψ₀ q hq β Ψ d D (fun b => (hqU b).1) hI.left.right) (k3 hx L' α' Ψ₀' q' hq' β' Ψ' d' D' (fun b => (hqU' b).1) hI'.left.right) fun b z hz => ?_⟩
  rcases hz with hz | hz
  · exact (k4 hx L' α' Ψ₀' q' hq' β' Ψ' d' D' _ hD' hI'.right.left b z hz).trans (k4 hx L α Ψ₀ q hq β Ψ d D _ hD hI.right.left b z hz).symm
  · obtain ⟨t, ht⟩ := k5 hx b z hz
    exact (ht L' σ α' Ψ₀' q' hq' β' Ψ' d' D' (fun b => (hqU' b).2) hr' hI'.right.right).trans (ht L σ α Ψ₀ q hq β Ψ d D (fun b => (hqU b).2) hr hI.right.right).symm

end SFT
