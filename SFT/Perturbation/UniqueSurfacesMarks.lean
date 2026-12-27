import SFT.Perturbation.UniqueSurfacesNodes

/-!
# The marked points of two decompositions of the same shape

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

* `PieceTransition.IsPieceMap.exists_mark`: on each component the marked points of the piece and of the member of the family with one label are the same.
* **`JoinedFamily.Placed.marks_subset`**, `marks_eq`: for two decompositions of the same shape the marked points over `W_i` with one label have the same images.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

section Piece

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {P' F' : Set (NodedSurface.sigma X.Y).S} {𝓕' : BuildingFamily X.B P' F'}

/-- **The marked points on one component**: a marked point of the piece is one of the member with the same label, on the same component, and conversely. -/
theorem PieceTransition.IsPieceMap.exists_mark {tr : PieceTransition X 𝓕'} {q : X.Sp 0} {o' : 𝓕'.T.Par} {Y : NodedSurface} {ϖ : (NodedSurface.sigma X.Y).S → Y.S} {θ : (multi (𝓕'.T.member o')).Iso Y} (h : tr.IsPieceMap q o' ϖ θ) (l : PointLabel) (c : X.I) :
    (∀ z, (⟨c, z⟩ : (NodedSurface.sigma X.Y).S) ∈ labelled X.B X.P l → ∃ w, (⟨c, w⟩ : (NodedSurface.sigma X.Y).S) ∈ labelled X.B P' l ∧ ϖ ⟨c, z⟩ = θ.φ (𝓕'.prAt o' ⟨c, w⟩)) ∧
      ∀ w, (⟨c, w⟩ : (NodedSurface.sigma X.Y).S) ∈ labelled X.B P' l → ∃ z, (⟨c, z⟩ : (NodedSurface.sigma X.Y).S) ∈ labelled X.B X.P l ∧ ϖ ⟨c, z⟩ = θ.φ (𝓕'.prAt o' ⟨c, w⟩) := by
  have h1 := h.marks l
  rw [𝓕'.T.multiMarks_member o' l] at h1
  constructor
  · intro z hz
    obtain ⟨_, ⟨⟨c', w⟩, hw, rfl⟩, h2⟩ := h1.symm.subset ⟨(⟨c, z⟩ : (NodedSurface.sigma X.Y).S), hz, rfl⟩
    obtain ⟨y', h3⟩ := h.comp c z
    have h4 : c' = c := congrArg Sigma.fst (θ.φ.injective (h2.trans h3))
    subst h4
    exact ⟨w, hw, h2.symm⟩
  · intro w hw
    obtain ⟨⟨c', z⟩, hz, h2⟩ := h1.subset ⟨_, ⟨(⟨c, w⟩ : (NodedSurface.sigma X.Y).S), hw, rfl⟩, rfl⟩
    obtain ⟨y', h3⟩ := h.comp c' z
    have h4 : c = c' := congrArg Sigma.fst (θ.φ.injective (h2.symm.trans h3))
    subst h4
    exact ⟨z, hz, h2⟩

end Piece

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L L' : ℝ} {d d' : p.floorPieces → DiscFam δ} {β β' : p.floorPieces → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]
  {q q' : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {hq' : ∀ b, q' b ∈ (Xb b).O}

/-- **Two decompositions of the same shape**, in the opposite order. -/
theorem Decomposition.SameShape.symm {𝔡 : Decomposition ρ L d β α} {𝔡' : Decomposition ρ L' d' β' α'} {Ξ : Building.Iso α α'} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}
    (h : 𝔡.SameShape 𝔡' Ξ Ψ Ψ') (hA : 𝔡.IsAdapted Φb Ψ) (hA' : 𝔡'.IsAdapted Φb Ψ') : 𝔡'.SameShape 𝔡 Ξ.symm Ψ' Ψ := by
  have hm : ∀ e ∈ chartEnds Xb, (pieceAt Ψ' e.1 e.2 ∈ 𝔡'.𝔓.A ↔ pieceAt Ψ e.1 e.2 ∈ 𝔡.𝔓.A) := fun e he => (hA'.mem e he).trans (hA.mem e he).symm
  have hs : ∀ y, Ξ.symm.φ.φ (Ξ.φ.φ y) = y := fun y => Ξ.φ.φ.symm_apply_apply y
  have hs' : ∀ y, Ξ.φ.φ (Ξ.symm.φ.φ y) = y := fun y => Ξ.φ.φ.apply_symm_apply y
  refine ⟨fun y => ?_, fun e he h1 => (h.zero e he ((hm e he).1 h1)).symm, fun e he h1 => ?_, fun b z hz => ?_⟩
  · have h1 := h.image (Ξ.symm.φ.φ y)
    rw [hs'] at h1; exact h1.symm
  · have h2 := h.center e he fun h3 => (h.zero e he h3).1 (h1 ((hm e he).2 h3))
    rw [h2, hs]
  · rw [h.points b z hz, hs]

namespace JoinedFamily.Placed

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} {𝓙 : JoinedFamily D} {tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)}
  {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {M M' : ℝ} {G G' : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l l' : Λ₀} {ε ε' : ℝ}
  {𝔡' : Decomposition ρ L' d' β' α'} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}

/-- An end which is not joined has the same place in both decompositions. -/
theorem pt_eq_of_end (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M' G' l' ε') {Ξ : Building.Iso α α'} (h : 𝔡.SameShape 𝔡' Ξ Ψ Ψ') {i : D.I₀} (k : 𝓙.Idx i) {z : (𝓙.surf i k).S}
    (he : (⟨k.b, ⟨k.c, z⟩⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∈ chartEnds Xb) (hn : ∀ x, ¬ Joined Φb ⟨k.b, ⟨k.c, z⟩⟩ x) : Pl'.pt i ⟨k, z⟩ = Ξ.φ.φ (Pl.pt i ⟨k, z⟩) := by
  have h1 := h.center _ he fun h2 => by
    obtain ⟨e', -, h3⟩ := (Pl.adapted.mem _ he).1 h2
    exact absurd h3 (hn e')
  have h2 : Pl'.pt i ⟨k, z⟩ = 𝔡'.Θ (pieceAt Ψ' k.b ⟨k.c, z⟩) := congrArg 𝔡'.Θ (Pl'.place_end k he)
  have h3 : Pl.pt i ⟨k, z⟩ = 𝔡.Θ (pieceAt Ψ k.b ⟨k.c, z⟩) := congrArg 𝔡.Θ (Pl.place_end k he)
  rw [h2, h3]; exact h1

/-- **The marked points over `W_i` with one label** of a decomposition are those of a second one of the same shape. -/
theorem marks_subset (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M' G' l' ε') {Ξ : Building.Iso α α'} (h : 𝔡.SameShape 𝔡' Ξ Ψ Ψ') (i : D.I₀) (s : PointLabel) :
    (fun P => Ξ.φ.φ (Pl.pt i P)) '' (𝓙.cutMap i ⁻¹' (markedPieces D.data D.pts i).P s) ⊆ Pl'.pt i '' (𝓙.cutMap i ⁻¹' (markedPieces D.data D.pts i).P s) := by
  rintro _ ⟨⟨k, z⟩, hz, rfl⟩
  have hz1 : D.e k.b ⟨k.c, z⟩ ∈ labelled D.data D.pts s := mem_of_eq_of_mem (𝓙.cutMap_spec i k z) hz
  -- the marked and the additional points
  have key : (∀ w : (𝓙.surf i k).S, D.e k.b ⟨k.c, w⟩ ∈ labelled D.data D.pts s ↔ (⟨k.c, w⟩ : (NodedSurface.sigma (Xb k.b).Y).S) ∈ labelled (Xb k.b).B (D.e k.b ⁻¹' D.pts) s) →
      (labelled (Xb k.b).B (Xb k.b).P s ⊆ (Xb k.b).B.mark ∪ (Xb k.b).P) →
      (fun P => Ξ.φ.φ (Pl.pt i P)) ⟨k, z⟩ ∈ Pl'.pt i '' (𝓙.cutMap i ⁻¹' (markedPieces D.data D.pts i).P s) := fun h1 h2 => by
    obtain ⟨y, hy, h3⟩ := ((Pl.piece k.b).exists_mark s k.c).2 z ((h1 z).1 hz1)
    obtain ⟨w, hw, h4⟩ := ((Pl'.piece k.b).exists_mark s k.c).1 y hy
    refine ⟨⟨k, w⟩, ?_, ?_⟩
    · have h5 : (⟨i, 𝓙.cutMap i ⟨k, w⟩⟩ : (NodedSurface.sigma D.W).S) ∈ labelled D.data D.pts s := mem_of_eq_of_mem (𝓙.cutMap_spec i k w).symm ((h1 w).2 hw)
      exact h5
    · have h5 : Pl'.pt i ⟨k, w⟩ = 𝔡'.Θ (pieceAt Ψ' k.b ⟨k.c, y⟩) := congrArg (fun t => 𝔡'.Θ ⟨k.b, t⟩) h4.symm
      have h6 : Pl.pt i ⟨k, z⟩ = 𝔡.Θ (pieceAt Ψ k.b ⟨k.c, y⟩) := congrArg (fun t => 𝔡.Θ ⟨k.b, t⟩) h3.symm
      change _ = Ξ.φ.φ (Pl.pt i ⟨k, z⟩)
      rw [h5, h6]; exact h.points k.b _ (h2 hy)
  cases s with
  | neg =>
    obtain ⟨h1, h2⟩ := (D.neg k.b ⟨k.c, z⟩).1 hz1
    exact ⟨⟨k, z⟩, hz, Pl.pt_eq_of_end Pl' h k (Or.inl h1) h2⟩
  | pos =>
    obtain ⟨h1, h2⟩ := (D.pos k.b ⟨k.c, z⟩).1 hz1
    exact ⟨⟨k, z⟩, hz, Pl.pt_eq_of_end Pl' h k (Or.inr h1) h2⟩
  | mark => exact key (fun w => (D.restr k.b).mark _) fun _ h => Or.inl h
  | extra => exact key (fun w => Iff.rfl) fun _ h => Or.inr h

/-- **The marked points over `W_i` with one label have the same images.** -/
theorem marks_eq (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M' G' l' ε') {Ξ : Building.Iso α α'} (h : 𝔡.SameShape 𝔡' Ξ Ψ Ψ') (i : D.I₀) (s : PointLabel) :
    (fun P => Ξ.φ.φ (Pl.pt i P)) '' (𝓙.cutMap i ⁻¹' (markedPieces D.data D.pts i).P s) = Pl'.pt i '' (𝓙.cutMap i ⁻¹' (markedPieces D.data D.pts i).P s) := by
  refine (Pl.marks_subset Pl' h i s).antisymm ?_
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨P', hP', h1⟩ := Pl'.marks_subset Pl (h.symm Pl.adapted Pl'.adapted) i s ⟨P, hP, rfl⟩
  refine ⟨P', hP', ?_⟩
  change Ξ.φ.φ (Pl.pt i P') = _
  rw [h1]; exact Ξ.φ.φ.apply_symm_apply _

end JoinedFamily.Placed

end SFT
