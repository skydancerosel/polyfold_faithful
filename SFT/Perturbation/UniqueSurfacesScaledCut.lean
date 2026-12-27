import SFT.Perturbation.UniqueSurfacesScaled

/-!
# A decomposition is glued from the pieces of the joined domain

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 2.

* `JoinedDomain.endOf`: the end of the decomposition which belongs to a nodal point of `W_i`.
* **`JoinedFamily.isScaledCut`**: the discs, coordinates and constants of a decomposition at the ends of the pieces in `W_i` are those of the cut pairs of `W_i`, up to factors of absolute value `M`.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]
  {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}

/-- The point of the pieces which belongs to a nodal point of `W_i`. -/
def JoinedDomain.endOf (D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (i : D.I₀) (x : nodalPts (D.W i)) : Σ b, (β b).dom.S := pieceAt Ψ (D.pre ⟨i, x.1⟩).1 (D.pre ⟨i, x.1⟩).2

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} (𝓙 : JoinedFamily D)
  (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b))

theorem endOf_eq (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (i : D.I₀) {x : nodalPts (D.W i)} (hx : x ∉ IsCut.inner _ (𝓙.isCut i)) : D.endOf Ψ i x = endAt Ψ ⟨_, 𝓙.pre_mem hx⟩ := rfl

theorem endOf_injOn (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) {i i' : D.I₀} {x : nodalPts (D.W i)} {x' : nodalPts (D.W i')} (hx : x ∉ IsCut.inner _ (𝓙.isCut i)) (hx' : x' ∉ IsCut.inner _ (𝓙.isCut i'))
    (h : D.endOf Ψ i x = D.endOf Ψ i' x') : (⟨i, x.1⟩ : (NodedSurface.sigma D.W).S) = ⟨i', x'.1⟩ :=
  D.pre_injective (congrArg Subtype.val (endAt_injective Ψ (a₁ := ⟨_, 𝓙.pre_mem hx⟩) (a₂ := ⟨_, 𝓙.pre_mem hx'⟩) h))

/-- A joined end is a cut nodal point. -/
theorem exists_cut_of_joined {e e' : Σ b, (NodedSurface.sigma (Xb b).Y).S} (h : Joined Φb e e') : ∃ (i : D.I₀) (x : nodalPts (D.W i)), x ∉ IsCut.inner _ (𝓙.isCut i) ∧ D.pre ⟨i, x.1⟩ = e := by
  obtain ⟨i, x, h1, -⟩ := mem_nodes_sigma.1 ((D.nodes e.1 e.2 e'.1 e'.2).2 (Or.inr h))
  have h2 : D.pre ⟨i, x.1⟩ = e := by rw [← h1]; exact D.pre_e _ _
  refine ⟨i, x, fun h3 => ?_, h2⟩
  obtain ⟨⟨k, z⟩, h4, h5⟩ := h3
  have h6 : D.pre ⟨i, x.1⟩ = ⟨k.b, ⟨k.c, z⟩⟩ := by rw [← h5]; exact 𝓙.pre_cutMap i k z
  have h7 : e.2 ∈ (Xb e.1).B.neg ∪ (Xb e.1).B.pos := ((isEndPairing_joined Φb).sign _ _ h).elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  obtain rfl := h2.symm.trans h6
  exact disjoint_left.1 (Xb k.b).hB.free_nodal (h7.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 (mem_nodalPts_sigma (Y := 𝓙.surf i).1 h4))

set_option maxHeartbeats 1000000 in
/-- A disc of the decomposition meets only the surface over the component of the joined domain which contains its end. -/
theorem idx_of_mem_disc (𝔡 : Decomposition ρ L d β α) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) {o' : ∀ b, (𝓙.𝓕' b).T.Par} {θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom}
    (hθ : ∀ b, (tr b).IsPieceMap (q b) (o' b) (fun y => (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)) (θ b)) (e : chartEnds Xb) {i : D.I₀} {y : (NodedSurface.sigma fun k : 𝓙.Idx i => ((𝓙.𝓕' k.b).T.member (o' k.b) k.c).X).S}
    (h : 𝓙.place θ i y ∈ (endDiscs 𝔡.φ).D (endAt Ψ e)) : (𝓙.𝔭 e.1.1).κ e.1.2.1 = i := by
  obtain ⟨s, h1, -⟩ := exists_of_mem_endDiscs h
  obtain ⟨⟨b, c, h2⟩, y⟩ := y
  obtain ⟨⟨b', z⟩, he⟩ := e
  obtain rfl : b = b' := congrArg Sigma.fst h1
  have h3 := 𝓙.fst_of_mem_disc tr 𝔡 Ψ ⟨⟨b, z⟩, he⟩ (hθ b) h
  have h4 : c = z.1 := (congrArg Sigma.fst ((θ b).φ.symm_apply_apply ⟨c, y⟩)).symm.trans h3
  exact (congrArg (𝓙.𝔭 b).κ h4).symm.trans h2

/-- **The discs of a decomposition at the cut pairs of `W_i`.** `w = ((λ, o), v)` is the parameter, `c` are the constants at the nodal pairs. -/
theorem isScaledCut (𝔡 : Decomposition ρ L d β α) {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} (hA : 𝔡.IsAdapted Φb Ψ) {o' : ∀ b, (𝓙.𝓕' b).T.Par} {θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (o' b))).Iso (β b).dom}
    (hθ : ∀ b, (tr b).IsPieceMap (q b) (o' b) (fun y => (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)) (θ b)) {M : ℝ} (hM : 0 < M) {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l : Λ₀} {υ : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → ℂ} (hG : 𝔡.HasGerm Ψ M G l υ)
    (hf : ∀ e : chartEnds Xb, 𝓙.endChange tr q e 0 = 0 ∧ ContinuousAt (𝓙.endChange tr q e) 0) (i : D.I₀) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} {B : NodalDiscs (D.W i) W O} {w : W} (hw : w ∈ O)
    (hg : ∀ x ∉ IsCut.inner _ (𝓙.isCut i), ∀ᶠ ζ in 𝓝 (0 : ℂ), 𝓙.cutCoord tr G (D.pre ⟨i, x.1⟩) (l, fun b => (Xb b).𝓕.famPar (q b)) ζ = (B.Γ x).G (w, ζ))
    (hs : ∀ x, ∀ ζ : ℂ, ‖ζ‖ < M⁻¹ → ‖(B.Γ' x).G (w, ζ)‖ < 1 ∧ DifferentiableAt ℂ (fun z => (B.Γ' x).G (w, z)) ζ) {c : (D.W i).nodes → ℂ}
    (hc : ∀ x ∉ IsCut.inner _ (𝓙.isCut i), 𝔡.𝔓.c (D.endOf Ψ i x) = c (nodeOf x) * (υ (D.pre ⟨i, x.1⟩) * M * (υ (D.pre ⟨i, (partner x).1⟩) * M))) :
    IsScaledCut (α := markedPieces D.data D.pts i) B (𝓙.𝓕.S.G i).𝒟 (𝓙.isCut i) w c (𝓙.cutProjMap o' i) (endDiscs 𝔡.φ) 𝔡.𝔓 (𝓙.place θ i) (D.endOf Ψ i) (fun x => υ (D.pre ⟨i, x.1⟩) * M) M := by
  have key : ∀ x ∉ IsCut.inner _ (𝓙.isCut i), (∀ s ∈ (endDiscs 𝔡.φ).D (D.endOf Ψ i x), ∃ P, 𝓙.cutMap i P ∈ (𝓙.𝓕.S.G i).𝒟.disk x 1 ∧ s = 𝓙.place θ i (𝓙.cutProjMap o' i P)) ∧
      ∀ P, 𝓙.cutMap i P ∈ (𝓙.𝓕.S.G i).𝒟.disk x 1 → ((𝓙.place θ i (𝓙.cutProjMap o' i P) ∈ (endDiscs 𝔡.φ).D (D.endOf Ψ i x) ↔ M * ‖B.coord (𝓙.𝓕.S.G i).𝒟 w x (𝓙.cutMap i P)‖ < 1) ∧
        (M * ‖B.coord (𝓙.𝓕.S.G i).𝒟 w x (𝓙.cutMap i P)‖ < 1 → (endDiscs 𝔡.φ).h (D.endOf Ψ i x) (𝓙.place θ i (𝓙.cutProjMap o' i P)) = υ (D.pre ⟨i, x.1⟩) * M * B.coord (𝓙.𝓕.S.G i).𝒟 w x (𝓙.cutMap i P))) := fun x hx => by
    obtain ⟨k, z₀, h1, h2⟩ := 𝓙.exists_idx i x.1
    have he : (⟨k.b, ⟨k.c, z₀⟩⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∈ chartEnds Xb := h2 ▸ 𝓙.pre_mem hx
    have hend : D.endOf Ψ i x = endAt Ψ ⟨_, he⟩ := by unfold JoinedDomain.endOf; rw [h2]; rfl
    have hgx := hg x hx
    rw [h2] at hgx
    obtain ⟨a1, a2⟩ := 𝓙.disc_end tr 𝔡 ⟨_, he⟩ (hθ _) hM (hG.1 _) (hG.2 _) (hf _) (g := fun z => (B.Γ x).G (w, z)) (g' := fun z => (B.Γ' x).G (w, z)) hgx (B.right x w hw) (B.left x w hw) ((B.Γ' x).zero w hw) (hs x)
    rw [hend, h2]
    refine ⟨fun s hs' => ?_, fun P hP => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := a1 s hs'
      obtain ⟨P, b1, b2⟩ := 𝓙.place_disc θ he h1 hz.le
      refine ⟨P, ?_, b2.symm⟩
      rw [b1]; exact SmallDiskStructure.pt_mem_disk hz.le hz
    · obtain ⟨P', b1, b2⟩ := 𝓙.place_disc θ he h1 (w := (𝓙.𝓕.S.G i).𝒟.chart x (𝓙.cutMap i P)) hP.2.le
      rw [SmallDiskStructure.pt_chart hP.1] at b1
      obtain rfl := (𝓙.isCut i).emb.emb.injective b1
      rw [b2]
      exact a2 _ hP.2
  have hu : ∀ e, ‖υ e * (M : ℂ)‖ = M := fun e => by rw [norm_mul, hG.1, one_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
  refine ⟨hM, fun x => hu _, fun x hx x' hx' h => ?_, fun x hx => ⟨?_, ?_, hc x hx⟩, fun x hx => (key x hx).1, fun x hx => (key x hx).2, fun e he hne => ?_⟩
  · exact Subtype.ext (eq_of_heq (Sigma.mk.inj (𝓙.endOf_injOn Ψ hx hx' h)).2)
  · exact (hA.mem _ (𝓙.pre_mem hx)).2 ⟨_, 𝓙.pre_mem (𝓙.partner_notMem_inner hx), 𝓙.joined_pre hx⟩
  · exact hA.partner _ (𝓙.pre_mem hx) _ (𝓙.pre_mem (𝓙.partner_notMem_inner hx)) (𝓙.joined_pre hx)
  · obtain ⟨e₁, rfl⟩ := exists_endAt Ψ (𝔡.ends he)
    obtain ⟨e₂, -, h2⟩ := (hA.mem _ e₁.2).1 he
    obtain ⟨i', x, hx, h3⟩ := 𝓙.exists_cut_of_joined h2
    refine disjoint_left.2 ?_
    rintro _ h4 ⟨y, rfl⟩
    have h5 := 𝓙.idx_of_mem_disc tr 𝔡 Ψ hθ e₁ h4
    obtain ⟨k, z, h6, h7⟩ := 𝓙.exists_idx i' x.1
    rw [h3] at h7
    have h8 : i' = i := by rw [← h5, h7]; exact k.eq.symm
    subst h8
    refine hne x hx ?_
    unfold JoinedDomain.endOf
    rw [h3]; rfl

end JoinedFamily

end SFT
