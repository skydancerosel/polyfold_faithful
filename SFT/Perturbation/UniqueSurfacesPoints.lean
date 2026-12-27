import SFT.Perturbation.UniqueSurfacesIso
import SFT.Perturbation.UniqueSurfacesTest

/-!
# The test points of the comparison

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 3.

`JoinedFamily.SameData.same` asks for common points of the images over the compact parts of the comparison of the members.

* `JoinedFamily.Placed.Meets`: this condition, for one point `t` of `W_i` and a neighbourhood `C` of it.
* `JoinedFamily.Placed.meets_of_end`: it holds at an end which is not joined.
* **`JoinedFamily.exists_respects`**: the isomorphisms of the pieces can be chosen compatible with finitely many points of the `W_i`.
* `JoinedFamily.Placed.meets_of_respects`: then the condition holds, if the images of two points near the test point agree.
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
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L L' : ℝ} {d d' : p.floorPieces → DiscFam δ} {β β' : p.floorPieces → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ}
  {Λ₀ : Type} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀] [FiniteDimensional ℝ Λ₀]
  {q q' : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {hq' : ∀ b, q' b ∈ (Xb b).O}

namespace JoinedFamily

variable {D : JoinedDomain (fun b => (Xb b).B) (Joined Φb)} {𝓙 : JoinedFamily D} {tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)}
  {G : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → Λ₀ × ℂ → ℂ} {l : Λ₀} {M ε : ℝ}
  {𝔡 : Decomposition ρ L d β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {𝔡' : Decomposition ρ L' d' β' α'} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))}

/-- **The images of the two decompositions have a common point over `C`**, which comes from the domains. -/
def Placed.Meets (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) (Ξ : Building.Iso α α') (i : D.I₀) (C : Set (D.W i).S) : Prop :=
  ∃ P P', 𝓙.cutMap i P ∈ C ∧ 𝓙.cutMap i P' ∈ C ∧ Ξ.φ.φ (Pl.pt i P) = Pl'.pt i P'

/-- The condition at an end which is not joined. -/
theorem Placed.meets_of_end (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) {Ξ : Building.Iso α α'} (h : 𝔡.SameShape 𝔡' Ξ Ψ Ψ') {i : D.I₀} {t : (D.W i).S} (ht : t ∉ nodalPts (D.W i)) (he : D.pre ⟨i, t⟩ ∈ chartEnds Xb)
    {C : Set (D.W i).S} (hC : t ∈ C) : Pl.Meets Pl' Ξ i C := by
  obtain ⟨k, z, h1, h2⟩ := 𝓙.exists_idx i t
  rw [h2] at he
  refine ⟨⟨k, z⟩, ⟨k, z⟩, h1 ▸ hC, h1 ▸ hC, (Pl.pt_eq_of_end Pl' h k he fun x hx => ht ?_).symm⟩
  -- a joined end is a nodal point
  have h3 := (D.nodes k.b ⟨k.c, z⟩ x.1 x.2).2 (Or.inr hx)
  rw [𝓙.cutMap_spec, h1] at h3
  obtain ⟨i', y, h4, -⟩ := mem_nodes_sigma.1 h3
  obtain ⟨rfl, h5⟩ := Sigma.mk.inj h4
  exact (eq_of_heq h5) ▸ y.2

/-- **The isomorphisms of the pieces are compatible with a test**: a point of `Z_b` in `U` has a representative in the family with image in `C`. -/
def Respects (𝓙 : JoinedFamily D) (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (θ : ∀ b, (multi ((𝓙.𝓕' b).T.member (𝓙.pieceParam tr q b))).Iso (β b).dom) (i : D.I₀) (k : 𝓙.Idx i) (U : Set ((Xb k.b).Y k.c).S) (C : Set (D.W i).S) : Prop :=
  ∀ z ∈ U, ∃ s, 𝓙.cutMap i ⟨k, s⟩ ∈ C ∧ pieceAt Ψ k.b ⟨k.c, z⟩ = 𝓙.place θ i (𝓙.cutProjMap (𝓙.pieceParam tr q) i ⟨k, s⟩)

/-- The condition at a point near which the images agree. -/
theorem Placed.meets_of_respects (Pl : 𝓙.Placed tr 𝔡 Ψ M G l ε) (Pl' : 𝓙.Placed tr 𝔡' Ψ' M G l ε) {Ξ : Building.Iso α α'} {i : D.I₀} {k : 𝓙.Idx i} {U : Set ((Xb k.b).Y k.c).S} {C : Set (D.W i).S} (hR : 𝓙.Respects tr Ψ Pl.θ i k U C) (hR' : 𝓙.Respects tr Ψ' Pl'.θ i k U C)
    {z z' : ((Xb k.b).Y k.c).S} (hz : z ∈ U) (hz' : z' ∈ U) (h : Ξ.φ.φ (𝔡.Θ (pieceAt Ψ k.b ⟨k.c, z⟩)) = 𝔡'.Θ (pieceAt Ψ' k.b ⟨k.c, z'⟩)) : Pl.Meets Pl' Ξ i C := by
  obtain ⟨s, h1, h2⟩ := hR z hz
  obtain ⟨s', h1', h2'⟩ := hR' z' hz'
  refine ⟨⟨k, s⟩, ⟨k, s'⟩, h1, h1', ?_⟩
  rw [h2, h2'] at h
  exact h

/-- **The isomorphisms of the pieces, compatible with finitely many points of the `W_i`.** On representatives they are `[y] ↦ j_b(o, y)`, `o` the parameters. -/
theorem exists_respects (𝓙 : JoinedFamily D) (tr : ∀ b, PieceTransition (Xb b) (𝓙.𝓕' b)) {ι : Type} [Finite ι] (i : ι → D.I₀) (k : ∀ s, 𝓙.Idx (i s)) (z : ∀ s, ((Xb (k s).b).Y (k s).c).S) (hz : ∀ s, z s ∉ nodalPts ((Xb (k s).b).Y (k s).c))
    (C : ∀ s, Set (D.W (i s)).S) (hC : ∀ s, C s ∈ 𝓝 (𝓙.cutMap (i s) ⟨k s, z s⟩)) :
    ∃ (U : ∀ s, Set ((Xb (k s).b).Y (k s).c).S) (j : ∀ b, ∀ o : ParOf (Xb b), (NodedSurface.sigma (Xb b).Y).S → (multi ((𝓙.𝓕' b).T.member (parMap (tr b).μ o))).S), (∀ s, U s ∈ 𝓝 (z s)) ∧ ∀ b, ∀ᶠ q₀ in 𝓝 (Xb b).center, ∀ (hq₀ : q₀ ∈ (Xb b).O) (β₀ : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso β₀ ((Xb b).glued q₀ hq₀)),
      ∃ θ : (multi ((𝓙.𝓕' b).T.member (parMap (tr b).μ ((Xb b).𝓕.famPar q₀)))).Iso β₀.dom, (tr b).IsPieceMap q₀ _ (fun y => Ψ₀.φ.symm.φ ((Xb b).pr q₀ y)) θ ∧
        (∀ y, Ψ₀.φ.symm.φ ((Xb b).pr q₀ y) = θ.φ (j b ((Xb b).𝓕.famPar q₀) y)) ∧ ∀ s, ∀ hs : (k s).b = b, ∀ y ∈ U s, ∃ w : ((Xb (k s).b).Y (k s).c).S, 𝓙.cutMap (i s) ⟨k s, w⟩ ∈ C s ∧
          Ψ₀.φ.symm.φ ((Xb b).pr q₀ (hs ▸ (⟨(k s).c, y⟩ : (NodedSurface.sigma (Xb (k s).b).Y).S))) = θ.φ ((𝓙.𝓕' b).prAt (parMap (tr b).μ ((Xb b).𝓕.famPar q₀)) (hs ▸ (⟨(k s).c, w⟩ : (NodedSurface.sigma (Xb (k s).b).Y).S))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  -- the points on one component and the preimages of the sets
  let S : ∀ b c, ((Xb b).Y c).S → ι → Prop := fun b c y s => (⟨⟨(k s).b, (k s).c⟩, z s⟩ : Σ e : (Σ b, (Xb b).I), ((Xb e.1).Y e.2).S) = ⟨⟨b, c⟩, y⟩
  let A : ι → Set (Σ e : (Σ b, (Xb b).I), ((Xb e.1).Y e.2).S) := fun s => Sigma.mk ⟨(k s).b, (k s).c⟩ '' {w | 𝓙.cutMap (i s) ⟨k s, w⟩ ∈ C s}
  have hA : ∀ s, A s ∈ 𝓝 (⟨⟨(k s).b, (k s).c⟩, z s⟩ : Σ e : (Σ b, (Xb b).I), ((Xb e.1).Y e.2).S) := fun s => by
    refine (IsOpenEmbedding.sigmaMk (σ := fun e : (Σ b, (Xb b).I) => ((Xb e.1).Y e.2).S)).isOpenMap.image_mem_nhds ?_
    exact ((((𝓙.isCut (i s)).emb).continuous.comp continuous_sigmaMk).tendsto (z s)) (hC s)
  let T : ∀ b c, Finset ((Xb b).Y c).S := fun b c => ((Set.finite_range fun s => (⟨⟨(k s).b, (k s).c⟩, z s⟩ : Σ e : (Σ b, (Xb b).I), ((Xb e.1).Y e.2).S)).preimage (f := fun y : ((Xb b).Y c).S => (⟨⟨b, c⟩, y⟩ : Σ e : (Σ b, (Xb b).I), ((Xb e.1).Y e.2).S)) (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)).toFinset
  let V : ∀ b c, ((Xb b).Y c).S → Set ((Xb b).Y c).S := fun b c y => {w | ∀ s, S b c y s → (⟨⟨b, c⟩, w⟩ : Σ e : (Σ b, (Xb b).I), ((Xb e.1).Y e.2).S) ∈ A s}
  have hT : ∀ b c, ∀ y ∈ T b c, y ∉ nodalPts ((Xb b).Y c) ∧ V b c y ∈ 𝓝 y := by
    intro b c y hy
    obtain ⟨s, hs⟩ := (Set.Finite.mem_toFinset _).1 hy
    constructor
    · have h1 := hz s
      have key : ∀ {e e' : Σ e : (Σ b, (Xb b).I), ((Xb e.1).Y e.2).S}, e = e' → e.2 ∉ nodalPts ((Xb e.1.1).Y e.1.2) → e'.2 ∉ nodalPts ((Xb e'.1.1).Y e'.1.2) := by rintro e _ rfl h; exact h
      exact key hs h1
    · refine (eventually_all.2 fun s' => ?_ : ∀ᶠ w in 𝓝 y, ∀ s, S b c y s → _)
      by_cases h : S b c y s'
      · have h1 := hA s'
        rw [show (⟨⟨(k s').b, (k s').c⟩, z s'⟩ : Σ e : (Σ b, (Xb b).I), ((Xb e.1).Y e.2).S) = ⟨⟨b, c⟩, y⟩ from h] at h1
        exact (((continuous_sigmaMk (σ := fun e : (Σ b, (Xb b).I) => ((Xb e.1).Y e.2).S) (i := ⟨b, c⟩)).tendsto y).eventually h1).mono fun w hw _ => hw
      · exact Eventually.of_forall fun w h' => absurd h' h
  choose U j hU h1 using fun b => (tr b).eventually_pieceMap (T b) (V b) (hT b)
  have hmem : ∀ s, z s ∈ T (k s).b (k s).c := fun s => (Set.Finite.mem_toFinset _).2 ⟨s, rfl⟩
  refine ⟨fun s => U (k s).b (k s).c (z s), j, fun s => hU _ _ _ (hmem s), fun b => (h1 b).mono fun q₀ h2 hq₀ β₀ Ψ₀ => ?_⟩
  obtain ⟨θ, h3, h4, h7⟩ := h2 hq₀ β₀ Ψ₀
  refine ⟨θ, h3, h7, fun s hs y hy => ?_⟩
  subst hs
  obtain ⟨w, hw, h5⟩ := h4 _ _ (hmem s) y hy
  obtain ⟨w', hw', h6⟩ := hw s rfl
  obtain rfl : w' = w := eq_of_heq (Sigma.mk.inj h6).2
  exact ⟨w', hw', h5⟩

end JoinedFamily

end SFT
