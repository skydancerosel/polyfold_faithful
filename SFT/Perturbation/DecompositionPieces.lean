import SFT.Perturbation.DecompositionDiscs
import SFT.Perturbation.DecompositionSolve

/-!
# The pieces of the buildings near a building, for discs with free parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13–16 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179.

Let `X` be a chart, `A_b` families with a centre, whose centres are the pieces of the centre of `X`, and `ζ exp G_z(τ, ζ)` coordinates at the free punctures of the pieces, which depend on a parameter `τ`
in a vector space of finite dimension.  For `(τ, p)` near `(τ₀, centre)` the building `Ψ(p)` decomposes, with these coordinates, into members `Q_{L, b}(τ, p)` of the families `A_b`.

* `PieceMaps`: the maps `Q_{L, b}` with the properties which are used to solve the equation for coherent discs: on compact parts of the cores the parameters and the maps of the pieces are given by a `LevelMap`,
  for large `L`, and do not depend on `τ` at the centre; `Q_{L, b}` is sc-smooth, near the centre, and `Ψ(p)` is glued from the pieces, by a map `Θ` which is near the inclusions of the pieces.
  The inclusions are given by relations `r_b(y, s)` between the points of the surfaces of `A_b` and of `X`.
* `famRel`: this relation for the pieces of a building `p`, with given isomorphisms at the centres.
* `HasPieceMaps`: these maps exist for all coordinates, multiplied by a large constant.
* `PieceMaps.refl`: one piece, the whole building, without free punctures: there `Q_L(τ, p) = p`. This is the only example which is proved here. If there are free punctures, the piece is `Ψ(p)`, straightened at these
  punctures, and already for one piece the sc-smoothness of `Q_L` has to be proved; for several pieces also the gluing.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **The place of the piece `b` in `p`**, in the chart `X` at `p` and the family `A_b` at `b`: `[s] = Φ(Φ_b⁻¹([y]))` at the centres. For charts `A_b` this is `pieceRel`. -/
def famRel {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {A : p.floorPieces → CenterFam δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem))
    (b : p.floorPieces) (y : (NodedSurface.sigma (A b).Y).S) (s : (NodedSurface.sigma X.Y).S) : Prop :=
  X.pr X.center s = Φ.φ.φ (p.pieceIncl b ((ΦA b).φ.symm.φ ((A b).pr (A b).center y)))

/-- **The pieces of the buildings near the centre of `X`**, for the coordinates `ζ exp G_z(τ, ζ)` at the free punctures of the pieces, `τ` near `τ₀`. -/
structure PieceMaps (ρ : EndStraightening H) (X : ChartData δ) {K : Type} (A : K → CenterFam δ) (R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (G : ∀ b, (NodedSurface.sigma (A b).Y).S → Λ × ℂ → ℂ) (τ₀ : Λ) where
  /-- the members of the families -/
  Q : ℝ → ∀ b, Λ × X.Sp 0 → (A b).Sp 0
  /-- **The parameters and the maps on compact parts of the cores**: they are given by a map `P(((ã, v), τ), ũ)` which respects `LevelSmoothOn`, does not depend on `τ` at the centre, and does not depend
  on `L`, if `L` is large, for `τ` in a neighbourhood which does not depend on `L`. -/
  core : ∀ b (K₁ : Set (NodedSurface.sigma (A b).Y).S), (A b).Core K₁ → ∃ (K₀ : Set (NodedSurface.sigma X.Y).S) (𝒲 : Set ((ParOf X × Λ) × CoreMap X)) (P : ParOf X × Λ → CoreMap X → (A b).Par × (A b).CoreMap),
    Core X K₀ ∧ LevelMap K₀ K₁ 𝒲 P ∧ ((X.𝓕.famPar X.center, τ₀), uOf X.center) ∈ 𝒲 ∧
    (∀ᶠ τ in 𝓝 τ₀, (P (X.𝓕.famPar X.center, τ) (uOf X.center)).1 = (A b).𝓕.famPar (A b).center ∧ EqOn (P (X.𝓕.famPar X.center, τ) (uOf X.center)).2 ((A b).uOf (A b).center) K₁) ∧
    ∃ C ∈ 𝓝 τ₀, ∀ᶠ L in atTop, ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ τ ∈ C, (A b).𝓕.famPar (Q L b (τ, p)) = (P (X.𝓕.famPar p, τ) (uOf p)).1 ∧ EqOn (P (X.𝓕.famPar p, τ) (uOf p)).2 ((A b).uOf (Q L b (τ, p))) K₁
  /-- the pieces are near the centres of the families for large `L` -/
  near : ∀ b, ∀ U ∈ 𝓝 (A b).center, ∀ᶠ L in atTop, ∀ᶠ q : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), Q L b q ∈ U
  smooth : ∀ᶠ L in atTop, ∃ W : Set (Λ × X.Sp 0), IsOpen W ∧ (τ₀, X.center) ∈ W ∧
    ∀ b, IsScSmooth (E := (ScBanach.const Λ).prod X.Sp) (F := (A b).Sp) (W ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}) (Q L b) ∧ ∀ q ∈ W, (∀ m, 0 ≤ q.2.1.1 m) → ∀ m, 0 ≤ (Q L b q).1.1 m
  /-- `Ψ(p)` decomposes into the members `Q_{L, b}(τ, p)`, for all fields `d_b` whose coordinates are the given ones; the maps of these members are straightened at all their free punctures.
  The gluing map `Θ` is near the inclusions of the pieces in the compact-open topology on the cores: for a test `𝒩` it maps the points `[y]`, `y ∈ C_i`, to points `[s]`, `s ∈ V_i`, if `L` is large and `(τ, p)` near `(τ₀, centre)`. -/
  decomposition : ∀ 𝒩 : NearTest (fun b => NodedSurface.sigma (A b).Y) (NodedSurface.sigma X.Y) (fun b => (A b).B.punct ∪ (NodedSurface.sigma (A b).Y).nodalPts) R, ∀ᶠ L in atTop, ∀ᶠ q : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ hp : q.2 ∈ X.O, ∃ hq : ∀ b, Q L b q ∈ (A b).O, ∀ d : K → DiscFam δ,
    (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, ∀ h ∈ (A b).readDiscs (G b) q.1 (Q L b q) ((A b).pr (Q L b q) z), d b ((A b).glued (Q L b q) (hq b)) ((A b).pr (Q L b q) z) = DiscAt.mk h) →
    ∃ D : Decomposition ρ L d (fun b => (A b).glued (Q L b q) (hq b)) (X.glued q.2 hp), D.IsExact (fun b => (A b).readDiscs (G b) q.1 (Q L b q)) ∧
      ∀ b i, ∀ y ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, D.Θ ⟨b, (A b).pr (Q L b q) y⟩ = X.pr q.2 s

/-- **The pieces exist for all coordinates** `ζ exp(G_z(τ, ζ) + σ)` with smooth `G_z`, holomorphic in `ζ`, and all large `σ`.  The constant `σ` is needed, since the discs at the ends are mapped onto the unit disc
by these coordinates.  The only example which is proved is one piece without free punctures (`hasPieceMaps_refl`). -/
def HasPieceMaps (ρ : EndStraightening H) (X : ChartData δ) {K : Type} (A : K → CenterFam δ) (R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop) : Prop :=
  ∀ (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (G : ∀ b, (NodedSurface.sigma (A b).Y).S → Λ × ℂ → ℂ) (τ₀ : Λ),
    (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, IsHolFam (G b z) τ₀) → ∀ᶠ σ : ℝ in atTop, Nonempty (PieceMaps ρ X A R (fun b z q => G b z q + σ) τ₀)

theorem isScDomain_pairs (X : ChartData δ) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {W : Set (Λ × X.Sp 0)} (hW : IsOpen W) :
    IsScDomain ((ScBanach.const Λ).prod X.Sp) (W ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}) := by
  have h1 := (isPartialQuadrant_univ (ScBanach.const Λ)).prod (X.𝓕.isPartialQuadrant_PSp (N := X.N) (hB := X.hB))
  have e : ((univ : Set Λ) ×ˢ {p : X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} : Set (Λ × X.Sp 0)) = {q | ∀ m, 0 ≤ q.2.1.1 m} := by ext q; exact and_iff_right (mem_univ _)
  rw [← e]
  exact IsRelOpenInQuadrant.isScDomain ⟨h1, W, hW, rfl⟩

/-- **One piece, the whole building, without free punctures**: `Q_L(τ, p) = p`. -/
def PieceMaps.refl (ρ : EndStraightening H) (X : ChartData δ) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (h0 : X.B.neg ∪ X.B.pos = ∅)
    (G : ∀ _ : Unit, (NodedSurface.sigma X.Y).S → Λ × ℂ → ℂ) (τ₀ : Λ) : PieceMaps ρ X (K := Unit) (fun _ => X.toFam) (fun _ y s => y = s) G τ₀ where
  Q _ _ q := q.2
  core _ K₁ h := ⟨K₁, univ, fun b u => (b.1, u), h, levelMap_fst, mem_univ _, Eventually.of_forall fun _ => ⟨rfl, fun _ _ => rfl⟩, univ, univ_mem, Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩
  near _ _ hU := Eventually.of_forall fun _ => (continuous_snd.tendsto (τ₀, X.center)).eventually hU
  smooth := Eventually.of_forall fun _ => ⟨univ, isOpen_univ, mem_univ _, fun _ => ⟨(ScBanach.prodSndOp (ScBanach.const Λ) X.Sp).isScSmooth (isScDomain_pairs X isOpen_univ), fun _ _ h => h⟩⟩
  decomposition 𝒩 := Eventually.of_forall fun L => Eventually.of_forall fun q hp => 
    have h1 : (X.glued q.2 hp).data.neg ∪ (X.glued q.2 hp).data.pos = ∅ := by
      have h2 := CenterFam.free_glued (A := X.toFam) (mem_toFam hp).choose
      rw [show X.toFam.B.neg ∪ X.toFam.B.pos = ∅ from h0, image_empty] at h2; exact h2
    ⟨fun _ => (mem_toFam hp).choose, fun d _ => ⟨Decomposition.single ρ L (d ()) (X.glued q.2 hp) h1, Decomposition.single_isExact ρ L (d ()) _ h1 _, fun b i y hy => ⟨y, 𝒩.mem b i y hy y rfl, rfl⟩⟩⟩

/-- One piece without free punctures. -/
theorem hasPieceMaps_refl (ρ : EndStraightening H) (X : ChartData δ) (h0 : X.B.neg ∪ X.B.pos = ∅) : HasPieceMaps ρ X (K := Unit) (fun _ => X.toFam) fun _ y s => y = s := fun _ _ _ _ G τ₀ _ =>
  Eventually.of_forall fun σ => ⟨.refl ρ X h0 (fun b z q => G b z q + σ) τ₀⟩

end SFT.Perturbation
