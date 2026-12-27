import SFT.Perturbation.CoherentDiscsCompose
import SFT.Perturbation.InductionGoodAt
import SFT.Perturbation.InductionCompose

/-!
# The composition of two decompositions near the identity, at one point

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, D1.7.

Let `α` be decomposed at the depth `L'` into pieces `y_c`, and let the `y_c` be decomposed at the depth `L` into pieces with charts `X_{κ(c,b')}`, where `κ` is a bijection onto the pieces of `p`. **`exists_composed_near`**: with constants at the ends as in `Decomposition.exists_composed`, and with tests which fit together, the composition is an exact decomposition of `α`, near the identity of `p`, with the same values.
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

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {db : p.floorPieces → DiscFam δ} {Λb : p.floorPieces → FormSpace δ → ℚ≥0}
  {C : Type} [Fintype C] {y₀ : C → Building H 3 (δ.δ 0).δ} [∀ c, (y₀ c).Partition] (κ : (Σ c, (y₀ c).floorPieces) ≃ p.floorPieces) {A : C → ChartData δ} {Φc : ∀ c, Building.Iso (y₀ c) ((A c).glued (A c).center (A c).center_mem)}
  {Ψp : ∀ c b', Building.Iso ((y₀ c).piece b') ((Xb (κ ⟨c, b'⟩)).glued (Xb (κ ⟨c, b'⟩)).center (Xb (κ ⟨c, b'⟩)).center_mem)}

/-- **The composition at one point.** `q = Ψ(r)`, `r ∈ Z`, is isomorphic to the member `x` of `X`, and its pieces, members `r_c` of `Z_c`, to the members `s_c` of the charts `A_c`, which have good decompositions. The composition carries the same fields of discs as the outer decomposition. -/
theorem exists_composed_near {d : C → DiscFam δ} {Λ' : C → FormSpace δ → ℚ≥0} {σ L : ℝ} (hL : 0 < L) {U : ∀ b, Set ((Xb b).Sp 0)} {𝒩 : PieceTest Φ Φb} {𝒩₁ : ∀ c, PieceTest (Xb := fun b' => Xb (κ ⟨c, b'⟩)) (Φc c) (Ψp c)}
    {𝒜 : ∀ c, Set (Σ b' : (y₀ c).floorPieces, (NodedSurface.sigma (Xb (κ ⟨c, b'⟩)).Y).S)} {T : ∀ c, ∀ (x : (A c).Sp 0) (b' : (y₀ c).floorPieces), (NodedSurface.sigma (Xb (κ ⟨c, b'⟩)).Y).S → (surf (A c) x).S}
    {s : ∀ c, (A c).Sp 0} (hs : ∀ c, s c ∈ (A c).O) (hpl : ∀ c, ((A c).glued (s c) (hs c)).IsPlain)
    (hG : ∀ c, GoodAt (Xb := fun b' => Xb (κ ⟨c, b'⟩)) (Φc c) (Ψp c) (fun b' => db (κ ⟨c, b'⟩)) (fun b' => Λb (κ ⟨c, b'⟩)) (Λ' c) (d c) σ (fun b' => U (κ ⟨c, b'⟩)) (𝒩₁ c) L (𝒜 c) (T c) (s c))
    {x : X.Sp 0} (hx : x ∈ X.O) {Z : ChartData δ} {r : Z.Sp 0} (hr : r ∈ Z.O) (F : Building.Iso (Z.glued r hr) (X.glued x hx)) {Zc : C → ChartData δ} {rc : ∀ c, (Zc c).Sp 0} (hrc : ∀ c, rc c ∈ (Zc c).O)
    (Fc : ∀ c, Building.Iso ((Zc c).glued (rc c) (hrc c)) ((A c).glued (s c) (hs c))) {σ' L' : ℝ} (hLL : L + 2 ≤ L')
    {α : Building H 3 (δ.δ 0).δ} (Ψ₀ : Building.Iso α (Z.glued r hr)) {y : C → Building H 3 (δ.δ 0).δ} (Ψ : ∀ c, Building.Iso (y c) ((Zc c).glued (rc c) (hrc c))) {D' : Decomposition stdRho L' d y α}
    (hD' : D'.IsExact fun c => pullDiscs (Ψ c) (normDiscs (Zc c) (d c) σ' (rc c) (hrc c)))
    {W : C → Set (Building H 3 (δ.δ 0).δ)} (hd : ∀ c, IsDiscField (W c) (d c)) (hW : ∀ c, (A c).glued (s c) (hs c) ∈ W c)
    -- the constants at the ends
    (hconst : ∀ c (e : chartEnds fun b' => Xb (κ ⟨c, b'⟩)), e.1 ∉ 𝒜 c → ∀ G : DecAt (A c) (fun b' => Xb (κ ⟨c, b'⟩)) (fun b' => db (κ ⟨c, b'⟩)) σ L (𝒜 c) (T c) (s c) (hs c), G.D.CarriesDiscs (d c) →
      ∀ w : ((Zc c).glued (rc c) (hrc c)).dom.S, w = (Fc c).φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ (endAt G.Ψ e))) → ∀ h' ∈ normDiscs (Zc c) (d c) σ' (rc c) (hrc c) w,
        ∃ k : ℂ, 1 ≤ ‖k‖ ∧ ‖k‖ ≤ Real.exp (2 * Real.pi * (L' - L)) ∧ ∀ᶠ v in 𝓝 (endAt G.Ψ e).2, h'.1 ((Fc c).φ.symm.φ (G.Ψ₀.φ.φ (G.D.Θ ⟨e.1.1, v⟩))) = k * G.D.φ (endAt G.Ψ e) v)
    -- the tests
    (htest : ∀ c b' j, ∀ z ∈ 𝒩.C (κ ⟨c, b'⟩) j, ∃ j₁, z ∈ (𝒩₁ c).C b' j₁ ∧ ∀ t ∈ (𝒩₁ c).V b' j₁, ∃ s₁ ∈ 𝒩.V (κ ⟨c, b'⟩) j, F.φ.φ (Ψ₀.φ.φ (D'.Θ ⟨c, (Ψ c).φ.symm.φ ((Fc c).φ.symm.φ ((A c).pr (s c) t))⟩)) = X.pr x s₁) :
    ∃ (q' : ∀ b, (Xb b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (D'' : Decomposition stdRho L db β' α), (∀ b, q' b ∈ U b) ∧
      D''.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) ∧ D''.IsNearId Φ Φb 𝒩 (Ψ₀.trans F) Ψ' ∧ (∀ d₀ : DiscFam δ, D''.CarriesDiscs d₀ ↔ D'.CarriesDiscs d₀) ∧ ∀ e v, D'.IsCollarValue Λ' e v → D''.IsCollarValue Λb e v := by
  choose G g1 g2 g3 g4 g5 using fun c => hG c (hs c)
  let g : ∀ c, Building.Iso (G c).α (y c) := fun c => ((G c).Ψ₀.trans (Fc c).symm).trans (Ψ c).symm
  have hgv : ∀ c u, (Ψ c).φ.φ ((g c).φ.φ u) = (Fc c).φ.symm.φ ((G c).Ψ₀.φ.φ u) := fun c u => (Ψ c).φ.φ_symm_apply _
  obtain ⟨D₁, a1, a2, -, -, -, a4, a3⟩ := Decomposition.exists_composed_discs (D := fun c => (G c).D) (Λ' := Λ') (Λ := fun c b' => Λb (κ ⟨c, b'⟩)) hL hLL hD' (fun c => (G c).exact) (fun c => (hpl c).iso (G c).Ψ₀.symm) g (fun c e he heA => by
      obtain ⟨e, rfl⟩ := exists_endAt (G c).Ψ he
      have he' : e.1 ∉ 𝒜 c := fun h => heA (((G c).mem_iff e).2 h)
      have k1 := (G c).mem_free (hpl c) e he'
      have k2 : (g c).φ.φ ((G c).D.Θ (endAt (G c).Ψ e)) ∈ (y c).data.neg ∪ (y c).data.pos := by
        rw [← (Ψ c).mem_free, hgv, ← (Fc c).mem_free, (Fc c).φ.φ_symm_apply]; exact k1
      obtain ⟨h1, h', h2, h3⟩ := hD'.coord ⟨c, (g c).φ.φ ((G c).D.Θ (endAt (G c).Ψ e))⟩ k2
      obtain ⟨k, k3, k4, k5⟩ := hconst c e he' (G c) (g3 c) _ (hgv c _) h' h2
      refine ⟨k, k3, k4, ?_⟩
      have k6 : Tendsto (fun v => (g c).φ.φ ((G c).D.Θ ⟨e.1.1, v⟩)) (𝓝 (endAt (G c).Ψ e).2) (𝓝 ((g c).φ.φ ((G c).D.Θ (endAt (G c).Ψ e)))) := by
        have k7 := (G c).D.isLocalHolIso_dom (endPt_zero (G c).Ψ e ▸ (G c).endPt_dom e he' (by rw [norm_zero]; exact one_pos))
        exact ((g c).φ.φ.continuous.tendsto _).comp k7.mdifferentiableAt.continuousAt
      filter_upwards [k5, k6.eventually h3] with v k5 h3
      exact (h3.trans (congrArg h'.1 (hgv c _))).trans k5) g4
  obtain ⟨q', hq', β', Ψ', D₂, b1, b2, b3, b5, b4⟩ := Decomposition.exists_renamed_ends κ (Xb := Xb) (db := db) (fun k => (G k.1).Ψ k.2) (D := D₁) a1
  refine ⟨q', hq', β', Ψ', D₂, b2 U fun k => g1 k.1 k.2, b1, fun b j z hz => ?_, fun d₀ => (b5 d₀).trans (a4 W (fun c => (hd c).natural) (fun c => (hd c).invariant _ _ ⟨(G c).Ψ₀.symm⟩ (hW c)) g3 d₀), fun e v h => b4 Λb e v (a3 e v h)⟩
  refine b3 (fun b _ z u _ => ∀ j, z ∈ 𝒩.C b j → ∃ s₁ ∈ 𝒩.V b j, F.φ.φ (Ψ₀.φ.φ u) = X.pr x s₁) ?_ b z j hz
  rintro ⟨c, b'⟩ z j hz
  obtain ⟨j₁, h1, h2⟩ := htest c b' j z hz
  obtain ⟨t, h3, h4⟩ := g2 c b' j₁ z h1
  obtain ⟨s₁, h5, h6⟩ := h2 t h3
  refine ⟨s₁, h5, ?_⟩
  rw [← h6, ← h4]
  exact congrArg (fun u => F.φ.φ (Ψ₀.φ.φ u)) (a2 c b' _ (g5 c b' j₁ z h1))

end SFT
