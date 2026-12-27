import SFT.Perturbation.DecompositionContinuousEnds
import SFT.Perturbation.DecompositionExists

/-!
# The pieces exist, with gluing maps which depend continuously on the member

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 and D1.7.

* **`PieceInput.hasPieceCont`**: for a chart with the data of the pieces (`PieceInput`) the pieces exist for all coordinates at their free punctures, and the gluing maps depend continuously on the member (`HasPieceCont`).
* **`exists_chart_hasPieceCont`**: every building is the centre of such a chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q]

/-- **The pieces exist, and their gluing maps depend continuously on the member**, for charts with the data of the pieces. The paired ends are the ends which are joined to each other by chains of trivial cylinders. -/
theorem PieceInput.hasPieceCont {X : ChartData δ} {K : Type} [Finite K] (𝔛 : PieceInput X K) {R : ∀ b, (NodedSurface.sigma (𝔛.fam b).Y).S → (NodedSurface.sigma X.Y).S → Prop}
    (hR : ∀ b y, y ∉ (𝔛.C b).punct ∪ (NodedSurface.sigma (𝔛.Y' b)).nodalPts → R b y (𝔛.e b y)) : HasPieceCont stdRho X 𝔛.fam R := by
  classical
  intro Λ _ _ _ G τ₀ hG
  obtain ⟨OΛ, D, Γf, Γf', S, 𝒞, Ec, h𝔇, -, -, -, h⟩ := 𝔛.exists_pieceMaps hR hG
  have hrS : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ c, r ≤ (S c).r := eventually_all.2 fun c => (eventually_lt_nhds (S c).r_pos).mono fun _ a => a.le
  filter_upwards [h, Real.tendsto_exp_neg_atTop_nhds_zero.eventually (hrS.and (eventually_lt_nhds 𝒞.ρ₀_pos)), eventually_ge_atTop 0] with σ ⟨M, hM⟩ ⟨h1, h2⟩ h3
  have hρ := Real.exp_pos (-σ)
  have hρ1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨M, fun b => 𝒞.pairedAt S b, fun 𝒩 K₁ hK₁ => ?_⟩
  filter_upwards [hM 𝒩] with L hL
  -- one gluing for every parameter
  let P : ∀ z : Λ × X.Sp 0, (∀ b, (NodedSurface.sigma (𝔛.fam b).Y).S → (surf X z.2).S) → Prop := fun z t =>
    ∀ hp : z.2 ∈ X.O, ∃ (hq : ∀ b, M.Q L b z ∈ (𝔛.fam b).O) (m : ℝ) (φ : ∀ e : Σ b, ((𝔛.fam b).surf (M.Q L b z)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (M.Q L e.1 z)).S ℂ)
      (SG : SurfaceGluing Γf S (Real.exp (-σ)) m z hp (fun b => M.Q L b z) φ), IsRawCharts Γf S (Real.exp (-σ)) z (fun b => M.Q L b z) φ ∧ SG.IsThrough S 𝒞 ∧ (∀ b y, t b y = SG.Θ ⟨b, (𝔛.fam b).pr (M.Q L b z) y⟩) ∧ ∀ d : K → DiscFam δ,
        (∀ b, ∀ y ∈ (𝔛.fam b).B.neg ∪ (𝔛.fam b).B.pos, ∀ h ∈ (𝔛.fam b).readDiscs (fun y p => G b y p + σ) z.1 (M.Q L b z) ((𝔛.fam b).pr (M.Q L b z) y), d b ((𝔛.fam b).glued (M.Q L b z) (hq b)) ((𝔛.fam b).pr (M.Q L b z) y) = DiscAt.mk h) →
        ∃ Dec : Decomposition stdRho L d (fun b => (𝔛.fam b).glued (M.Q L b z) (hq b)) (X.glued z.2 hp), Dec.IsExact (fun b => (𝔛.fam b).readDiscs (fun y p => G b y p + σ) z.1 (M.Q L b z)) ∧
          (∀ b i, ∀ y ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, Dec.Θ ⟨b, (𝔛.fam b).pr (M.Q L b z) y⟩ = X.pr z.2 s) ∧ (∀ b y, Dec.Θ ⟨b, y⟩ = SG.Θ ⟨b, y⟩) ∧ Dec.𝔓 = SG.𝔓
  have hP : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∃ t, P z t := by
    filter_upwards [hL] with z hz
    by_cases hp : z.2 ∈ X.O
    · obtain ⟨hq, m, φ, SG, a1, -, a3, a4⟩ := hz hp
      refine ⟨fun b y => SG.Θ ⟨b, (𝔛.fam b).pr (M.Q L b z) y⟩, fun _ => ⟨hq, m, φ, SG, a1, a3, fun _ _ => rfl, fun d hd => ?_⟩⟩
      obtain ⟨-, Dec, b1, b2, b3, b4, -⟩ := a4 d hd
      exact ⟨Dec, b1, b2, b3, b4⟩
    · exact ⟨fun b y => X.pr z.2 (𝔛.e b y), fun h => absurd h hp⟩
  have hex : ∀ z : Λ × X.Sp 0, ∃ t : ∀ b, (NodedSurface.sigma (𝔛.fam b).Y).S → (surf X z.2).S, (∃ t, P z t) → P z t := fun z => by
    by_cases h : ∃ t, P z t
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun b y => X.pr z.2 (𝔛.e b y), fun h' => absurd h' h⟩
  choose T hT using hex
  refine ⟨T, ?_, ?_⟩
  · filter_upwards [hP] with z hz hp
    obtain ⟨hq, m, φ, SG, a1, a2, a3, a4⟩ := hT z hz hp
    refine ⟨hq, fun d hd => ?_⟩
    obtain ⟨Dec, b1, b2, b3, b4⟩ := a4 d hd
    refine ⟨Dec, b1, b2, fun b y hy => ?_, fun b y _ => (b3 b _).trans (a3 b y).symm⟩
    obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := X.B) (Or.inl (((𝔛.hR b).punct y).2 (mem_punct_of_free hy)))
    rw [b4]
    refine (a2.1 b y hy x hx.symm).trans ?_
    exact ⟨fun h => ⟨x, h, hx.symm⟩, fun ⟨x', h, hx'⟩ => RawEnd.pt_injective X.hB (hx.trans hx') ▸ h⟩
  · filter_upwards [hP.eventually_nhds, PieceInput.eventually_surfCont S h𝔇 𝒞 hρ hρ1 h2.le (fun c => (by linarith [h1 c])) (K₁ := K₁) hK₁] with z₀ a1 a2 hz₀ b y hy hyp
    refine a2 hz₀ T (a1.mono fun z hz hp => ?_) b y hy hyp
    obtain ⟨-, m, φ, SG, c1, c2, c3, -⟩ := hT z hz hp
    exact ⟨m, _, φ, SG, c1, c2, c3⟩

/-- **Every building is the centre of a chart for which the pieces exist, with gluing maps which depend continuously on the member.** -/
theorem exists_chart_hasPieceCont (α : Building H 3 (δ.δ 0).δ) :
    ∃ X : ChartData δ, Nonempty (Building.Iso (bld X.hB) α) ∧ ∃ 𝔛 : PieceInput X (bld X.hB).floorPieces, HasPieceCont stdRho X 𝔛.fam fun b y s => s = 𝔛.e b y := by
  obtain ⟨X, h1, -, ⟨𝔛⟩⟩ := exists_chart_pieceInput α
  exact ⟨X, h1, 𝔛, 𝔛.hasPieceCont fun _ _ _ => rfl⟩

end SFT.Perturbation
