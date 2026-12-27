import SFT.Perturbation.DecompositionOneChart
import SFT.Perturbation.ChangeContinuous

/-!
# One chart at `p` is sufficient for the continuous decompositions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7.

* `Change.toFamChange`: the transition from a chart `X`, as a transition from the family of `X`.
* **`nearDecompositionCont_of_chart`**: the statement `NearDecompositionContAt` for one chart at `p` gives `NearDecompositionCont`. For another chart `X` with transition `f` and isomorphisms `Ψ_x : Ψ(x) ≅ Ψ₁(f(x))` the maps are `Ψ_x⁻¹ ∘ T_{f(x)}`; they are continuous by `Change.eventually_surfCont`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Decomposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The transition from a chart `X`, as a transition from the family of `X`. -/
def Change.toFamChange {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀) : FamChange X.toFam X' hp' Φ₀ :=
  ⟨C.Θ, C.smooth_Θ, C.Θ_emb, C.S, C.D, C.start, C.M, C.T, C.O, C.f, C.tr⟩

variable [CompactSpace Q] [HasProperEmbedding E Q] {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {X₁ : ChartData δ}

/-- **One chart at `p` is sufficient** for the decompositions near `p` which depend continuously on the point of the chart. -/
theorem nearDecompositionCont_of_chart {ρ : EndStraightening H} {Φ₁ : Building.Iso p (X₁.glued X₁.center X₁.center_mem)} (h : NearDecompositionContAt ρ Φ₁ db) : NearDecompositionCont ρ p db := by
  classical
  intro X Xb Φ Φb _ hXb
  obtain ⟨C⟩ := Change.nonempty X₁.center_mem (Φ.symm.trans Φ₁)
  filter_upwards [h Xb Φb hXb] with σ h1 U hU 𝒩
  obtain ⟨𝒩₁, h2⟩ := exists_movedTest_symm (db := db) Φ Φ₁ Φb C.toFamChange 𝒩
  filter_upwards [h1 U hU 𝒩₁] with L ⟨𝒜, T, h3, h4⟩
  obtain ⟨s₀, -⟩ := X.hB.nontrivial _ le_rfl
  -- the isomorphisms over `f`, and the maps
  let Q₀ : X.Sp 0 → Prop := fun x => ∃ (hp : x ∈ X.O) (hq : C.f x ∈ X₁.O) (Ψ : Building.Iso (X.glued x hp) (X₁.glued (C.f x) hq)), C.Over hp hq Ψ
  let T' : ∀ (x : X.Sp 0) (b), (NodedSurface.sigma (Xb b).Y).S → (surf X x).S := fun x b y => if hx : Q₀ x then hx.choose_spec.choose_spec.choose.φ.symm.φ (T (C.f x) b y) else X.pr x s₀
  have hT' : ∀ x, x ∈ X.O → Q₀ x → ∀ hp : x ∈ X.O, ∃ (hq : C.f x ∈ X₁.O) (Ψ : Building.Iso (X.glued x hp) (X₁.glued (C.f x) hq)), C.Over hp hq Ψ ∧ ∀ b y, T' x b y = Ψ.φ.symm.φ (T (C.f x) b y) := fun x _ hx _ =>
    ⟨hx.choose_spec.choose, hx.choose_spec.choose_spec.choose, hx.choose_spec.choose_spec.choose_spec, fun b y => dif_pos hx⟩
  have hO : ∀ᶠ x in 𝓝 X.center, x ∈ X.O → Q₀ x := C.eventually_iso.mono fun x hx hp => ⟨hp, (hx hp).2.2⟩
  refine ⟨𝒜, T', ?_, ?_⟩
  · filter_upwards [hO, h2, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually h3)] with x k1 k2 k3 hx
    obtain ⟨hq₁, F, hF, hT⟩ := hT' x hx (k1 hx) hx
    obtain ⟨hx', -⟩ := mem_toFam hx
    obtain ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, a3, a4⟩ := k3 hx hq₁
    exact ⟨α, Ψ₀.trans F.symm, q, hq, β, Ψ, a1, D, a2, k2 hx hx' hq₁ F hF D Ψ₀ Ψ a3, fun b z hz => ⟨(a4 b z hz).1, fun hA y hy hy1 => (congrArg F.φ.symm.φ ((a4 b z hz).2 hA y hy hy1)).trans (hT b y).symm⟩⟩
  · filter_upwards [C.eventually_surfCont, eventually_eventually_nhds.2 hO, C.eventually_iso, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually h4)] with x₀ k1 k2 k3 k4 hx₀ b z hz hA y hy hy1 hyz
    refine k1 hx₀ (fun x => T x b) (fun x => T' x b) y (k4 hx₀ (k3 hx₀).2.2.choose b z hz hA y hy hy1 hyz) ?_
    filter_upwards [(continuous_fst.tendsto (x₀, y)).eventually k2] with w hw hp
    obtain ⟨hq₁, F, hF, hT⟩ := hT' w.1 hp (hw hp) hp
    exact ⟨hq₁, F, hF, (congrArg F.φ.φ (hT b w.2)).trans (F.φ.φ_symm_apply _)⟩

end SFT.Perturbation
