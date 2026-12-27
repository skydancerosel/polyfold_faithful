import SFT.Perturbation.FamilyTransition
import SFT.Perturbation.JoinedFamily
import SFT.Perturbation.DiscFieldForm
import SFT.Building.Fullness
import SFT.Building.TransitionPunctures

/-!
# The pieces of a chart as members of another family

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 2.

Let `X` be a chart and let `𝓕'` be another family of the marked surface of its centre. The surface of `Ψ(q)`, `q` near the centre, is the member `μ(ã(q), v(q))` of `𝓕'`; `μ` is smooth and has a smooth left inverse, and the coordinates at the free punctures change by a holomorphic
family. This is `exists_familyTransition_inv` for all components together.

* `PieceTransition`: these data; `exists_pieceTransition`: they exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- A parameter in the domain of the family. -/
def parIn (X : ChartData δ) (o : ParOf X) (ho : ∀ c, o c ∈ (X.𝓕.T.F c).O) : X.𝓕.T.Par := fun c => ⟨o c, ho c⟩

/-- The parameter `(μ_c(o_c))_c`. -/
def parMap {X : ChartData δ} {P' F' : Set (NodedSurface.sigma X.Y).S} {𝓕' : BuildingFamily X.B P' F'} (μ : ∀ c, (X.𝓕.S.G c).Param → (𝓕'.T.F c).O) (o : ParOf X) : 𝓕'.T.Par := fun c => μ c (o c)

/-- **The transition from the family of the chart `X` to the family `𝓕'`**, for all components. If `T_c`, `V` is a test in the surface of the centre, then for small parameters the isomorphisms can be chosen such that they carry `[U_p]` into `[V_p]` for `p ∈ T_c`, for suitable neighbourhoods `U_p` of `p`. -/
structure PieceTransition (X : ChartData δ) {P' F' : Set (NodedSurface.sigma X.Y).S} (𝓕' : BuildingFamily X.B P' F') where
  μ : ∀ c, (X.𝓕.S.G c).Param → (𝓕'.T.F c).O
  μ_zero : ∀ c, (μ c 0).1 = 0
  smooth_μ : ∀ c, ∀ᶠ o in 𝓝 (0 : (X.𝓕.S.G c).Param), ContDiffAt ℝ ∞ (fun o => (μ c o).1) o
  κ : ∀ c, (𝓕'.S.G c).Param → (X.𝓕.S.G c).Param
  smooth_κ : ∀ c, ContDiffAt ℝ ∞ (κ c) 0
  left : ∀ c, ∀ᶠ o in 𝓝 (0 : (X.𝓕.S.G c).Param), κ c (μ c o).1 = o
  /-- the changes of the coordinates at the free punctures: `ζ_X = f(o, ζ)` -/
  f : ∀ z : X.Srf.S, (X.𝓕.S.G z.1).Param × ℂ → ℂ
  hol : ∀ z ∈ X.B.neg ∪ X.B.pos, IsHolFam (f z) 0 ∧ (∀ᶠ o in 𝓝 (0 : (X.𝓕.S.G z.1).Param), f z (o, 0) = 0) ∧ deriv (fun ζ => f z (0, ζ)) 0 ≠ 0
  iso : ∀ (T : ∀ c, Finset (X.Y c).S) (V : ∀ c, (X.Y c).S → Set (X.Y c).S), (∀ c, ∀ p ∈ T c, p ∉ nodalPts (X.Y c) ∧ V c p ∈ 𝓝 p) → ∃ U : ∀ c, (X.Y c).S → Set (X.Y c).S, (∀ c, ∀ p ∈ T c, U c p ∈ 𝓝 p) ∧
    ∀ᶠ o in 𝓝 (0 : ParOf X), ∀ ho : ∀ c, o c ∈ (X.𝓕.T.F c).O, ∃ Φ : MultiIso (X.𝓕.T.member (parIn X o ho)) (𝓕'.T.member (parMap μ o)),
    (∀ c y, ∃ y', Φ.1.φ (X.𝓕.T.pr (parIn X o ho) c y) = ⟨c, y'⟩) ∧
    (∀ c, ∀ p ∈ T c, ∀ z ∈ U c p, ∃ q ∈ V c p, Φ.1.φ (X.𝓕.T.pr (parIn X o ho) c z) = 𝓕'.T.pr (parMap μ o) c q) ∧
    ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), ∀ᶠ ζ in 𝓝 (0 : ℂ), ∃ y y', (X.𝓕.𝔅.free z hz).symm (f z (o z.1, ζ)) = ⟨z.1, y⟩ ∧ (𝓕'.𝔅.free z hz).symm ζ = ⟨z.1, y'⟩ ∧
      Φ.1.φ (X.𝓕.T.pr (parIn X o ho) z.1 y) = 𝓕'.T.pr (parMap μ o) z.1 y'

/-- **The transition exists**, for a family with the same additional points. -/
theorem exists_pieceTransition [CompactSpace Q] (X : ChartData δ) {P' F' : Set (NodedSurface.sigma X.Y).S} (hP : P' = X.P) (𝓕' : BuildingFamily X.B P' F') : Nonempty (PieceTransition X 𝓕') := by
  classical
  subst hP
  have hfin : X.P.Finite := by rw [← X.pts_eq]; exact X.K.pts.finite_toSet
  have hPs : Disjoint X.P X.B.special := X.pts_disjoint
  have hmark : ∀ {z : X.Srf.S}, z ∈ X.B.neg ∪ X.B.pos → z.2 ∈ (markedPieces X.B X.P z.1).marks := fun {z} hz => mem_marks_markedPieces.2 (Or.inl (hz.elim (fun h => Or.inl (Or.inl h)) Or.inr))
  -- the coordinates on the components
  have hch : ∀ {F₀ : Set X.Srf.S} (𝓖 : BuildingFamily X.B X.P F₀) (c) (i : (markedPieces X.B X.P c).marks), (⟨c, i.1⟩ : X.Srf.S) ∈ X.B.neg ∪ X.B.pos → i.1 ∉ (𝓖.S.G c).𝒟.union ∧ P1soHolChart (X.Y c) (pieceChart c (𝓖.𝔅.chart ⟨c, i.1⟩)) ∧
      i.1 ∈ (pieceChart c (𝓖.𝔅.chart ⟨c, i.1⟩)).source ∧ pieceChart c (𝓖.𝔅.chart ⟨c, i.1⟩) i.1 = 0 ∧ ∀ᶠ p in 𝓝 i.1, ∀ v ∈ (𝓖.S.G c).𝔡.V, ((𝓖.S.G c).𝔡.j v).J p = (X.Y c).j.J p := fun 𝓖 c i hz => by
    rw [BuildingDisks.chart_free hz]
    have h := 𝓖.𝔅.free_hol _ hz
    exact ⟨𝓖.free_notMem_union hz ⟨0, mem_closedBall_self zero_le_one, by rw [← h.2.1]; exact (𝓖.𝔅.free _ hz).left_inv h.1⟩, pieceChart_isHolChart h, (pieceChart_source c _ _).2 h.1, h.2.1, 𝓖.free_agrees_near hz⟩
  choose μ f κ h2 h3 h4 h5 h6 h7 using fun c => by
    have hα := admissible_markedPieces X.hB hfin hPs c
    have : Finite (markedPieces X.B X.P c).marks := hα.finite
    exact exists_familyTransition_inv (F := X.𝓕.T.F c) (F' := 𝓕'.T.F c) (X.𝓕.T.isUniformizing c) (𝓕'.T.isUniformizing c) (isStable_markedPieces X.hB hfin hPs X.stable c)
      (φ := fun i => pieceChart c (X.𝓕.𝔅.chart ⟨c, i.1⟩)) (ψ := fun i => pieceChart c (𝓕'.𝔅.chart ⟨c, i.1⟩)) (M := {i | (⟨c, i.1⟩ : X.Srf.S) ∈ X.B.neg ∪ X.B.pos}) (hch X.𝓕 c) (fun i hi => (hch 𝓕' c i hi).2)
  let g : ∀ z : X.Srf.S, (X.𝓕.S.G z.1).Param × ℂ → ℂ := fun z => if hz : z ∈ X.B.neg ∪ X.B.pos then f z.1 ⟨z.2, hmark hz⟩ else fun _ => 0
  have hg : ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), g z = f z.1 ⟨z.2, hmark hz⟩ := fun z hz => dif_pos hz
  have hhol : ∀ z ∈ X.B.neg ∪ X.B.pos, IsHolFam (g z) 0 ∧ (∀ᶠ o in 𝓝 (0 : (X.𝓕.S.G z.1).Param), g z (o, 0) = 0) ∧ deriv (fun ζ => g z (0, ζ)) 0 ≠ 0 := fun z hz => by
    rw [hg z hz]
    obtain ⟨a1, a2, a3, a4⟩ := h6 z.1 ⟨z.2, hmark hz⟩ hz
    exact ⟨⟨a1, a2⟩, a3, a4⟩
  have ht : ∀ c, Tendsto (fun o : ParOf X => o c) (𝓝 0) (𝓝 0) := fun c => (continuous_apply c).tendsto (0 : ParOf X)
  have hlim : ∀ᶠ o in 𝓝 (0 : ParOf X), ∀ z ∈ X.B.neg ∪ X.B.pos, Tendsto (fun ζ => g z (o z.1, ζ)) (𝓝 0) (𝓝 0) := (X.hB.finite_neg.union X.hB.finite_pos).eventually_all.2 fun z hz => by
    obtain ⟨b1, b2, -⟩ := hhol z hz
    filter_upwards [(ht z.1).eventually ((eventually_slices b1.smooth).mono fun _ h => h.self_of_nhds), (ht z.1).eventually b2] with o c1 c2
    have c3 := (c1.continuousAt.comp (f := fun ζ : ℂ => (o z.1, ζ)) (x := 0) (by fun_prop)).tendsto
    rwa [comp_apply, c2] at c3
  refine ⟨⟨μ, h2, h3, κ, h4, h5, g, hhol, fun T V hT => ?_⟩⟩
  choose U h1 h7 using fun c => h7 c (T c) (V c) (hT c)
  refine ⟨U, h1, ?_⟩
  filter_upwards [eventually_all.2 fun c => (ht c).eventually (h7 c), hlim] with o ho' hl ho
  choose Φ g1 g2 using fun c => ho' c (ho c)
  refine ⟨MultiIso.ofPieces (Equiv.refl _) Φ, fun c y => ⟨_, rfl⟩, fun c p hp z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨q, hq, h⟩ := g1 c p hp z hz
    exact ⟨q, hq, congrArg (Sigma.mk c) h⟩
  · have h8 := g2 z.1 ⟨z.2, hmark hz⟩ hz
    filter_upwards [h8, (hl z hz) (closedBall_mem_nhds (0 : ℂ) one_pos), closedBall_mem_nhds (0 : ℂ) one_pos] with ζ k1 k2 k3
    have e1 := (pieceChart_free_symm X.𝓕.𝔅 (c := z.1) (p := z.2) hz k2).2
    have e2 := (pieceChart_free_symm 𝓕'.𝔅 (c := z.1) (p := z.2) hz k3).2
    refine ⟨_, _, e1.symm, e2.symm, ?_⟩
    rw [hg z hz]
    rw [BuildingDisks.chart_free (z := ⟨z.1, z.2⟩) hz, BuildingDisks.chart_free (z := ⟨z.1, z.2⟩) hz] at k1
    exact congrArg (Sigma.mk z.1) k1

end SFT
