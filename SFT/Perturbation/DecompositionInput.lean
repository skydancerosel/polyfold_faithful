import SFT.Perturbation.DecompositionChart
import SFT.Perturbation.PieceMapCont
import SFT.Building.StraightenSplitNear
import SFT.Building.StraightenSplitCylData
import SFT.Building.FacesArea

/-!
# The pieces of the building at the centre of a chart, with their families

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* **`PieceInput X K`**: buildings `C_b` without interfaces, embedded in the building `B` of the chart `X` with disjoint images which cover everything except the trivial cylinders, with families `𝓕'_b` which have the discs of the chart, and with linear maps `λ_b` of the deformations, such that the embeddings are holomorphic from `j'(λ_b v)` to `j(v)`. These are the data of `ChartData.exists_restriction`.
  On the trivial cylinders `j(v) = j` near `v = 0`, and the coordinates of the chart at their punctures are linear in the coordinate of the cylinder.
* `PieceInput.fam`: the families `A_b`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **The pieces of the building of a chart, with families which are restrictions of the family of the chart.** -/
structure PieceInput (X : ChartData δ) (K : Type) where
  I' : K → Type
  fin : ∀ b, Fintype (I' b)
  Y' : ∀ b, I' b → NodalSurface 0
  C : ∀ b, BuildingData H (NodedSurface.sigma (Y' b))
  hC : ∀ b, (C b).IsBuilding 3 (δ.δ 0).δ
  e : ∀ b, (NodedSurface.sigma (Y' b)).S → (NodedSurface.sigma X.Y).S
  hR : ∀ b, (C b).IsRestr X.B (e b)
  hI : ∀ b, IsEmpty (IfacePair (C b))
  P' : ∀ b, Set (NodedSurface.sigma (Y' b)).S
  F' : ∀ b, Set (NodedSurface.sigma (Y' b)).S
  𝓕' : ∀ b, BuildingFamily (C b) (P' b) (F' b)
  hD : ∀ b, DiscRestr (𝓕' b).𝔅 X.𝓕.𝔅 (e b)
  L' : ∀ b, BaseLoops (C b) X.N
  hL : ∀ b, LoopRestr (L' b) X.L (e b)
  v₁ : ∀ b, (ZSp δ (hC b) X.N) 0
  h₁ : ∀ b, IsCenter (𝓕' b).𝔅 (L' b) (v₁ b)
  β' : K → ℝ → ℝ
  hβ' : ∀ b, IsCutoff (β' b)
  lam : ∀ b, X.𝓕.DefPar →L[ℝ] (𝓕' b).DefPar
  /-- the embeddings are holomorphic for the deformed structures -/
  hol : ∀ᶠ v in 𝓝 (0 : X.𝓕.DefPar), ∀ b y, Intertwines (sigmaACS fun c' => ((𝓕' b).S.G c').𝔡.j (lam b v c')) (sigmaACS fun c => (X.𝓕.S.G c).𝔡.j (v c)) (e b) y
  cover : ∀ x, ¬ X.B.IsTrivialCyl x → x ∈ ⋃ b, range (e b)
  not_cyl : ∀ b y, ¬ X.B.IsTrivialCyl (e b y)
  inj : Injective fun x : Σ b, (NodedSurface.sigma (Y' b)).S => e x.1 x.2
  /-- near the centre the parts of the glued buildings have the areas of the parts of `B` -/
  area : X.AreaNear
  /-- the coordinates at the punctures of the trivial cylinders are linear in the coordinate of the cylinder -/
  lin : LinearCyls X.𝓕.𝔅
  /-- the trivial cylinders are not deformed -/
  jcyl : ∀ᶠ v in 𝓝 (0 : X.𝓕.DefPar), ∀ x, X.B.IsTrivialCyl x → (sigmaACS fun c => (X.𝓕.S.G c).𝔡.j (v c)).J x = (NodedSurface.sigma X.Y).j.J x
  /-- every piece lies on one floor -/
  floor : ∀ b y y', X.B.floor (e b y) = X.B.floor (e b y')
  /-- near the centres the glued data of the pieces are buildings, if the glued maps have values in `ℝ × Q`; for small discs this is `exists_isBuilding_values` -/
  good : ∀ b, ∀ᶠ p in 𝓝 ((𝓕' b).pZero X.N (hC b) (v₁ b)), (∀ m, 0 ≤ p.1.1 m) →
    (∀ q ∈ MultiDisks.dom (𝓕' b).𝔅.𝒟 (gluePar p.1), q ∉ (C b).punct → (glueAt (β' b) (𝓕' b).𝔅 (L' b) ((𝓕' b).agrees_parO p) p.1 q).2 ∈ range (L' b).emb) →
      (glueBuilding (β' b) (𝓕' b).𝔅 (L' b) ((𝓕' b).agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ

attribute [instance] PieceInput.fin PieceInput.hI

/-- **The families `A_b` of the pieces.** -/
abbrev PieceInput.fam {X : ChartData δ} {K : Type} (𝔛 : PieceInput X K) (b : K) : CenterFam δ := pieceFam (𝔛.hC b) (𝔛.L' b) (𝔛.𝓕' b) (𝔛.h₁ b) (𝔛.hβ' b)

end SFT.Perturbation
