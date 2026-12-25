import SFT.Building.TransitionIso
import SFT.Building.TransitionFrame

/-!
# The transition between two charts: the isomorphisms of the glued surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; blueprint for the stable buildings, 12.1. The isomorphisms are those of HWZ, *Applications of
Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

* **`MovedPoints.exists_surfIso`**: the isomorphism of the domains of `Ψ(p)` and `Ψ'(p')` given by `φ_p`, for every `p'` whose parameters `(ã', v')` are those of the transition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP)

/-- `φ_p` and `φ_p⁻¹` are inverse to each other. -/
theorem φ_inv {p : (𝓕.PSp N hB) 0} (hp : p ∈ M.U) (c : I) (ζ) : (D.g c).φ (D.tau K' (p, M.x p) c) ((D.g c).inv (D.tau K' (p, M.x p) c) ζ) = ζ :=
  (PtGerm.inv_apply (D.g c) (M.germ p hp _ (M.mem_V p hp) c)).2 ζ

/-- **The isomorphism `φ_p` of the glued surfaces**, for a parameter `p'` with `(ã', v')(p') = (ã', v')(p)`: it maps `[y]` to `[q]` if and only if `φ_p⁻¹[q] = [y]`, and it preserves the punctures
and marked points. -/
theorem exists_surfIso {p : (𝓕.PSp N hB) 0} (hp : p ∈ M.U) {p' : (𝓕'.PSp N' hB') 0} (hg' : GlueReg p'.1) (hO' : ∀ c, 𝓕'.famPar p' c ∈ (𝓕'.T.F c).O) (hpar : 𝓕'.parO p' = M.par p) :
    ∃ φ : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).Iso (MultiDisks.glued 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p')),
      (∀ c y q, φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, q⟩ ↔
        (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y) ∧
      (∀ c y c' q, φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨c', q⟩ → c' = D.e c) ∧
      ∀ l, l ≠ PointLabel.extra → φ.φ '' (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) '' multiMarks (markedPieces B P) l) =
        MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') '' multiMarks (markedPieces B' P') l := by
  obtain ⟨e, he⟩ := exists_memberIso (M.glue p hp) (M.param p hp)
  have key : ∀ o, 𝓕'.parO p' = o → ∃ e' : (MultiDisks.glued 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p')).Iso (multi (𝓕'.T.member o)),
      ∀ c y, e'.φ (MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨c, y⟩) = 𝓕'.T.pr o c y := by
    rintro _ rfl; exact exists_memberIso hg' hO'
  obtain ⟨e', he'⟩ := key _ hpar
  obtain ⟨Φ, hΦ, hΦm, -⟩ := M.exists_iso hp
  let φ := (e.trans Φ).trans e'.symm
  have h1 : ∀ z w, φ.φ z = w ↔ Φ.φ (e.φ z) = e'.φ w := fun z w =>
    ⟨fun h => ((congrArg e'.φ h).symm.trans (e'.φ.apply_symm_apply _)).symm, fun h => (congrArg e'.φ.symm h).trans (e'.φ.symm_apply_apply _)⟩
  have h2 : ∀ c y q, (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y →
      Φ.φ (𝓕.T.pr (𝓕.parO p) c y) = 𝓕'.T.pr (M.par p) (D.e c) q := fun c y q h =>
    hΦ c _ q ((congrArg _ h).symm.trans (M.φ_inv hp c _))
  have h3 : ∀ c y c' q, Φ.φ (𝓕.T.pr (𝓕.parO p) c y) = 𝓕'.T.pr (M.par p) c' q → c' = D.e c ∧ ∀ q', (c' : I') = D.e c → HEq q q' → 
      (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q') = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y := fun c y c' q h => by
    obtain ⟨c₁, rfl⟩ := D.e.surjective c'
    obtain ⟨y₁, -, hy₁⟩ := GluingRel.exists_rep (G := (𝓕.S.G c₁).𝒟.plumb _) ((D.g c₁).inv (D.tau K' (p, M.x p) c₁) (M.tgtPr p c₁ q))
    have h4 := Φ.φ.injective (h.trans (h2 c₁ y₁ q hy₁.symm).symm)
    obtain rfl : c = c₁ := congrArg Sigma.fst h4
    refine ⟨rfl, fun q' _ hq => ?_⟩
    obtain rfl := eq_of_heq hq
    exact hy₁.symm.trans (sigma_mk_injective h4).symm
  refine ⟨φ, fun c y q => ?_, fun c y c' q h => ?_, fun l hl => ?_⟩
  · rw [h1, he, he']
    exact ⟨fun h => (h3 c y _ q h).2 q rfl HEq.rfl, h2 c y q⟩
  · rw [h1, he, he'] at h
    exact (h3 c y c' q h).1
  · have m1 : e.φ '' (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) '' multiMarks (markedPieces B P) l) = multiMarks (𝓕.T.member (𝓕.parO p)) l :=
      (image_image _ _ _).trans ((image_congr fun z _ => he z.1 z.2).trans (𝓕.T.multiMarks_member (𝓕.parO p) l).symm)
    have m2 : e'.φ '' (MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') '' multiMarks (markedPieces B' P') l) = multiMarks (𝓕'.T.member (M.par p)) l :=
      (image_image _ _ _).trans ((image_congr fun z _ => he' z.1 z.2).trans (𝓕'.T.multiMarks_member (M.par p) l).symm)
    refine e'.φ.injective.image_injective (Eq.trans ?_ m2.symm)
    refine Eq.trans ?_ ((congrArg (Φ.φ '' ·) m1).trans (hΦm l hl))
    refine (image_image _ _ _).trans (Eq.trans ?_ (image_image _ _ _).symm)
    exact image_congr fun z _ => ((h1 z _).1 rfl).symm

end MovedPoints

end BuildingFamily

end SFT
