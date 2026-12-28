import SFT.Invariance.CountSigns
import SFT.Invariance.CurveSignLaws
import SFT.Invariance.FloorSigns
import SFT.Invariance.FrameBasePoints
import SFT.Invariance.JoinGerm
import SFT.Orientation.PointOrientation

/-!
# The signs of the orientations at the curves, with the product rule for the signed counts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 18.

* `ConsistentPerturbation.isProductCount_signOf`: the product rule for the signed counts at two rigid curves, for lawful orientations with the gluing relation `IsGluedFloors`. It is proved at one object over the joined building, where a germ of variations exists whose parts are the floors, and it holds at all objects since the signs are natural;
* **`ConsistentPerturbation.exists_countSigns`**: the signs of the orientations `limDeco` are `CountSigns`;
* **`ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self`**: `H H = 0` for these signs.

*Hypothesis on the orientations*: `IsGluedFloors` for all buildings with one floor. It is proved: `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`. The other hypothesis `ModuliCompact δ` is proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean` (`moduliCompact`). The continuity `CentreContinuous` at the buildings with one floor and no nodes holds by `centreContinuous_all`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (hft : R.S.A.B.IsScFredholmSectionTame R.F) {hsec : R.S.A.B.HasScPlusSectionsThrough}

include h hR hft in
/-- **The product rule for the signed counts at two rigid curves**, for lawful orientations with the gluing relation of two floors. -/
theorem isProductCount_signOf (hadd : IndexAdditive R) {o : DecoOrientation hF bp} (ho : IsLawful hsec par o) (hg : IsGluedFloors par (fun _ => True) o) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u)
    (rv : IsRigid R 𝒰 Λ v) (ru : IsRigid R 𝒰 Λ u) (hM : M.dom.Nonempty) (hd : Fits M d d') : IsProductCount Λ Λ Λ par (signOf o) (signOf o) (signOf o) (-1) hv hu M d d' := by
  have hα := (OrientationSigns.isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩
  have hP := h.isCountable hR hF
  let B : CurveSigns R 𝒰 Λ par bp := h.curveBranchSigns hR hft ho
  obtain ⟨N, φ, hφ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hφ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨x, T₀, ⟨f₀⟩⟩ := h.exists_triv hR hF hα.1.1
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, bv, bu, h1, h2, h3⟩ := h.exists_floorGerm hR hF hadd 𝒜 hv hu M hM rv ru (x := x) ((class_bld T₀).trans (buildingClass_eq.2 ⟨f₀.symm⟩))
  obtain ⟨fv, fu, e, eN, eP, key⟩ := branchSum_of_gluedFloors h hR hft hadd o hg hv hu trivial trivial M d d' rv ru hM hd h1 h2 h3
  exact fun {_ _ _} => B.isProductCount_of_join hP hF hv hu M d d' (Or.inr hα)
    (fun f f' => (B.count_eq hP hF (Or.inl rv) (Deco.Along.map f d)).symm.trans (B.count_eq hP hF (Or.inl rv) (Deco.Along.map f' d)))
    (fun f f' => (B.count_eq hP hF (Or.inl ru) (Deco.Along.map f d')).symm.trans (B.count_eq hP hF (Or.inl ru) (Deco.Along.map f' d'))) fv fu h3.iso e eN eP key

variable {hft} (hn : 2 ≤ n) {hb : 𝔉.IsBased bp}

include h in
/-- **The orientations of the solutions give signs with all properties.** If the orientations `limDeco` satisfy the gluing relation of two floors, their signs at the rigid curves and at the boundary points are `CountSigns`. -/
theorem exists_countSigns (hadd : IndexAdditive R) (hg : IsGluedFloors 𝔉.orbPar (fun _ => True) (limDeco hR hX hF hft hsec hn hb)) : ∃ S : CountSigns R 𝒰 Λ 𝔉.orbPar bp, S.sgn = signOf (limDeco hR hX hF hft hsec hn hb) :=
  ⟨{ toBranchSigns := h.curveBranchSigns hR hft (isLawful_limDeco (centreContinuous_all hR hX hF hft hsec hn hb))
     product := fun hv hu M d d' rv ru hM hd => h.isProductCount_signOf hR hft hadd (isLawful_limDeco (centreContinuous_all hR hX hF hft hsec hn hb)) hg hv hu M d d' rv ru hM hd
     stokes := h.isBoundarySumZero_signOf hR hn (centreContinuous_all hR hX hF hft hsec hn hb) }, rfl⟩

end ConsistentPerturbation

/-- **`H H = 0` for the signs of the orientations `limDeco`**, for every consistent perturbation of `∂̄_J̃`. The parity `𝔉.orbPar` is `CZ + n - 3 mod 2`.

The base points are those of the frames `𝔉`. For each `δ` there are frames `𝔉` and decorations `dec` (`exists_orbitFrames_deco`), and each choice of points on the orbits which is the same for all covers of a simple orbit is `𝔉.basePoint` for some `𝔉` (`exists_orbitFrames_basePoint_eq`).

The hypothesis `IsGluedFloors` for the orientations is proved: `isGluedFloors_limDeco` in `SFT/Invariance/HamiltonianTheorem.lean`. The two existence statements do not contain it. The compactness of the spaces of holomorphic buildings, `ModuliCompact δ`, is a hypothesis here and holds by `moduliCompact` in `SFT/Compactness/CompactnessTheorem.lean`; the statement without it is `ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self_of_gluedFloors` in `SFT/Invariance/CompactnessTheoremCorollaries.lean`. -/
theorem ConsistentPerturbation.exists_countSigns_hamiltonian_mul_self (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
    (hg : IsGluedFloors 𝔉.orbPar (fun _ => True) (limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint)) :
    ∃ S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint, S.sgn = signOf (limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint) ∧
      S.hamiltonian h hn hR hc hN dec * S.hamiltonian h hn hR hc hN dec = 0 := by
  have e : 𝔉.orbPar = czParity J := funext fun P => (czParity_eq (𝔉.isFor P) (OrbitFrames.nondeg_orbit (δ.δ 0) P)).symm
  have key := h.exists_countSigns hR hn (indexAdditive hn hR (isTameFredholm_rep hn hR).1) hg
  rw [e] at key
  obtain ⟨S, hS⟩ := key
  exact ⟨S, hS, S.hamiltonian_mul_self h hn hR hN dec hc⟩

end SFT
