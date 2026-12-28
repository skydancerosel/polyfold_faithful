import SFT.MarkedInvariance.SphereShift
import SFT.MarkedInvariance.SphereRest
import SFT.MarkedInvariance.SpherePerturbation
import SFT.MarkedInvariance.SphereSplit

/-!
# Existence of the coordinates (value of the marked sphere, rest)

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§2.4, 9.1, 13.2 and 15.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13.2 and 14.

* `SphereBox.value_eq`, `SphereBox.inj`, `SphereBox.cls_eq'`: the fields of `SphereCoords` for a chart which is adapted to the sphere.
* **`PerturbationOver.hasSphereCoords`**: if the marked sphere is present on `𝒰`, the Cauchy–Riemann form of the solutions vanishes on it, and the solutions do not depend on the value of the constant sphere, then the coordinates `SphereCoords` exist at every solution with one floor.
* `SpherePerturbation.hasSphereCoords`: the case of a perturbation of the buildings with a marked sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization Polyfold.MPolyfold
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 EpGroupoid

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem Building ChartData StrongPolyfoldBundle SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {k : ℕ}
  {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {e : E ≃L[ℝ] Par k} {q₁ q₀ qs : Q} {R : CRRep δ}

namespace SphereBox

variable {x : R.S.A.Obj} {T : ChartTriv R x} {j : Fin (T.i.X.B.top + 1)} {hX : T.i.X.IsSphereChart j} (B : SphereBox hX T.V' e q₁ q₀ qs)

theorem value_eq {y : R.S.A.Obj} (hy : y ∈ T.V) (hyB : (T.pt y).1 ∈ B.O) {γ : Building H 3 (δ.δ 0).δ} (hγ : R.g y = buildingClass δ γ) {q : Q} (hq : γ.HasMarkValue q) :
    q ∈ (chartAt E q₁).source ∧ (hX.coordMap B.z B.g (T.pt y).1).1 = valueChart e q₁ q := by
  obtain ⟨f⟩ := buildingClass_eq.1 (hγ.symm.trans (T.g_eq hy))
  have h1 := B.coordMap_fst hyB (T.pt y).2 (hq.iso f)
  exact ⟨B.Uq_subset h1.1, h1.2⟩

theorem inj (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) {y y' : R.S.A.Obj} (hy : y ∈ T.chart.φ.source) (hyB : (T.pt y).1 ∈ B.O) (hy' : y' ∈ T.chart.φ.source) (hyB' : (T.pt y').1 ∈ B.O)
    (hs : IsOneSol R 𝒰 Λ y) (hs' : IsOneSol R 𝒰 Λ y') (he : hX.coordMap B.z B.g (T.pt y).1 = hX.coordMap B.z B.g (T.pt y').1) : y = y' := by
  have hv : y ∈ T.V := by rw [T.chart_source] at hy; exact hy
  have hv' : y' ∈ T.V := by rw [T.chart_source] at hy'; exact hy'
  have h1 := B.backMap_eq hyB (T.pt y).2 (hz _ ((SphereBox.isOneSol_iff hv).1 hs).1)
  have h2 := B.backMap_eq hyB' (T.pt y').2 (hz _ ((SphereBox.isOneSol_iff hv').1 hs').1)
  exact T.chart.φ.toPartialEquiv.injOn hy hy' (h1.symm.trans ((congrArg (hX.backMap B.G) he).trans h2))

theorem cls_eq' {y : R.S.A.Obj} (hy : y ∈ T.V) (hyB : (T.pt y).1 ∈ B.O) : hX.rest (T.pt y).1 ∈ B.D ∧ B.cls (hX.rest (T.pt y).1) = setSphereClass (R.g y) q₀ := by
  have h1 := B.cls_eq _ hyB (T.pt y).2
  have hm := B.isMarked hyB (T.pt y).2
  refine ⟨h1.1, (h1.2 hm).trans ?_⟩
  rw [T.g_eq hy]
  exact (setSphereClass_buildingClass hm q₀).symm

include B in
theorem center_mem_O (hc : (T.pt x).1 = T.i.X.center) : (T.pt x).1 ∈ B.O := hc ▸ B.center_mem

end SphereBox

set_option maxHeartbeats 2000000 in
/-- **Existence of the coordinates (value of the sphere, rest)** at every solution with one floor, if the buildings of `𝒰` have a marked sphere, the Cauchy–Riemann form of the solutions vanishes on it, and the solutions do not depend on the value of the constant sphere. -/
theorem PerturbationOver.hasSphereCoords (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hsub : 𝒰 ⊆ markedSet δ)
    (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hfree : ∀ {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked), IsSolutionFor 𝒰 Λ β → ∀ q, IsSolutionFor 𝒰 Λ (β.setSphere h q)) (e : E ≃L[ℝ] Par k) :
    HasSphereCoords R 𝒰 Λ e := by
  intro α hα _ q q₁ q₀ hq hq₁ x₀ _ hx₀
  obtain ⟨T, j, hX, hc, ⟨B⟩⟩ := exists_sphereBox e q₀ hx₀ (mem_markedSet.1 (hsub hα.1)) (hz _ hα) hq hq₁
  have hV : ∀ {y}, y ∈ T.chart.φ.source → y ∈ T.V := fun {y} hy => by rw [T.chart_source] at hy; exact hy
  have hs0 : R.S.A.X.PObj.levelVal 1 x₀ ∈ T.chart.φ.source := by rw [T.chart_source]; exact T.mem
  have hshift := fun W' (hW' : W' ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x₀)) => B.exists_shift' (𝒰 := 𝒰) (Λ := Λ) hc hfree hW'
  refine ⟨{
    G := T.i.X.Sp 0 × ℝ
    ψ := T.chart.φ
    isChart := T.chart.isChart
    O := B.O
    isOpen_O := B.isOpen_O
    mem_source := hs0
    mem_O := B.center_mem_O hc
    h := hX.coordMap B.z B.g
    contDiffOn := ((hX.contDiff_coordMap B.z B.hg).of_le (by simp)).contDiffOn
    value := fun y hy hyB γ hγ _ _ q' hq' => B.value_eq (hV hy) hyB hγ hq'
    inj := fun y hy hyB y' hy' hyB' hs hs' he => B.inj hz hy hyB hy' hyB' hs hs' he
    ker := fun y hy hyB hs L hL α' hα' h0 => B.eq_zero_of_ker h hn hR hz (hV hy) hyB hs hL hα' h0
    shift := hshift
    D := B.D
    measurable_D := B.measurable_D
    cls := B.cls
    continuousOn_cls := B.continuousOn_cls
    cls_eq := fun y hy hyB _ => B.cls_eq' (hV hy) hyB
    qN := q
    N := B.repl
    smooth_N := B.smooth_repl
    g_N := fun y hy hyB hs => (B.repl_solution hfree (hV hy) hyB hs).2
    n := B.restObj
    Tn := B.restTangent
    N_eq := fun y hy hyB hs => B.repl_eq hfree h hn hR hy hyB hs
    TN_eq := fun y hy hyB hs α' => B.tangent_repl_eq hfree h hn hR hy hyB hs α' (hX.fderiv_coordMap_snd B.z B.hg _ _) }⟩

/-- **The coordinates for a perturbation of the buildings with a marked sphere** which is a product over the parts at the sphere. -/
theorem SpherePerturbation.hasSphereCoords {𝒰₀ 𝒰₁ : Set (BldSpace δ)} {Λ₀ Λ₁ : FormSpace δ → ℚ≥0} (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hP : PerturbationOver R 𝒰 Λ) (hU : UnionPerturbation 𝒰 Λ) (hn : 2 ≤ n)
    (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (e : E ≃L[ℝ] Par k) : HasSphereCoords R 𝒰 Λ e :=
  hP.hasSphereCoords hn hR h.sub (fun γ hγ => h.vanish γ hγ.1 γ.cr hγ.2) (fun hm hβ q => (hU.free hm hβ q).1) e

end SFT
