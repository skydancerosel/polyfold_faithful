import SFT.MarkedInvariance.SphereBoxSolutions

/-!
# The replacement of the value of the marked sphere by the value at the centre

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§2.4, 9.1, 13.2 and 15.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13.2 and 14.

* `SphereBox.repl`, `SphereBox.smooth_repl`: the replacement as an sc-smooth map.
* **`SphereBox.repl_eq`, `SphereBox.tangent_repl_eq`**: on the solutions the map and its tangent map depend on the second part of the coordinates only.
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

section Rest

variable {x₀ : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x₀)} {j : Fin (T.i.X.B.top + 1)} {hX : T.i.X.IsSphereChart j} (B : SphereBox hX T.V' e q₁ q₀ qs)
  (hfree : ∀ {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked), IsSolutionFor 𝒰 Λ β → ∀ q, IsSolutionFor 𝒰 Λ (β.setSphere h q))

/-- The object with the parameter `p`. -/
def _root_.SFT.ChartTriv.inv {x : R.S.A.Obj} (T : ChartTriv R x) (p : T.i.X.Sp 0) : R.S.A.Obj := T.chart.φ.symm p

/-- The map which replaces the value of the sphere by `qs`. -/
def repl (_ : SphereBox hX T.V' e q₁ q₀ qs) (y : R.S.A.Obj) : R.S.A.Obj := T.inv (hX.rep qs (T.pt y).1)

/-- The replacement depends on the second part of the coordinates only. -/
theorem repl_eq_inv (y : R.S.A.Obj) : B.repl y = T.inv (hX.valMap qs (hX.rest (T.pt y).1)) := congrArg T.inv (hX.rep_eq_valMap qs (T.pt y).1)

theorem repl_spec {y : R.S.A.Obj} (hyB : (T.pt y).1 ∈ B.O) : B.repl y ∈ T.chart.φ.source ∧ (show T.i.X.Sp 0 from T.chart.φ (B.repl y)) = hX.rep qs (T.pt y).1 := by
  obtain ⟨hp', hV⟩ := B.rep_mem _ hyB (T.pt y).2
  exact ⟨by rw [T.chart_source]; exact T.chart_symm_mem hp' hV, apply_symm hp' hV⟩

theorem smooth_repl : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj B.repl (T.chart.φ.source ∩ T.chart.φ ⁻¹' B.O) :=
  MPolyfold.isScSmoothOn_of_chart T.chart.isChart (T := hX.rep qs) (hX.isScSmooth_rep qs) (T.chart.φ.continuousOn_toFun.isOpen_inter_preimage T.chart.φ.isOpen_source B.isOpen_O) inter_subset_left
    fun _ hy => B.repl_spec hy.2

include hfree in
theorem repl_solution {y : R.S.A.Obj} (hy : y ∈ T.V) (hyB : (T.pt y).1 ∈ B.O) (hs : IsOneSol R 𝒰 Λ y) : IsOneSol R 𝒰 Λ (B.repl y) ∧ R.g (B.repl y) = setSphereClass (R.g y) qs := by
  obtain ⟨s1, s2⟩ := (isOneSol_iff hy).1 hs
  obtain ⟨hp', hV⟩ := B.rep_mem _ hyB (T.pt y).2
  obtain ⟨v1, v2, v3⟩ := B.solution_rep hfree hyB (T.pt y).2 s1 qs hp'
  refine ⟨isOneSol_symm hp' hV v1 (v2.trans s2), (T.g_symm hp' hV).trans (v3.trans ?_)⟩
  rw [T.g_eq hy]

/-- The tangent map of the replacement in the chart. -/
theorem chartVec_repl {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ T.chart.φ.source) (hyB : (T.pt (R.S.A.X.PObj.levelVal 1 y)).1 ∈ B.O) (α : R.S.A.X.PObj.tangentFiber y) :
    (show T.i.X.Sp 0 from chartVec T.chart.isChart (tangentMapOn B.smooth_repl α.1)) = hX.lin (hX.rest (show T.i.X.Sp 0 from chartVec T.chart.isChart α.1)) := by
  have h4 : R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj α.1) = R.S.A.X.PObj.levelVal 1 y := congrArg _ α.2
  have hyO : R.S.A.X.PObj.levelVal 1 y ∈ T.chart.φ.source ∩ T.chart.φ ⁻¹' B.O := ⟨hy, hyB⟩
  exact MPolyfold.chartVec_tangentMapOn_of_chart T.chart.isChart (T := hX.rep qs) (hX.isScSmooth_rep qs) (fun _ hy => B.repl_spec hy.2) B.smooth_repl inter_subset_left (α := α.1) (by rw [h4]; exact hyO)
    (T' := hX.repDeriv) (hX.hasFDerivAt_rep qs _)

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

theorem exists_restObj (_ : SphereBox hX T.V' e q₁ q₀ qs) (g : T.i.X.Sp 0 × ℝ) :
    ∃ x : R.S.A.X.PObj.Level 1, T.inv (hX.valMap qs g) ∈ R.S.A.X.PObj.levelSet 1 → R.S.A.X.PObj.levelVal 1 x = T.inv (hX.valMap qs g) := by
  by_cases hg : T.inv (hX.valMap qs g) ∈ R.S.A.X.PObj.levelSet 1
  · exact ⟨⟨_, hg⟩, fun _ => rfl⟩
  · exact ⟨x₀, fun h1 => absurd h1 hg⟩

/-- The object with the value `qs` as a function of the second part of the coordinates. -/
def restObj (g : T.i.X.Sp 0 × ℝ) : R.S.A.X.PObj.Level 1 := (B.exists_restObj g).choose

theorem restObj_spec {g : T.i.X.Sp 0 × ℝ} {y : R.S.A.Obj} (h1 : y = T.inv (hX.valMap qs g)) (h2 : y ∈ R.S.A.X.PObj.levelSet 1) : y = R.S.A.X.PObj.levelVal 1 (B.restObj g) := by
  subst h1
  exact ((B.exists_restObj g).choose_spec h2).symm

/-- Its tangent map. -/
def restTangent (g : T.i.X.Sp 0 × ℝ) : (T.i.X.Sp 0 × ℝ) →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (B.restObj g) := (MPolyfold.exists_linearSection_all T.chart.isChart (B.restObj g) hX.valLin).choose

/-- The values of `restTangent` as tangent vectors. -/
def restVec (g v : T.i.X.Sp 0 × ℝ) : R.S.A.X.PObj.TangentSpace := (B.restTangent g v).1

theorem restTangent_spec {g v : T.i.X.Sp 0 × ℝ} (hg : R.S.A.X.PObj.levelVal 1 (B.restObj g) ∈ T.chart.φ.source) {β : R.S.A.X.PObj.TangentSpace} (hβ : β ∈ R.S.A.X.PObj.tangentFiber (B.restObj g))
    (h1 : (show T.i.X.Sp 0 from chartVec T.chart.isChart β) = hX.lin v) : β = B.restVec g v :=
  (congrArg Subtype.val ((MPolyfold.exists_linearSection_all T.chart.isChart (B.restObj g) hX.valLin).choose_spec hg v ⟨β, hβ⟩ h1)).symm

include hfree h hn hR in
/-- **The replacement depends on the second part of the coordinates only.** -/
theorem repl_eq {y : R.S.A.Obj} (hy : y ∈ T.chart.φ.source) (hyB : (T.pt y).1 ∈ B.O) (hs : IsOneSol R 𝒰 Λ y) : B.repl y = R.S.A.X.PObj.levelVal 1 (B.restObj (hX.rest (T.pt y).1)) := by
  have hy' : y ∈ T.V := by rw [T.chart_source] at hy; exact hy
  have h2 : B.repl y ∈ R.S.A.X.PObj.smoothSet := (B.repl_solution hfree hy' hyB hs).1.mem_smoothSet h hn hR
  have h3 : B.repl y ∈ R.S.A.X.PObj.levelSet 1 := mem_iInter.1 h2 1
  exact B.restObj_spec (B.repl_eq_inv y) h3

include hfree h hn hR in
/-- **The tangent map of the replacement depends on the second part of the coordinates only.** -/
theorem tangent_repl_eq {y : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ T.chart.φ.source) (hyB : (T.pt (R.S.A.X.PObj.levelVal 1 y)).1 ∈ B.O) (hs : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 y))
    (α : R.S.A.X.PObj.tangentFiber y) {v : T.i.X.Sp 0 × ℝ} (hv : v = hX.rest (show T.i.X.Sp 0 from chartVec T.chart.isChart α.1)) :
    tangentMapOn B.smooth_repl α.1 = B.restVec (hX.rest (T.pt (R.S.A.X.PObj.levelVal 1 y)).1) v := by
  have h1 := B.repl_eq hfree h hn hR hy hyB hs
  have hmem : R.S.A.X.PObj.levelVal 1 (B.restObj (hX.rest (T.pt (R.S.A.X.PObj.levelVal 1 y)).1)) ∈ T.chart.φ.source := h1 ▸ (B.repl_spec hyB).1
  have hyO : R.S.A.X.PObj.levelVal 1 y ∈ T.chart.φ.source ∩ T.chart.φ ⁻¹' B.O := ⟨hy, hyB⟩
  have h2 := tangentMapOn_mapsTo_fiber B.smooth_repl y hyO _ h1 α.2
  exact B.restTangent_spec hmem h2 ((B.chartVec_repl hy hyB α).trans (congrArg hX.lin hv.symm))

end Rest

end SphereBox

end SFT
