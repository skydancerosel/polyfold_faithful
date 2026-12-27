import SFT.Perturbation.ProductPositionSolutions
import Polyfold.Chapter5.FredholmPullbackIso
import Polyfold.Chapter2.StrongBundleRestrict

/-!
# The chart of a trivialization

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1 and §18.3; HWZ, *Polyfold and Fredholm Theory*, Definitions 2.6.5 and 3.1.16.

A trivialization `T` of the bundle `A` near `x` by a chart `X` of `ℰ_J` gives a strong bundle chart of `A` with the model of `X`:

* `ChartTriv.chart`: over `y ∈ V` it is `w ↦ (p, ξ)`, the point `p ∈ X.O` and the vector `ξ` of the fibre over `p`. The model spaces are `X.Sp` and `X.Fm`;
* `ChartTriv.form_eq`: the form of `w` along the building over `y` is `fibreEquiv ξ`; `ChartTriv.principal_chart`: the principal part of `∂̄_J̃` is the section `s` of the chart `X`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

namespace ChartTriv

variable {x : a.S.A.Obj} (T : ChartTriv a x)

/-- The trivialization as a local isomorphism of strong bundles. -/
def localIso : LocalIso a.S.A.B T.i.D.bundle T.V T.V' where
  ϕ := T.ψ
  g := T.ψinv
  Φ := T.Φ
  Ψ := T.Φinv
  Φ₁ := T.iso.one.choose
  Ψ₁ := T.iso.one.choose_spec.choose
  base := T.iso.base
  zero := T.iso.zero
  one := T.iso.one.choose_spec.choose_spec.2.2
  covers _ hy := T.iso.covers hy
  oneVal_Φ₁ := T.iso.one.choose_spec.choose_spec.1
  fiber_linear y y' hy hy' := by
    subst hy'
    obtain ⟨L, hL⟩ := T.iso.fiber_linear y hy
    exact ⟨fun v w => Subtype.ext (((hL _).symm.trans (congrArg Subtype.val (map_add L v w))).trans (congrArg Subtype.val (congrArg₂ (· + ·) (Subtype.ext (hL v)) (Subtype.ext (hL w))))),
      fun r v => Subtype.ext (((hL _).symm.trans (congrArg Subtype.val (map_smul L r v))).trans (congrArg Subtype.val (congrArg (r • ·) (Subtype.ext (hL v)))))⟩

/-- The chart of the model over `V'`. -/
def modelChart : StrongBundleChart T.i.X.polyfold T.i.D.proj := (T.i.D.model.chart ⟨_, T.i.X.center_mem⟩).restrict (subset_univ T.V') T.iso.base.isOpen_target

theorem isChart_modelChart : T.i.D.bundle.IsChart T.modelChart := fun c hc => (T.i.D.model.isChart_chart _ c hc).restrict_left _ _

/-- **The strong bundle chart of `A` given by a trivialization.** -/
def chart : StrongBundleChart a.S.A.X.PObj a.S.A.P := T.localIso.transportChart T.modelChart subset_rfl

theorem isChart_chart : a.S.A.B.IsChart T.chart := T.localIso.isChart_transportChart T.modelChart subset_rfl T.isChart_modelChart

theorem chart_E : T.chart.φ.model.E = T.i.X.Sp := rfl

theorem chart_F : T.chart.F = T.i.X.Fm := rfl

theorem chart_C : T.chart.φ.model.C = {p : T.i.X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} := rfl

theorem chart_source : T.chart.φ.source = T.V := inter_eq_left.2 fun _ hy => T.iso.base.mapsTo hy

theorem chart_apply (y : a.S.A.Obj) : (show T.i.X.Sp 0 from T.chart.φ y) = (T.pt y).1 := rfl

theorem chart_snd (w : a.S.A.W) : (show T.i.X.Fm 0 from (T.chart w).2) = (T.Φ w).down.1.2 := rfl

theorem mem_chart_O {p : T.i.X.Sp 0} : p ∈ T.chart.φ.model.O ↔ ∃ hp : p ∈ T.i.X.O, (ULift.up ⟨p, hp⟩ : T.i.X.Space) ∈ T.V' := by
  rw [show T.chart.φ.model.O = T.modelChart.φ.model.O from T.localIso.transportChart_model_O T.modelChart subset_rfl, ← T.modelChart.φ.image_source]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.down.2, hq⟩
  · rintro ⟨hp, h⟩
    exact ⟨_, h, rfl⟩

theorem chart_symm {p : T.i.X.Sp 0} (hp : p ∈ T.i.X.O) : T.chart.φ.symm p = T.ψinv (ULift.up ⟨p, hp⟩) := by
  change T.ψinv ((saURetractChart T.i.D.model.isScRetract _).symm p) = _
  exact congrArg T.ψinv (dif_pos hp)

theorem pt_chart_symm {p : T.i.X.Sp 0} (hp : p ∈ T.i.X.O) (h : (ULift.up ⟨p, hp⟩ : T.i.X.Space) ∈ T.V') : T.ψ (T.chart.φ.symm p) = ULift.up ⟨p, hp⟩ := by
  rw [T.chart_symm hp]; exact T.iso.base.right_inv _ h

theorem chart_symm_mem {p : T.i.X.Sp 0} (hp : p ∈ T.i.X.O) (h : (ULift.up ⟨p, hp⟩ : T.i.X.Space) ∈ T.V') : T.chart.φ.symm p ∈ T.V := by
  rw [T.chart_symm hp]; exact T.iso.base.mapsTo_inv h

theorem P_mem {T : ChartTriv a x} {y : a.S.A.Obj} (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) : a.S.A.P w.1 ∈ T.V := Eq.mpr (congrArg (· ∈ T.V) (show a.S.A.P w.1 = y from w.2)) hy

/-- The second component of the chart is in the fibre of the model. -/
theorem chart_snd_mem {y : a.S.A.Obj} (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) : (show T.i.X.Fm 0 from (T.chart w.1).2) ∈ T.i.D.model.fib (T.pt y) := by
  have h1 : T.i.D.proj (T.Φ w.1) = T.ψ y := (T.iso.covers (P_mem hy w)).trans (congrArg T.ψ w.2)
  exact (T.i.D.model.fibEquiv (T.ψ y) ⟨T.Φ w.1, h1⟩).2

/-- **The form of a vector** in terms of the chart. -/
theorem form_eq {y : a.S.A.Obj} (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) (h : (show T.i.X.Fm 0 from (T.chart w.1).2) ∈ T.i.X.Fm.levelSub (T.i.D.model.fib (T.pt y)) 0) :
    T.form y w = T.i.D.fibreEquiv₀ (T.pt y) (m := 0) (Nat.zero_le 1) ⟨(T.chart w.1).2, h⟩ :=
  (T.form_apply hy w ((T.iso.covers (P_mem hy w)).trans (congrArg T.ψ w.2))).trans (congrArg (T.i.D.fibreEquiv₀ (T.pt y) (m := 0) (Nat.zero_le 1)) (Subtype.ext rfl))

/-- **The principal part of `∂̄_J̃` in the chart is the section `s` of the chart `X`.** -/
theorem principal_chart (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {p : T.i.X.Sp 0} (hp : p ∈ T.i.X.O) (h : (ULift.up ⟨p, hp⟩ : T.i.X.Space) ∈ T.V') :
    (show T.i.X.Fm 0 from T.chart.principal a.F p) = T.i.D.s p := by
  have hy := T.chart_symm_mem hp h
  have h0 := T.pt_chart_symm hp h
  change (show T.i.X.Fm 0 from (T.chart (a.F (T.chart.φ.symm p))).2) = _
  revert hy h0
  generalize T.chart.φ.symm p = y
  intro hy h0
  have h1 : T.pt y = ⟨p, hp⟩ := congrArg ULift.down h0
  have h2 := T.chart_snd_mem hy ⟨a.F y, hF y⟩
  have h3 := T.form_eq hy ⟨a.F y, hF y⟩ (by rw [ScBanach.levelSub_zero]; exact h2)
  have h4 : (T.form y ⟨a.F y, hF y⟩).1 = (T.bld y).crSection δ := congrArg Subtype.val (form_section ha hy (hF y))
  have h5 : (⟨(T.chart (a.F y)).2, by rw [ScBanach.levelSub_zero]; exact h2⟩ : T.i.X.Fm.levelSub (T.i.D.model.fib (T.pt y)) 0) = ⟨T.i.D.s (T.pt y).1, T.i.D.mem_fib _⟩ :=
    (T.i.D.fibreEquiv₀ (T.pt y) (m := 0) (Nat.zero_le 1)).injective (h3.symm.trans (Subtype.ext (h4.trans (T.i.D.cr (T.pt y)).symm)))
  exact (congrArg Subtype.val h5).trans (congrArg (fun q : T.i.X.O => T.i.D.s q.1) h1)

end ChartTriv

end SFT
