import SFT.Invariance.ChartPairGerm

/-!
# The multisections along the germ of a map between two charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 18; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (arXiv 1707.08941), 15.3.

Let `P` be a map between two charts `X`, `X'` with the set `C`, and let `Λ`, `Λ'` be functions on the classes of forms.

* `ChartPair.Carries`: near the centre, a form `ξ` over `p` with `Λ(p, ξ) > 0` vanishes on `C`, and `Λ'(m(p), T ξ) > 0`.
* **`ChartPair.supports_germ`**: then the germ of `P` carries the multisection of `Λ` to the multisection of `Λ'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- The value of `Λ` at the form with the coordinates `ξ` over the point `p` of a chart. -/
def CRChart.val (i : CRChart δ fun _ => True) (Λ : FormSpace δ → ℚ≥0) (p : i.X.O) (ξ : i.X.Fm 0) (h : ξ ∈ i.D.model.fib p) : ℚ≥0 := Λ (formClass (i.X.glued p.1 p.2) (i.D.formOf p ξ h))

theorem CRChart.val_congr (i : CRChart δ fun _ => True) (Λ : FormSpace δ → ℚ≥0) {p p' : i.X.O} (e : p = p') {ξ ξ' : i.X.Fm 0} (e' : ξ = ξ') (h : ξ ∈ i.D.model.fib p) (h' : ξ' ∈ i.D.model.fib p') : i.val Λ p ξ h = i.val Λ p' ξ' h' := by
  subst e; subst e'; rfl

/-- The value of `Λ` at a vector, in terms of the chart. -/
theorem _root_.SFT.ChartTriv.pullΛ_vec {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) {y : R.S.A.Obj} (hy : y ∈ T.V) (Λ : FormSpace δ → ℚ≥0) (w : R.S.A.P ⁻¹' {y}) : pullΛ R Λ w.1 = T.i.val Λ (T.pt y) (T.vec w.1) (T.vec_mem hy w.2) :=
  (pullΛ_form (Λ := Λ) hy w).trans (congrArg (fun e => Λ (formClass (T.i.X.glued (T.pt y).1 (T.pt y).2) e)) (T.up_form hy w))

namespace ChartPair

variable {i i' : CRChart δ fun _ => True} {C : Set i.X.Srf.S} (P : ChartPair i i' C) {R : CRRep δ}

/-- **The map carries `Λ` to `Λ'`**: near the centre, a form `ξ` over `p` with `Λ(p, ξ) > 0` vanishes on `C`, and `Λ'(m(p), T ξ) > 0`. -/
def Carries (Λ Λ' : FormSpace δ → ℚ≥0) : Prop :=
  ∀ᶠ p in 𝓝 i.X.center, ∀ (hp : p ∈ i.X.O) (hd : p ∈ P.dom) (ξ : i.X.Fm 0) (hξ : ξ ∈ i.D.model.fib ⟨p, hp⟩), 0 < i.val Λ ⟨p, hp⟩ ξ hξ →
    0 < i'.val Λ' ⟨P.m p, P.maps p hp hd⟩ (P.T 0 ξ) (P.fib p hp hd ξ hξ) ∧ ∀ y ∈ C, evF 0 y ξ = 0

variable {x x' : R.S.A.X.PObj.Level 1} (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) (t' : TrivAt R i' (R.S.A.X.PObj.levelVal 1 x'))

set_option maxHeartbeats 1000000 in
/-- **The germ carries the multisection of `Λ` to the multisection of `Λ'`.** -/
theorem supports_germ (ht : i.X.B.top = 0) (h : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hsec : IsSection R.S.A.P R.F) {Λ Λ' : FormSpace δ → ℚ≥0} (hP : P.Carries Λ Λ') :
    (P.germ t t' ht h hR hsec).Supports (pullΛ R Λ) (fun _ => pullΛ R Λ') := by
  have h2 : ContinuousAt i.X.var 0 := (i.X.isScSmooth_var h).isSc1.isSc0.continuousOn_base.continuousAt (i.X.isOpen_varDom.mem_nhds i.X.zero_mem_varDom)
  unfold ContinuousAt at h2
  rw [i.X.var_zero] at h2
  have h3 : ∀ᶠ u in 𝓝 (0 : i.X.Var 0), u ∈ P.varSet t t' := (P.isOpen_varSet t t').mem_nhds (P.zero_mem_varSet t t' h)
  change ∀ᶠ u in 𝓝 (0 : i.X.Var 0), _
  filter_upwards [h3, h2.eventually hP] with u hu hC w hw hpos
  obtain ⟨-, a2, ⟨a3, a4⟩, a5, a6⟩ := P.varSet_subset t t' hu
  have hy : t.toTriv.chart.φ.symm (i.X.var u) ∈ t.toTriv.V := t.toTriv.chart_symm_mem a3 a4
  have e0 : t.toTriv.pt (t.toTriv.chart.φ.symm (i.X.var u)) = ⟨i.X.var u, a3⟩ := congrArg ULift.down (t.toTriv.pt_chart_symm a3 a4)
  have hy' : t'.toTriv.chart.φ.symm (P.m (i.X.var u)) ∈ t'.toTriv.V := t'.toTriv.chart_symm_mem a5 a6
  have e0' : t'.toTriv.pt (t'.toTriv.chart.φ.symm (P.m (i.X.var u))) = ⟨P.m (i.X.var u), a5⟩ := congrArg ULift.down (t'.toTriv.pt_chart_symm a5 a6)
  have hξ : t.toTriv.vec w ∈ i.D.model.fib ⟨i.X.var u, a3⟩ := e0 ▸ t.toTriv.vec_mem hy hw
  have b1 : 0 < i.val Λ ⟨i.X.var u, a3⟩ (t.toTriv.vec w) hξ := by
    have b2 := t.toTriv.pullΛ_vec hy Λ ⟨w, hw⟩
    rw [b2] at hpos
    exact lt_of_lt_of_eq hpos (i.val_congr Λ e0 rfl _ _)
  obtain ⟨c1, c2⟩ := hC a3 a2 _ hξ b1
  refine ⟨fun _ => ?_, fun y => c2 y.1 y.2⟩
  have d1 := P.fib _ a3 a2 _ hξ
  obtain ⟨w', hw'⟩ := t'.toTriv.exists_vec_eq hy' (ξ := P.T 0 (t.toTriv.vec w)) (by rw [e0']; exact d1)
  refine ⟨w'.1, w'.2, ?_, hw'⟩
  rw [t'.toTriv.pullΛ_vec hy' Λ' w']
  exact lt_of_lt_of_eq c1 (i'.val_congr Λ' e0'.symm hw'.symm _ _)

end ChartPair
end SFT
