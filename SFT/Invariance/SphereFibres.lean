import SFT.Invariance.SphereSpaces
import SFT.Invariance.SphereOverMap
import SFT.Invariance.SphereContinuous

/-!
# The fibres of the bundle of forms over the chart with a constant map on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 13.2, 14 and 15.

Let `X` be a chart which is adapted to the marked sphere, and `X_q` the chart with the constant map `q` on the sphere. The operator `T` which sets the forms to `0` on the sphere maps the fibre of `X_q` over `ρ_q(p)` to the fibre of `X` over `p`.

* `ChartData.IsSphereChart.formOf_cutOp_self`, `cutOp_eq_self`, `sphereZero_cutOp`: in one chart, the form of `T ξ` is `0` on the marked sphere, and `T ξ = ξ` if the form of `ξ` is `0` there.
* `ChartData.IsSphereChart.cutOp_mem_back`: the statement on the fibres.
* `ChartData.IsSphereChart.pr_chartU`: the projections to the glued surfaces are the same.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle Building ChartData SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i)

/-! ## 1. The operator in one chart -/

theorem cutOp_mem_self (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) {ξ : X.Fm 0} (h : ξ ∈ D.model.fib ⟨p, hp⟩) : hX.cutOp 0 ξ ∈ D.model.fib ⟨p, hp⟩ :=
  (D.mem_fib_iff ⟨p, hp⟩ _).2 (hX.levelPart.free.cutF_mem X.hB X.hβ X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) (mem_hatDom hp) rfl (fun _ _ _ _ => rfl) ((D.mem_fib_iff ⟨p, hp⟩ ξ).1 h))

set_option maxHeartbeats 2000000 in
/-- **The form of `T ξ` in the same chart** is `0` on the marked sphere, and it is the form of `ξ` off the sphere. -/
theorem formOf_cutOp_self (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (hs : (glued p hp).sphereSet = pr p '' X.sph) {ξ : X.Fm 0} (h : ξ ∈ D.model.fib ⟨p, hp⟩) (ζ : (glued p hp).dom.S) :
    (ζ ∈ (glued p hp).sphereSet → (D.formOf ⟨p, hp⟩ _ (hX.cutOp_mem_self D hp h)).down.1 ζ = 0) ∧ (ζ ∉ (glued p hp).sphereSet → (D.formOf ⟨p, hp⟩ _ (hX.cutOp_mem_self D hp h)).down.1 ζ = (D.formOf ⟨p, hp⟩ ξ h).down.1 ζ) := by
  obtain ⟨c, hc⟩ := hX.exists_piece
  have h1 := hX.levelPart.free.fibreEquiv_cutF_pt X.hB X.hβ X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) X.B.a X.B.u X.hB (x := p.1) (s' := p.1.2.2.2) (mem_hatDom hp) (mem_hatDom hp) (D.good p hp) (D.good p hp) (isBuilding hp) (isBuilding hp) D.proper D.isCxProj D.isCxProj
    (wAt_mem hp) (wAt_mem hp) hc (fun _ _ => rfl) Building.isLevel_zero Building.isLevel_zero ⟨ξ, (D.mem_level_iff ⟨p, hp⟩ (m := 0) ξ).1 h⟩ ⟨hX.cutOp 0 ξ, (D.mem_level_iff ⟨p, hp⟩ (m := 0) _).1 (hX.cutOp_mem_self D hp h)⟩ rfl ζ
  rw [hs]
  exact h1

theorem formOf_congr (D : X.FormData) {p : X.O} {ξ ξ' : X.Fm 0} (e : ξ = ξ') (h : ξ ∈ D.model.fib p) (h' : ξ' ∈ D.model.fib p) : D.formOf p ξ h = D.formOf p ξ' h' := by subst e; rfl

theorem cutOp_cutOp (ξ : X.Fm 0) : hX.cutOp 0 (hX.cutOp 0 ξ) = hX.cutOp 0 ξ := hX.levelPart.free.cutF_eq_self X.hB fun _ hy => hX.levelPart.free.ev_cutF_mem X.hB 0 ξ hy

/-- **A form which is `0` on the marked sphere does not change.** -/
theorem cutOp_eq_self (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (hs : (glued p hp).sphereSet = pr p '' X.sph) {ξ : X.Fm 0} (h : ξ ∈ D.model.fib ⟨p, hp⟩) (hz : SphereZero (D.formOf ⟨p, hp⟩ ξ h)) : hX.cutOp 0 ξ = ξ := by
  refine D.formOf_inj (h := hX.cutOp_mem_self D hp h) (h' := h) (ULift.ext _ _ (Subtype.ext (funext fun ζ => ?_)))
  obtain ⟨h1, h2⟩ := hX.formOf_cutOp_self D hp hs h ζ
  by_cases hζ : ζ ∈ (glued p hp).sphereSet
  · obtain ⟨x, hx, hy⟩ := hζ
    exact (h1 ⟨x, hx, hy⟩).trans (sphereZero_iff.1 hz x hx ζ hy).symm
  · exact h2 hζ

theorem sphereZero_cutOp (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (hs : (glued p hp).sphereSet = pr p '' X.sph) {ξ : X.Fm 0} (h : hX.cutOp 0 ξ ∈ D.model.fib ⟨p, hp⟩) : SphereZero (D.formOf ⟨p, hp⟩ _ h) := by
  rw [← formOf_congr D (hX.cutOp_cutOp ξ) (hX.cutOp_mem_self D hp h) h]
  exact sphereZero_iff.2 fun x hx y hy => (hX.formOf_cutOp_self D hp hs h y).1 ⟨x, hx, hy⟩

/-! ## 2. The operator from the chart with the value `q` -/

variable {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
  {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)
  (D : X.FormData) (D' : (hX.chartU hq u1 u2 u3 u4).FormData)

theorem chartU_isSphereChart : (hX.chartU hq u1 u2 u3 u4).IsSphereChart i :=
  let h := hX.chart_isSphereChart hq
  ⟨h.marked, h.anchors, h.disj, h.split⟩

set_option maxHeartbeats 1000000 in
/-- **The operator maps the fibre over `ρ_q(p)` to the fibre over `p`.** -/
theorem cutOp_mem_back {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.rep q p ∈ (hX.chartU hq u1 u2 u3 u4).O) {ξ : X.Fm 0} (h : ξ ∈ D'.model.fib ⟨hX.rep q p, hp'⟩) : hX.cutOp 0 ξ ∈ D.model.fib ⟨p, hp⟩ := by
  have h1 := (hX.mem_fib_chart hq u1 u2 u3 u4 D' hp' ξ).1 h
  have h0 : (hX.rep q p).1 ∈ hatDom X.hB := mem_hatDom (X := hX.chartU hq u1 u2 u3 u4) hp'
  have h2 := (IsFreePart.gluedFib_withMaps X.hB X.hβ X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) (hX.aS q) (hX.uS q) (hX.hBS q) (Pr := D'.Pr) (hX.rep q p).1).le h1
  have h3 := hX.levelPart.free.cutF_mem X.hB X.hβ X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) (x := (hX.rep q p).1) (x' := p.1) h0 rfl (fun y _ _ hy => (hX.wAt_rep p hy).symm) h2
  exact (D.mem_fib_iff ⟨p, hp⟩ _).2 (gluedFib_congr_Pr X.hβ (X.𝓕.agrees_parO p) (hX.isCxProj_chart hq u1 u2 u3 u4 D') D.isCxProj (wAt_mem hp) h3)

set_option maxHeartbeats 1000000 in
/-- A form of the chart with the value `q` which is `0` on the marked sphere does not change. -/
theorem cutOp_eq_self_chart {p : X.Sp 0} (hp' : hX.rep q p ∈ (hX.chartU hq u1 u2 u3 u4).O)
    (hs : (glued (X := hX.chartU hq u1 u2 u3 u4) (hX.rep q p) hp').sphereSet = pr (X := hX.chartU hq u1 u2 u3 u4) (hX.rep q p) '' (hX.chartU hq u1 u2 u3 u4).sph) {ξ : X.Fm 0} (h : ξ ∈ D'.model.fib ⟨hX.rep q p, hp'⟩) (hz : SphereZero (D'.formOf ⟨hX.rep q p, hp'⟩ ξ h)) : hX.cutOp 0 ξ = ξ := by
  have hX' := hX.chartU_isSphereChart hq u1 u2 u3 u4
  have h1 := hX'.cutOp_eq_self D' hp' hs h hz
  refine hX.levelPart.free.cutF_eq_self X.hB fun y hy => ?_
  have h2 := hX'.levelPart.free.ev_cutF_mem (hX.chartU hq u1 u2 u3 u4).hB 0 ξ (y := y) ((hX.sph_chart hq).superset hy)
  exact (congrArg (fun η => evF 0 y η) h1).symm.trans h2

/-! ## 3. The glued surfaces -/

include hX in
theorem discs_disj {y : X.Srf.S} (hy : y ∈ X.sph) : y ∉ discPart (X := X.Srf) X.𝓕.𝔅.chart X.freePts 0 := by
  rintro ⟨z, hz, h1, h2⟩
  refine disjoint_left.1 (hX.levelPart.free.disjoint_disc X.𝓕.𝔅 (z := z) (Or.inl (hz.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)))) ⟨X.𝓕.𝔅.chart z y, ?_, (X.𝓕.𝔅.chart z).left_inv h1⟩ hy
  rw [mul_zero, Real.exp_zero] at h2
  exact mem_closedBall_zero_iff.2 h2.le

include hX in
theorem sphere_pr {p : X.Sp 0} (hp : p ∈ X.O) (hs : (glued p hp).sphereSet = pr p '' X.sph) {y : X.Srf.S} (h : pr p y ∈ (glued p hp).sphereSet) : y ∈ X.sph := by
  obtain ⟨c, hc⟩ := hX.exists_piece
  obtain ⟨y', hy', e⟩ := hs.subset h
  have h1 : y'.1 = y.1 := congrArg (fun z : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S => z.1) e
  rw [hc] at hy' ⊢
  exact h1.symm.trans hy'

private theorem proj_heq (p : X.Sp 0) (y : X.Srf.S) (g : MultiPar X.Y) (e : g = gluePar p.1) (h : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.str p c)) : HEq (MultiDisks.proj X.𝓕.𝔅.𝒟 g h y) (pr p y) := by
  subst e; exact HEq.rfl

private theorem pr_heq (p : X.Sp 0) (y : X.Srf.S) : HEq (pr (X := hX.chart q hq) (hX.rep q p) y) (pr p y) := proj_heq p y (gluePar (hX.rep q p).1) rfl _

set_option maxHeartbeats 1000000 in
/-- The projections to the glued surfaces of the two charts are the same. -/
theorem pr_chartU (p : X.Sp 0) (hp' : hX.rep q p ∈ (hX.chartU hq u1 u2 u3 u4).O) (y : X.Srf.S) :
    (pr p y : (glued (X := hX.chartU hq u1 u2 u3 u4) (hX.rep q p) hp').dom.S) = pr (X := hX.chartU hq u1 u2 u3 u4) (hX.rep q p) y := eq_of_heq (hX.pr_heq hq p y).symm

end ChartData.IsSphereChart

end SFT
