import SFT.Invariance.SpherePair
import SFT.Invariance.SphereContinuous

/-!
# The forms and the section under the map between the charts with two values on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 15 and 18.

Let `X` be a chart which is adapted to the marked sphere `C`, `X_q` the chart with the value `q` on `C`, `ρ_q` the map of the parameters and `T` the operator which sets the forms to `0` on `C` (`SpherePair`).

* `formOf_apply`: the values of the form which belongs to an element of the fibre.
* `formB_pt`: the form of `T ξ` is `0` on the marked sphere and the form of `ξ` off it.
* **`exists_iso_formU`**: there is an isomorphism from the building of `X` at `p` with the constant map `q` on the marked sphere to the building of `X_q` at `ρ_q(p)`, the identity on the points, which carries the form of `ξ`, set to `0` on the marked sphere, to the form of `T ξ`, for all `ξ`.

The section and the pair of charts are in `SpherePairMain`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open GWMemoir.Neck (expProfile IsCutoff fstSc sndSc)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle Building ChartData SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q]

/-- The values of the form which belongs to an element of the fibre. -/
theorem formOf_apply {X : ChartData δ} (D : X.FormData) (p : X.O) (ξ : X.Fm 0) (hξ : ξ ∈ D.model.fib p) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1.1)) (v : E2) :
    embC X.L.emb J.Jtilde ((glued p.1 p.2).data.u (ChartData.pr p.1 y)) ((D.formOf p ξ hξ).down.1 (ChartData.pr p.1 y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1.1) (X.𝓕.agrees_parO p.1) y v)) = evF 0 y ξ (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p.1)).j y v) :=
  D.fibreEquiv_apply p Building.isLevel_zero (Nat.zero_le 1) ⟨ξ, by rw [ScBanach.levelSub_zero]; exact hξ⟩ hy v

-- The spaces of sections are compared by their systems of ends, not by their definitions.
seal EndSystem.sp EndBundle.sp

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
  {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)
  (D : X.FormData) (D' : (hX.chartU hq u1 u2 u3 u4).FormData)

/-- The map of the parameters, with values in the space of `X_q`. -/
def repU (p : X.Sp 0) : (hX.chartU hq u1 u2 u3 u4).Sp 0 := hX.rep q p

set_option maxHeartbeats 4000000 in
/-- The operator on the forms, with values in the space of `X_q`. -/
def cutU : ScOperator X.Fm (hX.chartU hq u1 u2 u3 u4).Fm := hX.cutOp

set_option maxHeartbeats 4000000 in
theorem cutU_mem {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.repU hq u1 u2 u3 u4 p ∈ (hX.chartU hq u1 u2 u3 u4).O) {ξ : X.Fm 0} (h : ξ ∈ D.model.fib ⟨p, hp⟩) : hX.cutU hq u1 u2 u3 u4 0 ξ ∈ D'.model.fib ⟨hX.repU hq u1 u2 u3 u4 p, hp'⟩ :=
  hX.cutOp_mem hq u1 u2 u3 u4 D D' hp hp' h

/-- The form of `T ξ` along the building of `X_q`. -/
def formU {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.repU hq u1 u2 u3 u4 p ∈ (hX.chartU hq u1 u2 u3 u4).O) (ξ : X.Fm 0) (hξ : ξ ∈ D.model.fib ⟨p, hp⟩) : (glued (X := hX.chartU hq u1 u2 u3 u4) (hX.repU hq u1 u2 u3 u4 p) hp').Forms :=
  D'.formOf ⟨hX.repU hq u1 u2 u3 u4 p, hp'⟩ (hX.cutU hq u1 u2 u3 u4 0 ξ) (hX.cutU_mem hq u1 u2 u3 u4 D D' hp hp' hξ)

set_option maxHeartbeats 4000000 in
/-- The same form along the building in terms of the data of `X`. -/
def formB {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.repU hq u1 u2 u3 u4 p ∈ (hX.chartU hq u1 u2 u3 u4).O) (ξ : X.Fm 0) (hξ : ξ ∈ D.model.fib ⟨p, hp⟩) : (⟨_, _, hX.isBld_rep hq u1 u2 u3 u4 hp'⟩ : Building H 3 (δ.δ 0).δ).Forms :=
  hX.formU hq u1 u2 u3 u4 D D' hp hp' ξ hξ

theorem formU_apply {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.repU hq u1 u2 u3 u4 p ∈ (hX.chartU hq u1 u2 u3 u4).O) (ξ : X.Fm 0) (hξ : ξ ∈ D.model.fib ⟨p, hp⟩) {y : (NodedSurface.sigma (hX.chartU hq u1 u2 u3 u4).Y).S} (hy : y ∈ ((hX.chartU hq u1 u2 u3 u4).𝓕.𝔅.necks (hX.chartU hq u1 u2 u3 u4).hB).mid (hatPar (hX.repU hq u1 u2 u3 u4 p).1)) (v : E2) :
    embC (hX.chartU hq u1 u2 u3 u4).L.emb J.Jtilde ((glued (X := (hX.chartU hq u1 u2 u3 u4)) (hX.repU hq u1 u2 u3 u4 p) hp').data.u (ChartData.pr (X := (hX.chartU hq u1 u2 u3 u4)) (hX.repU hq u1 u2 u3 u4 p) y)) ((hX.formU hq u1 u2 u3 u4 D D' hp hp' ξ hξ).down.1 (ChartData.pr (X := (hX.chartU hq u1 u2 u3 u4)) (hX.repU hq u1 u2 u3 u4 p) y) (MultiDisks.D (hX.chartU hq u1 u2 u3 u4).𝓕.𝔅.𝒟 (gluePar (hX.repU hq u1 u2 u3 u4 p).1) ((hX.chartU hq u1 u2 u3 u4).𝓕.agrees_parO (hX.repU hq u1 u2 u3 u4 p)) y v)) = evF 0 y (hX.cutU hq u1 u2 u3 u4 0 ξ) (shiftJ (NodedSurface.sigma (hX.chartU hq u1 u2 u3 u4).Y).j (MultiDisks.withK ((hX.chartU hq u1 u2 u3 u4).str (hX.repU hq u1 u2 u3 u4 p))).j y v) :=
  formOf_apply D' ⟨(hX.repU hq u1 u2 u3 u4 p), hp'⟩ (hX.cutU hq u1 u2 u3 u4 0 ξ) (hX.cutU_mem hq u1 u2 u3 u4 D D' hp hp' hξ) hy v

theorem mid_chartU {p : X.Sp 0} {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) : y ∈ ((hX.chartU hq u1 u2 u3 u4).𝓕.𝔅.necks (hX.chartU hq u1 u2 u3 u4).hB).mid (hatPar (hX.repU hq u1 u2 u3 u4 p).1) := hy

unseal EndSystem.sp EndBundle.sp in
theorem evF_cutU (y : (NodedSurface.sigma X.Y).S) (ξ : X.Fm 0) (v : E2) : (evF (hB := hX.hBS q) 0 y (hX.cutU hq u1 u2 u3 u4 0 ξ)) v = (evF (hB := X.hB) 0 y (hX.cutOp 0 ξ)) v := rfl

set_option maxHeartbeats 2000000 in
theorem formB_pr {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.repU hq u1 u2 u3 u4 p ∈ (hX.chartU hq u1 u2 u3 u4).O) (ξ : X.Fm 0) (hξ : ξ ∈ D.model.fib ⟨p, hp⟩) (y : (NodedSurface.sigma X.Y).S) (v : E2) :
    ((hX.formB hq u1 u2 u3 u4 D D' hp hp' ξ hξ).down.1 (ChartData.pr p y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v) : ℝ × E) =
      (hX.formU hq u1 u2 u3 u4 D D' hp hp' ξ hξ).down.1 (ChartData.pr (X := (hX.chartU hq u1 u2 u3 u4)) (hX.repU hq u1 u2 u3 u4 p) y) (MultiDisks.D (hX.chartU hq u1 u2 u3 u4).𝓕.𝔅.𝒟 (gluePar (hX.repU hq u1 u2 u3 u4 p).1) ((hX.chartU hq u1 u2 u3 u4).𝓕.agrees_parO (hX.repU hq u1 u2 u3 u4 p)) y v) := rfl

set_option maxHeartbeats 2000000 in
theorem data_u_chartU {p : X.Sp 0} (hp' : (hX.repU hq u1 u2 u3 u4 p) ∈ (hX.chartU hq u1 u2 u3 u4).O) (y : (NodedSurface.sigma X.Y).S) :
    glueQ (hB := hX.hBS q) X.β (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (X.𝓕.agrees_parO p) (hX.rep q p).1 (ChartData.pr p y) = (glued (X := (hX.chartU hq u1 u2 u3 u4)) (hX.repU hq u1 u2 u3 u4 p) hp').data.u (ChartData.pr (X := (hX.chartU hq u1 u2 u3 u4)) (hX.repU hq u1 u2 u3 u4 p) y) := rfl

/-- The equation for the values of the form of `T ξ`, with the data of `X`. -/
theorem formB_apply {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.repU hq u1 u2 u3 u4 p ∈ (hX.chartU hq u1 u2 u3 u4).O) (ξ : X.Fm 0) (hξ : ξ ∈ D.model.fib ⟨p, hp⟩) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) (v : E2) :
    embC X.L.emb J.Jtilde (glueQ (hB := hX.hBS q) X.β (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (X.𝓕.agrees_parO p) (hX.rep q p).1 (ChartData.pr p y))
      ((hX.formB hq u1 u2 u3 u4 D D' hp hp' ξ hξ).down.1 (ChartData.pr p y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v)) = evF 0 y (hX.cutOp 0 ξ) (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y v) :=
  (congr (congrArg (embC (E := E) X.L.emb J.Jtilde · : Q → ℝ × E → Cx (RN X.N)) (hX.data_u_chartU hq u1 u2 u3 u4 hp' y)) (hX.formB_pr hq u1 u2 u3 u4 D D' hp hp' ξ hξ y v)).trans
    ((hX.formU_apply hq u1 u2 u3 u4 D D' hp hp' ξ hξ (y := y) (hX.mid_chartU hq u1 u2 u3 u4 hy) v).trans (hX.evF_cutU hq u1 u2 u3 u4 y ξ (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y v)))

unseal EndSystem.sp EndBundle.sp in
set_option maxHeartbeats 1000000 in
/-- **The form of `T ξ`** is `0` on the marked sphere and the form of `ξ` off it. -/
theorem formB_pt {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.repU hq u1 u2 u3 u4 p ∈ (hX.chartU hq u1 u2 u3 u4).O) (ξ : X.Fm 0) (hξ : ξ ∈ D.model.fib ⟨p, hp⟩) (ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S) :
    (ζ ∈ ChartData.pr p '' X.sph → (hX.formB hq u1 u2 u3 u4 D D' hp hp' ξ hξ).down.1 ζ = 0) ∧ (ζ ∉ ChartData.pr p '' X.sph → (hX.formB hq u1 u2 u3 u4 D D' hp hp' ξ hξ).down.1 ζ = (D.formOf ⟨p, hp⟩ ξ hξ).down.1 ζ) := by
  have hv := fun y (hy : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) v => formOf_apply D ⟨p, hp⟩ ξ hξ hy v
  have hv' := fun y (hy : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) v => hX.formB_apply hq u1 u2 u3 u4 D D' hp hp' ξ hξ hy v
  exact hX.levelPart.free.cutF_pt X.hB X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) (hX.aS q) (hX.uS q) (hX.hBS q) (s' := (hX.rep q p).1.2.2.2) (mem_hatDom hp) (D.good p hp) (isBuilding hp) D.proper (wAt_mem hp) (hX.wAt_mem_chart hq u1 u2 u3 u4 hp') hX.exists_piece.choose_spec
    (fun y hy => hX.wAt_rep p hy) ξ (D.formOf ⟨p, hp⟩ ξ hξ).down.1 (hX.formB hq u1 u2 u3 u4 D D' hp hp' ξ hξ).down.1 hv hv' ζ

set_option maxHeartbeats 1000000 in
theorem exists_iso_formB {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.repU hq u1 u2 u3 u4 p ∈ (hX.chartU hq u1 u2 u3 u4).O) (hs : (glued p hp).sphereSet = ChartData.pr p '' X.sph) (h : (glued p hp).IsMarked) :
    ∃ f : Building.Iso ((glued p hp).setSphere h q) (⟨_, _, hX.isBld_rep hq u1 u2 u3 u4 hp'⟩ : Building H 3 (δ.δ 0).δ), (∀ ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S, f.φ.φ ζ = ζ) ∧
      ∀ ξ (hξ : ξ ∈ D.model.fib ⟨p, hp⟩), f.actCLE ((glued p hp).setSphereForm h q (D.formOf ⟨p, hp⟩ ξ hξ)) = hX.formB hq u1 u2 u3 u4 D D' hp hp' ξ hξ := by
  obtain ⟨f, hf⟩ := hX.exists_iso_self hp (hX.isBld_rep hq u1 u2 u3 u4 hp') hs h
  refine ⟨f, hf, fun ξ hξ => ?_⟩
  have h1 := hX.formB_pt hq u1 u2 u3 u4 D D' hp hp' ξ hξ
  exact actCLE_setSphereForm (h₁ := isBuilding hp) (h₂ := hX.isBld_rep hq u1 u2 u3 u4 hp') h f hf (D.formOf ⟨p, hp⟩ ξ hξ) (hX.formB hq u1 u2 u3 u4 D D' hp hp' ξ hξ) fun ζ => ⟨fun hz => (h1 ζ).1 (hs.subset hz), fun hz => (h1 ζ).2 fun h3 => hz (hs.superset h3)⟩

set_option maxHeartbeats 4000000 in
/-- **The map between the charts on the forms.** For `p` with a marked sphere there is an isomorphism from the building of `X` at `p` with the constant map `q` on the marked sphere to the building of `X_q` at `ρ_q(p)`; it is the identity on the points, and it carries the form of `ξ`, set to `0` on the marked sphere, to the form of `T ξ`, for all `ξ`. -/
theorem exists_iso_formU {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.repU hq u1 u2 u3 u4 p ∈ (hX.chartU hq u1 u2 u3 u4).O) (hs : (glued p hp).sphereSet = ChartData.pr p '' X.sph) (h : (glued p hp).IsMarked) :
    ∃ f : Building.Iso ((glued p hp).setSphere h q) (glued (X := hX.chartU hq u1 u2 u3 u4) (hX.repU hq u1 u2 u3 u4 p) hp'), (∀ ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S, f.φ.φ ζ = ζ) ∧
      ∀ ξ (hξ : ξ ∈ D.model.fib ⟨p, hp⟩), f.actCLE ((glued p hp).setSphereForm h q (D.formOf ⟨p, hp⟩ ξ hξ)) = D'.formOf ⟨hX.repU hq u1 u2 u3 u4 p, hp'⟩ (hX.cutU hq u1 u2 u3 u4 0 ξ) (hX.cutU_mem hq u1 u2 u3 u4 D D' hp hp' hξ) :=
  hX.exists_iso_formB hq u1 u2 u3 u4 D D' hp hp' hs h

end ChartData.IsSphereChart

end SFT
