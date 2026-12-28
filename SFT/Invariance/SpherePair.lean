import SFT.Invariance.SphereGlued
import SFT.Invariance.SphereFormPair
import SFT.Perturbation.PlainNear
import SFT.Invariance.ChartPairSupports

/-!
# The map between the charts with two values on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 15 and 18.

Let `X` be a chart which is adapted to the marked sphere `C`, and let `X_q` be the chart with the value `q` on `C`. The map `ρ_q` from the parameters of `X` to those of `X_q` replaces the values on `C` by `(ℓ(ũ), q)`. The operator `T` sets the forms to `0` on `C`.

* `chartU`: the chart `X_q` with a smaller neighbourhood of the centre; `cutOp`: the operator `T`.
* `exists_iso_self`: the building of `X_q` at `ρ_q(p)` is the building of `X` at `p` with the constant map `q` on the marked sphere.
* `actCLE_setSphereForm`: a form which is set to `0` on the marked sphere, carried by an isomorphism which is the identity on the points.
* **`cutOp_mem`**: `T` maps the fibre over `p` to the fibre over `ρ_q(p)`.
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

/-- An isomorphism which is the identity on the points is the identity on the tangent vectors. -/
theorem _root_.SFT.NodedSurface.Iso.D_eq_self {X : NodedSurface} (φ : X.Iso X) (h : ∀ x, φ.φ x = x) (x : X.S) (v : E2) : φ.D x v = v := by
  have h1 : (φ.φ : X.S → X.S) = id := funext h
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.φ x v = v
  rw [h1, mfderiv_id]; rfl

/-- **The action of an isomorphism of two buildings on the same surface which is the identity on the points.** -/
theorem actCLE_same {S : NodedSurface} {B₁ B₂ : BuildingData H S} {h₁ : B₁.IsBuilding 3 (δ.δ 0).δ} {h₂ : B₂.IsBuilding 3 (δ.δ 0).δ} (f : Building.Iso (⟨S, B₁, h₁⟩ : Building H 3 (δ.δ 0).δ) ⟨S, B₂, h₂⟩) (hf : ∀ ζ : S.S, f.φ.φ ζ = ζ)
    {e : (⟨S, B₁, h₁⟩ : Building H 3 (δ.δ 0).δ).Forms} {e' : (⟨S, B₂, h₂⟩ : Building H 3 (δ.δ 0).δ).Forms} (h : ∀ ζ : S.S, e'.down.1 ζ = e.down.1 ζ) : f.actCLE e = e' := by
  refine Building.Forms.ext_eval fun ζ v => ?_
  have hD : f.φ.D ζ v = v := by
    have h2 : (f.φ.φ : S.S → S.S) = id := funext hf
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f.φ.φ : S.S → S.S) ζ v = v
    rw [h2, mfderiv_id]; rfl
  have h3 : (f.actCLE e).eval (f.φ.φ ζ) (f.φ.D ζ v) = e.eval ζ v := Building.Iso.act_apply_φ f e.down ζ v
  rw [hD, show f.φ.φ ζ = ζ from hf ζ] at h3
  exact h3.trans (congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) (h ζ)).symm

/-- **The form with the value `0` on the marked sphere, carried by such an isomorphism.** -/
theorem actCLE_setSphereForm {S : NodedSurface} {B₁ B₂ : BuildingData H S} {h₁ : B₁.IsBuilding 3 (δ.δ 0).δ} {h₂ : B₂.IsBuilding 3 (δ.δ 0).δ} {q : Q} (h : (⟨S, B₁, h₁⟩ : Building H 3 (δ.δ 0).δ).IsMarked)
    (f : Building.Iso ((⟨S, B₁, h₁⟩ : Building H 3 (δ.δ 0).δ).setSphere h q) (⟨S, B₂, h₂⟩ : Building H 3 (δ.δ 0).δ)) (hf : ∀ ζ : S.S, f.φ.φ ζ = ζ) (e : (⟨S, B₁, h₁⟩ : Building H 3 (δ.δ 0).δ).Forms) (e' : (⟨S, B₂, h₂⟩ : Building H 3 (δ.δ 0).δ).Forms)
    (h0 : ∀ ζ : S.S, (ζ ∈ (⟨S, B₁, h₁⟩ : Building H 3 (δ.δ 0).δ).sphereSet → e'.down.1 ζ = 0) ∧ (ζ ∉ (⟨S, B₁, h₁⟩ : Building H 3 (δ.δ 0).δ).sphereSet → e'.down.1 ζ = e.down.1 ζ)) :
    f.actCLE (setSphereForm (⟨S, B₁, h₁⟩ : Building H 3 (δ.δ 0).δ) h q e) = e' := by
  refine actCLE_same f hf fun ζ => ?_
  by_cases hz : ζ ∈ (⟨S, B₁, h₁⟩ : Building H 3 (δ.δ 0).δ).sphereSet
  · exact ((h0 ζ).1 hz).trans (setSphereForm_mem h e hz).symm
  · exact ((h0 ζ).2 hz).trans (setSphereForm_notMem h e hz).symm

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i) {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
  {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)

/-- The chart with the value `q` on the marked sphere, with the smaller neighbourhood `U`. -/
abbrev chartU : ChartData δ := (hX.chart q hq).withU U u1 u2 u3 u4

/-- The operator which sets the forms to `0` on the marked sphere. -/
def cutOp : ScOperator X.Fm X.Fm := hX.levelPart.free.cutF X.N X.hB

theorem rep_mem_chartU {p : X.Sp 0} (hp : p ∈ X.O) (h : hX.rep q p ∈ U) : hX.rep q p ∈ (hX.chartU hq u1 u2 u3 u4).O := by
  rw [show (hX.chartU hq u1 u2 u3 u4).O = (hX.chart q hq).O ∩ U from withU_O u1 u2 u3 u4]; exact ⟨hX.rep_mem_of_mem hq hp (u4 h), h⟩

/-- The glued maps agree off the sphere. -/
theorem wAt_rep (p : X.Sp 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.sph) :
    wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) (hX.rep q p).1 X.β y = wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y := by
  obtain ⟨c, hc⟩ := hX.exists_piece
  exact congrArg Prod.snd (glueMap_replL hX.levelPart (X.𝓕.agrees_parO p) q p.1 _ fun y' hy' h => hy (by rw [hc] at h ⊢; exact hy'.symm.trans h))

/-- The glued data of the chart with the value `q` at a parameter `p`. -/
abbrev IsBld (q : Q) (p : X.Sp 0) : Prop := (glueBuilding (hB := hX.hBS q) X.β (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (X.𝓕.agrees_parO p) (hX.rep q p).1).IsBuilding 3 (δ.δ 0).δ

theorem isBld_rep {p : X.Sp 0} (hp' : hX.rep q p ∈ (hX.chartU hq u1 u2 u3 u4).O) : hX.IsBld q p := isBuilding (X := hX.chartU hq u1 u2 u3 u4) hp'

set_option maxHeartbeats 1000000 in
/-- **The building of `X_q` at `ρ_q(p)`** is the building of `X` at `p` with the constant map `q` on the marked sphere. -/
theorem exists_iso_self {p : X.Sp 0} (hp : p ∈ X.O) (hb : hX.IsBld q p) (hs : (glued p hp).sphereSet = pr p '' X.sph) (h : (glued p hp).IsMarked) :
    ∃ f : Building.Iso ((glued p hp).setSphere h q) (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ), ∀ ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S, f.φ.φ ζ = ζ := by
  have h1 : (glueBuilding (hB := X.hB) X.β (X.𝓕.𝔅.withMaps X.B.a X.B.u) (X.L.withMaps X.B.a X.B.u) (X.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ := isBuilding hp
  have h2 : (glueBuilding (hB := hX.hBS q) X.β (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (X.𝓕.agrees_parO p) ((p.1.1, p.1.2.1, replL hX.levelPart X.𝓕.𝔅 X.L q p.1.2.2) : (GSp δ X.hB X.N) 0)).IsBuilding 3 (δ.δ 0).δ := hb
  have h4 := hX.sphereLevel_glued hp hs h
  have h5 := exists_iso_replL (q := q) (x := p.1) hX.levelPart X.hβ (X.𝓕.agrees_parO p) X.hB (hX.hBS q) hX.exists_piece.choose_spec (fun y hy => hX.uS_notMem hy) h1 h2 h hs h4
  exact h5

variable (D : X.FormData) (D' : (hX.chartU hq u1 u2 u3 u4).FormData)

theorem isCxProj_chart : IsCxProj J.Jtilde X.L.emb D'.Pr := D'.isCxProj

theorem wAt_mem_chart {p : X.Sp 0} (hp' : hX.rep q p ∈ (hX.chartU hq u1 u2 u3 u4).O) : ∀ y ∉ (endSystem δ (hX.hBS q)).pts, y ∈ ((X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)).necks (hX.hBS q)).kept (hatPar (hB := hX.hBS q) (hX.rep q p).1) →
    wAt (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (hX.hBS q) (k := X.str p) (X.𝓕.agrees_parO p) (hX.rep q p).1 X.β y ∈ range X.L.emb := wAt_mem (X := hX.chartU hq u1 u2 u3 u4) hp'

set_option maxHeartbeats 4000000 in
theorem mem_fib_chart {p : X.Sp 0} (hp' : hX.rep q p ∈ (hX.chartU hq u1 u2 u3 u4).O) (ξ : X.Fm 0) : ξ ∈ D'.model.fib ⟨hX.rep q p, hp'⟩ ↔
    ξ ∈ gluedFib X.hβ (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (hX.hBS q) (k := X.str p) (X.𝓕.agrees_parO p) D'.Pr (hX.rep q p).1 := D'.mem_fib_iff ⟨hX.rep q p, hp'⟩ ξ

theorem cutOp_gluedFib {Pr Pr' : RN X.N → Cx (RN X.N) →L[ℝ] Cx (RN X.N)} (a : IsCxProj J.Jtilde X.L.emb Pr) (b : IsCxProj J.Jtilde X.L.emb Pr') {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.rep q p ∈ (hX.chartU hq u1 u2 u3 u4).O) {ξ : X.Fm 0}
    (h1 : ξ ∈ gluedFib X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) Pr p.1) :
    hX.cutOp 0 ξ ∈ gluedFib X.hβ (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (hX.hBS q) (k := X.str p) (X.𝓕.agrees_parO p) Pr' (hX.rep q p).1 :=
  hX.levelPart.free.cutF_mem_withMaps X.hB X.hβ X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) (hX.aS q) (hX.uS q) (hX.hBS q) (s' := (hX.rep q p).1.2.2.2) (mem_hatDom hp) a b (hX.wAt_mem_chart hq u1 u2 u3 u4 hp') (fun y hy => hX.wAt_rep p hy) h1

/-- **`T` maps the fibre over `p` to the fibre over `ρ_q(p)`**. -/
theorem cutOp_mem {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.rep q p ∈ (hX.chartU hq u1 u2 u3 u4).O) {ξ : X.Fm 0} (h : ξ ∈ D.model.fib ⟨p, hp⟩) : hX.cutOp 0 ξ ∈ D'.model.fib ⟨hX.rep q p, hp'⟩ :=
  (hX.mem_fib_chart hq u1 u2 u3 u4 D' hp' _).2 (hX.cutOp_gluedFib hq u1 u2 u3 u4 D.isCxProj (hX.isCxProj_chart hq u1 u2 u3 u4 D') hp hp' ((D.mem_fib_iff ⟨p, hp⟩ ξ).1 h))

end ChartData.IsSphereChart

end SFT
