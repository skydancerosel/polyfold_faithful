import SFT.Building.RetractBundle
import SFT.Building.FormAction
import SFT.Building.ChartData
import SFT.Building.CRDomain
import SFT.Building.LimitFamily

/-!
# The strong bundle over the parameter space of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; blueprint for the stable buildings, 14.5, 15.1 and 15.2.

Let `X` be the data for a chart at a building, `O` its parameter space, and `p ↦ Ψ(p)` the gluing.

* **`ChartData.FormData`**: a projection `Pr` onto the image of `T(ℝ × Q) ⊗ ℂ`, and the hypotheses on the structures `j(v)` of the domain under which the fibres are those of the glued buildings.
* **`FormData.model`**: the strong bundle model over `O`; `mem_fib_iff`: its fibre over `p` is the fibre `{ξ | ρ_a ξ = ξ, Pr(w_p) ξ = ξ}` of `GluedFibre.lean`.
* **`FormData.fibreEquiv`**: the linear isomorphism `ξ ↦ ⊕̂(ξ) ∘ χ` from the fibre over `p` onto the `(0,1)`-forms along `Ψ(p)` of class `(2 + m, δ_m)`, for `m ≤ m₀ + 1` if `Ψ(p)` is of class
  `(3 + m₀, δ_{m₀})`; `m = 0, 1` without a hypothesis: `fibreEquiv₀`.
* **`FormData.act_mem_fib`**, **`FormData.fibreEquiv_act`**: `(p, ξ) ↦ (f ∗ p, ξ ∘ Tf⁻¹)` preserves the fibres, and corresponds to the isomorphism `Ψ(p) → Ψ(f ∗ p)`, `[y] ↦ [f(y)]`.
* **`ChartData.CRData`**: `FormData` with an sc-smooth section of the model which corresponds to the Cauchy–Riemann section `Ψ(p) ↦ ½ (T ũ + J̃ T ũ j)`; **`CRData.sec_act`**: it is equivariant.
* **`ChartData.exists_nhds_crData`**: such data exist for all sufficiently small parameter sets `U`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

/-! ## 1. The fibres -/

/-- The structures `j(v)` of the pieces at the parameter `p`. -/
abbrev str (X : ChartData δ) (p : X.Sp 0) : ∀ c, AlmostComplexStructure E2 (X.Y c).S := fun c => (X.𝓕.S.G c).𝔡.j (X.𝓕.parO p c).1.2

/-- The space of the forms on the surface before gluing. -/
abbrev Fm (X : ChartData δ) : ScBanach := formSc X.N δ X.hB

/-- **The data for the bundle over a chart**: a projection onto the image of `T(ℝ × Q) ⊗ ℂ`, and the hypotheses on the structures `j(v)`. -/
structure FormData (X : ChartData δ) where
  proper : IsProperEmbedding E X.L.emb
  Pr : RN X.N → Cx (RN X.N) →L[ℝ] Cx (RN X.N)
  isCxProj : IsCxProj J.Jtilde X.L.emb Pr
  good : ∀ p ∈ X.O, IsGoodStructure X.B (X.str p)

variable {X : ChartData δ}

theorem mem_hatDom {p : X.Sp 0} (hp : p ∈ X.O) : p.1 ∈ hatDom X.hB := tauDom_subset_hatDom X.𝓕.𝔅 X.L X.hB X.hβ (tgtRet_subset (tgtDom_of_mem hp))

theorem tgt_eq {p : X.Sp 0} (hp : p ∈ X.O) : tgt X.hβ X.𝓕.𝔅 X.R X.hB p.1 = p.1 := (mem_O_iff.1 hp).1.2.2.2.1

theorem wAt_mem {p : X.Sp 0} (hp : p ∈ X.O) : ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) →
    wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y ∈ range X.L.emb :=
  fun y hy hyk => (isBundleBase_tgt X.hβ X.R (X.𝓕.agrees_parO p)).value p.1 (tgtDom_of_mem hp) (tgt_eq hp) y hy hyk

namespace FormData

variable (D : X.FormData)

/-- The retraction of the model over the maps into `ℝ × Q`. -/
private def bR : (GSp δ X.hB X.N) 0 × X.Fm 0 → (GSp δ X.hB X.N) 0 × X.Fm 0 :=
  bundleRet X.hβ (isBundleBase_tgt X.hβ X.R fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) D.isCxProj.isProjFamily

private lemma isStrong_bR : IsStrongBundleRetraction (E := GSp δ X.hB X.N) (F := X.Fm) (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U D.bR :=
  isStrongBundleRetraction_bundleRet _ _ _

private lemma bR_fst (y : (GSp δ X.hB X.N) 0 × X.Fm 0) : (D.bR y).1 = tgt X.hβ X.𝓕.𝔅 X.R X.hB y.1 := bundleRet_fst _ _ _ y

private lemma mem_base {x : (GSp δ X.hB X.N) 0} : x ∈ (D.isStrong_bR.baseRetraction (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).relOpen).retract ↔
    x ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB ∧ tgt X.hβ X.𝓕.𝔅 X.R X.hB x = x := by
  rw [ScRetraction.mem_retract_iff]
  exact and_congr_right fun _ => by rw [IsStrongBundleRetraction.baseRetraction_apply, bR_fst]

private lemma isMap_fst : IsScSmoothRetractMap X.Sp {p | ∀ m, 0 ≤ p.1.1 m} X.retr.retract (GSp δ X.hB X.N) {x | ∀ m, 0 ≤ x.1 m}
    (D.isStrong_bR.baseRetraction (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).relOpen).retract Prod.fst :=
  (ScBanach.prodFstOp _ _).isScSmoothRetractMap X.retr.isScRetract fun _ hp => D.mem_base.2 ⟨tgtDom_of_mem hp, tgt_eq hp⟩

/-- **The strong bundle model over `O`**: `R(p, ξ) = (r(p), 𝑓̂(Pr(w_{r(p)}) · ⊕̂ξ))`. -/
def model : RetractBundle X.Sp X.Fm {p | ∀ m, 0 ≤ p.1.1 m} X.O where
  U := X.retr.U
  R := pullbackRetraction D.bR X.retr Prod.fst
  relOpen := X.retr.relOpen
  isRetraction := isStrongBundleRetraction_pullback _ D.isStrong_bR X.retr D.isMap_fst
  retract_eq := by
    ext p
    rw [ScRetraction.mem_retract_iff]
    exact X.retr.mem_retract_iff.symm

theorem model_R (p : X.Sp 0) (ξ : X.Fm 0) : (D.model.R (p, ξ)).1 = X.retr p := rfl

/-- **The fibre over `p`**: the forms `ξ` with `ρ_a ξ = ξ`, and `Pr(w_p) ξ = ξ` at the points used for the glued surface. -/
theorem mem_fib_iff (p : X.O) (ξ : X.Fm 0) : ξ ∈ D.model.fib p ↔ ξ ∈ gluedFib X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) D.Pr p.1.1 := by
  have h1 : X.retr p.1 = p.1 := X.retr.apply_eq_self_of_mem_retract p.2
  rw [RetractBundle.mem_fib]
  change (D.bR ((X.retr p.1).1, ξ)).2 = ξ ↔ _
  rw [h1, ← gluedFib_congr X.hβ (fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) (X.𝓕.agrees_parO p.1) (mem_hatDom p.2)]
  have h2 := bundleRet_eq_self_iff_mem X.hβ X.𝓕.𝔅 X.L X.hB _ (isBundleBase_tgt X.hβ X.R fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) D.isCxProj.isProjFamily
    (x := p.1.1) (tgtDom_of_mem p.2) ξ
  constructor
  · intro h
    exact (h2.1 (Prod.ext ((D.bR_fst _).trans (tgt_eq p.2)) h)).2
  · intro h
    exact congrArg Prod.snd (h2.2 ⟨tgt_eq p.2, h⟩)

theorem fib_eq (p : X.O) : D.model.fib p = gluedFib X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) D.Pr p.1.1 := Submodule.ext (D.mem_fib_iff p)

instance fibAddCommGroup (x : ULift.{1} X.O) : AddCommGroup (D.model.proj ⁻¹' {x}) := D.model.fibAddCommGroup x

instance fibModule (x : ULift.{1} X.O) : Module ℝ (D.model.proj ⁻¹' {x}) := D.model.fibModule x

theorem mem_level_iff (p : X.O) {m : ℕ} (ξ : X.Fm m) : ξ ∈ X.Fm.levelSub (D.model.fib p) m ↔ ξ ∈ X.Fm.levelSub (gluedFib X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) D.Pr p.1.1) m := by
  rw [D.fib_eq]

/-! ## 2. The fibres are the forms along the glued buildings -/

variable (p : X.O) {m₀ m : ℕ}

/-- **The fibrewise bijection `ξ ↦ ⊕̂(ξ) ∘ χ`** (14.5) from the fibre of the model over `p` onto the space `μ` of the `(0,1)`-forms along `Ψ(p)` of class `(2 + m, δ_m)`, on all levels `m ≤ m₀ + 1` if
`Ψ(p)` is of class `(3 + m₀, δ_{m₀})`. -/
def fibreEquiv (hl : (glued p.1 p.2).IsLevel δ m₀) (hm : m ≤ m₀ + 1) : X.Fm.levelSub (D.model.fib p) m ≃ₗ[ℝ] (glued p.1 p.2).mu δ m :=
  (LinearEquiv.ofEq _ _ (congrArg (fun S => X.Fm.levelSub S m) (D.fib_eq p))).trans
    (SFT.fibreEquiv X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) (mem_hatDom p.2) (D.good p.1 p.2) (isBuilding p.2) D.proper D.isCxProj (wAt_mem p.2) hl hm)

theorem fibreEquiv_eq (hl : (glued p.1 p.2).IsLevel δ m₀) (hm : m ≤ m₀ + 1) (ξ : X.Fm.levelSub (D.model.fib p) m) (h : ξ.1 ∈ X.Fm.levelSub (gluedFib X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) D.Pr p.1.1) m) :
    D.fibreEquiv p hl hm ξ =
      SFT.fibreEquiv X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) (mem_hatDom p.2) (D.good p.1 p.2) (isBuilding p.2) D.proper D.isCxProj (wAt_mem p.2) hl hm ⟨ξ.1, h⟩ := rfl

/-- On the levels `0` and `1`, the two filtrations of the strong bundle at level `0`, there is no hypothesis on `p`. -/
abbrev fibreEquiv₀ (hm : m ≤ 1) : X.Fm.levelSub (D.model.fib p) m ≃ₗ[ℝ] (glued p.1 p.2).mu δ m := D.fibreEquiv p (m₀ := 0) Building.isLevel_zero hm

/-- **The values of the bijection** at the points `y` with `s < R/2 + 1`; the images of these points cover the glued surface. -/
theorem fibreEquiv_apply (hl : (glued p.1 p.2).IsLevel δ m₀) (hm : m ≤ m₀ + 1) (ξ : X.Fm.levelSub (D.model.fib p) m) {y : (NodedSurface.sigma X.Y).S}
    (hy : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1.1)) (v : E2) :
    embC X.L.emb J.Jtilde ((glued p.1 p.2).data.u (pr p.1 y)) ((D.fibreEquiv p hl hm ξ).1 (pr p.1 y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1.1) (X.𝓕.agrees_parO p.1) y v)) =
      evF m y ξ.1 (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p.1)).j y v) :=
  SFT.fibreEquiv_apply X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) (mem_hatDom p.2) (D.good p.1 p.2) (isBuilding p.2) D.proper D.isCxProj (wAt_mem p.2) hl hm _ hy v

/-- **The bijections on the levels are compatible with the inclusions of the levels.** -/
theorem fibreEquiv_val_eq {m' : ℕ} (hl : (glued p.1 p.2).IsLevel δ m₀) (hm : m ≤ m₀ + 1) (hm' : m' ≤ m₀ + 1) (ξ : X.Fm.levelSub (D.model.fib p) m) (ξ' : X.Fm.levelSub (D.model.fib p) m')
    (e : X.Fm.toBase m ξ.1 = X.Fm.toBase m' ξ'.1) : (D.fibreEquiv p hl hm ξ).1 = (D.fibreEquiv p hl hm' ξ').1 := by
  rw [D.fibreEquiv_eq p hl hm ξ ((D.mem_level_iff _ _).1 ξ.2), D.fibreEquiv_eq p hl hm' ξ' ((D.mem_level_iff _ _).1 ξ'.2)]
  exact SFT.fibreEquiv_val_eq X.hβ (X.𝓕.agrees_parO p.1) (mem_hatDom p.2) (D.good p.1 p.2) (isBuilding p.2) D.proper D.isCxProj (wAt_mem p.2) hl hm hm' _ _ e

/-! ## 3. The action of the group -/

variable (f : X.Aut) {p} {p' : X.O} (e : p'.1 = act f p.1)
include e

/-- **`ξ ↦ ξ ∘ Tf⁻¹` maps the fibre over `p` to the fibre over `f ∗ p`**, on every level. -/
theorem act_mem_level {ξ : X.Fm m} (hξ : ξ ∈ X.Fm.levelSub (D.model.fib p) m) : formAct f m ξ ∈ X.Fm.levelSub (D.model.fib p') m := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨p', hp'⟩ := p'
  change p' = _ at e
  subst e
  rw [D.fib_eq] at hξ ⊢
  obtain ⟨θ, h1, h2⟩ := BuildingFamily.exists_pulled' X.h₀ X.hP f
  exact formAct_mem_level f h1 (h2 p) (BuildingFamily.base_eq X.hL f) X.hβ (X.𝓕.agrees_parO p) (X.𝓕.agrees_parO _) (mem_hatDom hp) (mem_hatDom hp')
    (fun y hy hy' => BuildingFamily.glueMap_smulP X.h₀ X.hP X.hL f (mem_glueDom hp) (goodAt hp).param X.hβ hy hy') hξ

theorem act_mem_fib {ξ : X.Fm 0} (hξ : ξ ∈ D.model.fib p) : formAct f 0 ξ ∈ D.model.fib p' := D.act_mem_level (m := 0) f e hξ

omit e in
private theorem fibreEquiv_act_aux {p : X.Sp 0} (hp : p ∈ X.O) (hp' : act f p ∈ X.O) {m₀' : ℕ} (hl : (glued p hp).IsLevel δ m₀) (hl' : (glued _ hp').IsLevel δ m₀') (hm : m ≤ m₀ + 1) (hm' : m ≤ m₀' + 1)
    (Φ : Building.Iso (glued p hp) (glued _ hp')) (hΦ : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), Φ.φ.φ (pr p y) = pr (act f p) (f.φ.φ y)) (ξ : X.Fm m)
    (h3 : formAct f m ξ ∈ X.Fm.levelSub (gluedFib X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO (act f p)) D.Pr (act f p).1) m)
    (h4 : ξ ∈ X.Fm.levelSub (gluedFib X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) D.Pr p.1) m) :
    SFT.fibreEquiv X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO _) (mem_hatDom hp') (D.good _ hp') (isBuilding hp') D.proper D.isCxProj (wAt_mem hp') hl' hm' ⟨_, h3⟩ =
      Φ.act m (SFT.fibreEquiv X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) (mem_hatDom hp) (D.good _ hp) (isBuilding hp) D.proper D.isCxProj (wAt_mem hp) hl hm ⟨ξ, h4⟩) := by
  obtain ⟨θ, h1, h2⟩ := BuildingFamily.exists_pulled' X.h₀ X.hP f
  have hw := fun y hy hy' => BuildingFamily.glueMap_smulP X.h₀ X.hP X.hL f (mem_glueDom hp) (goodAt hp).param X.hβ (y := y) hy hy'
  have hd := fun y hy => (BuildingFamily.mem_dom_smulP X.h₀ X.hP X.hL f (mem_glueDom hp) (goodAt hp).param y).2 hy
  exact fibreEquiv_formAct f h1 (h2 p) (BuildingFamily.base_eq X.hL f) X.hβ (X.𝓕.agrees_parO p) (X.𝓕.agrees_parO _) (mem_hatDom hp) (mem_hatDom hp')
    hw (D.good _ hp) (D.good _ hp') (isBuilding hp) (isBuilding hp') D.proper D.isCxProj (wAt_mem hp) (wAt_mem hp') hl hl' hm hm' Φ hd hΦ ⟨ξ, h4⟩

/-- **The action on the fibres is the action of the isomorphism `Φ : Ψ(p) → Ψ(f ∗ p)`, `[y] ↦ [f(y)]`,** on the forms along the glued buildings. -/
theorem fibreEquiv_act {m₀' : ℕ} (hl : (glued p.1 p.2).IsLevel δ m₀) (hl' : (glued p'.1 p'.2).IsLevel δ m₀') (hm : m ≤ m₀ + 1) (hm' : m ≤ m₀' + 1) (Φ : Building.Iso (glued p.1 p.2) (glued p'.1 p'.2))
    (hΦ : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1), Φ.φ.φ (pr p.1 y) = pr p'.1 (f.φ.φ y)) (ξ : X.Fm.levelSub (D.model.fib p) m) :
    D.fibreEquiv p' hl' hm' ⟨formAct f m ξ.1, D.act_mem_level f e ξ.2⟩ = Φ.act m (D.fibreEquiv p hl hm ξ) := by
  obtain ⟨p', hp'⟩ := p'
  change p' = _ at e
  subst e
  have h3 := (D.mem_level_iff _ _).1 (D.act_mem_level (p' := ⟨_, hp'⟩) f rfl ξ.2)
  have h4 := (D.mem_level_iff _ _).1 ξ.2
  have h5 := D.fibreEquiv_act_aux f p.2 hp' hl hl' hm hm' Φ hΦ ξ.1 h3 h4
  have h6 := D.fibreEquiv_eq _ hl hm ξ h4
  have h7 := D.fibreEquiv_eq ⟨_, hp'⟩ hl' hm' ⟨formAct f m ξ.1, D.act_mem_level (p' := ⟨_, hp'⟩) f rfl ξ.2⟩ h3
  rw [h6]
  exact h7.trans h5

end FormData

/-! ## 4. The Cauchy–Riemann section -/

/-- **The data for the bundle with the Cauchy–Riemann section** (15.2): `s : O → F` is sc-smooth on the model, and `fibreEquiv` maps `s(p)` to `½ (T ũ + J̃ T ũ j)` on `Ψ(p)`. -/
structure CRData (X : ChartData δ) extends X.FormData where
  s : X.Sp 0 → X.Fm 0
  mem_fib : ∀ p : X.O, s p.1 ∈ toFormData.model.fib p
  smooth : IsScSmooth X.retr.U fun p => s (X.retr p)
  cr : ∀ p : X.O, (toFormData.fibreEquiv₀ p (m := 0) (Nat.zero_le 1) ⟨s p.1, mem_fib p⟩).1 = (glued p.1 p.2).crSection δ

namespace CRData

variable (D : X.CRData)

theorem model_sec : ∀ p ∈ X.O, D.model.R (p, D.s p) = (p, D.s p) := fun p hp => (D.model.mem_K_iff.1 ⟨hp, (D.model.mem_fib (u := ⟨p, hp⟩)).1 (D.mem_fib ⟨p, hp⟩)⟩).2

/-- **The section is an sc-smooth section of the strong bundle over `O`** (15.2 in the chart). -/
theorem isScSmoothSection (o : X.O) : (D.model.bundle o).IsScSmoothSection (D.model.sec D.model_sec) := D.model.isScSmoothSection_sec o D.model_sec D.smooth

/-- **The section is equivariant**: `s(f ∗ p) = s(p) ∘ Tf⁻¹`. -/
theorem sec_act (f : X.Aut) {p p' : X.O} (e : p'.1 = act f p.1) : D.s p'.1 = formAct f 0 (D.s p.1) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Building.Iso (glued p.1 p.2) (glued p'.1 p'.2), ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1), Φ.φ.φ (pr p.1 y) = pr p'.1 (f.φ.φ y) := by
    obtain ⟨p, hp⟩ := p
    obtain ⟨p', hp'⟩ := p'
    change p' = _ at e
    subst e
    exact BuildingFamily.exists_canonIso X.h₀ X.hP X.hL f (mem_glueDom hp) (goodAt hp).param X.hβ (glueMap_mem_of_tgt_eq _ (tgtDom_of_mem hp) (tgt_eq hp)) (isBuilding hp) (isBuilding hp')
  have h1 := D.fibreEquiv_act f e Building.isLevel_zero Building.isLevel_zero (Nat.zero_le 1) (Nat.zero_le 1) Φ hΦ ⟨D.s p.1, D.mem_fib p⟩
  have h2 := (D.fibreEquiv₀ p' (m := 0) (Nat.zero_le 1)).injective (a₁ := ⟨D.s p'.1, D.mem_fib p'⟩) (a₂ := ⟨formAct f 0 (D.s p.1), D.act_mem_level f e (D.mem_fib p)⟩) (by
    refine Subtype.ext ((D.cr p').trans (Eq.trans ?_ (congrArg Subtype.val h1).symm))
    refine (Building.pushForm_crSection Φ).trans ?_
    exact congrArg (pushForm (ℝ × E) Φ.φ) (D.cr p).symm)
  exact congrArg Subtype.val h2

end CRData

/-- **The data exist for all sufficiently small parameter sets** (14.5, 15.2). -/
theorem exists_nhds_crData (X : ChartData δ) (hΦ : IsProperEmbedding E X.L.emb) : ∃ W ∈ 𝓝 X.center, ∀ (U : Set (X.Sp 0)) (h1 : IsOpen U) (h2 : X.center ∈ U) (h3 : X.𝓕.IsInvariant X.h₀ X.hP U) (h4 : U ⊆ X.U),
    U ⊆ W → Nonempty (X.withU U h1 h2 h3 h4).CRData := by
  obtain ⟨𝒥, hJ, hE⟩ := exists_isCRField (J := J) X.hB X.L hΦ
  obtain ⟨Pr, hPr⟩ := exists_isCxProj hΦ J.toCylJ.smooth J.toCylJ.sq
  obtain ⟨Ω, hk, ξ, hΩ, h0, -, hs, hξ⟩ := X.𝓕.exists_crSection X.hβ X.L X.hB hJ hE
  refine ⟨{p | p.2 ∈ Ω}, (hΩ.preimage continuous_snd).mem_nhds h0, fun U h1 h2 h3 h4 hU => ?_⟩
  set X' := X.withU U h1 h2 h3 h4 with hX'
  have hO : ∀ p ∈ X'.O, p.2 ∈ Ω := fun p hp => hU (O_subset hp)
  have hstr : ∀ p ∈ X'.O, (fun c => (X.𝓕.S.G c).𝔡.j (p.2 c)) = X'.str p := fun p hp => funext fun c => by
    have h5 : (X.𝓕.parO p c).1 = X.𝓕.famPar p c := optO_val _ ((goodAt hp).param c)
    change _ = (X.𝓕.S.G c).𝔡.j (X.𝓕.parO p c).1.2
    rw [h5]; rfl
  have hgood : ∀ p ∈ X'.O, IsGoodStructure X.B (X'.str p) := fun p hp => hstr p hp ▸ hk.isGoodStructure (hO p hp)
  let D : X'.FormData := ⟨hΦ, Pr, hPr, hgood⟩
  have key : ∀ (p : X'.Sp 0) (hp : p ∈ X'.O) (k : ∀ c, AlmostComplexStructure E2 (X.Y c).S) (_ : (fun c => (X.𝓕.S.G c).𝔡.j (p.2 c)) = k) (h5 : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c)) (h6 : IsGoodStructure X.B k)
      (h : (glueBuilding X.β X.𝓕.𝔅 X.L h5 p.1).IsBuilding 3 (δ.δ 0).δ)
      (hA : ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → wAt X.𝓕.𝔅 X.L X.hB h5 p.1 X.β y ∈ range X.L.emb),
      ∃ h7 : ξ p ∈ gluedFib X.hβ X.𝓕.𝔅 X.L X.hB h5 Pr p.1, ∀ hl : (gluedB X.𝓕.𝔅 X.L X.hB h5 h).IsLevel δ 0,
        (SFT.fibreEquiv X.hβ X.𝓕.𝔅 X.L X.hB h5 (mem_hatDom (X := X') hp) h6 h hΦ hPr hA hl (Nat.zero_le (0 + 1)) ⟨ξ p, h7⟩).1 = (gluedB X.𝓕.𝔅 X.L X.hB h5 h).crSection δ := by
    rintro p hp _ rfl h5 h6 h hA
    obtain ⟨h7, h8⟩ := (hξ p.2 (hO p hp) p.1 (mem_hatDom (X := X') hp)).2 h hA Pr hPr
    exact ⟨h7, h8 hΦ 0⟩
  have hkey := fun p : X'.O => key p.1 p.2 _ (hstr p.1 p.2) (X.𝓕.agrees_parO p.1) (hgood p.1 p.2) (isBuilding (X := X') p.2) (wAt_mem (X := X') p.2)
  have hm : ∀ p : X'.O, ξ p.1 ∈ D.model.fib p := fun p => (D.mem_fib_iff p _).2 (hkey p).choose
  refine ⟨{ D with s := ξ, mem_fib := hm, smooth := ?_, cr := fun p => (hkey p).choose_spec Building.isLevel_zero }⟩
  refine IsScSmooth.comp X'.retr.isScDomain ?_ hs X'.retr.isScSmooth fun p hp => ?_
  · have hO' : IsRelOpenInQuadrant (ScBanach.const X.𝓕.DefPar) univ Ω := ⟨isPartialQuadrant_univ _, Ω, hΩ, (inter_univ _).symm⟩
    exact (IsRelOpenInQuadrant.prod (isRelOpen_hatDom (N := X.N) X.hB) hO').isScDomain
  · have h5 := X'.retr.apply_mem_retract hp
    exact ⟨mem_hatDom (X := X') h5, hO _ h5⟩

end ChartData

end SFT
