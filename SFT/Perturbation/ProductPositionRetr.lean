import SFT.Building.BuildingClosure
import SFT.Building.PartGlueMap

/-!
# The retraction of a chart at parameters which satisfy the conditions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.4, 9.2 and 9.3, §18.3.

Let `X` be the data of a chart. The retraction `X.retr` moves a parameter `p` to the levels of the centre by shifts of the floors, projects the glued map to `ℝ × Q`, and makes it satisfy the constraints.

* `ChartData.toLevel`: the first step, a shift on every floor; `glueAt_toLevel`.
* **`ChartData.retr_eq_tau_toLevel`**: if after the shift the constraints hold and the glued map has values in `ℝ × Q`, then `X.retr p` is the shifted parameter, normalized by `τ`; so its glued map is the one of `p`, shifted (`ChartData.glueAt_retr`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable (X : ChartData δ)

/-- **The shift of the floors** which moves the levels of `p` to those of the centre. -/
def toLevel (p : X.Sp 0) : X.Sp 0 := X.𝓕.sRet (L := X.L) X.hB X.A X.lam p

variable {X}

@[simp] theorem toLevel_r (p : X.Sp 0) : (X.toLevel p).1.1 = p.1.1 := rfl
@[simp] theorem toLevel_a (p : X.Sp 0) : (X.toLevel p).1.2.1 = p.1.2.1 := rfl
@[simp] theorem toLevel_snd (p : X.Sp 0) : (X.toLevel p).2 = p.2 := rfl

theorem toLevel_eq {p : X.Sp 0} (h : X.level p = X.lam) : X.toLevel p = p := X.𝓕.sRet_eq X.lam h

theorem mapOf_toLevel (p : X.Sp 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) :
    mapOf δ X.𝓕.𝔅 X.L X.hB (X.toLevel p).1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y + (X.lam (flo X.hB y) - X.level p (flo X.hB y), 0) :=
  mapOf_zShift _ _ _ _ _ hy

@[simp] theorem retr_r (p : X.Sp 0) : (X.retr p).1.1 = p.1.1 := rfl
@[simp] theorem retr_a (p : X.Sp 0) : (X.retr p).1.2.1 = p.1.2.1 := rfl
@[simp] theorem retr_snd (p : X.Sp 0) : (X.retr p).2 = p.2 := rfl

/-- **`X.retr p` for a parameter which satisfies the conditions after the shift.** -/
theorem retr_eq_tau_toLevel {p : X.Sp 0} (hp : p ∈ X.retr.U) (hs : X.K.Sat X.L X.hB (X.toLevel p).1.2.2) {k : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c))
    (hv : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (X.toLevel p).1), y ∉ X.B.punct → (glueAt X.β X.𝓕.𝔅 X.L hk (X.toLevel p).1 y).2 ∈ range X.L.emb) :
    (X.toLevel p).1 ∈ tauDom X.hβ X.𝓕.𝔅 X.L X.hB ∧ X.retr p = (tau X.hβ X.𝓕.𝔅 X.L X.hB (X.toLevel p).1, p.2) := by
  have h3 : X.toLevel p ∈ X.𝓕.mDom X.hβ X.R X.hB X.K X.U := hp
  have ht : (X.toLevel p).1 ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB := h3.1.1.1
  have hd : (X.toLevel p).1.2.2 ∈ X.K.dom X.L X.hB := h3.1.1.2
  have h6 : kapG X.L X.hB X.K (X.toLevel p).1 = (X.toLevel p).1 := by rw [kapG, Constraints.kap_eq_of_sat hd hs]
  have h7 : tgt X.hβ X.𝓕.𝔅 X.R X.hB (X.toLevel p).1 = tau X.hβ X.𝓕.𝔅 X.L X.hB (X.toLevel p).1 := by
    have hx := ht.1.1
    rw [← tgt_tau hx]
    refine tgt_eq_self hk ⟨tau_mem hx, ?_, ?_⟩ (tau_tau hx) fun y hy hy' => ?_
    · rw [← tau_v, tau_tau hx]; exact ht.1.2.1
    · rw [tau_tau hx]; exact ht.1.2.2
    · rw [gluePar_tau] at hy
      rw [glueAt_tau X.hβ hk hx hy hy']
      exact hv y hy hy'
  refine ⟨ht.1.1, ?_⟩
  change (retG X.hβ X.R X.hB X.K (X.toLevel p).1, p.2) = _
  rw [retG, (kap_tgt (hβ := X.hβ) X.anchorsOff hd).2, h6, h7]

/-- **The glued map of `X.retr p`** is the one of the shifted parameter. -/
theorem glueAt_retr {p : X.Sp 0} (hp : p ∈ X.retr.U) (hs : X.K.Sat X.L X.hB (X.toLevel p).1.2.2) {k : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c))
    (hv : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (X.toLevel p).1), y ∉ X.B.punct → (glueAt X.β X.𝓕.𝔅 X.L hk (X.toLevel p).1 y).2 ∈ range X.L.emb)
    {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (X.toLevel p).1)) (hy' : y ∉ X.B.punct) : glueAt X.β X.𝓕.𝔅 X.L hk (X.retr p).1 y = glueAt X.β X.𝓕.𝔅 X.L hk (X.toLevel p).1 y := by
  obtain ⟨h1, h2⟩ := retr_eq_tau_toLevel hp hs hk hv
  rw [h2]
  exact glueAt_tau X.hβ hk h1 hy hy'

end ChartData

end SFT
