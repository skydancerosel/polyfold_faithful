import SFT.Building.NeckPatching
import SFT.Filler.ShearReading
import SFT.Fredholm.FamilyBundle

/-!
# The shears of the necks of a surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.28 (the decoration `ϑ` at a periodic orbit) and Lecture 18; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*,
Definition 3.1.11.

Let `𝒩` be the necks of a surface, with the restrictions `ρ_n`, `ρ'_n` and the extensions `η_n`, `η'_n` of `NeckMaps`.  On the second half of the neck `n` we use the shear `Sh_θ` with a function `χ_n(s)` which is `0`
for `s > -(s₀ + 2)`, so that it acts only where `ρ_n η_n` is the identity.

* `IsNeckProfile s₀ χ`: `χ` is a shear profile with `χ = 0` for `s ≥ -(s₀ + 2)`; `isNeckProfile_cutoff`: an example, equal to `1` for `s ≤ -(s₀ + 4)`.
* `NeckSystem.secShear`, `NeckSystem.formShear`: the operators `1 + ∑_n η_n (Sh_{θ_n} - 1) ρ_n` on the sections and on the forms of type `(0,1)`.
* **`NeckSystem.linAction_secShear`**, **`NeckSystem.linAction_formShear`**: they are an action of `ℝ^𝒩`, sc-smooth in `θ`. All levels have the same domain, all of `ℝ^𝒩`.
* `NeckSystem.ρ_secShear`: `ρ_n` carries the shear of the surface to the shear of the neck.
* **`NeckSystem.isStrongBundleIso_shear`**: `((g, θ, h), y) ↦ ((g, θ, Ψ_θ (h₀ + h) - h₀), Ψ'_θ y)` is a strong bundle isomorphism, for every smooth `h₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Filler (IsRep IsMulOp exists_isRep_one isRep_pairShear)
open SFT.Fredholm

noncomputable section

namespace SFT

/-- **The profiles of the shears of a neck**: `χ = 0` for `s ≥ -(s₀ + 2)`. -/
structure IsNeckProfile (s₀ : ℝ) (χ : ℝ → ℝ) : Prop where
  prof : IsShearProfile χ
  zero : ∀ s, -(s₀ + 2) ≤ s → χ s = 0

/-- An example, which is `1` for `s ≤ -(s₀ + 4)`. -/
theorem isNeckProfile_cutoff {β : ℝ → ℝ} (hβ : GWMemoir.Neck.IsCutoff β) (s₀ : ℝ) :
    IsNeckProfile s₀ (fun s => β (s - -(s₀ + 3))) ∧ ∀ s ≤ -(s₀ + 4), β (s - -(s₀ + 3)) = 1 :=
  ⟨⟨isShearProfile_cutoff hβ _, fun s hs => hβ.zero_of_ge (by linarith)⟩, fun s hs => hβ.one_of_le _ (by linarith)⟩

variable {ι : Type} [Fintype ι]

/-- The action of `ℝ` on the pairs. -/
theorem linAction_pairShear {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {χ : ℝ → ℝ} (h : IsShearProfile χ) : LinAction (pairShear ℓ δ h0 hmono (Option ι) χ) where
  zero := pairShear_zero _ h
  add := pairShear_add _ h
  fam := isScFam_pairShear _ h

/-- An operator which is the multiplication with a function `φ`, `φ = 1` for `s ≥ s₀ + 2`, does not change `Sh_θ x - x`. -/
theorem mulOp_shear_sub {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {χ : ℝ → ℝ} {s₀ : ℝ} (h : IsNeckProfile s₀ χ) {m : ℕ} (hk : 2 ≤ ℓ + m) {φ : ℝ → ℝ} (hφ : ∀ s, s₀ + 2 ≤ s → φ s = 1)
    {T : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m} (hT : IsMulOp (fun _ y => φ y.1) T) (θ : ℝ) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) :
    T (pairShear ℓ δ h0 hmono (Option ι) χ θ m x - x) = pairShear ℓ δ h0 hmono (Option ι) χ θ m x - x := by
  obtain ⟨f, hf⟩ := exists_isRep_one hk x
  obtain ⟨f', h1, h2⟩ := isRep_pairShear h.prof hf θ
  have h3 := hf.lin h1 (-1)
  rw [show (-1 : ℝ) • x + pairShear ℓ δ h0 hmono (Option ι) χ θ m x = pairShear ℓ δ h0 hmono (Option ι) χ θ m x - x by module] at h3
  refine (hT hk _ _ h3).unique h3 fun b y hy => ?_
  rcases le_or_gt (s₀ + 2) y.1 with hs | hs
  · exact (congrArg (· • _) (hφ _ hs)).trans (one_smul ℝ _)
  · have e : (-1 : ℝ) • f b y + f' b y = 0 := by
      cases b
      · rw [(h2 y hy).2, h.zero (-y.1) (by linarith), mul_zero, sub_zero]; module
      · rw [(h2 y hy).1]; module
    change φ y.1 • ((-1 : ℝ) • f b y + f' b y) = (-1 : ℝ) • f b y + f' b y
    rw [e, smul_zero]

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] (𝒮 : NeckSystem B A 𝒩 ι) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {hB : B.IsMatched}
  (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)) {χ : 𝒩 → ℝ → ℝ}

namespace NeckSystem

/-- **The shears on the sections.** -/
def secShear (χ : 𝒩 → ℝ → ℝ) : (𝒩 → ℝ) → ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) :=
  patchAct (fun n => (M n).ρ) (fun n => (M n).η) fun n => pairShear (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι) (χ n)

/-- **The shears on the forms of type `(0,1)`.** -/
def formShear (χ : 𝒩 → ℝ → ℝ) : (𝒩 → ℝ) → ScOperator (B.sp ℓ hℓ) (B.sp ℓ hℓ) :=
  patchAct (fun n => (M n).ρ') (fun n => (M n).η') fun n => pairShear ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι) (χ n)

lemma κ_sq (n : 𝒩) (s : ℝ) (hs : (𝒮.𝒯 n).s₀ + 2 ≤ s) : (𝒮.𝒯 n).κ s * (𝒮.𝒯 n).κ s = 1 := by rw [(𝒮.𝒯 n).κ_one hs, one_mul]

variable (hχ : ∀ n, IsNeckProfile (𝒮.𝒯 n).s₀ (χ n))

include hχ

/-- **The shears of the sections are an action of `ℝ^𝒩`**, sc-smooth, with one domain for all levels. -/
theorem linAction_secShear : LinAction (𝒮.secShear M χ) :=
  linAction_patch _ _ _ (fun n => linAction_pairShear (hχ n).prof) (𝒮.necks M (P := fun _ => Unit) fun _ _ => ScOperator.zeroOp _ _).disj fun n θ m x =>
    mulOp_shear_sub (hχ n) (by omega) (φ := fun s => (𝒮.𝒯 n).κ s * (𝒮.𝒯 n).κ s) (𝒮.κ_sq n) (isMulOp_ρη (M n) m) θ x

/-- **The shears of the forms are an action of `ℝ^𝒩`**, sc-smooth, with one domain for all levels. -/
theorem linAction_formShear : LinAction (𝒮.formShear M χ) :=
  linAction_patch _ _ _ (fun n => linAction_pairShear (hχ n).prof) (𝒮.necks M (P := fun _ => Unit) fun _ _ => ScOperator.zeroOp _ _).disj' fun n θ m x =>
    mulOp_shear_sub (hχ n) (by omega) (φ := fun s => (𝒮.𝒯 n).κ s * (𝒮.𝒯 n).κ s) (𝒮.κ_sq n) (isMulOp_ρη' (M n) m) θ x

/-- `ρ_n Ψ_θ = Sh_{θ_n} ρ_n`. -/
theorem ρ_secShear (θ : 𝒩 → ℝ) (n : 𝒩) (m : ℕ) (x : (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) :
    (M n).ρ m (𝒮.secShear M χ θ m x) = pairShear (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι) (χ n) (θ n) m ((M n).ρ m x) :=
  ρ_patchAct _ _ _ (𝒮.necks M (P := fun _ => Unit) fun _ _ => ScOperator.zeroOp _ _).disj (fun n θ m x =>
    mulOp_shear_sub (hχ n) (by omega) (φ := fun s => (𝒮.𝒯 n).κ s * (𝒮.𝒯 n).κ s) (𝒮.κ_sq n) (isMulOp_ρη (M n) m) θ x) θ n m x

/-- `ρ'_n Ψ'_θ = Sh_{θ_n} ρ'_n`. -/
theorem ρ'_formShear (θ : 𝒩 → ℝ) (n : 𝒩) (m : ℕ) (x : (B.sp ℓ hℓ) m) :
    (M n).ρ' m (𝒮.formShear M χ θ m x) = pairShear ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι) (χ n) (θ n) m ((M n).ρ' m x) :=
  ρ_patchAct _ _ _ (𝒮.necks M (P := fun _ => Unit) fun _ _ => ScOperator.zeroOp _ _).disj' (fun n θ m x =>
    mulOp_shear_sub (hχ n) (by omega) (φ := fun s => (𝒮.𝒯 n).κ s * (𝒮.𝒯 n).κ s) (𝒮.κ_sq n) (isMulOp_ρη' (M n) m) θ x) θ n m x

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The shears of all necks as a strong bundle isomorphism.** `g` are the other parameters, with the corner conditions `Ct`. -/
theorem isStrongBundleIso_shear {x₀ : (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) 0} (hx : x₀ ∈ (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))).smooth) {Ct : Set G}
    {U : Set ((ScBanach.paramProd G (ScBanach.paramProd (𝒩 → ℝ) (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))))) 0)} (hU : IsRelOpenInQuadrant _ (Ct ×ˢ univ) U) :
    IsRelOpenInQuadrant (ScBanach.paramProd G (ScBanach.paramProd (𝒩 → ℝ) (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))))) (Ct ×ˢ univ) (actBase (𝒮.secShear M χ) x₀ ⁻¹' U) ∧
      IsStrongBundleIso (F := B.sp ℓ hℓ) (F' := B.sp ℓ hℓ) U (actBase (𝒮.secShear M χ) x₀ ⁻¹' U)
        (actBundle (fun θ => 𝒮.secShear M χ (-θ)) (fun θ => 𝒮.formShear M χ (-θ)) x₀) (actBundle (𝒮.secShear M χ) (𝒮.formShear M χ) x₀) :=
  ⟨isRelOpenInQuadrant_actBase (𝒮.linAction_secShear M hχ) hx hU, isStrongBundleIso_actBundle (𝒮.linAction_secShear M hχ) (𝒮.linAction_formShear M hχ) hx hU⟩

end NeckSystem

end SFT
