import GWMemoir.P1CSmTo17
import GWMemoir.P1TSmInv1

/-!
# The inverse of the corner chart map into the smooth chart: the domain map `Θ_C⁻¹` and its
families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (pp. 72–74), for the inverse of the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The condition `τ_C(a₁, a₂, η) = z` reads (`p1cst_tau_iff_gl`) `G(Θ_C y) = M_κ⁻¹ M_p ex_y(ξ(y))`
with `Θ_C = S_{a₁} ∘ M_{W(a₂)}` (`GWMemoir.P1CSmTo4`); in the variable `y' = Θ_C y` the right side
involves `ξ ∘ Θ_C⁻¹`.  This file gives:

* `p1csThi τ a₁ a₂ = Θ_C⁻¹ = M_{W(a₂)}⁻¹ ∘ S_{a₁}⁻¹` (`p1csThm_p1csThi`, `p1csThi_p1csThm`) and
  its joint map `p1csThif`, jointly `C^∞` on `t4kΛ × t4kΛ` (**`contMDiffAt_p1csThif`**);
* **`p1csi_exists_thiFam`**: the family `η ↦ η ∘ Θ_C(a₁, a₂)⁻¹` in the two parameters;
* **`p1csi_exists_xiFam`**: composed with the reading in `ℝ³` (`p1nseMi`), a family mapping the
  representatives of `ξ` to those of `y' ↦ ι ξ(Θ_C⁻¹ y')`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. `Θ_C` and `Θ_C⁻¹` -/

section Thi

variable (τ : Equiv.Perm (Fin 3))

/-- **The domain map** `Θ_C(a₁, a₂) = S_{a₁} ∘ M_{W(a₂)}`. -/
def p1csThm (a₁ a₂ : ℂ) (y : S2) : S2 := p1tsS a₁ (p1csTh τ a₂ y)

/-- **`Θ_C(a₁, a₂)⁻¹ = M_{W(a₂)}⁻¹ ∘ S_{a₁}⁻¹`.** -/
def p1csThi (a₁ a₂ : ℂ) (y : S2) : S2 := p1MobInv (p1csW τ a₂) ((p1tsS a₁).symm y)

@[simp] lemma p1csThm_p1csThi (a₁ a₂ : ℂ) (y : S2) :
    p1csThm τ a₁ a₂ (p1csThi τ a₁ a₂ y) = y := by
  rw [p1csThm, p1csThi, p1csTh, p1Mob_p1MobInv]
  exact (p1tsS a₁).apply_symm_apply y

@[simp] lemma p1csThi_p1csThm (a₁ a₂ : ℂ) (y : S2) :
    p1csThi τ a₁ a₂ (p1csThm τ a₁ a₂ y) = y := by
  rw [p1csThm, p1csThi, (p1tsS a₁).symm_apply_apply]
  exact p1MobInv_p1Mob _ _

lemma p1csThi_eq_iff (a₁ a₂ : ℂ) (y y' : S2) :
    p1csThi τ a₁ a₂ y = y' ↔ y = p1csThm τ a₁ a₂ y' := by
  constructor
  · rintro rfl; exact (p1csThm_p1csThi τ a₁ a₂ y).symm
  · rintro rfl; exact p1csThi_p1csThm τ a₁ a₂ y'

lemma continuous_p1csThi (a₁ a₂ : ℂ) : Continuous (p1csThi τ a₁ a₂) :=
  (contMDiff_p1MobInv_left (p1csW τ a₂)).continuous.comp (p1tsS a₁).symm.continuous

lemma continuous_p1csThm (a₁ a₂ : ℂ) : Continuous (p1csThm τ a₁ a₂) :=
  (p1tsS a₁).continuous.comp (continuous_p1csTh τ a₂)

/-- The joint map of `Θ_C⁻¹`: `(a₁, a₂, y) ↦ M_{W(a₂)}⁻¹(S_{a₁}⁻¹ y)`. -/
def p1csThif (q : ℂ × ℂ × S2) : S2 := p1MobInv (p1csW τ q.2.1) (p1tsSif (q.1, q.2.2))

lemma p1csThi_eq_f {a₁ : ℂ} (ha : a₁ ∈ t4kΛ) (a₂ : ℂ) (y : S2) :
    p1csThi τ a₁ a₂ y = p1csThif τ (a₁, a₂, y) := by
  rw [p1csThi, p1tsS_symm_eq_f ha]
  rfl

/-- **`(a₁, a₂, y) ↦ Θ_C(a₁, a₂)⁻¹(y)` is jointly `C^∞`** on `t4kΛ × t4kΛ`. -/
theorem contMDiffAt_p1csThif {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞ (p1csThif τ) (a₁, a₂, y) := by
  have hS : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × ℂ × S2 => p1tsSif (q.1, q.2.2)) (a₁, a₂, y) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (a₁, a₂, y) (g := p1tsSif)
      (contMDiffAt_p1tsSif ha₁ y) (contMDiffAt_fst.prodMk (contMDiffAt_snd.comp _ contMDiffAt_snd))
  have hV : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : ℂ × ℂ × S2 => p1csW τ q.2.1) (a₁, a₂, y) :=
    (contMDiffAt_p1csW τ ha₂).comp (a₁, a₂, y) (contMDiffAt_fst.comp _ contMDiffAt_snd)
  have h : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
        (fun q : ℂ × ℂ × S2 => ((p1csW τ q.2.1, p1tsSif (q.1, q.2.2)) : p1Conf3 × S2)))
      (a₁, a₂, y) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (a₁, a₂, y) (contMDiff_p1MobInv _)
      (hV.prodMk hS)
  exact h

/-- **`(a, y) ↦ M_{W(a)}⁻¹(y)` is jointly `C^∞`** on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1csMobInvW {a : ℂ} (h : a ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => p1MobInv (p1csW τ q.1) q.2) (a, y) := by
  have hp : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × S2 => ((p1csW τ q.1, q.2) : p1Conf3 × S2)) (a, y) :=
    ((contMDiffAt_p1csW τ h).comp (a, y) contMDiffAt_fst).prodMk contMDiffAt_snd
  have hc : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
        (fun q : ℂ × S2 => ((p1csW τ q.1, q.2) : p1Conf3 × S2))) (a, y) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (a, y) (contMDiff_p1MobInv _) hp
  exact hc

end Thi

/-! ## 2. The families -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) (τ : Equiv.Perm (Fin 3))

/-- **The family `η ↦ η ∘ M_{W(a)}⁻¹`** near every `a₀` with `0 < |a₀| < 1/2`. -/
theorem p1csi_exists_wiFam {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1MobInv (p1csW τ a) y)) (U a 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := fun q : ℂ × S2 => p1MobInv (p1csW τ q.1) q.2)
    (N := fun a => (p1MAutDiffeo (p1MobAut (p1csW τ a))).symm)
    (fun _ ha y => contMDiffAt_p1csMobInvW τ ha y) (fun _ _ _ => rfl) As δs h0s hmonos ha₀

/-- **The family `η ↦ η ∘ Θ_C(a₁, a₂)⁻¹`**, `Θ_C⁻¹ = M_{W(a₂)}⁻¹ ∘ S_{a₁}⁻¹`, near every
`(a₁⁰, a₂⁰)` in `t4kΛ × t4kΛ`. -/
theorem p1csi_exists_thiFam {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ q ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1csThi τ q.1 q.2 y)) (U q 0 v) := by
  obtain ⟨B₁, hB₁o, ha₁B₁, hB₁, S, hS, hSr⟩ := p1ts_exists_siFam As δs h0s hmonos ha₁
  obtain ⟨B₂, hB₂o, ha₂B₂, hB₂, V, hV, hVr⟩ := p1csi_exists_wiFam As δs h0s hmonos τ ha₂
  refine ⟨B₁ ×ˢ B₂, hB₁o.prod hB₂o, ⟨ha₁B₁, ha₂B₂⟩, prod_mono hB₁ hB₂,
    fun q => (S q.1).comp (V q.2), fun n => ?_, fun q hq η v hr => ?_⟩
  · exact IsScFam.comp (hB₁o.prod hB₂o)
      ((hS n).comp_clm (ContinuousLinearMap.fst ℝ ℂ ℂ) fun _ hq => hq.1)
      ((hV n).comp_clm (ContinuousLinearMap.snd ℝ ℂ ℂ) fun _ hq => hq.2)
  · have h := hSr q.1 hq.1 _ _ (hVr q.2 hq.2 η v hr)
    rw [ScOperator.comp_apply]
    exact h

end Fam

section Xi

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) (τ : Equiv.Perm (Fin 3))

/-- **The section of the smooth chart moved by `Θ_C⁻¹`, read in `ℝ³`**: near every `(a₁⁰, a₂⁰)`
in `t4kΛ × t4kΛ`, a family from the blocks of `As` to the blocks of the constant atlas with values
in `ℝ³`, in the class `IsScFam n` for every `n`, mapping the representatives of `ξ` to those of
`y' ↦ ι ξ(Θ_C⁻¹ y')`. -/
theorem p1csi_exists_xiFam {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos)
          (blocks (p1nsCst E3 As) δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos)
          (blocks (p1nsCst E3 As) δs h0s hmonos) B U) ∧
        ∀ q ∈ B, ∀ (ξ : Section E2 sphere3) (v : (blocks As δs h0s hmonos) 0),
          IsRep (A := As) ξ v →
          IsRep (A := p1nsCst E3 As)
            (fun y => incD (p1csThi τ q.1 q.2 y) (ξ (p1csThi τ q.1 q.2 y))) (U q 0 v) := by
  obtain ⟨B, hBo, ha₀B, hBΛ, U, hU, hUr⟩ :=
    p1csi_exists_thiFam (p1nsCst E3 As) δs h0s hmonos τ ha₁ ha₂
  refine ⟨B, hBo, ha₀B, hBΛ, fun q => (U q).comp (p1nseMi As δs h0s hmonos), fun n => ?_,
    fun q hq ξ v hv => ?_⟩
  · exact IsScFam.comp (X := blocks As δs h0s hmonos) (Y := blocks (p1nsCst E3 As) δs h0s hmonos)
      (Z := blocks (p1nsCst E3 As) δs h0s hmonos) (S := U)
      (T := fun _ => p1nseMi As δs h0s hmonos) hBo (hU n)
      (isScFam_const n B (p1nseMi As δs h0s hmonos))
  · exact hUr q hq (fun y => incD y (ξ y)) (p1nseMi As δs h0s hmonos 0 v)
      (p1nseMi_isRep As δs h0s hmonos hv)

end Xi

end GWMemoir
