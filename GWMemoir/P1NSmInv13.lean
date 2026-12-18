import GWMemoir.P1NSmInv12

/-!
# The inverse chart map `Ψ_sm → N_s`: the section of the smooth chart moved by `Θ_a⁻¹`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) and
Theorem 2.55, for the inverse of the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

The condition `τ(a, η) = z` reads (`p1nst_tau_iff_gl`) `Gl_a(η)(Θ_a y) = M_c⁻¹ M_p ex_y(ξ(y))`; in
the variable `y' = Θ_a y` the right side involves `ξ ∘ Θ_a⁻¹`.  This file gives:

* `p1nseThi s a = Θ_a⁻¹` and its joint map `p1nseThif` (`(a, y) ↦ M_{W(a)}⁻¹(M_{c(a)} y)`),
  jointly `C^∞` on `0 < |a| < 1/2` (`contMDiffAt_p1nseThif`);
* **`p1nse_exists_thiFam`**: the family `η ↦ η ∘ Θ_a⁻¹` on the blocks of a constant atlas of
  `sphere3`;
* **`p1nse_exists_xiFam`**: composed with the reading in `ℝ³` (`p1nseMi`), a family from the
  blocks of an atlas of `sphere3` at `u = id` to the blocks of the constant atlas with values in
  `ℝ³`, mapping the representatives of `ξ` to those of `y' ↦ ι ξ(Θ_a⁻¹ y')`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. `Θ_a⁻¹` -/

section Thi

/-- **`Θ_a⁻¹ = M_{W(a)}⁻¹ ∘ M_{c(a)}`.** -/
def p1nseThi (s : Fin 3) (a : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := (p1nsTh s a).symm

lemma p1nseThi_apply (s : Fin 3) (a : ℂ) (y : S2) :
    p1nseThi s a y = p1MobInv (p1nsW s a) (t4kM a y) := rfl

@[simp] lemma p1nsTh_p1nseThi (s : Fin 3) (a : ℂ) (y : S2) : p1nsTh s a (p1nseThi s a y) = y :=
  (p1nsTh s a).apply_symm_apply y

@[simp] lemma p1nseThi_p1nsTh (s : Fin 3) (a : ℂ) (y : S2) : p1nseThi s a (p1nsTh s a y) = y :=
  (p1nsTh s a).symm_apply_apply y

/-- The joint map of `Θ_a⁻¹`. -/
def p1nseThif (s : Fin 3) (q : ℂ × S2) : S2 := p1MobInv (p1nsW s q.1) (t4kMf q)

lemma p1nseThi_eq_f (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    p1nseThi s a y = p1nseThif s (a, y) := by
  rw [p1nseThi_apply, t4kM_apply_f ha]; rfl

/-- **`(a, y) ↦ Θ_a⁻¹(y)` is jointly `C^∞`** on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1nseThif (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (p1nseThif s) (a, y) := by
  have hp : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × S2 => ((p1nsW s q.1, t4kMf q) : p1Conf3 × S2)) (a, y) :=
    ((contMDiffAt_p1nsW s ha).comp (a, y) contMDiffAt_fst).prodMk (t4kMf_contMDiffAt ha y)
  have h : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
        (fun q : ℂ × S2 => ((p1nsW s q.1, t4kMf q) : p1Conf3 × S2))) (a, y) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (a, y) (contMDiff_p1MobInv _) hp
  exact h

end Thi

/-! ## 2. The families -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}

/-- **The family `η ↦ η ∘ Θ_a⁻¹`** on the blocks of a constant atlas of `sphere3`, near every
`a₀` with `0 < |a₀| < 1/2`. -/
theorem p1nse_exists_thiFam (s : Fin 3) (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
    (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1nseThi s a y)) (U a 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := p1nseThif s) (N := p1nseThi s)
    (fun _ hκ y => contMDiffAt_p1nseThif s hκ y) (fun _ hκ y => p1nseThi_eq_f s hκ y) As δs h0s
    hmonos ha₀

end Fam

section Xi

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- **The section of the smooth chart moved by `Θ_a⁻¹`, read in `ℝ³`**: near every `a₀` with
`0 < |a₀| < 1/2`, a family from the blocks of `As` to the blocks of the constant atlas with
values in `ℝ³`, in the class `IsScFam n` for every `n`, mapping the representatives of `ξ` to
those of `y' ↦ ι ξ(Θ_a⁻¹ y')`. -/
theorem p1nse_exists_xiFam (s : Fin 3) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks (p1nsCst E3 As) δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks (p1nsCst E3 As) δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (ξ : Section E2 sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep (A := As) ξ v →
          IsRep (A := p1nsCst E3 As)
            (fun y => incD (p1nseThi s a y) (ξ (p1nseThi s a y))) (U a 0 v) := by
  obtain ⟨B, hBo, ha₀B, hBΛ, U, hU, hUr⟩ :=
    p1nse_exists_thiFam s (p1nsCst E3 As) δs h0s hmonos ha₀
  refine ⟨B, hBo, ha₀B, hBΛ, fun a => (U a).comp (p1nseMi As δs h0s hmonos), fun n => ?_,
    fun a ha ξ v hv => ?_⟩
  · exact IsScFam.comp (X := blocks As δs h0s hmonos) (Y := blocks (p1nsCst E3 As) δs h0s hmonos)
      (Z := blocks (p1nsCst E3 As) δs h0s hmonos) (S := U)
      (T := fun _ => p1nseMi As δs h0s hmonos) hBo (hU n)
      (isScFam_const n B (p1nseMi As δs h0s hmonos))
  · exact hUr a ha (fun y => incD y (ξ y)) (p1nseMi As δs h0s hmonos 0 v)
      (p1nseMi_isRep As δs h0s hmonos hv)

end Xi

end GWMemoir
