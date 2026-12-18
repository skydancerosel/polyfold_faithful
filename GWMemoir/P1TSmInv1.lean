import GWMemoir.P1TSmTo12
import GWMemoir.P1NSmFin1

/-!
# The inverse chart map `Ψ_sm → T`: the Möbius map `Θ_T⁻¹` and its families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (pp. 72–74), for the inverse of the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`
(the chart `T` at `D₁₂₃`).

The condition `τ(λ, a, η) = z` reads (`p1tst_tau_iff_gl`) `G(Θ_T y) = M_c⁻¹ M_p ex_y(ξ(y))`,
`Θ_T(a, κ) = S_a ∘ M_{V(κ)}` (`GWMemoir.P1TSmTo4`); in the variable `y' = Θ_T y` the right side
involves `ξ ∘ Θ_T⁻¹`.  This file gives:

* `p1tsSif`: the joint map of `S_a⁻¹ = J⁻¹ ∘ I_a⁻¹`, jointly `C^∞` on `0 < |a| < 1/2`
  (`contMDiffAt_p1tsSif`, `p1tsS_symm_eq_f`);
* `p1tsThi l a κ = Θ_T⁻¹ = M_{V(κ)}⁻¹ ∘ S_a⁻¹` (`p1tsTh_p1tsThi`, `p1tsThi_p1tsTh`) and its
  joint map `p1tsThif`, jointly `C^∞` on `0 < |a| < 1/2`, `P1TripLam l κ`
  (**`contMDiffAt_p1tsThif`**);
* **`p1tse_exists_thiFam`**: the family `η ↦ η ∘ Θ_T(a, κ)⁻¹` in the two parameters `(a, κ)`, the
  composite of a family in `κ` (`η ↦ η ∘ M_{V(κ)}⁻¹`) and a family in `a` (`ζ ↦ ζ ∘ S_a⁻¹`);
* **`p1tse_exists_xiFam`**: composed with the reading in `ℝ³` (`p1nseMi`), a family mapping the
  representatives of `ξ` to those of `y' ↦ ι ξ(Θ_T⁻¹ y')`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. `S_a⁻¹` and `Θ_T⁻¹` -/

section Thi

variable {a l κ : ℂ}

/-- The joint map of `S_a⁻¹ = J⁻¹ ∘ I_a⁻¹`. -/
def p1tsSif (q : ℂ × S2) : S2 :=
  nodeSaMfd_mob 0 (-1) (-1) 0
    (nodeSaMfd_mob (t4kIT q.1) (-t4kIQ q.1) (-t4kIR q.1) (t4kIP q.1) q.2)

lemma p1tsS_symm_eq_f (ha : a ∈ t4kΛ) (y : S2) : (p1tsS a).symm y = p1tsSif (a, y) := by
  change (t4kJ a).symm ((t4kI a).symm y) = _
  rw [t4kN_symm_apply (t4kI_ok ha)]
  unfold t4kJ
  rw [t4kN_symm_apply (P := fun _ => (0 : ℂ)) (Q := fun _ => 1) (R := fun _ => 1)
    (T := fun _ => 0) (κ := a) p1ts_J_ok]
  rfl

/-- **`(a, y) ↦ S_a⁻¹(y)` is jointly `C^∞`** on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1tsSif (ha : a ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ p1tsSif (a, y) := by
  have hI := t4k_mob_contMDiffAt (P := fun b => t4kIT b) (Q := fun b => -t4kIQ b)
    (R := fun b => -t4kIR b) (T := fun b => t4kIP b) t4kI_contDiff.2.2.2
    t4kI_contDiff.2.1.neg t4kI_contDiff.2.2.1.neg t4kI_contDiff.1 (t4kI_ok ha).symm y
  have hJ := t4k_mob_contMDiffAt (P := fun _ => (0 : ℂ)) (Q := fun _ => (-1 : ℂ))
    (R := fun _ => (-1 : ℂ)) (T := fun _ => (0 : ℂ)) contDiff_const contDiff_const
    contDiff_const contDiff_const (κ := a) p1ts_J_ok.symm
    (nodeSaMfd_mob (t4kIT a) (-t4kIQ a) (-t4kIR a) (t4kIP a) y)
  exact t4k_comp_contMDiffAt
    (g := fun q : ℂ × S2 => nodeSaMfd_mob (t4kIT q.1) (-t4kIQ q.1) (-t4kIR q.1) (t4kIP q.1) q.2)
    (f := fun q : ℂ × S2 => nodeSaMfd_mob 0 (-1) (-1) 0 q.2) hI hJ

/-- **`Θ_T(a, κ)⁻¹ = M_{V(κ)}⁻¹ ∘ S_a⁻¹`.** -/
def p1tsThi (l a κ : ℂ) (y : S2) : S2 := p1MobInv (p1tsV1 l κ) ((p1tsS a).symm y)

@[simp] lemma p1tsTh_p1tsThi (l a κ : ℂ) (y : S2) : p1tsTh l a κ (p1tsThi l a κ y) = y := by
  rw [p1tsTh, p1tsThi, p1Mob_p1MobInv]
  exact (p1tsS a).apply_symm_apply y

@[simp] lemma p1tsThi_p1tsTh (l a κ : ℂ) (y : S2) : p1tsThi l a κ (p1tsTh l a κ y) = y := by
  rw [p1tsTh, p1tsThi, (p1tsS a).symm_apply_apply]
  exact p1MobInv_p1Mob _ _

lemma p1tsThi_eq_iff (l a κ : ℂ) (y y' : S2) : p1tsThi l a κ y = y' ↔ y = p1tsTh l a κ y' := by
  constructor
  · rintro rfl; exact (p1tsTh_p1tsThi l a κ y).symm
  · rintro rfl; exact p1tsThi_p1tsTh l a κ y'

/-- The joint map of `Θ_T⁻¹`: `(a, κ, y) ↦ M_{V(κ)}⁻¹(S_a⁻¹ y)`. -/
def p1tsThif (l : ℂ) (q : ℂ × ℂ × S2) : S2 := p1MobInv (p1tsV1 l q.2.1) (p1tsSif (q.1, q.2.2))

lemma p1tsThi_eq_f (l : ℂ) (ha : a ∈ t4kΛ) (κ : ℂ) (y : S2) :
    p1tsThi l a κ y = p1tsThif l (a, κ, y) := by
  rw [p1tsThi, p1tsS_symm_eq_f ha]
  rfl

/-- **`(a, κ, y) ↦ Θ_T(a, κ)⁻¹(y)` is jointly `C^∞`** on `0 < |a| < 1/2`, `P1TripLam l κ`. -/
theorem contMDiffAt_p1tsThif (l : ℂ) (ha : a ∈ t4kΛ) (hκ : P1TripLam l κ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞ (p1tsThif l) (a, κ, y) := by
  have hS : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × ℂ × S2 => p1tsSif (q.1, q.2.2)) (a, κ, y) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (a, κ, y) (g := p1tsSif)
      (contMDiffAt_p1tsSif ha y) (contMDiffAt_fst.prodMk (contMDiffAt_snd.comp _ contMDiffAt_snd))
  have hV : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : ℂ × ℂ × S2 => p1tsV1 l q.2.1) (a, κ, y) :=
    (contMDiffAt_p1tsV1 hκ).comp (a, κ, y) (contMDiffAt_fst.comp _ contMDiffAt_snd)
  have h : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
        (fun q : ℂ × ℂ × S2 => ((p1tsV1 l q.2.1, p1tsSif (q.1, q.2.2)) : p1Conf3 × S2)))
      (a, κ, y) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (a, κ, y) (contMDiff_p1MobInv _)
      (hV.prodMk hS)
  exact h

end Thi

/-! ## 2. The families -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- **The family `η ↦ η ∘ S_a⁻¹`** near every `a₀` with `0 < |a₀| < 1/2`. -/
theorem p1ts_exists_siFam {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η ((p1tsS a).symm y)) (U a 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := p1tsSif) (N := fun a => (p1tsS a).symm) (fun _ hκ y => contMDiffAt_p1tsSif hκ y)
    (fun _ hκ y => p1tsS_symm_eq_f hκ y) As δs h0s hmonos ha₀

/-- **`(κ, y) ↦ M_{V(κ)}⁻¹(y)` is jointly `C^∞`** on `P1TripLam l`. -/
theorem contMDiffAt_p1tsMobInvV1 {l κ : ℂ} (h : P1TripLam l κ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => p1MobInv (p1tsV1 l q.1) q.2) (κ, y) := by
  have hp : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × S2 => ((p1tsV1 l q.1, q.2) : p1Conf3 × S2)) (κ, y) :=
    ((contMDiffAt_p1tsV1 h).comp (κ, y) contMDiffAt_fst).prodMk contMDiffAt_snd
  have hc : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
        (fun q : ℂ × S2 => ((p1tsV1 l q.1, q.2) : p1Conf3 × S2))) (κ, y) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (κ, y) (contMDiff_p1MobInv _) hp
  exact hc

/-- **The family `η ↦ η ∘ M_{V(κ)}⁻¹`** near every `κ₀` with `P1TripLam l κ₀`. -/
theorem p1ts_exists_viFam (l : ℂ) {κ₀ : ℂ} (hκ₀ : P1TripLam l κ₀) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ {κ | P1TripLam l κ} ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ κ ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1MobInv (p1tsV1 l κ) y)) (U κ 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl)
    (p1cet_isOpen_lam l) (Nf := fun q : ℂ × S2 => p1MobInv (p1tsV1 l q.1) q.2)
    (N := fun κ => (p1MAutDiffeo (p1MobAut (p1tsV1 l κ))).symm)
    (fun _ hκ y => contMDiffAt_p1tsMobInvV1 hκ y) (fun _ _ _ => rfl) As δs h0s hmonos hκ₀

/-- **The family `η ↦ η ∘ Θ_T(a, κ)⁻¹`**, `Θ_T⁻¹ = M_{V(κ)}⁻¹ ∘ S_a⁻¹`, near every `(a₀, κ₀)` with
`0 < |a₀| < 1/2` and `P1TripLam l κ₀`. -/
theorem p1tse_exists_thiFam (l : ℂ) {a₀ κ₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (hκ₀ : P1TripLam l κ₀) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₀, κ₀) ∈ B ∧ B ⊆ t4kΛ ×ˢ {κ | P1TripLam l κ} ∧
      ∃ U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ q ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1tsThi l q.1 q.2 y)) (U q 0 v) := by
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁, S, hS, hSr⟩ := p1ts_exists_siFam As δs h0s hmonos ha₀
  obtain ⟨B₂, hB₂o, hκ₀B₂, hB₂, V, hV, hVr⟩ := p1ts_exists_viFam As δs h0s hmonos l hκ₀
  refine ⟨B₁ ×ˢ B₂, hB₁o.prod hB₂o, ⟨ha₀B₁, hκ₀B₂⟩, prod_mono hB₁ hB₂,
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
  (hmonos : StrictMono δs)

/-- **The section of the smooth chart moved by `Θ_T⁻¹`, read in `ℝ³`**: near every `(a₀, κ₀)`
with `0 < |a₀| < 1/2` and `P1TripLam l κ₀`, a family from the blocks of `As` to the blocks of the
constant atlas with values in `ℝ³`, in the class `IsScFam n` for every `n`, mapping the
representatives of `ξ` to those of `y' ↦ ι ξ(Θ_T⁻¹ y')`. -/
theorem p1tse_exists_xiFam (l : ℂ) {a₀ κ₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (hκ₀ : P1TripLam l κ₀) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₀, κ₀) ∈ B ∧ B ⊆ t4kΛ ×ˢ {κ | P1TripLam l κ} ∧
      ∃ U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos)
          (blocks (p1nsCst E3 As) δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos)
          (blocks (p1nsCst E3 As) δs h0s hmonos) B U) ∧
        ∀ q ∈ B, ∀ (ξ : Section E2 sphere3) (v : (blocks As δs h0s hmonos) 0),
          IsRep (A := As) ξ v →
          IsRep (A := p1nsCst E3 As)
            (fun y => incD (p1tsThi l q.1 q.2 y) (ξ (p1tsThi l q.1 q.2 y))) (U q 0 v) := by
  obtain ⟨B, hBo, ha₀B, hBΛ, U, hU, hUr⟩ :=
    p1tse_exists_thiFam (p1nsCst E3 As) δs h0s hmonos l ha₀ hκ₀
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
