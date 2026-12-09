import GWMemoir.Torus4ZR1

/-!
# The relabellings of the smooth chart on the forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.3 (Lemma 3.17, pp. 72–74), for the splittings `13 | 24` and `14 | 23` of
`GWMemoir.Torus4GlobS2`.

The chart map of the splitting `s` is `τ_s = μ_s ∘ τ`, where `μ_s` relabels the smooth chart by
`ξ ↦ ξ ∘ M_{s, κ}⁻¹`, `κ = λ(a)` (`t4g_nodeChartE_rel`).  On the forms it is the pull-back by
`M_{s, λ(a)}⁻¹`, with inverse the pull-back by `M_{s, λ(a)}`.

* `zrMob s a`: `M_{s, λ(a)}` for `0 < |a| < 1/2`, the identity elsewhere; it is holomorphic
  (`zrMob_holo`, `zrMob_symm_holo`) and jointly smooth in `(a, y)` together with its inverse
  (`zrMob_joint`; for `s = 2` through `λ = t4γLam`, `C^∞` on `ℂ`);
* **`zr_exists_rel`**: two families `P_s(a)`, `P'_s(a)` on the fibre `F₀`, the operators of the
  pull-backs by `M_{s, λ(a)}⁻¹` and `M_{s, λ(a)}` for every `0 < |a| < 1/2`, in the class
  `IsScFam n` for every `n` near every such `a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsScFam)

noncomputable section

namespace GWMemoir

/-! ## 1. The Möbius maps of the relabellings as families in `a` -/

section Mob

open Classical in
/-- **`M_{s, λ(a)}`** for `0 < |a| < 1/2` (`a ∈ t4kΛ`), the identity elsewhere. -/
def zrMob (s : Fin 3) (a : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  if h : a ∈ t4kΛ then t4gMob s ⟨t4gLam a, t4gLam_mem h.1 h.2⟩ else Diffeomorph.refl _ _ _

lemma zrMob_of {s : Fin 3} {a : ℂ} (h : a ∈ t4kΛ) :
    zrMob s a = t4gMob s ⟨t4gLam a, t4gLam_mem h.1 h.2⟩ := by
  rw [zrMob, dif_pos h]

/-- `M_{s, λ(a)}` is holomorphic. -/
lemma zrMob_holo (s : Fin 3) (a : ℂ) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (zrMob s a) y).comp (sphere3.j.J y) =
      (sphere3.j.J (zrMob s a y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (zrMob s a) y) := by
  by_cases h : a ∈ t4kΛ
  · rw [zrMob_of h]
    exact t4gMob_holo s _ y
  · rw [zrMob, dif_neg h]
    change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y).comp (jStdMap y) =
      (jStdMap y).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y)
    rw [mfderiv_id]
    rfl

/-- `M_{s, λ(a)}⁻¹` is holomorphic. -/
lemma zrMob_symm_holo (s : Fin 3) (a : ℂ) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (zrMob s a).symm y).comp (sphere3.j.J y) =
      (sphere3.j.J ((zrMob s a).symm y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (zrMob s a).symm y) :=
  zr_holo_symm (X := sphere3) (zrMob_holo s a) y

lemma zr_t4gMob2_apply (κ : torus4ΛStd) (y : S2) :
    t4gMob2 κ y = nodeSaMfd_mob (1 - (κ : ℂ)) 0 1 (-(κ : ℂ)) y := by
  unfold t4gMob2 nodeProp24_mobD
  rw [dif_neg one_ne_zero]
  rfl

/-- A constant diffeomorphism is jointly smooth as a constant family. -/
lemma zr_const_contMDiffAt (M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (q : ℂ × S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : ℂ × S2 => M q.2) q :=
  M.contMDiff.contMDiffAt.comp q contMDiffAt_snd

/-- **`M_{s, λ(a)}` and its inverse are jointly smooth in `(a, y)` on `0 < |a| < 1/2`.** -/
theorem zrMob_joint (s : Fin 3) :
    ∃ Nf Nf' : ℂ × S2 → S2,
      (∀ a ∈ t4kΛ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (a, y)) ∧
      (∀ a ∈ t4kΛ, ∀ y, zrMob s a y = Nf (a, y)) ∧
      (∀ a ∈ t4kΛ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf' (a, y)) ∧
      (∀ a ∈ t4kΛ, ∀ y, (zrMob s a).symm y = Nf' (a, y)) := by
  fin_cases s
  · refine ⟨fun q => q.2, fun q => q.2, fun _ _ _ => contMDiffAt_snd, fun a ha y => ?_,
      fun _ _ _ => contMDiffAt_snd, fun a ha y => ?_⟩
    · rw [zrMob_of ha]; rfl
    · rw [zrMob_of ha]; rfl
  · refine ⟨fun q => t4gMob1 q.2, fun q => t4gMob1.symm q.2,
      fun _ _ _ => zr_const_contMDiffAt _ _, fun a ha y => ?_,
      fun _ _ _ => zr_const_contMDiffAt _ _, fun a ha y => ?_⟩
    · rw [zrMob_of ha]; rfl
    · rw [zrMob_of ha]; rfl
  · have hL := t4γLam_contDiff
    have hκ : ∀ a ∈ t4kΛ, t4γLam a ≠ 0 ∧ t4γLam a ≠ 1 := fun a ha => by
      rw [t4γLam_eq ha.1]
      exact torus4ΛStd_spec _ (t4gLam_mem ha.1 ha.2)
    refine ⟨fun q => nodeSaMfd_mob (1 - t4γLam q.1) 0 1 (-t4γLam q.1) q.2,
      fun q => nodeSaMfd_mob (-t4γLam q.1) (-0) (-1) (1 - t4γLam q.1) q.2,
      fun a ha y => ?_, fun a ha y => ?_, fun a ha y => ?_, fun a ha y => ?_⟩
    · refine t4r4_mob_contMDiffAt (P := fun a => 1 - t4γLam a) (Q := fun _ => 0)
        (R := fun _ => 1) (T := fun a => -t4γLam a) (contDiff_const.sub hL) contDiff_const
        contDiff_const hL.neg one_ne_zero ?_ y
      obtain ⟨h0, h1⟩ := hκ a ha
      intro h
      apply mul_ne_zero (sub_ne_zero.2 (Ne.symm h1)) h0
      linear_combination -h
    · rw [zrMob_of ha]
      change t4gMob2 _ y = _
      rw [zr_t4gMob2_apply]
      simp only [t4γLam_eq ha.1]
    · refine t4r4_mob_contMDiffAt (P := fun a => -t4γLam a) (Q := fun _ => -0)
        (R := fun _ => -1) (T := fun a => 1 - t4γLam a) hL.neg contDiff_const
        contDiff_const (contDiff_const.sub hL) (by norm_num) ?_ y
      obtain ⟨h0, h1⟩ := hκ a ha
      intro h
      apply mul_ne_zero h0 (sub_ne_zero.2 (Ne.symm h1))
      linear_combination -h
    · rw [zrMob_of ha]
      change t4r4_N1 _ y = _
      rw [t4r4_N1_apply]
      simp only [t4γLam_eq ha.1]

end Mob

/-! ## 2. The relabelling families on the fibre -/

section Rel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (J : AlmostComplexStructure E Q) {q : Q} (As : SectionAtlas (E := E) sphere3 (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "F₀" => fibSc J As δ h0 hmono
local notation "hdF" => sphere3_formsDense J q As δ h0 hmono

/-- **The relabelling `s` on the forms**: families `P_s(a)`, `P'_s(a)` on `F₀`, the operators of
the pull-backs by `M_{s, λ(a)}⁻¹` and by `M_{s, λ(a)}` for every `0 < |a| < 1/2`, in the class
`IsScFam n` for every `n` near every such `a`. -/
theorem zr_exists_rel (s : Fin 3) :
    ∃ P P' : ℂ → ScOperator (F₀) (F₀),
      (∀ a ∈ t4kΛ, ZrPullRep J (hdF) (zrMob s a).symm (P a)) ∧
      (∀ a ∈ t4kΛ, ZrPullRep J (hdF) (zrMob s a) (P' a)) ∧
      ∀ a₀ ∈ t4kΛ, ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
        ∀ n, IsScFam n ℂ (F₀) (F₀) B P ∧ IsScFam n ℂ (F₀) (F₀) B P' := by
  obtain ⟨Nf, Nf', hNf, hN, hNf', hN'⟩ := zrMob_joint s
  obtain ⟨P, hP, hPf⟩ := zr_exists_pull J As δ h0 hmono isOpen_t4kΛ hNf' hN'
    (fun a _ y => zrMob_symm_holo s a y)
  obtain ⟨P', hP', hPf'⟩ := zr_exists_pull J As δ h0 hmono isOpen_t4kΛ hNf hN
    (fun a _ y => zrMob_holo s a y)
  refine ⟨P, P', hP, hP', fun a₀ ha₀ => ?_⟩
  obtain ⟨B, hBo, haB, hBΛ, hB⟩ := hPf a₀ ha₀
  obtain ⟨B', hBo', haB', -, hB'⟩ := hPf' a₀ ha₀
  exact ⟨B ∩ B', hBo.inter hBo', ⟨haB, haB'⟩, fun a ha => hBΛ ha.1,
    fun n => ⟨(hB n).mono inter_subset_left, (hB' n).mono inter_subset_right⟩⟩

end Rel

end GWMemoir
