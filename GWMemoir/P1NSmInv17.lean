import GWMemoir.P1NSmInv16

/-!
# The inverse chart map `Ψ_sm → N_s`: the section and the gluing identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and
Lemma 3.17 (pp. 72–74), for the inverse of the chart map `τ : N_s → Ψ_sm` of
`GWMemoir.P1NSmTo2`.

For a map `T : S² → S²` and `0 < |a| < 1/2`, with the far field `F = (1 - θ) ex⁻¹(T)`
(`p1neFarT`), the neck field `Z = θ' (φ ∘ T - b_a φ)` (`p1neZtT`) and a section `ζ` of
`twoSpheres` gluing to `Z`, the section `η = F ⊔ 0 + (θ Γ_{e₂ → ·} ζ ⊔ ζ)` (`p1neSec`) satisfies:

* **`p1ne_gl`**: `⊕_a exp_{u₀}(η) = T` on `S²`, if `1 + ⟪c(y), T(y)⟫ ≠ 0` for all `y` and
  `ζ = t4mEta a Z` with `nodeSec_G a ζ = Z`;
* `p1neSec_pt1`: `η(e₁) = 0` if `T(e₁) = e₁`;
* `isContSection_p1neSec`, `p1neSec_matching`: `η` is continuous along `u₀`, with matching
  values at the node, for `T` and `ζ` continuous;
* `continuous_p1neZtT`: the neck field is continuous.

For `T = p1neTg` these are the far and neck fields of `GWMemoir.P1NSmInv16` (by definition), and
`T(Θ_a y) = M_c⁻¹ M_p ex_id(ξ)(y)` (`p1neTg_Th`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The section -/

section Sec

variable (a : ℂ) (T : S2 → S2)

/-- The far field `(1 - θ(y)) ex_y⁻¹(T(y))`. -/
def p1neFarT (y : S2) : E2 := (1 - p1neTh y) • p1NLocInv y (T y)

/-- The neck field `θ'(y) (φ(T(y)) - b_a(y) φ(y))`. -/
def p1neZtT (y : S2) : E2 :=
  p1neTh' y • (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (T y) -
    nodeSec_b stdCutoff (glLength a) (nodeU_chart y) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y)

/-- **The section of the inverse**: `F ⊔ 0 + (θ Γ_{e₂ → ·} ζ ⊔ ζ)`. -/
def p1neSec (ζ : Section E2 twoSpheres) : Section E2 twoSpheres :=
  p1nseF0 (p1neFarT T) + p1nseZinv p1neTh ζ

lemma p1neFar_eq_T (s : Fin 3) (c p₀ : p1Conf3) (w : E2 × E2 × E2) (ξ : Section E2 sphere3) :
    p1neFar s c p₀ a w ξ = p1neFarT (p1neTg s c p₀ a w ξ) := rfl

lemma p1neZt_eq_T (s : Fin 3) (c p₀ : p1Conf3) (w : E2 × E2 × E2) (ξ : Section E2 sphere3) :
    p1neZt s c p₀ a w ξ = p1neZtT a (p1neTg s c p₀ a w ξ) := rfl

variable {T}

lemma p1neFarT_eq_zero {y : S2} (hy : 4 / 5 ≤ p1nsHt y) : p1neFarT T y = 0 := by
  have h1 : p1neTh y = 1 := p1nsCut_eq_one (by norm_num) hy
  rw [p1neFarT, h1, sub_self, zero_smul]

lemma p1neSec_inl (ζ : Section E2 twoSpheres) (y : S2) :
    p1neSec T ζ (Sum.inl y) = p1neFarT T y +
      p1neTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (ζ (Sum.inl y)) := rfl

lemma p1neSec_inr (ζ : Section E2 twoSpheres) (y : S2) :
    p1neSec T ζ (Sum.inr y) = ζ (Sum.inr y) := by
  change (0 : E2) + ζ (Sum.inr y) = _
  rw [zero_add]

/-- **`η(e₁) = 0`** if `T(e₁) = e₁`. -/
theorem p1neSec_pt1 (ζ : Section E2 twoSpheres) (hT : T (pt 1) = pt 1) :
    p1neSec T ζ (Sum.inl (pt 1)) = 0 := by
  have h0 : p1neTh (pt 1) = 0 := p1nsCut_eq_zero (by norm_num) (by rw [p1nsHt_pt1]; norm_num)
  rw [p1neSec_inl, p1neFarT, hT, p1NLocInv_self, h0, smul_zero, zero_smul, add_zero]

/-- **Matching values at the node.** -/
theorem p1neSec_matching {ζ : Section E2 twoSpheres} (hm : IsMatchingSection twoSpheres ζ) :
    IsMatchingSection twoSpheres (p1neSec T ζ) := by
  have h1 : p1neTh (pt 2) = 1 := p1nsCut_eq_one (by norm_num) (by rw [p1nsHt_pt2]; norm_num)
  have e : p1neSec T ζ (Sum.inl (pt 2)) = ζ (Sum.inl (pt 2)) := by
    rw [p1neSec_inl, p1neFarT_eq_zero (by rw [p1nsHt_pt2]; norm_num), h1, one_smul,
      tangentCoordChange_self (mem_extChartAt_source _), zero_add]
  have hn : s(Sum.inl (pt 2), Sum.inr (pt 2)) ∈ twoSpheres.nodes := mem_singleton _
  have e2 := hm _ _ hn
  intro x y hxy
  have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [e, p1neSec_inr]; exact e2
  · rw [e, p1neSec_inr]; exact e2.symm

end Sec

/-! ## 2. The gluing identity -/

section Gl

variable {a : ℂ} {T : S2 → S2}

/-- At height `≤ 4/5`, `b_a(χ(y)) = 1`, for `0 < |a| < 1/2`. -/
lemma p1ne_b_one (ha : a ∈ t4kΛ) {y : S2} (hy : y ≠ -pt 2) (h : p1nsHt y ≤ 4 / 5) :
    nodeSec_b stdCutoff (glLength a) (nodeU_chart y) = 1 := by
  have hc := p1ns_chi_ge hy h
  have h0 : nodeU_chart y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc; norm_num at hc
  refine nodeSec_b_eq_one isCutoff_stdCutoff h0 ?_
  have hR := Neck.four_lt_glLength ha.1 ha.2
  have he : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  linarith [p1ns_exp_lt]

/-- At height `≥ 1/2`, the margin `1 + ⟪c(y), T(y)⟫ ≠ 0` gives `T(y) ≠ -e₂`. -/
lemma p1ne_T_ne {y : S2} (hmar : T y ∈ p1NLocImg y) (hy : 1 / 2 ≤ p1nsHt y) : T y ≠ -pt 2 := by
  intro h
  apply hmar
  change 1 + inner ℝ (p1lCen (y : E3)) ((T y : S2) : E3) = 0
  rw [p1ns_cen_eq hy, h, real_inner_comm]
  change 1 + p1nsHt (-pt 2) = 0
  rw [p1nsHt_neg_two]
  norm_num

/-- At height `≥ 1/2`, `ex_y⁻¹(Y) = Γ_{e₂ → y}(φ(Y) - φ(y))` for `Y ≠ -e₂`. -/
lemma p1ne_locInv_mid {y Y : S2} (hy : 1 / 2 ≤ p1nsHt y) (hY : Y ≠ -pt 2) :
    p1NLocInv y Y = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) Y - extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y) := by
  have hsrc := p1ng_mem_source (p1ns_ne_neg_of_ht (y := y) (by linarith))
  have e : p1NLoc.ex ⟨y, tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) Y - extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y)⟩ = Y := by
    rw [p1NLoc_chart hsrc (p1ns_cen_eq hy), s2_tcc_inv' (pt 2) y hsrc, add_sub_cancel,
      p1ng_symm_phi hY]
  calc p1NLocInv y Y = p1NLocInv y (p1NLoc.ex ⟨y, tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
        (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) Y - extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y)⟩) := by rw [e]
    _ = _ := p1NLocInv_ex y _

/-- Between heights `3/5` and `4/5`, `t4mEta a Z = Z = φ ∘ T - φ` on the first sphere. -/
lemma p1ne_zeta_inl (ha : a ∈ t4kΛ) {y : S2} (h1 : 3 / 5 ≤ p1nsHt y) (h2 : p1nsHt y ≤ 4 / 5) :
    t4mEta stdCutoff a (p1neZtT a T) (Sum.inl y) =
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (T y) - extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y := by
  have hy : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
  have hb := p1ne_b_one ha hy h2
  have hθ : p1neTh' y = 1 := p1nsCut_eq_one (by norm_num) h1
  change t4mG1 stdCutoff a (p1neZtT a T) y = _
  rw [t4mG1, if_neg hy, hb, F3_one, one_smul, add_sub_cancel, p1neZtT, hθ, hb, one_smul,
    one_smul]

/-- `nodeSec_G a ζ y` depends on `ζ(y)` on the first sphere and on `ζ` on the second sphere. -/
lemma p1ne_nodeSec_G_congr {β : ℝ → ℝ}
    {ζ ζ' : twoSpheres.S → E2} {y : S2} (hy : y ≠ -pt 2) (h1 : ζ (Sum.inl y) = ζ' (Sum.inl y))
    (h2 : ∀ z, ζ (Sum.inr z) = ζ' (Sum.inr z)) : nodeSec_G β a ζ y = nodeSec_G β a ζ' y := by
  simp only [nodeSec_G, if_neg hy, h1, h2]

/-- **The gluing identity**: for `0 < |a| < 1/2`, `1 + ⟪c(y), T(y)⟫ ≠ 0` for all `y` and
`nodeSec_G a (t4mEta a Z) = Z` (`Z` the neck field), `⊕_a exp_{u₀}(η) = T`. -/
theorem p1ne_gl (ha : a ∈ t4kΛ) (hmar : ∀ y, T y ∈ p1NLocImg y)
    (hg : nodeSec_G stdCutoff a (t4mEta stdCutoff a (p1neZtT a T)) = p1neZtT a T) (y : S2) :
    p1NGl stdCutoff a (p1NPre p1NLoc (p1neSec T (t4mEta stdCutoff a (p1neZtT a T)))) y =
      T y := by
  set ζc := t4mEta stdCutoff a (p1neZtT a T) with hζc
  set η := p1neSec T ζc with hη
  by_cases h45 : p1nsHt y ≤ 4 / 5
  · rw [p1ns_gl_far isCutoff_stdCutoff ha _ h45]
    change p1NLoc.ex ⟨y, η (Sum.inl y)⟩ = T y
    have e : η (Sum.inl y) = p1NLocInv y (T y) := by
      rw [hη, p1neSec_inl, p1neFarT]
      by_cases h35 : p1nsHt y ≤ 3 / 5
      · have h0 : p1neTh y = 0 := p1nsCut_eq_zero (by norm_num) h35
        rw [h0, sub_zero, one_smul, zero_smul, add_zero]
      · have h35' : 3 / 5 ≤ p1nsHt y := le_of_lt (not_le.1 h35)
        have hm : 1 / 2 ≤ p1nsHt y := by linarith
        rw [hζc, p1ne_zeta_inl ha h35' h45, ← p1ne_locInv_mid hm (p1ne_T_ne (hmar y) hm),
          ← add_smul, sub_add_cancel, one_smul]
    rw [e]
    exact p1NLoc_ex_inv (hmar y)
  · have h45' : 4 / 5 ≤ p1nsHt y := le_of_lt (not_le.1 h45)
    have hm : 1 / 2 ≤ p1nsHt y := by linarith
    have hy2 : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
    have hsrc := p1ng_mem_source hy2
    set ζ'' : twoSpheres.S → E2 := Sum.elim
      (fun y => tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
      (fun z => η (Sum.inr z)) with hζ''
    rw [p1ns_gl_neck stdCutoff a η (ζ := ζ'') (fun _ _ => rfl) (fun _ => rfl) hm]
    have hG : nodeSec_G stdCutoff a ζ'' y = p1neZtT a T y := by
      rw [← hg]
      refine p1ne_nodeSec_G_congr hy2 ?_ fun z => ?_
      · have h1 : p1neTh y = 1 := p1nsCut_eq_one (by norm_num) h45'
        change tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)) = ζc (Sum.inl y)
        rw [hη, p1neSec_inl, p1neFarT_eq_zero h45', h1, one_smul, zero_add,
          s2_tcc_inv' (pt 2) y hsrc]
      · change η (Sum.inr z) = ζc (Sum.inr z)
        rw [hη, p1neSec_inr]
    have hθ : p1neTh' y = 1 := p1nsCut_eq_one (by norm_num) (by linarith)
    rw [hG, p1neZtT, hθ, one_smul, add_sub_cancel, p1ng_symm_phi (p1ne_T_ne (hmar y) hm)]

end Gl

/-! ## 3. Continuity -/

section Cont

variable {T : S2 → S2}

/-- **The far field is continuous**: `y ↦ Γ_{y → y₀}((1 - θ(y)) ex_y⁻¹(T(y)))` is continuous
at `y₀`, for `T` continuous at `y₀` with `1 + ⟪c(y₀), T(y₀)⟫ ≠ 0`. -/
theorem p1ne_contAt_far {y₀ : S2} (hT : ContinuousAt T y₀) (hmar : T y₀ ∈ p1NLocImg y₀) :
    ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) y y₀ y (p1neFarT T y)) y₀ := by
  set ψ := extChartAt 𝓘(ℝ, E2) y₀
  have hψ : ContinuousAt ψ y₀ := continuousAt_extChartAt y₀
  have hl : lbq y₀ (ψ y₀) = y₀ := ψ.left_inv (mem_extChartAt_source y₀)
  have hCn : ContinuousAt (fun y => mmCn y₀ (ψ y)) y₀ :=
    (contDiffAt_mmCn y₀ (ψ y₀)).continuousAt.comp hψ
  have hQ : ContinuousAt (fun y => s2Inc y₀ (ψ y)) y₀ :=
    (contDiff_s2Inc y₀).continuous.continuousAt.comp hψ
  have hS1 : ContinuousAt (fun y => p1lS (mmCn y₀ (ψ y)) (s2Inc y₀ (ψ y))) y₀ :=
    ContinuousAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun y => (mmCn y₀ (ψ y), s2Inc y₀ (ψ y)))
      (contDiffAt_p1lS (q := (mmCn y₀ (ψ y₀), s2Inc y₀ (ψ y₀))) (mmCn_ne y₀ _)).continuousAt
      (hCn.prodMk hQ)
  have hM : 1 + inner ℝ (mmCn y₀ (ψ y₀)) ((T y₀ : S2) : E3) ≠ 0 := by
    have e : mmCn y₀ (ψ y₀) = p1lCen (y₀ : E3) := by
      change p1lCen (s2Inc y₀ (ψ y₀)) = _
      rw [s2Inc_eq, hl]
    rw [e]; exact hmar
  have hTc : ContinuousAt (fun y => ((T y : S2) : E3)) y₀ :=
    continuous_subtype_val.continuousAt.comp hT
  have hS2 : ContinuousAt (fun y => p1lS (mmCn y₀ (ψ y)) ((T y : S2) : E3)) y₀ :=
    ContinuousAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun y => (mmCn y₀ (ψ y), ((T y : S2) : E3)))
      (contDiffAt_p1lS (q := (mmCn y₀ (ψ y₀), ((T y₀ : S2) : E3))) hM).continuousAt
      (hCn.prodMk hTc)
  have hSD := contDiff_mmSD.continuous.continuousAt.comp (x := y₀)
    (hCn.prodMk (hS1.prodMk (hS2.sub hS1)))
  have hL := ((contDiff_lbM y₀).continuous.continuousAt.comp hψ).clm_apply hSD
  have hθ : ContinuousAt (fun y => 1 - p1neTh y) y₀ :=
    continuousAt_const.sub (contMDiff_p1nsCut _ _).continuous.continuousAt
  refine (hθ.smul hL).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀] with y hy
  have hly : lbq y₀ (ψ y) = y := ψ.left_inv hy
  have e := p1ne_tcc_locInv y₀ (ψ y) (T y)
  rw [hly] at e
  rw [p1neFarT, map_smul, e]
  rfl

/-- **`η` is continuous along `u₀`**, for `T` continuous with `1 + ⟪c, T⟫ ≠ 0` and `ζ`
continuous. -/
theorem isContSection_p1neSec (hT : Continuous T) (hmar : ∀ y, T y ∈ p1NLocImg y)
    {ζ : Section E2 twoSpheres} (hζ : Continuous ζ) :
    IsContSection p1NFold (p1neSec T ζ) := by
  intro x
  rcases x with y₀ | y₀
  · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    change ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y y₀ y
      (p1neSec T ζ (Sum.inl y))) y₀
    simp only [p1neSec_inl, map_add]
    refine (p1ne_contAt_far hT.continuousAt (hmar y₀)).add ?_
    by_cases hy : p1nsHt y₀ < 3 / 5
    · have hev : ∀ᶠ y in 𝓝 y₀, p1nsHt y < 3 / 5 :=
        contMDiff_p1nsHt.continuous.continuousAt.eventually_lt continuousAt_const hy
      refine (continuousAt_const (y := (0 : E2))).congr (EventuallyEq.symm ?_)
      filter_upwards [hev] with y hy'
      have h0 : p1neTh y = 0 := p1nsCut_eq_zero (by norm_num) hy'.le
      rw [h0, zero_smul, map_zero]
    · have hy0 : y₀ ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith [not_lt.1 hy])
      have hs0 : y₀ ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := p1ng_mem_source hy0
      have hc : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y₀ y) y₀ :=
        continuousAt_tcc hs0 (mem_extChartAt_source y₀)
      have hθ : ContinuousAt p1neTh y₀ := (contMDiff_p1nsCut _ _).continuous.continuousAt
      have hv : ContinuousAt (fun y => ζ (Sum.inl y)) y₀ :=
        (hζ.comp continuous_inl).continuousAt
      refine (hθ.smul (hc.clm_apply hv)).congr ?_
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀,
        (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hs0] with y hy1 hy2
      rw [map_smul, tangentCoordChange_comp ⟨⟨hy2, mem_extChartAt_source y⟩, hy1⟩]
      rfl
  · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
    have e : (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) (p1NFold (Sum.inr y))
        (p1NFold (Sum.inr y₀)) (p1NFold (Sum.inr y)) (p1neSec T ζ (Sum.inr y))) =
        fun y => ζ (Sum.inr y) := funext fun y => by
      rw [p1neSec_inr]
      exact tangentCoordChange_self (mem_extChartAt_source _)
    change ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) (p1NFold (Sum.inr y))
        (p1NFold (Sum.inr y₀)) (p1NFold (Sum.inr y)) (p1neSec T ζ (Sum.inr y))) y₀
    rw [e]
    exact (hζ.comp continuous_inr).continuousAt

/-- **The neck field is continuous**, for `a ≠ 0` and `T` continuous with
`1 + ⟪c, T⟫ ≠ 0`. -/
theorem continuous_p1neZtT {a : ℂ} (ha : a ≠ 0) (hT : Continuous T)
    (hmar : ∀ y, T y ∈ p1NLocImg y) : Continuous (p1neZtT a T) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  by_cases hy : p1nsHt y₀ < 1 / 2
  · have hev : ∀ᶠ y in 𝓝 y₀, p1nsHt y < 1 / 2 :=
      contMDiff_p1nsHt.continuous.continuousAt.eventually_lt continuousAt_const hy
    refine (continuousAt_const (y := (0 : E2))).congr (EventuallyEq.symm ?_)
    filter_upwards [hev] with y hy'
    have h0 : p1neTh' y = 0 := p1nsCut_eq_zero (by norm_num) hy'.le
    rw [p1neZtT, h0, zero_smul]
  · have hm : 1 / 2 ≤ p1nsHt y₀ := not_lt.1 hy
    have hy0 : y₀ ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
    have hT0 := p1ne_T_ne (hmar y₀) hm
    have hφT : ContinuousAt (fun y => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (T y)) y₀ :=
      (continuousAt_extChartAt' (p1ng_mem_source hT0)).comp hT.continuousAt
    have hb := (contMDiffAt_p1ns_bphi isCutoff_stdCutoff ha hy0).continuousAt
    have hb' : ContinuousAt (fun y : S2 => nodeSec_b stdCutoff (glLength a) (nodeU_chart y) •
        extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y) y₀ :=
      hb.comp (f := fun y : S2 => (a, y)) (continuousAt_const.prodMk continuousAt_id)
    exact (contMDiff_p1nsCut _ _).continuous.continuousAt.smul (hφT.sub hb')

/-! ## 4. The target map -/

variable (s : Fin 3) (c p₀ : p1Conf3) (a : ℂ) (w : E2 × E2 × E2) (ξ : Section E2 sphere3)

/-- `T'(Θ_a y) = M_c⁻¹ M_p ex_id(ξ)(y)`. -/
lemma p1neTg_Th (y : S2) :
    p1neTg s c p₀ a w ξ (p1nsTh s a y) =
      p1MobInv c (p1Mob (p1nsiCf p₀ w) (p1SmEx ξ y)) := by
  rw [p1neTg, p1nseThi, Diffeomorph.symm_apply_apply]

/-- `T'(e₁) = e₁` if `M_p ex_id(ξ)(y*(a)) = M_c(e₁)`. -/
lemma p1neTg_pt1 (ha : a ∈ t4kΛ)
    (h : p1Mob (p1nsiCf p₀ w) (p1SmEx ξ (p1nsiYs s a)) = p1Mob c (pt 1)) :
    p1neTg s c p₀ a w ξ (pt 1) = pt 1 := by
  conv_lhs => rw [← p1nsTh_Ys s ha]
  rw [p1neTg_Th, h, p1MobInv_p1Mob]

/-- **`T'` is continuous** for `ex_id(ξ)` continuous. -/
lemma continuous_p1neTg (hξ : Continuous (p1SmEx ξ)) : Continuous (p1neTg s c p₀ a w ξ) := by
  have h0 : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := contMDiff_p1Mob.continuous
  have hp : Continuous (fun y : S2 => ((p1nsiCf p₀ w, y) : p1Conf3 × S2)) :=
    continuous_const.prodMk continuous_id
  have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      (fun y : S2 => ((p1nsiCf p₀ w, y) : p1Conf3 × S2))) := h0.comp hp
  have h3 : Continuous (p1SmEx ξ ∘ (p1nseThi s a)) := hξ.comp (p1nseThi s a).continuous
  have h2 : Continuous (p1MobInv c ∘ (((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      (fun y : S2 => ((p1nsiCf p₀ w, y) : p1Conf3 × S2))) ∘ (p1SmEx ξ ∘ (p1nseThi s a)))) :=
    (contMDiff_p1MobInv_left c).continuous.comp (h1.comp h3)
  exact h2

end Cont

end GWMemoir
