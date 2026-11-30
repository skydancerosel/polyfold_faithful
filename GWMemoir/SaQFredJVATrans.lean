import GWMemoir.SaQFredJVCk
import GWMemoir.Comp51
import GWMemoir.GlueEquationsLeibniz
import GWMemoir.ScSmoothHatAllTerm

/-!
# Prop 4.12 (2) jointly in `a`: translations and the reflection are sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2) (p. 107)
and its proof (pp. 168–169); Appendix 5.1, Theorem 5.1 (p. 137).

The cut-off gluing of the neck blocks contains the reflected block `u(R - s, ϑ - t)`
(`Neck.reflH R ϑ`).  On a single level, `(R, ϑ) ↦ reflH R ϑ` is only strongly continuous, so the
joint dependence on `(R, ϑ)` has to be read on the scale.  This file does that through Theorem
5.1 of the memoir (`Comp51.memoir_theorem_5_1_cyl`).

* `saQJVA_Ψ`: the family `Ψ(p, x) = x - p`, `p = (R, ϑ) ∈ ℝ²`, in the normal form
  `x + d(p) + r(p, x)` with `d(p) = -p`, `r = 0`; it satisfies `Comp51.c51_NormalForm` on
  `B = ℝ²` (`saQJVA_normalForm`), hence every field of `Comp51.c51_MapHyp`
  (`saQJVA_mapHyp`, and `saQJVA_mapHyp_sub` for `fun z => z.2 - z.1`).
* `saQJVA_bar`: on the strip coordinates `ψ̄_p` is the shift-rotation `shT R ϑ`, so the operators
  of Theorem 5.1 for this family are the shifts `u ↦ u(s - R, t - ϑ)` (`saQJVA_core_eq`).
* **`saQJVA_trans_isScSmooth`**: `(p, u) ↦ τ_p u = u(s - R, t - ϑ)` is sc-smooth on
  `ℝ² ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)`, for every offset `ℓ`.
* `saQJVA_reflH_eq`: `reflH R ϑ = τ_{(R,ϑ)} ∘ reflH 0 0`, with `reflH 0 0` a single sc-operator.
* **`saQJVA_refl_isScSmooth`**: `(p, u) ↦ reflH R ϑ u = u(R - s, ϑ - t)` is sc-smooth on
  `ℝ² ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)`.
* `saQJVA_Zs_lvl`: the level `m` of the scale `Zs δ h0 hmono 3` is, by definition, the space
  `saQJV_H δ h0 hmono m 3 = H^{3+m,δ_m}(ℝ × S¹)` of the blocks of `SaQFredJVC1N`.

The reflection itself is not of the form of Theorem 5.1 (it reverses `t`, and
`|(R - s) - s|` is unbounded); it enters through the factorization.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51
open GWMemoir.Neck (Zs famMap famDom IsScFam shH reflH rot ofValSc δ_nonneg val_shH
  valCLM_reflH val_shH_eq shH_comp_reflH)

noncomputable section

namespace GWMemoir

/-! ## 1. The family `Ψ(p, x) = x - p` -/

/-- `d(p) = -p`. -/
def saQJVA_d (p : ℝ × ℝ) : ℝ × ℝ := -p

/-- `r = 0`. -/
def saQJVA_r (_z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ := 0

/-- **The translations** `Ψ(p, x) = x + d(p) + r(p, x) = x - p`. -/
abbrev saQJVA_Ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := c51_nf saQJVA_d saQJVA_r

lemma saQJVA_nf_apply (p x : ℝ × ℝ) : c51_nf saQJVA_d saQJVA_r (p, x) = x - p := by
  simp only [c51_nf, saQJVA_d, saQJVA_r, add_zero, sub_eq_add_neg]

lemma saQJVA_Ψ_apply (p x : ℝ × ℝ) : saQJVA_Ψ (p, x) = x - p := saQJVA_nf_apply p x

lemma saQJVA_Ψ_eq : saQJVA_Ψ = fun z => z.2 - z.1 := funext fun z => saQJVA_Ψ_apply z.1 z.2

lemma saQJVA_contDiff_r : ContDiff ℝ ∞ saQJVA_r := contDiff_const

lemma saQJVA_fderiv_slice (p x : ℝ × ℝ) :
    _root_.fderiv ℝ (fun y => saQJVA_Ψ (p, y)) x = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  change _root_.fderiv ℝ (fun y => c51_nf saQJVA_d saQJVA_r (p, y)) x = _
  rw [c51_fderiv_nf_slice (d := saQJVA_d) saQJVA_contDiff_r p x]
  have e : (fun y : ℝ × ℝ => saQJVA_r (p, y)) = fun _ => 0 := rfl
  rw [e, fderiv_const_apply, add_zero]

/-- **The hypotheses of the normal form hold for the translations on `B = ℝ²`.** -/
theorem saQJVA_normalForm : c51_NormalForm (univ : Set (ℝ × ℝ)) saQJVA_d saQJVA_r where
  isOpen := isOpen_univ
  smooth_d := contDiff_neg
  smooth_r := saQJVA_contDiff_r
  per_r _ _ _ := rfl
  bdd_r := c51_Bdd.const univ 0
  decay := fun _ _ ε hε => ⟨0, Eventually.of_forall fun p x _ => by
    have e : (fun y : ℝ × ℝ => saQJVA_r (p, y)) = fun _ => 0 := rfl
    rw [e, fderiv_const_apply, norm_zero]
    exact hε.le⟩
  inj := fun p _ x y k h => ⟨k, by
    simp only [saQJVA_nf_apply] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    ext
    · simp only [Prod.fst_add, add_zero]; linarith
    · simp only [Prod.snd_add]; linarith⟩
  det_ne := fun p _ x => by
    rw [saQJVA_fderiv_slice, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id]
    exact one_ne_zero

/-- **The hypotheses `c51_MapHyp` of Theorem 5.1 hold for `Ψ(p, x) = x - p` on `ℝ²`.** -/
theorem saQJVA_mapHyp : c51_MapHyp (univ : Set (ℝ × ℝ)) saQJVA_Ψ :=
  saQJVA_normalForm.mapHyp

/-- The same, with `Ψ` written as `(p, x) ↦ x - p`. -/
theorem saQJVA_mapHyp_sub :
    c51_MapHyp (univ : Set (ℝ × ℝ)) fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2 - z.1 := by
  rw [← saQJVA_Ψ_eq]; exact saQJVA_mapHyp

/-- The determinant of `Dψ_p` is `1` and the displacement is `|-R|`. -/
lemma saQJVA_det_disp (p x : ℝ × ℝ) :
    (_root_.fderiv ℝ (fun y => saQJVA_Ψ (p, y)) x).det = 1 ∧
      (saQJVA_Ψ (p, x)).1 - x.1 = -p.1 := by
  refine ⟨?_, ?_⟩
  · rw [saQJVA_fderiv_slice, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id]
  · rw [saQJVA_Ψ_apply, Prod.fst_sub]; ring

/-! ## 2. On the strip: the shift-rotation -/

lemma saQJVA_rot (ϑ t : ℝ) : rot 0 (t - ϑ) = rot ϑ t := by
  simp only [rot, AddCircle.coe_zero, sub_zero, AddCircle.coe_sub]

/-- `ψ̄_p = shT R ϑ` for `p = (R, ϑ)`. -/
lemma saQJVA_bar (p x : ℝ × ℝ) :
    c51_bar (fun y => saQJVA_Ψ (p, y)) x = Neck.shT p.1 p.2 x := by
  simp only [c51_bar, c51_w, saQJVA_Ψ_apply, Neck.shT, Prod.fst_sub, Prod.snd_sub, saQJVA_rot]

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The operators of Theorem 5.1 for the translations are the shifts** `u ↦ u(s - R, t - ϑ)`,
on every level. -/
theorem saQJVA_core_eq (p : ℝ × ℝ) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    c51_core ℓ δ h0 hmono (fun _ => 1) saQJVA_Ψ p m u = shH p.1 p.2 u := by
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [c51_coeFn_core ℓ δ h0 hmono saQJVA_mapHyp (mem_univ p) m u,
    val_shH p.1 p.2 u] with x h1 h2
  rw [h1, h2, saQJVA_bar]

/-! ## 3. The shift and the reflection as sc-operators -/

/-- `τ_p u = u(s - R, t - ϑ)` as an sc-operator on `H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
def saQJVA_shSc (p : ℝ × ℝ) : ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  ofValSc (fun _ => shH p.1 p.2) fun _ _ _ h => val_shH_eq _ _ _ _ h

/-- `u ↦ u(R - s, ϑ - t)` as an sc-operator on `H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
def saQJVA_reflSc (p : ℝ × ℝ) : ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  ofValSc (fun _ => reflH p.1 p.2) fun _ _ _ h => by rw [valCLM_reflH, valCLM_reflH, h]

lemma saQJVA_shSc_apply (p : ℝ × ℝ) (m : ℕ) (u : (Zs δ h0 hmono ℓ) m) :
    saQJVA_shSc ℓ δ h0 hmono p m u = shH p.1 p.2 u := rfl

lemma saQJVA_reflSc_apply (p : ℝ × ℝ) (m : ℕ) (u : (Zs δ h0 hmono ℓ) m) :
    saQJVA_reflSc ℓ δ h0 hmono p m u = reflH p.1 p.2 u := rfl

/-- The family of Theorem 5.1 for the translations is the family of shifts. -/
lemma saQJVA_core_eq_shSc (p : ℝ × ℝ) :
    c51_core ℓ δ h0 hmono (fun _ => 1) saQJVA_Ψ p = saQJVA_shSc ℓ δ h0 hmono p :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun u => saQJVA_core_eq ℓ δ h0 hmono p 0 u)

/-- **`reflH R ϑ = τ_{(R,ϑ)} ∘ reflH 0 0`.** -/
theorem saQJVA_reflH_eq {m : ℕ} {d : ℝ} {hd : 0 ≤ d} (R ϑ : ℝ) :
    (reflH R ϑ : H m hd →L[ℝ] H m hd) = (shH R ϑ).comp (reflH 0 0) :=
  ContinuousLinearMap.ext fun u => by
    rw [ContinuousLinearMap.comp_apply, shH_comp_reflH, zero_add, zero_add]

/-- The same for the sc-operators. -/
lemma saQJVA_reflSc_eq (p : ℝ × ℝ) :
    saQJVA_reflSc ℓ δ h0 hmono p =
      (saQJVA_shSc ℓ δ h0 hmono p).comp (saQJVA_reflSc ℓ δ h0 hmono (0, 0)) :=
  ScOperator.ext_base (saQJVA_reflH_eq p.1 p.2)

/-! ## 4. Sc-smoothness in `(p, u)` -/

lemma saQJVA_famDom_univ :
    famDom (Zs δ h0 hmono ℓ) (univ : Set (ℝ × ℝ)) = univ := by
  ext x; simp [famDom]

/-- The shifts are in the class `IsScFam n` on `ℝ²`, for every `n`. -/
theorem saQJVA_isScFam_sh (n : ℕ) :
    IsScFam n (ℝ × ℝ) (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) univ (saQJVA_shSc ℓ δ h0 hmono) := by
  have h := c51_isScFam ℓ δ h0 hmono n saQJVA_mapHyp.hyp
  have e : c51_core ℓ δ h0 hmono (fun _ => 1) saQJVA_Ψ = saQJVA_shSc ℓ δ h0 hmono :=
    funext (saQJVA_core_eq_shSc ℓ δ h0 hmono)
  rwa [e] at h

/-- **Translation is sc-smooth**: `(p, u) ↦ τ_p u = u(s - R, t - ϑ)` is sc-smooth on
`ℝ² ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)` (Theorem 5.1 for `Ψ(p, x) = x - p`). -/
theorem saQJVA_trans_isScSmooth :
    IsScSmooth (univ : Set (((ScBanach.const (ℝ × ℝ)).prod (Zs δ h0 hmono ℓ)) 0))
      (famMap (saQJVA_shSc ℓ δ h0 hmono)) := by
  have h := (memoir_theorem_5_1_cyl ℓ δ h0 hmono saQJVA_mapHyp).1
  rw [saQJVA_famDom_univ] at h
  have e : c51_Φ ℓ δ h0 hmono saQJVA_Ψ = famMap (saQJVA_shSc ℓ δ h0 hmono) := by
    funext x
    exact saQJVA_core_eq ℓ δ h0 hmono x.1 0 x.2
  rwa [e] at h

/-- The reflections are in the class `IsScFam n` on `ℝ²`, for every `n`. -/
theorem saQJVA_isScFam_refl (n : ℕ) :
    IsScFam n (ℝ × ℝ) (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) univ
      (saQJVA_reflSc ℓ δ h0 hmono) := by
  have h := (saQJVA_isScFam_sh ℓ δ h0 hmono n).sandwich (ScOperator.id _)
    (saQJVA_reflSc ℓ δ h0 hmono (0, 0))
  have e : (fun p => (ScOperator.id (Zs δ h0 hmono ℓ)).comp
      ((saQJVA_shSc ℓ δ h0 hmono p).comp (saQJVA_reflSc ℓ δ h0 hmono (0, 0)))) =
      saQJVA_reflSc ℓ δ h0 hmono := by
    funext p
    rw [saQJVA_reflSc_eq ℓ δ h0 hmono p]
    exact ScOperator.ext_base (ContinuousLinearMap.ext fun _ => rfl)
  rwa [e] at h

/-- **The reflection is sc-smooth jointly in the gluing parameter**:
`((R, ϑ), u) ↦ u(R - s, ϑ - t)` is sc-smooth on `ℝ² ⊕ H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
theorem saQJVA_refl_isScSmooth :
    IsScSmooth (univ : Set (((ScBanach.const (ℝ × ℝ)).prod (Zs δ h0 hmono ℓ)) 0))
      (famMap (saQJVA_reflSc ℓ δ h0 hmono)) := by
  rw [← saQJVA_famDom_univ ℓ δ h0 hmono]
  exact fun n => (saQJVA_isScFam_refl ℓ δ h0 hmono n).isSck isOpen_univ

lemma saQJVA_famMap_refl (p : ℝ × ℝ) (u : (Zs δ h0 hmono ℓ) 0) :
    famMap (saQJVA_reflSc ℓ δ h0 hmono) (p, u) = reflH p.1 p.2 u := rfl

lemma saQJVA_famMap_sh (p : ℝ × ℝ) (u : (Zs δ h0 hmono ℓ) 0) :
    famMap (saQJVA_shSc ℓ δ h0 hmono) (p, u) = shH p.1 p.2 u := rfl

/-! ## 5. The levels of `Zs δ h0 hmono 3` -/

/-- The level `m` of `Zs δ h0 hmono 3` is the space `H^{3+m,δ_m}(ℝ × S¹)` of the blocks. -/
theorem saQJVA_Zs_lvl (m : ℕ) : (Zs δ h0 hmono 3) m = saQJV_H δ h0 hmono m 3 := rfl

/-- The level inclusions of `Zs δ h0 hmono 3` are the inclusions `inclH` of the cylinder
spaces. -/
theorem saQJVA_Zs_incl (m : ℕ) (u : (Zs δ h0 hmono 3) (m + 1)) :
    (Zs δ h0 hmono 3).incl m u =
      inclH (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono (m + 1)) (Nat.le_succ (3 + m))
        (hmono (Nat.lt_succ_self m)).le u := rfl

end GWMemoir
