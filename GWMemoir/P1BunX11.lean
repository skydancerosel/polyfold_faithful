import GWMemoir.P1BunX10
import GWMemoir.P1NN104

/-!
# Glued maps and forms on both sides of a neck, across `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing and the hat
gluing, pp. 38–52) and Lemma 3.17 (pp. 72–74).  For a gluing parameter `b` and a section `η` of the
centre over `S² ∪ S²`, `u = exp(η)`, let `E⁺ = u ∘ inl`, `E⁻ = u ∘ inr` for `b = 0` and `E⁺ = G`,
`E⁻ = G ∘ I_b` for `b ≠ 0`, `G = G_b(η)`.  Similarly a pair of forms `F` gives the filled forms
`W⁺`, `W⁻`.  This file reads these maps and forms on a neck as the glued functions `p1bxGp`,
`p1bxGm`.

* `p1bxMP`, `p1bxMM`: the maps `E^±`; `p1bxWP`, `p1bxWM`: the filled forms `W^±`; `p1bxLP`,
  `p1bxLM`: the glued `J₀`-forms;
* `p1bx11_WP_far`, `p1bx11_WM_far`, `p1bx11_WP_near`, `p1bx11_WM_near`: the filled forms away from the
  neck and near it;
* **`p1bx11_readP`**, **`p1bx11_readM`**: the maps on the neck;
* **`p1bx11_formP`**, **`p1bx11_formM`**: the forms on the neck.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Polar coordinates -/

lemma p1bx11_PS_rot (s ϑ t : ℝ) : zyPS (s, Neck.rot ϑ t) = zyPS (s, t - ϑ) := by
  obtain ⟨k, hk⟩ := Neck.rot_int ϑ t
  rw [hk, zyPS_add_int]

lemma p1bx11_DS_rot (s ϑ t : ℝ) : zyDS (s, Neck.rot ϑ t) = zyDS (s, t - ϑ) := by
  obtain ⟨k, hk⟩ := Neck.rot_int ϑ t
  rw [hk, zyDS_add_int]

/-- **`∂_t σ = j ∂_s σ`.** -/
theorem p1bx11_DT (p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p : ℝ × ℝ →L[ℝ] E2) (0, 1) =
      jStdMap (zyPS p) (zyDS p) := by
  obtain ⟨L, hL, hI⟩ := hasFDerivAt_expPolar p
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) nodeU_chart.symm (expPolar p) :=
    mdifferentiable_holChart_symm (-1) _ _
  have h := mfderiv_comp p h1 hL.differentiableAt.mdifferentiableAt
  have e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) expPolar p = L := by
    rw [mfderiv_eq_fderiv]; exact hL.fderiv
  have h3 : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p : ℝ × ℝ →L[ℝ] E2) v =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) nodeU_chart.symm (expPolar p) : ℂ →L[ℝ] E2) (L v) := fun v => by
    have h' := congrArg (fun T : ℝ × ℝ →L[ℝ] E2 => T v) h
    refine h'.trans ?_
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) nodeU_chart.symm (expPolar p) : ℂ →L[ℝ] E2)
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) expPolar p : ℝ × ℝ →L[ℝ] ℂ) v) = _
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) nodeU_chart.symm (expPolar p) : ℂ →L[ℝ] E2)
      (congrArg (fun T : ℝ × ℝ →L[ℝ] ℂ => T v) e2)
  rw [zyDS, h3, h3, hI]
  exact DtauS_I (-1) _ (expPolar p) (L (1, 0))

/-! ## 2. The maps and the filled forms -/

section Defs

variable (b : ℂ) (η : Section E2 twoSpheres)

open Classical in
/-- **`E⁺`**. -/
def p1bxMP (z : S2) : S2 := if b = 0 then p1bxPre η (Sum.inl z) else p1bu1G b η z

open Classical in
/-- **`E⁻`**. -/
def p1bxMM (w : S2) : S2 := if b = 0 then p1bxPre η (Sum.inr w) else p1bu1G b η (t4kI b w)

open Classical in
/-- **The glued form of a pair of `J₀`-forms**, on the first sphere. -/
def p1bxLP (ν : Form E2 twoSpheres) : Form E2 sphere3 :=
  if b = 0 then zwSide Sum.inl ν else p1bu1Glu b ν

open Classical in
/-- The glued form on the second sphere. -/
def p1bxLM (ν : Form E2 twoSpheres) : Form E2 sphere3 :=
  if b = 0 then zwSide Sum.inr ν else zwPull (t4kI b) (p1bu1Glu b ν)

open Classical in
/-- **The filled form `W⁺`**: `M F₁` for `b = 0`, `H_b F` for `b ≠ 0`. -/
def p1bxWP (F : Form E2 twoSpheres) : Form E2 sphere3 :=
  if h : b ∈ t4kΛ then (p1bu1TrN h η (p1bu1_hU η)).H F
  else fun z => (p1bu1M η z).comp (F (Sum.inl z))

open Classical in
/-- **The filled form `W⁻`**: `K F₂` for `b = 0`, `I_b^* H_b F` for `b ≠ 0`. -/
def p1bxWM (F : Form E2 twoSpheres) : Form E2 sphere3 :=
  if h : b ∈ t4kΛ then zwPull (t4kI b) ((p1bu1TrN h η (p1bu1_hU η)).H F)
  else fun w => (p1bxKM η w).comp (F (Sum.inr w))

variable {b}

lemma p1bx11_zero_notMem : (0 : ℂ) ∉ t4kΛ := fun h => h.1 rfl

lemma p1bx11_mem (hb : ‖b‖ < 1 / 2) (h : b ≠ 0) : b ∈ t4kΛ := ⟨h, hb⟩

/-- `W⁺ = M F₁` away from the neck. -/
lemma p1bx11_WP_far (hb : ‖b‖ < 1 / 2) {z : S2} (h : b = 0 ∨ zyB b z = 1)
    (F : Form E2 twoSpheres) : p1bxWP b η F z = (p1bu1M η z).comp (F (Sum.inl z)) := by
  by_cases h0 : b = 0
  · rw [p1bxWP, dif_neg (by rw [h0]; exact p1bx11_zero_notMem)]
  · rw [p1bxWP, dif_pos (p1bx11_mem hb h0)]
    exact p1bx10_H_one _ η (h.resolve_left h0) F

/-- `W⁻ = K F₂` away from the neck. -/
lemma p1bx11_WM_far (hb : ‖b‖ < 1 / 2) {w : S2} (h : b = 0 ∨ zyB b (t4kI b w) = 0)
    (F : Form E2 twoSpheres) : p1bxWM b η F w = (p1bxKM η w).comp (F (Sum.inr w)) := by
  by_cases h0 : b = 0
  · rw [p1bxWM, dif_neg (by rw [h0]; exact p1bx11_zero_notMem)]
  · rw [p1bxWM, dif_pos (p1bx11_mem hb h0)]
    exact p1bx10_H_zero _ η (h.resolve_left h0) F

lemma p1bx11_MP_far {z : S2} (h : b = 0 ∨ zyB b z = 1) :
    p1bxMP b η z = p1bxPre η (Sum.inl z) := by
  by_cases h0 : b = 0
  · rw [p1bxMP, if_pos h0]
  · rw [p1bxMP, if_neg h0]; exact p1bx10_G_one η (h.resolve_left h0)

lemma p1bx11_MM_far (hb : ‖b‖ < 1 / 2) {w : S2} (h : b = 0 ∨ zyB b (t4kI b w) = 0) :
    p1bxMM b η w = p1bxPre η (Sum.inr w) := by
  by_cases h0 : b = 0
  · rw [p1bxMM, if_pos h0]
  · rw [p1bxMM, if_neg h0]; exact p1bx10_G_zero (p1bx11_mem hb h0) η (h.resolve_left h0)

/-- **`W⁺` near the neck**: `K` times the glued form of `Q F`. -/
lemma p1bx11_WP_near (hb : ‖b‖ < 1 / 2) {z : S2} (hz : p1bu1Chi z = 1) (F : Form E2 twoSpheres) :
    p1bxWP b η F z = (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bxMP b η z) (p1bxMP b η z)).comp
      (p1bxLP b (p1bvQf F) z) := by
  have hh : (1 / 2 : ℝ) ≤ p1nsHt z := by
    linarith [p1bu1Chi_ht (y := z) (by rw [hz]; exact one_ne_zero)]
  by_cases h0 : b = 0
  · rw [p1bxWP, dif_neg (by rw [h0]; exact p1bx11_zero_notMem), p1bxMP, if_pos h0, p1bxLP,
      if_pos h0, p1bx10_M η hh]
    change _ = ContinuousLinearMap.comp _ (p1bu1Chi z •
      (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp (F (Sum.inl z)))
    rw [hz, one_smul, ContinuousLinearMap.comp_assoc]
  · have ha := p1bx11_mem hb h0
    rw [p1bxWP, dif_pos ha, p1bxMP, if_neg h0, p1bxLP, if_neg h0,
      P1Bu1Tr.H_of_eq (p1bu1TrN ha η (p1bu1_hU η)) (z := z) hz, p1bvQf_eq]
    rfl

/-- **`W⁻` near the neck.** -/
lemma p1bx11_WM_near (hb : ‖b‖ < 1 / 2) {w : S2} (h : b = 0 ∨ p1bu1Chi (t4kI b w) = 1)
    (F : Form E2 twoSpheres) :
    p1bxWM b η F w = (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bxMM b η w) (p1bxMM b η w)).comp
      (p1bxLM b (p1bvQf F) w) := by
  by_cases h0 : b = 0
  · rw [p1bxWM, dif_neg (by rw [h0]; exact p1bx11_zero_notMem), p1bxMM, if_pos h0, p1bxLM,
      if_pos h0]
    rfl
  · have ha := p1bx11_mem hb h0
    have hz := h.resolve_left h0
    rw [p1bxWM, dif_pos ha, p1bxMM, if_neg h0, p1bxLM, if_neg h0]
    refine ContinuousLinearMap.ext fun v => ?_
    change (p1bu1TrN ha η (p1bu1_hU η)).H F (t4kI b w)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI b) w v) = _
    rw [P1Bu1Tr.H_of_eq (p1bu1TrN ha η (p1bu1_hU η)) (z := t4kI b w) hz, p1bvQf_eq]
    rfl

end Defs

/-! ## 3. The maps on the neck -/

section Read

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "v2" => valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
local notation "v3" => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)

/-- **The node pairs of `GWMemoir.P1NN64`** as node pairs with values in `ℝ²`. -/
def p1bxRe : ScOperator (p1ndtD2 δ h0 hmono) (p1bxPr δ h0 hmono 2) where
  lvl m := (p1ndtCvL δ h0 hmono m).prod (ContinuousLinearMap.pi fun i : Fin 2 =>
    if i = 0 then (ContinuousLinearMap.snd ℝ ℝ ((Zs δ h0 hmono 3) m × (Zs δ h0 hmono 3) m)).comp
      (ContinuousLinearMap.fst ℝ ((p1ndtE1 δ h0 hmono) m) ((p1ndtE1 δ h0 hmono) m))
    else (ContinuousLinearMap.snd ℝ ℝ ((Zs δ h0 hmono 3) m × (Zs δ h0 hmono 3) m)).comp
      (ContinuousLinearMap.snd ℝ ((p1ndtE1 δ h0 hmono) m) ((p1ndtE1 δ h0 hmono) m)))
  incl_comm m x := by
    refine Prod.ext ?_ ?_
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl

lemma p1bxRe_fst (ξ : (p1ndtD2 δ h0 hmono) 0) :
    (p1bxRe δ h0 hmono 0 ξ).1 = p1ndtCv δ h0 hmono 0 ξ := p1ndtCvL_apply δ h0 hmono 0 ξ

lemma p1bxRe_snd (ξ : (p1ndtD2 δ h0 hmono) 0) (j : Fin 2) :
    (p1bxRe δ h0 hmono 0 ξ).2 j = (p1ndtUv δ h0 hmono 0 ξ j, p1ndtVv δ h0 hmono 0 ξ j) := by
  fin_cases j <;> rfl

/-- **A pair of functions glued**: readings `p` for `s ≥ 1` and `q` for `s ≤ -1` of the two sides give
the glued function on the neck. -/
lemma p1bx11_gp {β : ℝ → ℝ} {b : ℂ} {f g p q : ℝ × ℝ → ℝ}
    (hf : ∀ᵐ x ∂cyl, 1 ≤ x.1 → f x = p x) (hg : ∀ᵐ x ∂cyl, x.1 ≤ -1 → g x = q x) :
    ∀ᵐ x ∂cyl, 1 ≤ x.1 → (b = 0 ∨ x.1 ≤ glLength b - 1) → p1bxGp β b f g x = p1bxGp β b p q x := by
  filter_upwards [hf, (measurePreserving_shT (glLength b) (glTwist b)).quasiMeasurePreserving.ae hg]
    with x h1 h2 h3 h4
  rw [p1bxGp, p1bxGp, h1 h3]
  by_cases h : b = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, h2 (by
      change x.1 - glLength b ≤ -1; linarith [h4.resolve_left h])]

lemma p1bx11_gm {β : ℝ → ℝ} {b : ℂ} {f g p q : ℝ × ℝ → ℝ}
    (hf : ∀ᵐ x ∂cyl, 1 ≤ x.1 → f x = p x) (hg : ∀ᵐ x ∂cyl, x.1 ≤ -1 → g x = q x) :
    ∀ᵐ x ∂cyl, x.1 ≤ -1 → (b = 0 ∨ 1 - glLength b ≤ x.1) → p1bxGm β b f g x = p1bxGm β b p q x := by
  filter_upwards [hg, (measurePreserving_shT (-glLength b) (-glTwist b)).quasiMeasurePreserving.ae hf]
    with x h1 h2 h3 h4
  rw [p1bxGm, p1bxGm, h1 h3]
  by_cases h : b = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, h2 (by
      change 1 ≤ x.1 - -glLength b; linarith [h4.resolve_left h])]

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ h0 hmono) (hs1 : ∀ j, A.s0 j = 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- The background node pair. -/
def P1bxBg (b₀ : (p1ndtD2 δ h0 hmono) 0) : Prop :=
  ∀ (β : ℝ → ℝ) (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
    p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y

/-- The reading of the section at the node is at most `1/4`. -/
def P1bxSmN (x : (EU) 0) : Prop := ∃ (ζ : twoSpheres.S → E2) (d : ℝ),
  P1NGluNeck 1 d (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4

/-- **The node pair of `exp(η_x)`.** -/
def p1bxXs (b₀ : (p1ndtD2 δ h0 hmono) 0) (x : (EU) 0) : (p1bxPr δ h0 hmono 2) 0 :=
  p1bxRe δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x.1 + b₀)

/-- The readings of the two sides. -/
def p1bxRs (η : Section E2 twoSpheres) (j : Fin 2) : Bool → ℝ × ℝ → ℝ
  | true, y => crd (p1nexCast j) (φp (p1bxPre η (Sum.inl (zyPS (y.1 + 1, y.2)))))
  | false, y => crd (p1nexCast j) (φp (p1bxPre η (Sum.inr (zyPS (1 - y.1, -y.2)))))

variable {δ h0 hmono hA hD}

include hs1 in
/-- **The two sides of the node pair** read `exp(η_x)`. -/
theorem p1bx11_sides {b₀ : (p1ndtD2 δ h0 hmono) 0} (hb : P1bxBg δ h0 hmono b₀) {x : (EU) 0}
    (hx : P1bxSmN δ h0 hmono hA hD x) (j : Fin 2) :
    (∀ᵐ y ∂cyl, 1 ≤ y.1 → (v3 ((p1bxXs δ h0 hmono hA hD b₀ x).2 j).1 : ℝ × ℝ → ℝ) y =
        p1bxRs (ηe x) j true y - (p1bxXs δ h0 hmono hA hD b₀ x).1 j) ∧
    ∀ᵐ y ∂cyl, y.1 ≤ -1 → (v3 ((p1bxXs δ h0 hmono hA hD b₀ x).2 j).2 : ℝ × ℝ → ℝ) y =
        p1bxRs (ηe x) j false y - (p1bxXs δ h0 hmono hA hD b₀ x).1 j := by
  obtain ⟨ζ, d, hN, hζ⟩ := hx
  obtain ⟨-, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  obtain ⟨e1, e2⟩ := p1ng1_sides δ h0 hmono hA hr b₀ hb j
  rw [p1bxXs, p1bxRe_snd, p1bxRe_fst]
  constructor
  · filter_upwards [e1] with y hy h1
    have h2 := (p1ng1_read_X hA (hs1 _) p1NLoc_affine hN hζ h1 y.2).2.2 (p1nexCast j)
    rw [Real.smoothTransition.one_of_one_le h1, one_mul] at hy
    exact eq_sub_of_add_eq' (hy.trans h2)
  · filter_upwards [e2] with y hy h1
    have h2 := (p1ng1_read_Y hA (hs1 _) p1NLoc_affine hN hζ (s := -y.1) (by linarith) (-y.2)).2.2
      (p1nexCast j)
    rw [p1nez_const_Y hA hm] at h2
    refine eq_sub_of_add_eq' (hy.trans (h2.trans ?_))
    rw [p1ng1Pt, p1bxRs, zyPS, show -y.1 + 1 = 1 - y.1 by ring]

/-- A glued affine function. -/
lemma p1bx11_gp_sub (β : ℝ → ℝ) (b : ℂ) (p q : ℝ × ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) :
    c + p1bxGp β b (fun y => p y - c) (fun y => q y - c) x = p1bxGp β b p q x := by
  rw [p1bxGp, p1bxGp]; split_ifs <;> ring

lemma p1bx11_gm_sub (β : ℝ → ℝ) (b : ℂ) (p q : ℝ × ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) :
    c + p1bxGm β b (fun y => p y - c) (fun y => q y - c) x = p1bxGm β b p q x := by
  rw [p1bxGm, p1bxGm]; split_ifs <;> ring

/-- The height at `s = 1`. -/
lemma p1bx11_Hs1 : 9 / 10 ≤ p1nnHs 1 := by
  rw [p1nnHs_eq]
  have h1 : Real.exp (-2 * Real.pi * 1) ≤ 1 / 7 := by
    have h2 := Real.add_one_le_exp (2 * Real.pi * 1)
    have h3 := Real.pi_gt_three
    rw [show -2 * Real.pi * 1 = -(2 * Real.pi * 1) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h0 := Real.exp_pos (-2 * Real.pi * 1)
  have h4 : Real.exp (-2 * Real.pi * 1) ^ 2 ≤ 1 / 49 := by nlinarith
  have h5 : (19 / 10 : ℝ) ≤ 2 / (1 + Real.exp (-2 * Real.pi * 1) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- Heights on the neck: `s ≥ 0` gives height `≥ 9/10`. -/
lemma p1bx11_ht' {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : 9 / 10 ≤ p1nsHt (zyPS (s + 1, t)) := by
  rw [zyPS, p1nsHt_polar]
  exact p1bx11_Hs1.trans (p1nnHs_mono (by change 1 ≤ s + 1; linarith))

lemma p1bx11_ht {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : 1 / 2 ≤ p1nsHt (zyPS (s + 1, t)) := by
  linarith [p1bx11_ht' hs t]

/-- **`E⁺` on the neck is the glued function.** -/
theorem p1bx11_MP_PS {b : ℂ} (hb : ‖b‖ < 1 / 2) (η : Section E2 twoSpheres) (j : Fin 2)
    {x : ℝ × ℝ} (hx : 0 ≤ x.1) : crd (p1nexCast j) (φp (p1bxMP b η (zyPS (x.1 + 1, x.2)))) =
      p1bxGp stdCutoff b (p1bxRs η j true) (p1bxRs η j false) x := by
  by_cases h : b = 0
  · rw [p1bxMP, if_pos h, p1bxGp, if_pos h]; rfl
  · have ha := p1bx11_mem hb h
    rw [p1bxMP, if_neg h, p1bx10_G ha η (p1bx11_ht hx _), p1bxGp, if_neg h, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, zyB_PS, zyI_PS ha]
    have e : zyPS (1 - (x.1 - glLength b), -Neck.rot (glTwist b) x.2) =
        zyPS (glLength b + 2 - (x.1 + 1), glTwist b - x.2) := by
      obtain ⟨k, hk⟩ := Neck.rot_int (glTwist b) x.2
      rw [hk, show -(x.2 - glTwist b + (k : ℝ)) = glTwist b - x.2 + ((-k : ℤ) : ℝ) by
        push_cast; ring, zyPS_add_int]
      congr 2; ring
    change _ = stdCutoff (x.1 - glLength b / 2) * _ + (1 - stdCutoff (x.1 - glLength b / 2)) *
      crd (p1nexCast j) (φp (p1bxPre η (Sum.inr
        (zyPS (1 - (x.1 - glLength b), -Neck.rot (glTwist b) x.2)))))
    rw [e]
    rfl

/-- **`E⁻` on the neck is the glued function.** -/
theorem p1bx11_MM_PS {b : ℂ} (hb : ‖b‖ < 1 / 2) (η : Section E2 twoSpheres) (j : Fin 2)
    {x : ℝ × ℝ} (hx : b = 0 ∨ -glLength b ≤ x.1) :
    crd (p1nexCast j) (φp (p1bxMM b η (zyPS (1 - x.1, -x.2)))) =
      p1bxGm stdCutoff b (p1bxRs η j true) (p1bxRs η j false) x := by
  by_cases h : b = 0
  · rw [p1bxMM, if_pos h, p1bxGm, if_pos h]; rfl
  · have ha := p1bx11_mem hb h
    have hx' := hx.resolve_left h
    have e0 : t4kI b (zyPS (1 - x.1, -x.2)) = zyPS (x.1 + glLength b + 1, x.2 + glTwist b) := by
      rw [zyI_PS ha]; congr 1; ext <;> simp <;> ring
    rw [p1bxMM, if_neg h, p1bx10_G ha η (by rw [e0]; exact p1bx11_ht (by linarith) _),
      t4kI_invol ha, e0, zyB_PS, p1bxGm, if_neg h, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    have e : zyPS (x.1 - -glLength b + 1, Neck.rot (-glTwist b) x.2) =
        zyPS (x.1 + glLength b + 1, x.2 + glTwist b) := by
      rw [p1bx11_PS_rot, sub_neg_eq_add, sub_neg_eq_add]
    change _ = stdCutoff (x.1 + glLength b / 2) * crd (p1nexCast j) (φp (p1bxPre η (Sum.inl
        (zyPS (x.1 - -glLength b + 1, Neck.rot (-glTwist b) x.2))))) +
      (1 - stdCutoff (x.1 + glLength b / 2)) * _
    rw [e, βa, show x.1 + glLength b - glLength b / 2 = x.1 + glLength b / 2 by ring]
    rfl

include hs1 in
/-- **The map `E⁺` on the neck from the node pair.** -/
theorem p1bx11_readP {b₀ : (p1ndtD2 δ h0 hmono) 0} (hb₀ : P1bxBg δ h0 hmono b₀) {x : (EU) 0}
    (hx : P1bxSmN δ h0 hmono hA hD x) {b : ℂ} (hb : ‖b‖ < 1 / 2) :
    ∀ᵐ y ∂cyl, 1 ≤ y.1 → (b = 0 ∨ y.1 ≤ glLength b - 1) →
      ((p1bxXs δ h0 hmono hA hD b₀ x).1 : Fin 2 → ℝ) + (fun j => p1bxGp stdCutoff b
        (v3 ((p1bxXs δ h0 hmono hA hD b₀ x).2 j).1) (v3 ((p1bxXs δ h0 hmono hA hD b₀ x).2 j).2) y) =
      p1nexC (φp (p1bxMP b (ηe x) (zyPS (y.1 + 1, y.2)))) := by
  filter_upwards [ae_all_iff.2 fun j => p1bx11_gp (β := stdCutoff) (b := b)
    (p1bx11_sides hs1 hb₀ hx j).1 (p1bx11_sides hs1 hb₀ hx j).2] with y hy h1 h2
  funext j
  exact (congrArg (fun r : ℝ => (p1bxXs δ h0 hmono hA hD b₀ x).1 j + r) (hy j h1 h2)).trans
    ((p1bx11_gp_sub stdCutoff b _ _ _ y).trans (p1bx11_MP_PS hb _ j (by linarith)).symm)

include hs1 in
/-- **The map `E⁻` on the neck from the node pair.** -/
theorem p1bx11_readM {b₀ : (p1ndtD2 δ h0 hmono) 0} (hb₀ : P1bxBg δ h0 hmono b₀) {x : (EU) 0}
    (hx : P1bxSmN δ h0 hmono hA hD x) {b : ℂ} (hb : ‖b‖ < 1 / 2) :
    ∀ᵐ y ∂cyl, y.1 ≤ -1 → (b = 0 ∨ 1 - glLength b ≤ y.1) →
      ((p1bxXs δ h0 hmono hA hD b₀ x).1 : Fin 2 → ℝ) + (fun j => p1bxGm stdCutoff b
        (v3 ((p1bxXs δ h0 hmono hA hD b₀ x).2 j).1) (v3 ((p1bxXs δ h0 hmono hA hD b₀ x).2 j).2) y) =
      p1nexC (φp (p1bxMM b (ηe x) (zyPS (1 - y.1, -y.2)))) := by
  filter_upwards [ae_all_iff.2 fun j => p1bx11_gm (β := stdCutoff) (b := b)
    (p1bx11_sides hs1 hb₀ hx j).1 (p1bx11_sides hs1 hb₀ hx j).2] with y hy h1 h2
  funext j
  exact (congrArg (fun r : ℝ => (p1bxXs δ h0 hmono hA hD b₀ x).1 j + r) (hy j h1 h2)).trans
    ((p1bx11_gm_sub stdCutoff b _ _ _ y).trans
      (p1bx11_MM_PS hb _ j (h2.imp_right fun h => by linarith)).symm)

end Read

/-! ## 4. The forms on the neck -/

section FormRead

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "v2" => valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "Z2" => Zs δ h0 hmono 2

/-- The readings of a pair of forms on `∂_s`. -/
def p1bxRf (ν : Form E2 twoSpheres) (k : NN) : Bool → ℝ × ℝ → ℝ
  | true, y => crd k (ν (Sum.inl (zyPS (y.1 + 1, y.2))) (zyDS (y.1 + 1, y.2)))
  | false, y => -crd k (ν (Sum.inr (zyPS (1 - y.1, -y.2))) (zyDS (1 - y.1, -y.2)))

/-- `L⁺` on the neck. -/
theorem p1bx11_LP_PS {b : ℂ} (hb : ‖b‖ < 1 / 2) (ν : Form E2 twoSpheres) (k : NN) (x : ℝ × ℝ) :
    crd k (p1bxLP b ν (zyPS (x.1 + 1, x.2)) (zyDS (x.1 + 1, x.2))) =
      p1bxGp stdCutoff b (p1bxRf ν k true) (p1bxRf ν k false) x := by
  by_cases h : b = 0
  · rw [p1bxLP, if_pos h, p1bxGp, if_pos h]; rfl
  · have ha := p1bx11_mem hb h
    rw [p1bxLP, if_neg h, p1bxGp, if_neg h]
    have e : ((1 - (x.1 - glLength b), -Neck.rot (glTwist b) x.2) : ℝ × ℝ) =
        (glLength b + 2 - (x.1 + 1), -Neck.rot (glTwist b) x.2) := by ext <;> simp; ring
    obtain ⟨m, hm⟩ := Neck.rot_int (glTwist b) x.2
    have e' : -Neck.rot (glTwist b) x.2 = glTwist b - x.2 + ((-m : ℤ) : ℝ) := by
      rw [hm]; push_cast; ring
    change crd k (zyB b (zyPS (x.1 + 1, x.2)) • ν (Sum.inl (zyPS (x.1 + 1, x.2))) (zyDS (x.1 + 1, x.2)) +
      (1 - zyB b (zyPS (x.1 + 1, x.2))) • zyQ b ν (zyPS (x.1 + 1, x.2)) (zyDS (x.1 + 1, x.2))) =
      stdCutoff (x.1 - glLength b / 2) * _ + (1 - stdCutoff (x.1 - glLength b / 2)) *
      -crd k (ν (Sum.inr (zyPS (1 - (x.1 - glLength b), -Neck.rot (glTwist b) x.2)))
        (zyDS (1 - (x.1 - glLength b), -Neck.rot (glTwist b) x.2)))
    rw [e, e', zyPS_add_int, zyDS_add_int, zyQ_read ha, zyB_PS, map_add, map_smul, map_smul,
      map_neg]
    rfl

/-- `L⁻` on the neck. -/
theorem p1bx11_LM_PS {b : ℂ} (hb : ‖b‖ < 1 / 2) (ν : Form E2 twoSpheres) (k : NN) (x : ℝ × ℝ) :
    -crd k (p1bxLM b ν (zyPS (1 - x.1, -x.2)) (zyDS (1 - x.1, -x.2))) =
      p1bxGm stdCutoff b (p1bxRf ν k true) (p1bxRf ν k false) x := by
  by_cases h : b = 0
  · rw [p1bxLM, if_pos h, p1bxGm, if_pos h]; rfl
  · have ha := p1bx11_mem hb h
    have e0 : ((glLength b + 2 - (1 - x.1, -x.2).1, glTwist b - (1 - x.1, -x.2).2) : ℝ × ℝ) =
        ((x.1 + glLength b) + 1, x.2 + glTwist b) := by ext <;> simp <;> ring
    have e1 := p1bx11_LP_PS hb ν k (x.1 + glLength b, x.2 + glTwist b)
    rw [p1bxLP, if_neg h, p1bxGp, if_neg h] at e1
    rw [p1bxLM, if_neg h, p1bxGm, if_neg h]
    have e2 : zwPull (t4kI b) (p1bu1Glu b ν) (zyPS (1 - x.1, -x.2)) (zyDS (1 - x.1, -x.2)) =
        -(p1bu1Glu b ν (zyPS ((x.1 + glLength b) + 1, x.2 + glTwist b))
          (zyDS ((x.1 + glLength b) + 1, x.2 + glTwist b))) := by
      change p1bu1Glu b ν (t4kI b (zyPS (1 - x.1, -x.2)))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI b) (zyPS (1 - x.1, -x.2)) (zyDS (1 - x.1, -x.2))) = _
      rw [zyDI_PS ha, zyI_PS ha, e0, map_neg]
    rw [e2, map_neg, neg_neg, e1]
    have e3 : (x.1 + glLength b) - glLength b / 2 = x.1 + glLength b / 2 := by ring
    have e4 : p1bxRf ν k true (Neck.shT (-glLength b) (-glTwist b) x) =
        p1bxRf ν k true (x.1 + glLength b, x.2 + glTwist b) := by
      change crd k (ν (Sum.inl (zyPS (x.1 - -glLength b + 1, Neck.rot (-glTwist b) x.2)))
        (zyDS (x.1 - -glLength b + 1, Neck.rot (-glTwist b) x.2))) = _
      rw [p1bx11_PS_rot, p1bx11_DS_rot, sub_neg_eq_add, sub_neg_eq_add]; rfl
    have e5 : p1bxRf ν k false (Neck.shT (glLength b) (glTwist b)
        (x.1 + glLength b, x.2 + glTwist b)) = p1bxRf ν k false x := by
      obtain ⟨m, hm⟩ := Neck.rot_int (glTwist b) (x.2 + glTwist b)
      have hq : ((1 - (x.1 + glLength b - glLength b), -Neck.rot (glTwist b) (x.2 + glTwist b)) :
          ℝ × ℝ) = (1 - x.1, -x.2 + ((-m : ℤ) : ℝ)) := by
        rw [hm]; ext <;> simp [add_comm]
      change -crd k (ν (Sum.inr (zyPS (1 - (x.1 + glLength b - glLength b),
          -Neck.rot (glTwist b) (x.2 + glTwist b))))
        (zyDS (1 - (x.1 + glLength b - glLength b),
          -Neck.rot (glTwist b) (x.2 + glTwist b)))) = _
      rw [hq, zyPS_add_int, zyDS_add_int]; rfl
    rw [e4, e5]
    simp only [e3]

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2))} (hA : IsStdNeck A)
  (hs1 : ∀ j, A.s0 j = 1)

/-- The pair of two sc-operators. -/
def p1bxPair {X Y Z : ScBanach} (S : ScOperator X Y) (T : ScOperator X Z) :
    ScOperator X (Y.prod Z) where
  lvl m := (S.lvl m).prod (T.lvl m)
  incl_comm m x := Prod.ext (S.incl_comm m x) (T.incl_comm m x)

/-- `v ↦ -v(1 - s, -t)`. -/
def p1bxVo : ScOperator (Z2) (Z2) :=
  smulSc (-1) ((p1ndtSh δ h0 hmono 2 (1, 0)).comp (gkReflSc δ h0 hmono 2))

lemma p1bxVo_val (u : (Z2) 0) : (v2 (p1bxVo δ h0 hmono 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
    fun x => -(v2 u : ℝ × ℝ → ℝ) (1 - x.1, Neck.rot x.2 0) := by
  have e : v2 (p1bxVo δ h0 hmono 0 u) = -v2 (p1ndtSh δ h0 hmono 2 (1, 0) 0 (reflH 0 0 u)) :=
    ((v2).map_smul (-1 : ℝ) (p1ndtSh δ h0 hmono 2 (1, 0) 0 (reflH 0 0 u))).trans (neg_one_smul ℝ _)
  rw [e]
  filter_upwards [Lp.coeFn_neg (v2 (p1ndtSh δ h0 hmono 2 (1, 0) 0 (reflH 0 0 u))),
    val_shH 1 0 (reflH 0 0 u : H (2 + 0) (δ_nonneg δ h0 hmono 0)),
    (measurePreserving_shT 1 0).quasiMeasurePreserving.ae (val_reflH 0 0 u)] with q h1 h2 h3
  refine h1.trans ((congrArg Neg.neg h2).trans (congrArg Neg.neg (h3.trans ?_)))
  refine congrArg (v2 u : ℝ × ℝ → ℝ) (Prod.ext ?_ ?_)
  · change 0 - (q.1 - 1) = 1 - q.1; ring
  · change Neck.rot (Neck.rot 0 q.2) 0 = Neck.rot q.2 0
    exact p1bx9_rot q.2

lemma p1bx11_mp : MeasureTheory.Measure.QuasiMeasurePreserving (fun x : ℝ × ℝ => (1 - x.1, Neck.rot x.2 0)) cyl cyl :=
  (measurePreserving_rfT 1 0).quasiMeasurePreserving

/-- **The node pairs of a pair of forms** represented on `A`: `u = ν₁(∂_s)(s + 1, t)`,
`v = -ν₂(∂_s)(1 - s, -t)`. -/
def p1bxUo (A : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2))) :
    ScOperator (fibreBlocks A δ h0 hmono) (p1bxNk δ h0 hmono (Module.finrank ℝ E2)) :=
  ntPtdTup fun k => (p1bxPair ((p1ndtSh δ h0 hmono 2 (-1, 0)).comp
    (gwIsoFib_projOp (fun _ : Fin A.nn × NN => Z2) (glNodeX A, k)))
    ((p1bxVo δ h0 hmono).comp (gwIsoFib_projOp (fun _ : Fin A.nn × NN => Z2) (glNodeY A, k)))).comp
      (ScBanach.prodSndOp _ _)

include hA hs1 in
theorem p1bx11_node {ν : Form E2 twoSpheres} {w : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ν w) (k : NN) :
    (∀ᵐ x ∂cyl, 1 ≤ x.1 → (v2 (p1bxUo δ h0 hmono A 0 w k).1 : ℝ × ℝ → ℝ) x = p1bxRf ν k true x) ∧
    ∀ᵐ x ∂cyl, x.1 ≤ -1 → (v2 (p1bxUo δ h0 hmono A 0 w k).2 : ℝ × ℝ → ℝ) x =
      p1bxRf ν k false x := by
  have hX : A.node (glNodeX A) = Sum.inl (pt 2) := A.exists_node_inl.choose_spec
  have hY : A.node (glNodeY A) = Sum.inr (pt 2) := (SectionAtlas.exists_node_inr A).choose_spec
  constructor
  · filter_upwards [val_shH (-1) 0 (fNeckBlock w (glNodeX A) k),
      (measurePreserving_shT (-1) 0).quasiMeasurePreserving.ae (hr.2 (glNodeX A) k)] with x h1 h2 h3
    refine h1.trans (h2.trans ?_)
    rw [p1bv_neckS_inl A hA hX, hs1, p1bvsN, Real.smoothTransition.one_of_one_le (by
      change 1 ≤ x.1 - -1 - 1; linarith), one_mul]
    change crd k (ν (Sum.inl (zyPS (x.1 - -1, Neck.rot 0 x.2))) (zyDS (x.1 - -1, Neck.rot 0 x.2))) = _
    rw [p1bx11_PS_rot, p1bx11_DS_rot, sub_neg_eq_add, sub_zero]; rfl
  · filter_upwards [p1bxVo_val δ h0 hmono (w.2 (glNodeY A, k)),
      p1bx11_mp.ae (hr.2 (glNodeY A) k)] with x h1 h2 h3
    refine h1.trans ((congrArg Neg.neg h2).trans ?_)
    rw [p1bv_neckS_inr A hA hY, hs1, p1bvsN, Real.smoothTransition.one_of_one_le (by
      change 1 ≤ 1 - x.1 - 1; linarith), one_mul]
    change -crd k (ν (Sum.inr (zyPS (1 - x.1, Neck.rot x.2 0))) (zyDS (1 - x.1, Neck.rot x.2 0))) = _
    rw [p1bx11_PS_rot, p1bx11_DS_rot, zero_sub]; rfl

include hA hs1 in
/-- **`L⁺` on the neck from the node pairs.** -/
theorem p1bx11_formP {ν : Form E2 twoSpheres} {w : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ν w) {b : ℂ} (hb : ‖b‖ < 1 / 2) :
    ∀ᵐ x ∂cyl, 1 ≤ x.1 → (b = 0 ∨ x.1 ≤ glLength b - 1) → ∀ k : NN,
      p1bxGp stdCutoff b (v2 (p1bxUo δ h0 hmono A 0 w k).1) (v2 (p1bxUo δ h0 hmono A 0 w k).2) x =
        crd k (p1bxLP b ν (zyPS (x.1 + 1, x.2)) (zyDS (x.1 + 1, x.2))) := by
  filter_upwards [ae_all_iff.2 fun k => p1bx11_gp (β := stdCutoff) (b := b)
    (p1bx11_node δ h0 hmono hA hs1 hr k).1 (p1bx11_node δ h0 hmono hA hs1 hr k).2] with x hx h1 h2 k
  exact (hx k h1 h2).trans (p1bx11_LP_PS hb ν k x).symm

include hA hs1 in
/-- **`L⁻` on the neck from the node pairs.** -/
theorem p1bx11_formM {ν : Form E2 twoSpheres} {w : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ν w) {b : ℂ} (hb : ‖b‖ < 1 / 2) :
    ∀ᵐ x ∂cyl, x.1 ≤ -1 → (b = 0 ∨ 1 - glLength b ≤ x.1) → ∀ k : NN,
      p1bxGm stdCutoff b (v2 (p1bxUo δ h0 hmono A 0 w k).1) (v2 (p1bxUo δ h0 hmono A 0 w k).2) x =
        -crd k (p1bxLM b ν (zyPS (1 - x.1, -x.2)) (zyDS (1 - x.1, -x.2))) := by
  filter_upwards [ae_all_iff.2 fun k => p1bx11_gm (β := stdCutoff) (b := b)
    (p1bx11_node δ h0 hmono hA hs1 hr k).1 (p1bx11_node δ h0 hmono hA hs1 hr k).2] with x hx h1 h2 k
  exact (hx k h1 h2).trans (p1bx11_LM_PS hb ν k x).symm

end FormRead

end GWMemoir
