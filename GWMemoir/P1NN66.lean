import GWMemoir.P1NN65

/-!
# The target change in the neck: the glued identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the glued map
`⊕_a(ξ⁺, ξ⁻) = β_a ξ⁺ + (1 − β_a) ξ⁻(· − R, · − ϑ)`), for the transitions between two
ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (Lemmas 3.14–3.17, Prop 3.12, Thm 3.13).

For a node pair `ξ = (c, u, v)` in `ℝ²`, represented on the whole cylinder, and gluing parameters
`(R, ϑ)`, the glued representative is

  `⊕_{R,ϑ} ξ (s, t) = c + β(s − R/2) u(s, t) + (1 − β(s − R/2)) v(s − R, t − ϑ)`

(`p1ndtGl`; on `[0, R] × S¹` it is the glued map `⊕_a` of the memoir applied to the classes of
`c + u` on `ℝ⁺ × S¹` and of `c + v` on `ℝ⁻ × S¹`).  The main result is

* **`p1ndt_glue_Xi`**: for `0 < |a| < 1/2`, `R = φ(|a|)`, `ϑ = glTwist a`,
  `⊕_{R,ϑ} Ξ(a, ξ) = G ∘ ⊕_{R,ϑ} ξ` almost everywhere on `ℝ × S¹`,

for the adjusted target change `Ξ` of `GWMemoir.P1NN65` (sc-smooth across `a = 0`, equal to the
sidewise target change at `a = 0`).  The pointwise core is `p1ndt_glue_pt`: on the window the
placed window term equals the deviation `G(βx + (1 − β)y) − βG(x) − (1 − β)G(y)` of
`GWMemoir.P1NN61`, and off the window both vanish.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Evaluation of the operators on level `0` -/

section Eval

lemma p1ndt_inlSc_apply {X Y : ScBanach} (m : ℕ) (x : X m) :
    inlSc X Y m x = ((x, 0) : (X.prod Y) m) := rfl
lemma p1ndt_inrSc_apply {X Y : ScBanach} (m : ℕ) (y : Y m) :
    inrSc X Y m y = ((0, y) : (X.prod Y) m) := rfl
lemma p1ndt_fstSc_apply {X Y : ScBanach} (m : ℕ) (p : (X.prod Y) m) : fstSc X Y m p = p.1 := rfl
lemma p1ndt_sndSc_apply {X Y : ScBanach} (m : ℕ) (p : (X.prod Y) m) : sndSc X Y m p = p.2 := rfl
lemma p1ndt_id_apply {X : ScBanach} (m : ℕ) (x : X m) : ScOperator.id X m x = x := rfl
lemma p1ndt_smulSc_apply {X Y : ScBanach} (c : ℝ) (T : ScOperator X Y) (m : ℕ) (x : X m) :
    smulSc c T m x = c • T m x := rfl

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)

/-- The placement on level `0`. -/
lemma p1ndtP_apply (a : ℂ) (z : (p1ndtZ2 δ h0 hmono) 0) :
    p1ndtP δ h0 hmono hW a 0 z =
      (((0 : ℝ), (p1ndtFP δ h0 hmono hW a 0 z.1, p1ndtFM δ h0 hmono hW a 0 z.1)),
       ((0 : ℝ), (p1ndtFP δ h0 hmono hW a 0 z.2, p1ndtFM δ h0 hmono hW a 0 z.2))) := by
  unfold p1ndtP p1ndtPl1
  repeat (first | rw [ScOperator.add_apply] | rw [ScOperator.comp_apply] |
    rw [p1ndt_inlSc_apply] | rw [p1ndt_inrSc_apply] | rw [p1ndt_fstSc_apply] |
    rw [p1ndt_sndSc_apply] | rw [p1ndt_id_apply])
  first
    | (simp only [Prod.mk_add_mk, add_zero, zero_add]; done)
    | (erw [Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk]; simp)

/-- The window inputs on level `0`. -/
lemma p1ndtExt2_apply (a : ℂ) (ξ : (p1ndtD2 δ h0 hmono) 0) :
    p1ndtExt2 δ h0 hmono hW a 0 ξ =
      ((p1ndtFUk δ h0 hmono hW a 0 ξ.1.2.1 + (-1 : ℝ) • p1ndtFVk δ h0 hmono hW a 0 ξ.1.2.2,
          (p1ndtFU0 δ h0 hmono hW a 0 ξ.1.2.1, p1ndtFV0 δ h0 hmono hW a 0 ξ.1.2.2)),
        (p1ndtFUk δ h0 hmono hW a 0 ξ.2.2.1 + (-1 : ℝ) • p1ndtFVk δ h0 hmono hW a 0 ξ.2.2.2,
          (p1ndtFU0 δ h0 hmono hW a 0 ξ.2.2.1, p1ndtFV0 δ h0 hmono hW a 0 ξ.2.2.2))) := by
  unfold p1ndtExt2 p1ndtExt1 p1ndtUP p1ndtVP
  repeat (first | rw [ScOperator.add_apply] | rw [ScOperator.comp_apply] |
    rw [p1ndt_inlSc_apply] | rw [p1ndt_inrSc_apply] | rw [p1ndt_fstSc_apply] |
    rw [p1ndt_sndSc_apply] | rw [p1ndt_id_apply] | rw [p1ndt_smulSc_apply])
  first
    | (simp only [Prod.mk_add_mk, add_zero, zero_add]; done)
    | (simp; done)
    | (erw [Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk,
        Prod.mk_add_mk, Prod.mk_add_mk]; simp)

/-- The extraction on level `0`. -/
lemma p1ndtT_apply (a : ℂ) (ξ : (p1ndtD2 δ h0 hmono) 0) :
    p1ndtT δ h0 hmono hW a 0 ξ = (p1ndtCv δ h0 hmono 0 ξ, p1ndtExt2 δ h0 hmono hW a 0 ξ) := by
  unfold p1ndtT
  rw [ScOperator.add_apply, ScOperator.comp_apply, ScOperator.comp_apply, ScOperator.comp_apply,
    p1ndt_inlSc_apply, p1ndt_inrSc_apply, p1ndt_id_apply]
  have hc : p1ndtCop δ h0 hmono 0 ξ = p1ndtCv δ h0 hmono 0 ξ := p1ndtCvL_apply δ h0 hmono 0 ξ
  rw [hc]
  first
    | (simp only [Prod.mk_add_mk, add_zero, zero_add]; done)
    | (erw [Prod.mk_add_mk]; simp)

end Eval

/-! ## 2. The pointwise identity -/

section Pt

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)}

lemma p1ndtV_eta {X : Type*} (W : Fin 2 → X) : p1ndtV (W 0) (W 1) = W := by
  funext i; fin_cases i <;> rfl

/-- The window function at a point where `ψ = 1`. -/
lemma p1ndt_Ft_eq_phi (hG : ContDiff ℝ ∞ G) (k : Fin 2) {χσ b E : ℝ} (c U V : Fin 2 → ℝ)
    {z : Fin 10 → ℝ} (hz0 : z 0 = χσ) (hz1 : z 1 = b) (hz2 : z 2 = E * (U 0 - V 0))
    (hz3 : z 3 = E * (U 1 - V 1)) (hz4 : z 4 = c 0) (hz5 : z 5 = c 1) (hz6 : z 6 = U 0)
    (hz7 : z 7 = U 1) (hz8 : z 8 = V 0) (hz9 : z 9 = V 1) :
    p1ndtFt G k z = χσ * E ^ 2 * p1ndtPhi (fun x => G x k) ((b, c + V + b • (U - V)), U - V) := by
  have hGk : ContDiff ℝ ∞ fun x => G x k := contDiff_pi.1 hG k
  rw [p1ndt_phi_eq_sum hGk]
  simp only [p1ndtFt, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9]
  have e1 : p1ndtV (c 0) (c 1) = c := p1ndtV_eta c
  have e2 : p1ndtV (U 0) (U 1) = U := p1ndtV_eta U
  have e3 : p1ndtV (V 0) (V 1) = V := p1ndtV_eta V
  rw [e1, e2, e3]
  simp only [Fin.sum_univ_two, p1ndtV_zero, p1ndtV_one, Pi.sub_apply]
  ring

/-- `β(σ) ∈ {0, 1}` where `χ(σ) ≠ 1`. -/
lemma p1ndt_beta_of_chi {β : ℝ → ℝ} (hβ : IsCutoff β) {σ : ℝ} (h : p1ndtChi σ ≠ 1) :
    β σ = 0 ∨ β σ = 1 := by
  have hσ : σ < -1 ∨ 1 < σ := by
    by_contra hc
    push_neg at hc
    exact h (p1ndt_chi_spec.2.2 σ ⟨hc.1, hc.2⟩)
  rcases hσ with hσ | hσ
  · exact Or.inr (hβ.one_of_le σ hσ.le)
  · left
    have h1 := hβ.symm σ
    have h2 := hβ.one_of_le (-σ) (by linarith)
    linarith

/-- **The pointwise glued identity**: if `L E² = 1`, `ψ = 1` where `χ ≠ 0` and `β ∈ {0, 1}` where
`χ ≠ 1`, then the adjusted sides glue to `G` of the glued value. -/
theorem p1ndt_glue_pt (hG : ContDiff ℝ ∞ G) (k : Fin 2) {χσ ψσ b E L : ℝ} (hEL : L * E ^ 2 = 1)
    (hψ : χσ ≠ 0 → ψσ = 1) (hb : χσ ≠ 1 → b = 0 ∨ b = 1) (c U V : Fin 2 → ℝ)
    {z : Fin 10 → ℝ} (hz0 : z 0 = χσ) (hz1 : z 1 = b * ψσ)
    (hz2 : z 2 = E * (ψσ * U 0) + (-1) * (E * (ψσ * V 0)))
    (hz3 : z 3 = E * (ψσ * U 1) + (-1) * (E * (ψσ * V 1))) (hz4 : z 4 = c 0) (hz5 : z 5 = c 1)
    (hz6 : z 6 = ψσ * U 0) (hz7 : z 7 = ψσ * U 1) (hz8 : z 8 = ψσ * V 0)
    (hz9 : z 9 = ψσ * V 1) :
    G c k + b * ((G (c + U) k - G c k) + L * p1ndtFt G k z) +
        (1 - b) * ((G (c + V) k - G c k) + L * p1ndtFt G k z) =
      G (c + b • U + (1 - b) • V) k := by
  set Δ := G (b • (c + U) + (1 - b) • (c + V)) k - b * G (c + U) k - (1 - b) * G (c + V) k
  have hm : b • (c + U) + (1 - b) • (c + V) = c + b • U + (1 - b) • V := by module
  have hm' : b • (c + U) + (1 - b) • (c + V) = c + V + b • (U - V) := by module
  have hxy : c + U - (c + V) = U - V := by abel
  have hphi : p1ndtPhi (fun x => G x k) ((b, c + V + b • (U - V)), U - V) = Δ := by
    rw [← hm', ← hxy, ← p1ndt_dev_eq_phi]
  have hΔb : (b = 0 ∨ b = 1) → Δ = 0 := by
    rintro (h | h) <;> simp only [Δ, h] <;> simp
  have hFt : ψσ = 1 → p1ndtFt G k z = χσ * E ^ 2 * Δ := fun h1 => by
    rw [← hphi]
    refine p1ndt_Ft_eq_phi hG k c U V hz0 (by rw [hz1, h1, mul_one]) (by rw [hz2, h1]; ring)
      (by rw [hz3, h1]; ring) hz4 hz5 (by rw [hz6, h1, one_mul]) (by rw [hz7, h1, one_mul])
      (by rw [hz8, h1, one_mul]) (by rw [hz9, h1, one_mul])
  have key : L * p1ndtFt G k z = Δ := by
    by_cases h1 : χσ = 1
    · rw [hFt (hψ (by rw [h1]; exact one_ne_zero)), h1]
      linear_combination Δ * hEL
    · have hΔ := hΔb (hb h1)
      by_cases h0 : χσ = 0
      · simp only [p1ndtFt, hz0, h0, zero_mul, mul_zero, hΔ]
      · rw [hFt (hψ h0), hΔ]; ring
  rw [key, ← hm]
  simp only [Δ]
  ring

end Pt

/-! ## 3. Values of the families on the cylinder -/

section Val

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)

local notation "hdm" m => δ_nonneg δ h0 hmono m

lemma p1ndt_val_ext (r c θ : ℝ) (u : H (3 + 0) (hdm 0)) :
    (H.val (r • (mulHL p1ndtPsi (p1ndt_mult_psi (3 + 0)) (shH c θ u) : H (3 + 0) (hdm 0))) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => r * (p1ndtPsi x.1 * H.val u (Neck.shT c θ x)) := by
  filter_upwards [val_smul_ae r (mulHL p1ndtPsi (p1ndt_mult_psi (3 + 0)) (shH c θ u)),
    val_mulHL p1ndtPsi (p1ndt_mult_psi (3 + 0)) (shH c θ u), val_shH c θ u] with x h1 h2 h3
  rw [h1, smul_eq_mul]
  erw [h2, h3]
  rfl

lemma p1ndt_val_pl (r c θ : ℝ) (u : H (3 + 0) (hdm 0)) :
    (H.val (r • (shH c θ u : H (3 + 0) (hdm 0))) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => r * H.val u (Neck.shT c θ x) := by
  filter_upwards [val_smul_ae r (shH c θ u), val_shH c θ u] with x h1 h3
  rw [h1, smul_eq_mul]
  erw [h3]
  rfl

variable {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
include ha ha'

lemma p1ndt_val_FUk (u : (Zs δ h0 hmono 3) 0) :
    (H.val (p1ndtFUk δ h0 hmono hW a 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => Real.exp (κ * glLength a) *
        (p1ndtPsi x.1 * H.val u (Neck.shT (-(glLength a / 2)) 0 x)) := by
  have e : p1ndtFUk δ h0 hmono hW a 0 u = Real.exp (κ * glLength a) •
      (mulHL p1ndtPsi (p1ndt_mult_psi (3 + 0)) (shH (p1ndtAU (cc a)).1 (p1ndtAU (cc a)).2 u) :
        H (3 + 0) (hdm 0)) := p1ndtF_of_mem (p1ndtExtU δ h0 hmono hW κ le_rfl) ha ha' 0 u
  simp only [p1ndtAU_apply] at e
  rw [e]
  exact p1ndt_val_ext δ h0 hmono _ _ _ u

lemma p1ndt_val_FU0 (u : (Zs δ h0 hmono 3) 0) :
    (H.val (p1ndtFU0 δ h0 hmono hW a 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => p1ndtPsi x.1 * H.val u (Neck.shT (-(glLength a / 2)) 0 x) := by
  have e : p1ndtFU0 δ h0 hmono hW a 0 u = Real.exp (0 * glLength a) •
      (mulHL p1ndtPsi (p1ndt_mult_psi (3 + 0)) (shH (p1ndtAU (cc a)).1 (p1ndtAU (cc a)).2 u) :
        H (3 + 0) (hdm 0)) := p1ndtF_of_mem (p1ndtExtU δ h0 hmono hW 0 hW.pos.le) ha ha' 0 u
  simp only [p1ndtAU_apply] at e
  rw [e]
  filter_upwards [p1ndt_val_ext δ h0 hmono (Real.exp (0 * glLength a)) _ _ u] with x hx
  rw [hx, zero_mul, Real.exp_zero, one_mul]; rfl

lemma p1ndt_val_FVk (u : (Zs δ h0 hmono 3) 0) :
    (H.val (p1ndtFVk δ h0 hmono hW a 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => Real.exp (κ * glLength a) *
        (p1ndtPsi x.1 * H.val u (Neck.shT (glLength a / 2) (glTwist a) x)) := by
  have e : p1ndtFVk δ h0 hmono hW a 0 u = Real.exp (κ * glLength a) •
      (mulHL p1ndtPsi (p1ndt_mult_psi (3 + 0)) (shH (p1ndtAV (cc a)).1 (p1ndtAV (cc a)).2 u) :
        H (3 + 0) (hdm 0)) := p1ndtF_of_mem (p1ndtExtV δ h0 hmono hW κ le_rfl) ha ha' 0 u
  simp only [p1ndtAV_apply] at e
  rw [e]
  exact p1ndt_val_ext δ h0 hmono _ _ _ u

lemma p1ndt_val_FV0 (u : (Zs δ h0 hmono 3) 0) :
    (H.val (p1ndtFV0 δ h0 hmono hW a 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => p1ndtPsi x.1 * H.val u (Neck.shT (glLength a / 2) (glTwist a) x) := by
  have e : p1ndtFV0 δ h0 hmono hW a 0 u = Real.exp (0 * glLength a) •
      (mulHL p1ndtPsi (p1ndt_mult_psi (3 + 0)) (shH (p1ndtAV (cc a)).1 (p1ndtAV (cc a)).2 u) :
        H (3 + 0) (hdm 0)) := p1ndtF_of_mem (p1ndtExtV δ h0 hmono hW 0 hW.pos.le) ha ha' 0 u
  simp only [p1ndtAV_apply] at e
  rw [e]
  filter_upwards [p1ndt_val_ext δ h0 hmono (Real.exp (0 * glLength a)) _ _ u] with x hx
  rw [hx, zero_mul, Real.exp_zero, one_mul]; rfl

lemma p1ndt_val_FP (u : (Zs δ h0 hmono 3) 0) :
    (H.val (p1ndtFP δ h0 hmono hW a 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => Real.exp (-(2 * κ) * glLength a) * H.val u (Neck.shT (glLength a / 2) 0 x) := by
  have e : p1ndtFP δ h0 hmono hW a 0 u = Real.exp (-(2 * κ) * glLength a) •
      (shH (p1ndtAP (cc a)).1 (p1ndtAP (cc a)).2 u : H (3 + 0) (hdm 0)) :=
    p1ndtF_of_mem (p1ndtPlP δ h0 hmono hW) ha ha' 0 u
  simp only [p1ndtAP_apply] at e
  rw [e]
  exact p1ndt_val_pl δ h0 hmono _ _ _ u

lemma p1ndt_val_FM (u : (Zs δ h0 hmono 3) 0) :
    (H.val (p1ndtFM δ h0 hmono hW a 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => Real.exp (-(2 * κ) * glLength a) *
        H.val u (Neck.shT (-(glLength a / 2)) (-glTwist a) x) := by
  have e : p1ndtFM δ h0 hmono hW a 0 u = Real.exp (-(2 * κ) * glLength a) •
      (shH (p1ndtAM (cc a)).1 (p1ndtAM (cc a)).2 u : H (3 + 0) (hdm 0)) :=
    p1ndtF_of_mem (p1ndtPlM δ h0 hmono hW) ha ha' 0 u
  simp only [p1ndtAM_apply] at e
  rw [e]
  exact p1ndt_val_pl δ h0 hmono _ _ _ u

end Val

/-! ## 4. The components of `Ξ` -/

section Comp

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The `k`-th coordinate of the window map. -/
abbrev p1ndtMk (q : (p1ndtMD δ h0 hmono) 0) (k : Fin 2) : H (3 + 0) (hdm 0) :=
  p1ndtV (p1ndtM hG hβ δ h0 hmono q).1 (p1ndtM hG hβ δ h0 hmono q).2 k

/-- `p1ndtFP` on level `0`, as a map of `H^{3,δ₀}`. -/
abbrev p1ndtPF (a : ℂ) (z : H (3 + 0) (hdm 0)) : H (3 + 0) (hdm 0) := p1ndtFP δ h0 hmono hW a 0 z

/-- `p1ndtFM` on level `0`, as a map of `H^{3,δ₀}`. -/
abbrev p1ndtMF (a : ℂ) (z : H (3 + 0) (hdm 0)) : H (3 + 0) (hdm 0) := p1ndtFM δ h0 hmono hW a 0 z

lemma p1ndt_Cv_add (ξ η : (p1ndtD2 δ h0 hmono) 0) :
    p1ndtCv δ h0 hmono 0 (ξ + η) = p1ndtCv δ h0 hmono 0 ξ + p1ndtCv δ h0 hmono 0 η := by
  funext j; fin_cases j <;> rfl

lemma p1ndt_Uv_add (ξ η : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    p1ndtUv δ h0 hmono 0 (ξ + η) k = p1ndtUv δ h0 hmono 0 ξ k + p1ndtUv δ h0 hmono 0 η k := by
  fin_cases k <;> rfl

lemma p1ndt_Vv_add (ξ η : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    p1ndtVv δ h0 hmono 0 (ξ + η) k = p1ndtVv δ h0 hmono 0 ξ k + p1ndtVv δ h0 hmono 0 η k := by
  fin_cases k <;> rfl

lemma p1ndt_Xi_Cv (a : ℂ) (ξ : (p1ndtD2 δ h0 hmono) 0) :
    p1ndtCv δ h0 hmono 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ)) = G (p1ndtCv δ h0 hmono 0 ξ) := by
  rw [p1ndtXi, p1ndt_Cv_add]
  change _ + p1ndtCv δ h0 hmono 0 (p1ndtP δ h0 hmono hW a 0 _) = _
  rw [p1ndtP_apply]
  funext j; fin_cases j <;> simp [p1ndtCv, p1ndtS, p1ndtSLvl, p1ndtSk]

lemma p1ndt_Xi_Uv (a : ℂ) (ξ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    p1ndtUv δ h0 hmono 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ)) k =
      p1ndtUv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k +
        p1ndtPF δ h0 hmono hW a
          (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k) := by
  rw [p1ndtXi, p1ndt_Uv_add]
  change _ + p1ndtUv δ h0 hmono 0 (p1ndtP δ h0 hmono hW a 0 _) k = _
  rw [p1ndtP_apply]
  fin_cases k <;> rfl

lemma p1ndt_Xi_Vv (a : ℂ) (ξ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    p1ndtVv δ h0 hmono 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ)) k =
      p1ndtVv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k +
        p1ndtMF δ h0 hmono hW a
          (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k) := by
  rw [p1ndtXi, p1ndt_Vv_add]
  change _ + p1ndtVv δ h0 hmono 0 (p1ndtP δ h0 hmono hW a 0 _) k = _
  rw [p1ndtP_apply]
  fin_cases k <;> rfl

lemma p1ndt_val_SU (ξ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    (H.val (p1ndtUv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => G (p1ndtCv δ h0 hmono 0 ξ + fun m => H.val (p1ndtUv δ h0 hmono 0 ξ m) x) k -
        G (p1ndtCv δ h0 hmono 0 ξ) k := by
  have e : p1ndtUv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k =
      SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + 0) (hdm 0) (p1ndt_contDiff_Gk hG k)
        (p1ndtCv δ h0 hmono 0 ξ) (p1ndtUv δ h0 hmono 0 ξ) := by
    fin_cases k <;> rfl
  rw [e]
  exact SobCompN.sobCompN_val_compShift _ _ _ _ _

lemma p1ndt_val_SV (ξ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    (H.val (p1ndtVv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => G (p1ndtCv δ h0 hmono 0 ξ + fun m => H.val (p1ndtVv δ h0 hmono 0 ξ m) x) k -
        G (p1ndtCv δ h0 hmono 0 ξ) k := by
  have e : p1ndtVv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k =
      SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + 0) (hdm 0) (p1ndt_contDiff_Gk hG k)
        (p1ndtCv δ h0 hmono 0 ξ) (p1ndtVv δ h0 hmono 0 ξ) := by
    fin_cases k <;> rfl
  rw [e]
  exact SobCompN.sobCompN_val_compShift _ _ _ _ _

lemma p1ndt_val_Mk (q : (p1ndtMD δ h0 hmono) 0) (k : Fin 2) :
    (H.val (p1ndtMk hG hβ δ h0 hmono q k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => p1ndtFt G k (p1ndtCt q.1 + fun i => H.val (p1ndtRt hβ δ h0 hmono 0 q.2 i) x) := by
  have e : p1ndtMk hG hβ δ h0 hmono q k =
      SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + 0) (hdm 0) (p1ndt_contDiff_Ft hG k)
        (p1ndtCt q.1) (p1ndtRt hβ δ h0 hmono 0 q.2) := by
    fin_cases k <;> rfl
  rw [e]
  filter_upwards [SobCompN.sobCompN_val_compShift (by omega : 3 ≤ 3 + 0) (hdm 0)
    (p1ndt_contDiff_Ft hG k) (p1ndtCt q.1) (p1ndtRt hβ δ h0 hmono 0 q.2)] with x hx
  rw [hx, p1ndt_Ft_Ct, sub_zero]

end Comp

/-! ## 5. The glued identity -/

section Glue

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)

local notation "hdm" m => δ_nonneg δ h0 hmono m

variable (β) in
/-- **The glued representative** of a node pair `ξ = (c, u, v)` with gluing parameters `(R, ϑ)`:
`c + β(s − R/2) u(s, t) + (1 − β(s − R/2)) v(s − R, t − ϑ)`, coordinate `k`. -/
def p1ndtGl (R ϑ : ℝ) (ξ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) (x : ℝ × ℝ) : ℝ :=
  p1ndtCv δ h0 hmono 0 ξ k + β (x.1 - R / 2) * H.val (p1ndtUv δ h0 hmono 0 ξ k) x +
    (1 - β (x.1 - R / 2)) * H.val (p1ndtVv δ h0 hmono 0 ξ k) (Neck.shT R ϑ x)

lemma p1ndt_shT_fst (R ϑ : ℝ) (x : ℝ × ℝ) : (Neck.shT R ϑ x).1 = x.1 - R := rfl

lemma p1ndt_shT_g1 (R ϑ : ℝ) (x : ℝ × ℝ) :
    Neck.shT (-(R / 2)) (-ϑ) (Neck.shT R ϑ x) = Neck.shT (R / 2) 0 x := by
  simp only [Neck.shT, rot_rot, add_neg_cancel]
  congr 1; ring

lemma p1ndt_shT_g2 (R : ℝ) {x : ℝ × ℝ} (hx : x.2 ∈ Ioc (0 : ℝ) 1) :
    Neck.shT (-(R / 2)) 0 (Neck.shT (R / 2) 0 x) = x := by
  have := Neck.shT_shT (R := R / 2) (ϑ := 0) hx
  rwa [neg_zero] at this

lemma p1ndt_shT_g3 (R ϑ : ℝ) {x : ℝ × ℝ} (hx : x.2 ∈ Ioc (0 : ℝ) 1) :
    Neck.shT (R / 2) ϑ (Neck.shT (R / 2) 0 x) = Neck.shT R ϑ x := by
  simp only [Neck.shT, rot_of_mem hx]
  congr 1; ring

/-- The values of the fixed inputs `χ`, `βψ`, `0`, `0` of the window map. -/
lemma p1ndt_val_Rt (W : (p1ndtW2 δ h0 hmono) 0) :
    ∀ᵐ p ∂cyl, H.val (p1ndtRt hβ δ h0 hmono 0 W 0) p = p1ndtChi p.1 ∧
      H.val (p1ndtRt hβ δ h0 hmono 0 W 1) p = β p.1 * p1ndtPsi p.1 ∧
      H.val (p1ndtRt hβ δ h0 hmono 0 W 4) p = 0 ∧ H.val (p1ndtRt hβ δ h0 hmono 0 W 5) p = 0 := by
  filter_upwards [val_toH (m := 3 + 0) (hδ := hdm 0) p1ndt_isTest_chi,
    val_toH (m := 3 + 0) (hδ := hdm 0) (p1ndt_isTest_b hβ),
    val_zero_ae (k := 3 + 0) (hd := hdm 0)] with p h1 h2 h3
  exact ⟨h1, h2, h3, h3⟩

lemma p1ndt_exp_EL (κ R : ℝ) : Real.exp (-(2 * κ) * R) * Real.exp (κ * R) ^ 2 = 1 := by
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  convert Real.exp_zero using 2
  ring

variable {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
include ha ha'

lemma p1ndt_val_wcomb (u v : (Zs δ h0 hmono 3) 0) :
    ∀ᵐ p ∂cyl, H.val (p1ndtFUk δ h0 hmono hW a 0 u + (-1 : ℝ) • p1ndtFVk δ h0 hmono hW a 0 v :
        H (3 + 0) (hdm 0)) p =
      Real.exp (κ * glLength a) * (p1ndtPsi p.1 * H.val u (Neck.shT (-(glLength a / 2)) 0 p)) +
        (-1) * (Real.exp (κ * glLength a) * (p1ndtPsi p.1 *
          H.val v (Neck.shT (glLength a / 2) (glTwist a) p))) := by
  filter_upwards [val_add_ae (p1ndtFUk δ h0 hmono hW a 0 u : H (3 + 0) (hdm 0))
      ((-1 : ℝ) • p1ndtFVk δ h0 hmono hW a 0 v),
    val_smul_ae (-1 : ℝ) (p1ndtFVk δ h0 hmono hW a 0 v : H (3 + 0) (hdm 0)),
    p1ndt_val_FUk δ h0 hmono hW ha ha' u, p1ndt_val_FVk δ h0 hmono hW ha ha' v]
    with p e1 e2 e3 e4
  refine e1.trans ?_
  erw [e2, e3, e4, smul_eq_mul]

/-- The values of the window inputs `(ŵ, û, v̂)`. -/
lemma p1ndt_val_Ext2 (ξ : (p1ndtD2 δ h0 hmono) 0) :
    ∀ᵐ p ∂cyl, ∀ k : Fin 2,
      H.val (p1ndtV (p1ndtExt2 δ h0 hmono hW a 0 ξ).1.1 (p1ndtExt2 δ h0 hmono hW a 0 ξ).2.1 k) p =
        Real.exp (κ * glLength a) * (p1ndtPsi p.1 *
          H.val (p1ndtUv δ h0 hmono 0 ξ k) (Neck.shT (-(glLength a / 2)) 0 p)) +
        (-1) * (Real.exp (κ * glLength a) * (p1ndtPsi p.1 *
          H.val (p1ndtVv δ h0 hmono 0 ξ k) (Neck.shT (glLength a / 2) (glTwist a) p))) ∧
      H.val (p1ndtV (p1ndtExt2 δ h0 hmono hW a 0 ξ).1.2.1 (p1ndtExt2 δ h0 hmono hW a 0 ξ).2.2.1 k)
          p = p1ndtPsi p.1 * H.val (p1ndtUv δ h0 hmono 0 ξ k) (Neck.shT (-(glLength a / 2)) 0 p) ∧
      H.val (p1ndtV (p1ndtExt2 δ h0 hmono hW a 0 ξ).1.2.2 (p1ndtExt2 δ h0 hmono hW a 0 ξ).2.2.2 k)
          p = p1ndtPsi p.1 *
            H.val (p1ndtVv δ h0 hmono 0 ξ k) (Neck.shT (glLength a / 2) (glTwist a) p) := by
  have hw : ∀ k : Fin 2, ∀ᵐ p ∂cyl,
      H.val (p1ndtV (p1ndtExt2 δ h0 hmono hW a 0 ξ).1.1 (p1ndtExt2 δ h0 hmono hW a 0 ξ).2.1 k) p =
        Real.exp (κ * glLength a) * (p1ndtPsi p.1 *
          H.val (p1ndtUv δ h0 hmono 0 ξ k) (Neck.shT (-(glLength a / 2)) 0 p)) +
        (-1) * (Real.exp (κ * glLength a) * (p1ndtPsi p.1 *
          H.val (p1ndtVv δ h0 hmono 0 ξ k) (Neck.shT (glLength a / 2) (glTwist a) p))) := by
    intro k
    rw [p1ndtExt2_apply]
    fin_cases k
    · exact p1ndt_val_wcomb δ h0 hmono hW ha ha' ξ.1.2.1 ξ.1.2.2
    · exact p1ndt_val_wcomb δ h0 hmono hW ha ha' ξ.2.2.1 ξ.2.2.2
  have hu : ∀ k : Fin 2, ∀ᵐ p ∂cyl,
      H.val (p1ndtV (p1ndtExt2 δ h0 hmono hW a 0 ξ).1.2.1 (p1ndtExt2 δ h0 hmono hW a 0 ξ).2.2.1 k)
          p = p1ndtPsi p.1 *
            H.val (p1ndtUv δ h0 hmono 0 ξ k) (Neck.shT (-(glLength a / 2)) 0 p) := by
    intro k
    rw [p1ndtExt2_apply]
    fin_cases k
    · exact p1ndt_val_FU0 δ h0 hmono hW ha ha' ξ.1.2.1
    · exact p1ndt_val_FU0 δ h0 hmono hW ha ha' ξ.2.2.1
  have hv : ∀ k : Fin 2, ∀ᵐ p ∂cyl,
      H.val (p1ndtV (p1ndtExt2 δ h0 hmono hW a 0 ξ).1.2.2 (p1ndtExt2 δ h0 hmono hW a 0 ξ).2.2.2 k)
          p = p1ndtPsi p.1 *
            H.val (p1ndtVv δ h0 hmono 0 ξ k) (Neck.shT (glLength a / 2) (glTwist a) p) := by
    intro k
    rw [p1ndtExt2_apply]
    fin_cases k
    · exact p1ndt_val_FV0 δ h0 hmono hW ha ha' ξ.1.2.2
    · exact p1ndt_val_FV0 δ h0 hmono hW ha ha' ξ.2.2.2
  filter_upwards [hw 0, hw 1, hu 0, hu 1, hv 0, hv 1] with p w0 w1 u0 u1 v0 v1
  intro k
  fin_cases k
  · exact ⟨w0, u0, v0⟩
  · exact ⟨w1, u1, v1⟩

/-- **The glued identity.**  For `0 < |a| < 1/2`, `R = φ(|a|)`, `ϑ = glTwist a`, the adjusted target
change `Ξ(a, ·)` is compatible with gluing: `⊕_{R,ϑ} Ξ(a, ξ) = G ∘ ⊕_{R,ϑ} ξ` almost everywhere on
`ℝ × S¹`. -/
theorem p1ndt_glue_Xi (ξ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    (fun x => p1ndtGl β δ h0 hmono (glLength a) (glTwist a)
        (p1ndtXi hG hβ δ h0 hmono hW (a, ξ)) k x) =ᵐ[cyl]
      fun x => G (fun j => p1ndtGl β δ h0 hmono (glLength a) (glTwist a) ξ j x) k := by
  have hq : p1ndtT δ h0 hmono hW a 0 ξ =
      (p1ndtCv δ h0 hmono 0 ξ, p1ndtExt2 δ h0 hmono hW a 0 ξ) := p1ndtT_apply δ h0 hmono hW a ξ
  have A1 : ∀ᵐ y ∂cyl,
      H.val (p1ndtUv δ h0 hmono 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ)) k) y =
        (G (p1ndtCv δ h0 hmono 0 ξ + fun m => H.val (p1ndtUv δ h0 hmono 0 ξ m) y) k -
          G (p1ndtCv δ h0 hmono 0 ξ) k) +
        Real.exp (-(2 * κ) * glLength a) *
          H.val (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k)
            (Neck.shT (glLength a / 2) 0 y) := by
    rw [p1ndt_Xi_Uv]
    filter_upwards [val_add_ae (p1ndtUv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k)
        (p1ndtPF δ h0 hmono hW a (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k)),
      p1ndt_val_SU hG δ h0 hmono ξ k,
      p1ndt_val_FP δ h0 hmono hW ha ha'
        (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k)] with y e1 e2 e3
    rw [e1, e2]
    erw [e3]
  have A2 : ∀ᵐ y ∂cyl,
      H.val (p1ndtVv δ h0 hmono 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ)) k) y =
        (G (p1ndtCv δ h0 hmono 0 ξ + fun m => H.val (p1ndtVv δ h0 hmono 0 ξ m) y) k -
          G (p1ndtCv δ h0 hmono 0 ξ) k) +
        Real.exp (-(2 * κ) * glLength a) *
          H.val (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k)
            (Neck.shT (-(glLength a / 2)) (-glTwist a) y) := by
    rw [p1ndt_Xi_Vv]
    filter_upwards [val_add_ae (p1ndtVv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k)
        (p1ndtMF δ h0 hmono hW a (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k)),
      p1ndt_val_SV hG δ h0 hmono ξ k,
      p1ndt_val_FM δ h0 hmono hW ha ha'
        (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k)] with y e1 e2 e3
    rw [e1, e2]
    erw [e3]
  have A3 := p1ndt_val_Mk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k
  have A4 := p1ndt_val_Rt hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ).2
  have A5 := p1ndt_val_Ext2 δ h0 hmono hW ha ha' ξ
  have qR := (Neck.measurePreserving_shT (glLength a) (glTwist a)).quasiMeasurePreserving
  have qH := (Neck.measurePreserving_shT (glLength a / 2) 0).quasiMeasurePreserving
  filter_upwards [Neck.ae_snd_mem, A1, qR.ae A2, qH.ae A3, qH.ae A4, qH.ae A5]
    with x hx e1 e2 e3 e4 e5
  have hU2 : ∀ j : Fin 2, H.val (p1ndtUv δ h0 hmono 0 ξ j)
      (Neck.shT (-(glLength a / 2)) 0 (Neck.shT (glLength a / 2) 0 x)) =
        H.val (p1ndtUv δ h0 hmono 0 ξ j) x := fun j => by rw [p1ndt_shT_g2 _ hx]
  have hV2 : ∀ j : Fin 2, H.val (p1ndtVv δ h0 hmono 0 ξ j)
      (Neck.shT (glLength a / 2) (glTwist a) (Neck.shT (glLength a / 2) 0 x)) =
        H.val (p1ndtVv δ h0 hmono 0 ξ j) (Neck.shT (glLength a) (glTwist a) x) := fun j => by
    rw [p1ndt_shT_g3 _ _ hx]
  have key := p1ndt_glue_pt hG k (χσ := p1ndtChi (x.1 - glLength a / 2))
    (ψσ := p1ndtPsi (x.1 - glLength a / 2)) (b := β (x.1 - glLength a / 2))
    (p1ndt_exp_EL κ (glLength a)) (fun h => p1ndt_psi_of_chi h) (fun h => p1ndt_beta_of_chi hβ h)
    (p1ndtCv δ h0 hmono 0 ξ) (fun m => H.val (p1ndtUv δ h0 hmono 0 ξ m) x)
    (fun m => H.val (p1ndtVv δ h0 hmono 0 ξ m) (Neck.shT (glLength a) (glTwist a) x))
    (z := p1ndtCt (p1ndtT δ h0 hmono hW a 0 ξ).1 + fun i =>
      H.val (p1ndtRt hβ δ h0 hmono 0 (p1ndtT δ h0 hmono hW a 0 ξ).2 i)
        (Neck.shT (glLength a / 2) 0 x))
    (by simp only [Pi.add_apply]; rw [e4.1]; exact zero_add _)
    (by simp only [Pi.add_apply]; rw [e4.2.1]; exact zero_add _)
    (by
      simp only [Pi.add_apply]
      rw [hq]
      have := (e5 0).1
      rw [hU2, hV2] at this
      exact (zero_add _).trans this)
    (by
      simp only [Pi.add_apply]
      rw [hq]
      have := (e5 1).1
      rw [hU2, hV2] at this
      exact (zero_add _).trans this)
    (by simp only [Pi.add_apply]; rw [e4.2.2.1, add_zero, hq]; rfl)
    (by simp only [Pi.add_apply]; rw [e4.2.2.2, add_zero, hq]; rfl)
    (by
      simp only [Pi.add_apply]
      rw [hq]
      have := (e5 0).2.1
      rw [hU2] at this
      exact (zero_add _).trans this)
    (by
      simp only [Pi.add_apply]
      rw [hq]
      have := (e5 1).2.1
      rw [hU2] at this
      exact (zero_add _).trans this)
    (by
      simp only [Pi.add_apply]
      rw [hq]
      have := (e5 0).2.2
      rw [hV2] at this
      exact (zero_add _).trans this)
    (by
      simp only [Pi.add_apply]
      rw [hq]
      have := (e5 1).2.2
      rw [hV2] at this
      exact (zero_add _).trans this)
  calc p1ndtGl β δ h0 hmono (glLength a) (glTwist a) (p1ndtXi hG hβ δ h0 hmono hW (a, ξ)) k x
      = _ := by
        simp only [p1ndtGl]
        rw [p1ndt_Xi_Cv, e1, e2, p1ndt_shT_g1, e3]
    _ = _ := key
    _ = _ := by
        congr 1

end Glue

/-! ## 6. A witness -/

/-- The hypotheses are satisfiable: nodal weights with `κ = 1`, `D = π`, the identity as `G`, the
standard cut-off and `a = 1/4`. -/
example (ξ : (p1ndtD2 nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) 0) (k : Fin 2) :
    (fun x => p1ndtGl stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (glLength (1 / 4 : ℂ)) (glTwist (1 / 4 : ℂ))
        (p1ndtXi (G := fun x => x) contDiff_id isCutoff_stdCutoff nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 p1ndtWt_nodeWeights ((1 / 4 : ℂ), ξ)) k x)
      =ᵐ[cyl] fun x => p1ndtGl stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (glLength (1 / 4 : ℂ)) (glTwist (1 / 4 : ℂ)) ξ k x :=
  p1ndt_glue_Xi contDiff_id isCutoff_stdCutoff _ _ _ p1ndtWt_nodeWeights (by norm_num)
    (by rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num) ξ k

end GWMemoir
