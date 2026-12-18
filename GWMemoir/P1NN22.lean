import GWMemoir.P1NN21
import GWMemoir.P1NSmTo15

/-!
# Two ghost-bubble charts of one stratum: the margin and the smallness of the moved sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The representation of the new section on the main sphere (`GWMemoir.p1nn_out_moved`) asks for
the margin `1 + ⟪c(y), g(N K(y))⟫ ≥ 2m` for all `y`, and the reading near the node
(`GWMemoir.p1nn_near_read`) asks for `|Z(y)| ≤ 1/4`.  Both are open conditions in `(κ, x)`: the
moved sections `A`, `Z` are continuous in `y` and represented by inputs which depend continuously
on `(κ, x)`, so by the sup bound of the constant atlas (`GWMemoir.p1ns_cst_sup_sub`) they move
uniformly in `y`, and the margin is uniformly continuous on the compact set of the data at a base
point (`IsCompact.uniformContinuousAt_of_continuousAt`), as in `GWMemoir.p1nst_V_mem_nhds`.

* `p1nn_continuous_Aq`, `p1nn_continuous_Zq`: `y ↦ A(y)`, `y ↦ Z(y)` are continuous;
* `p1nnAq_zero`, `p1nnZq_zero`: at `x = 0` both vanish;
* `p1nnIP`, **`continuousAt_p1nnIP`**: the margin `1 + ⟪c(y), g(N K(μ_κ y, A, Z))⟫` as a function
  of `(κ, y, A, Z)`, continuous where `Q_f(κ) ≠ e₀, e₂` and `K ≠ 0`;
* **`p1nn_near_base`**: if the margin is `≥ 4m` at `q₁ = (κ₁, x₁)`, then for `q` near `q₁` it is
  `≥ 2m`, and `A_q`, `Z_q` are uniformly `ε`-close to `A_{q₁}`, `Z_{q₁}`;
* **`p1nn_near_zero`**: at `x₁ = 0`, `|Z_q(y)| < ε` near `q₁`, in particular `≤ 1/4`;
* **`p1nn_moved_near`**: the same along the moved point `q(x) = (ι⁻¹(κ₀ + G x), x)` near `x₁`;
* **`p1nnIP_zero`**: at `x = 0`, `K = ι μ_κ y` and the margin is `1 + ⟪c(y), g(μ_κ y)⟫`;
  `p1nnIP_id`: for `g = id` and `μ = id` it is `≥ 1`, so the hypothesis of `p1nn_near_base`
  holds with `m = 1/4` (`p1nn_near_witness`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Continuity and vanishing of the moved sections -/

section Cont

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {Qf : ℂ → S2}

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **`y ↦ A(y)` is continuous.** -/
theorem p1nn_continuous_Aq (q : ((ScBanach.const ℂ).prod EU) 0) :
    Continuous (p1nnAq hA δ h0 hmono hD Qf q) := by
  have hψ : Continuous p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff.continuous
  have h := hψ.smul (p1ns_continuous_incD (p1NEta_spec hA δ h0 hmono hD q.2).1)
  exact h.comp (p1nnMuQ Qf q.1).continuous

/-- **`y ↦ Z(y)` is continuous.** -/
theorem p1nn_continuous_Zq (q : ((ScBanach.const ℂ).prod EU) 0) :
    Continuous (p1nnZq hA δ h0 hmono hD Qf p1nnPhiB q) := by
  have hχ : Continuous p1nsChit := (contMDiff_p1nsCut _ _).continuous
  have hz := p1ns_zeta_continuous hχ (fun y hy => p1nsChit_eq_zero hy)
    (p1NEta_spec hA δ h0 hmono hD q.2).1
  have hzl : Continuous fun y : S2 =>
      p1nsZeta p1nsChit (p1NEta hA δ h0 hmono hD q.2) (Sum.inl y) :=
    hz.comp continuous_inl
  have hφ : Continuous fun y : S2 => p1nnPhiB y := p1nnPhiB.contMDiff.continuous
  have hμ := (p1nnMuQ Qf q.1).continuous
  exact ((hφ.comp hμ).smul (hzl.comp hμ)).add
    ((continuous_const.sub (hφ.comp hμ)).smul continuous_const)

/-- At `x = 0`, `A = 0`. -/
lemma p1nnAq_zero (κ : ℂ) (y : S2) :
    p1nnAq hA δ h0 hmono hD Qf ((κ, 0) : ((ScBanach.const ℂ).prod EU) 0) y = 0 := by
  change p1nsAf (p1NEta hA δ h0 hmono hD 0) _ = 0
  rw [p1NEta_zero hA δ h0 hmono hD, p1nsAf]
  change p1nsPsi _ • incD _ (0 : E2) = 0
  rw [map_zero, smul_zero]

/-- At `x = 0`, `Z = 0`. -/
lemma p1nnZq_zero (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (κ : ℂ) (y : S2) :
    p1nnZq hA δ h0 hmono hD Qf φ ((κ, 0) : ((ScBanach.const ℂ).prod EU) 0) y = 0 := by
  have hz : ∀ w : S2, p1nsZeta p1nsChit (0 : Section E2 twoSpheres) (Sum.inl w) = 0 :=
    fun w => by
      change p1nsChit w • tangentCoordChange 𝓘(ℝ, E2) w (pt 2 : S2) w (0 : E2) = 0
      rw [map_zero, smul_zero]
  have hη0 : p1NEta hA δ h0 hmono hD 0 = 0 := p1NEta_zero hA δ h0 hmono hD
  simp only [p1nnZq, hη0]
  rw [hz, hz, smul_zero, smul_zero, add_zero]

end Cont

/-! ## 2. The margin as a function of the data -/

section IP

variable (Qf : ℂ → S2) (gf : S2 → S2)

/-- **The margin** `1 + ⟪c(y), g(N K(μ_κ y, A, Z))⟫` at `(κ, y, A, Z)`. -/
def p1nnIP (w : ℂ × S2 × E3 × E2) : ℝ :=
  1 + inner ℝ (p1lCen (w.2.1 : E3))
    ((gf (retr (p1nnKE (p1nnMuQ Qf w.1 w.2.1) w.2.2.1 w.2.2.2)) : S2) : E3)

variable {Qf gf}

/-- **The margin is continuous** where `Q_f(κ) ≠ e₀, e₂` and `K ≠ 0`. -/
theorem continuousAt_p1nnIP (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf) (hg : Continuous gf)
    {w : ℂ × S2 × E3 × E2} (hw : w.1 ∈ p1nnLamQ Qf)
    (hK : p1nnKE (p1nnMuQ Qf w.1 w.2.1) w.2.2.1 w.2.2.2 ≠ 0) :
    ContinuousAt (p1nnIP Qf gf) w := by
  have hp : ContinuousAt (fun w : ℂ × S2 × E3 × E2 => (w.1, w.2.1)) w :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have hμ : ContinuousAt (fun w : ℂ × S2 × E3 × E2 => p1nnMuQ Qf w.1 w.2.1) w := by
    have h1 : ContinuousAt (fun q : ℂ × S2 => p1Mob (p1nnConfT (Qf q.1)) q.2) (w.1, w.2.1) :=
      (contMDiffAt_p1nnMuQ hQ hw w.2.1).continuousAt
    exact ContinuousAt.comp (g := fun q : ℂ × S2 => p1Mob (p1nnConfT (Qf q.1)) q.2)
      (f := fun w : ℂ × S2 × E3 × E2 => (w.1, w.2.1)) h1 hp
  have hAZ : ContinuousAt (fun w : ℂ × S2 × E3 × E2 => (w.2.2.1, w.2.2.2)) w :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
  have hKc : ContinuousAt (fun w : ℂ × S2 × E3 × E2 =>
      p1nnKE (p1nnMuQ Qf w.1 w.2.1) w.2.2.1 w.2.2.2) w := by
    have h2 : ContinuousAt (fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2)
        (p1nnMuQ Qf w.1 w.2.1, w.2.2.1, w.2.2.2) :=
      (contMDiffAt_p1nnKE _ _ _).continuousAt
    exact ContinuousAt.comp (g := fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2)
      (f := fun w : ℂ × S2 × E3 × E2 => (p1nnMuQ Qf w.1 w.2.1, w.2.2.1, w.2.2.2)) h2
      (hμ.prodMk hAZ)
  have hr : ContinuousAt retr (p1nnKE (p1nnMuQ Qf w.1 w.2.1) w.2.2.1 w.2.2.2) :=
    (ncM_contMDiffAt_retr hK).continuousAt
  have hrK : ContinuousAt (fun w : ℂ × S2 × E3 × E2 =>
      retr (p1nnKE (p1nnMuQ Qf w.1 w.2.1) w.2.2.1 w.2.2.2)) w :=
    ContinuousAt.comp (g := retr)
      (f := fun w : ℂ × S2 × E3 × E2 => p1nnKE (p1nnMuQ Qf w.1 w.2.1) w.2.2.1 w.2.2.2) hr hKc
  have hgK : ContinuousAt (fun w : ℂ × S2 × E3 × E2 =>
      gf (retr (p1nnKE (p1nnMuQ Qf w.1 w.2.1) w.2.2.1 w.2.2.2))) w :=
    ContinuousAt.comp (g := gf) (f := fun w : ℂ × S2 × E3 × E2 =>
      retr (p1nnKE (p1nnMuQ Qf w.1 w.2.1) w.2.2.1 w.2.2.2)) hg.continuousAt hrK
  have hY : ContinuousAt (fun w : ℂ × S2 × E3 × E2 =>
      ((gf (retr (p1nnKE (p1nnMuQ Qf w.1 w.2.1) w.2.2.1 w.2.2.2)) : S2) : E3)) w :=
    continuous_subtype_val.continuousAt.comp hgK
  have hC : ContinuousAt (fun w : ℂ × S2 × E3 × E2 => p1lCen ((w.2.1 : S2) : E3)) w :=
    ContinuousAt.comp (g := p1lCen) (f := fun w : ℂ × S2 × E3 × E2 => ((w.2.1 : S2) : E3))
      (contDiffAt_p1lCen w.2.1).continuousAt
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousAt
  exact continuousAt_const.add (hC.inner hY)

/-- `ex_y(0) = y` in `ℝ³`: `p1lG(c(y), y, 0) = y`. -/
lemma p1nn_p1lG_zero (y : S2) : p1lG (p1lCen (y : E3)) y 0 = (y : E3) := by
  have h := p1NLoc_ex_coe y 0
  rw [map_zero] at h
  rw [← h, show p1NLoc.ex ⟨y, (0 : E2)⟩ = y from p1NLoc.ex_zero y]

/-- **At `A = Z = 0`, `K = ι y`.** -/
lemma p1nnKE_zero (y : S2) : p1nnKE y 0 0 = (y : E3) := by
  unfold p1nnKE
  rw [p1nn_p1lG_zero]
  by_cases hy : y = -pt 2
  · rw [p1nsTht, p1nsCut_eq_zero (by norm_num) (by rw [hy, p1nsHt_neg_two]; norm_num),
      zero_smul, add_zero, sub_zero, one_smul]
  · have hs : y ∈ (φ₂).source := p1ns_mem_source hy
    have e : p1nnNk y 0 = y := by
      rw [p1nnNk, add_zero]
      exact (φ₂).left_inv hs
    rw [e, ← add_smul, sub_add_cancel, one_smul]

/-- **The margin at `A = Z = 0`** is `1 + ⟪c(y), g(μ_κ y)⟫`. -/
lemma p1nnIP_zero (κ : ℂ) (y : S2) :
    p1nnIP Qf gf (κ, y, 0, 0) =
      1 + inner ℝ (p1lCen (y : E3)) ((gf (p1nnMuQ Qf κ y) : S2) : E3) := by
  rw [p1nnIP]
  dsimp only
  rw [p1nnKE_zero, retr_coe]

/-- `⟪c(y), y⟫ ≥ 0`: the centre is the normalization of `(1 − h) y + h e₂`, `h = 0` where
`⟪y, e₂⟫ < 1/4`. -/
lemma p1nn_inner_cen_nonneg (y : S2) : 0 ≤ inner ℝ (p1lCen (y : E3)) (y : E3) := by
  have hM : 0 ≤ inner ℝ (p1lM (y : E3)) (y : E3) := by
    rw [p1lM, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere y]
    simp only [RCLike.conj_to_real, one_pow, mul_one]
    have h0 := p1lH_nonneg (y : E3)
    have h1 := p1lH_le_one (y : E3)
    by_cases hh : p1lH (y : E3) = 0
    · rw [hh]; norm_num
    · have hpos : 0 < 4 * inner ℝ (y : E3) ((pt 2 : S2) : E3) - 1 := by
        by_contra hc
        exact hh (Real.smoothTransition.zero_of_nonpos (not_lt.1 hc))
      have hi : 0 ≤ inner ℝ ((pt 2 : S2) : E3) (y : E3) := by
        rw [real_inner_comm]; linarith
      nlinarith
  rw [p1lCen, inner_smul_left]
  simp only [RCLike.conj_to_real]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hM

/-- **For `g = id` and `μ = id` the margin at `A = Z = 0` is `≥ 1`.** -/
lemma p1nnIP_id {κ : ℂ} (hμ : ∀ y, p1nnMuQ Qf κ y = y) (y : S2) :
    1 ≤ p1nnIP Qf id (κ, y, 0, 0) := by
  rw [p1nnIP_zero, id, hμ]
  linarith [p1nn_inner_cen_nonneg y]

end IP

/-! ## 3. The open conditions near a base point -/

section Near

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {Qf : ℂ → S2} {gf : S2 → S2}

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "Aq" => p1nnAq hA δ h0 hmono hD Qf
local notation "Zq" => p1nnZq hA δ h0 hmono hD Qf p1nnPhiB

/-- **The margin and the closeness of the moved sections near a base point**: for inputs `X`
continuous on `{κ ∈ B}` and representing `A_q`, `ι Z_q`, and a base point `q₁` with `κ₁ ∈ B` and
margin `≥ 4m`, for all `q` near `q₁`: `κ ∈ B`, the margin is `≥ 2m`, and `A_q`, `Z_q` are
uniformly `ε`-close to `A_{q₁}`, `Z_{q₁}`. -/
theorem p1nn_near_base (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf) (hg : Continuous gf)
    {B : Set ℂ} (hBo : IsOpen B) (hBΛ : B ⊆ p1nnLamQ Qf)
    {X : ((ScBanach.const ℂ).prod EU) 0 → (p1nsX 2 As δs h0s hmonos) 0}
    (hXc : ContinuousOn X (famDom EU B))
    (hXr : ∀ q : ((ScBanach.const ℂ).prod EU) 0, q.1 ∈ B →
      IsRep (A := p1nsCst E3 As) (Aq q) (X q).2.1 ∧
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zq q y)) (X q).2.2.1)
    {q₁ : ((ScBanach.const ℂ).prod EU) 0} (hq₁ : q₁.1 ∈ B) {m : ℝ} (hm : 0 < m)
    (hmar₁ : ∀ y : S2, 4 * m ≤ p1nnIP Qf gf (q₁.1, y, Aq q₁ y, Zq q₁ y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 q₁, q.1 ∈ B ∧ (∀ y : S2, 2 * m ≤ p1nnIP Qf gf (q.1, y, Aq q y, Zq q y)) ∧
      ∀ y : S2, ‖Aq q y - Aq q₁ y‖ < ε ∧ ‖Zq q y - Zq q₁ y‖ < ε := by
  have hdo : IsOpen (famDom EU B) := hBo.preimage continuous_fst
  have hq₁d : q₁ ∈ famDom EU B := hq₁
  obtain ⟨hX1₁, hX2₁⟩ := hXr q₁ hq₁
  -- uniform continuity on the compact set of the data at `q₁`
  set f₁ : S2 → ℂ × S2 × E3 × E2 := fun y => (q₁.1, y, Aq q₁ y, Zq q₁ y) with hf₁def
  have hA₁c := p1nn_continuous_Aq hA δ h0 hmono hD (Qf := Qf) q₁
  have hZ₁c := p1nn_continuous_Zq hA δ h0 hmono hD (Qf := Qf) q₁
  have hf₁ : Continuous f₁ :=
    continuous_const.prodMk (continuous_id.prodMk (hA₁c.prodMk hZ₁c))
  have hK₁ : IsCompact (range f₁) := isCompact_range hf₁
  have hcK : ∀ k ∈ range f₁, ContinuousAt (p1nnIP Qf gf) k := by
    rintro _ ⟨y, rfl⟩
    have hn : ‖p1nnKE (p1nnMuQ Qf q₁.1 y) (Aq q₁ y) (Zq q₁ y)‖ = 1 :=
      norm_p1nnKE_act hA δ h0 hmono hD (Qf := Qf) q₁ y
    have hne : p1nnKE (p1nnMuQ Qf q₁.1 y) (Aq q₁ y) (Zq q₁ y) ≠ 0 := by
      intro h0'
      rw [h0', norm_zero] at hn
      exact zero_ne_one hn
    exact continuousAt_p1nnIP hQ hg (hBΛ hq₁) hne
  have hU := hK₁.uniformContinuousAt_of_continuousAt (p1nnIP Qf gf) hcK
    (Metric.dist_mem_uniformity hm)
  obtain ⟨δu, hδu, hδ⟩ := Metric.mem_uniformity_dist.1 hU
  set δe : ℝ := min δu ε with hδedef
  have hδe : 0 < δe := lt_min hδu hε
  set C : ℝ := (‖p1nsP32‖ + 1) * (ncLocK E3 + 1) with hCdef
  have hK0 : 0 ≤ ncLocK E3 := ncLocK_nonneg
  have hC : 0 < C := by positivity
  have hKC : ncLocK E3 ≤ C := by
    rw [hCdef]
    nlinarith [norm_nonneg p1nsP32]
  have hPKC : ‖p1nsP32‖ * ncLocK E3 ≤ C := by
    rw [hCdef]
    nlinarith [norm_nonneg p1nsP32]
  have ev1 : ∀ᶠ q in 𝓝 q₁, q ∈ famDom EU B := hdo.mem_nhds hq₁d
  have ev4 : ∀ᶠ q : ((ScBanach.const ℂ).prod EU) 0 in 𝓝 q₁, q.1 ∈ Metric.ball q₁.1 δu :=
    continuous_fst.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
  have ev6 : ∀ᶠ q in 𝓝 q₁, X q ∈ Metric.ball (X q₁) (δe / C) :=
    (hXc.continuousAt (hdo.mem_nhds hq₁d)).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [ev1, ev4, ev6] with q hq1 hq4 hq6
  obtain ⟨hX1, hX2⟩ := hXr q hq1
  have hΔ : ‖X q₁ - X q‖ < δe / C := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_ball.1 hq6
  have hCΔ : C * ‖X q₁ - X q‖ < δe := by
    rw [lt_div_iff₀ hC] at hΔ
    linarith
  have hAc := p1nn_continuous_Aq hA δ h0 hmono hD (Qf := Qf) q
  have hZc := p1nn_continuous_Zq hA δ h0 hmono hD (Qf := Qf) q
  have hAcl : ∀ y : S2, ‖Aq q₁ y - Aq q y‖ < δe := by
    intro y
    have e1 := p1ns_cst_sup_sub hA₁c hAc hX1₁ hX1 y
    have e2 : ‖(X q₁).2.1 - (X q).2.1‖ ≤ ‖X q₁ - X q‖ :=
      (norm_fst_le (X q₁ - X q).2).trans (norm_snd_le (X q₁ - X q))
    calc _ ≤ ncLocK E3 * ‖(X q₁).2.1 - (X q).2.1‖ := e1
      _ ≤ C * ‖X q₁ - X q‖ := mul_le_mul hKC e2 (norm_nonneg _) hC.le
      _ < δe := hCΔ
  have hZcl : ∀ y : S2, ‖Zq q₁ y - Zq q y‖ < δe := by
    intro y
    have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hZ₁c) (p1nsI23.continuous.comp hZc)
      hX2₁ hX2 y
    have e2 : ‖(X q₁).2.2.1 - (X q).2.2.1‖ ≤ ‖X q₁ - X q‖ :=
      ((norm_fst_le (X q₁ - X q).2.2).trans (norm_snd_le (X q₁ - X q).2)).trans
        (norm_snd_le (X q₁ - X q))
    calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (Zq q₁ y) - p1nsI23 (Zq q y)‖ := p1ns_norm_sub_le_I23 _ _
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖(X q₁).2.2.1 - (X q).2.2.1‖) :=
          mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X q₁ - X q‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hK0) (norm_nonneg _)
      _ = (‖p1nsP32‖ * ncLocK E3) * ‖X q₁ - X q‖ := by ring
      _ ≤ C * ‖X q₁ - X q‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
      _ < δe := hCΔ
  refine ⟨hq1, fun y => ?_, fun y => ⟨?_, ?_⟩⟩
  · have hdist : dist (f₁ y) (q.1, y, Aq q y, Zq q y) < δu := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))
      · rw [dist_comm]; exact Metric.mem_ball.1 hq4
      · change dist y y < δu
        rw [dist_self]; exact hδu
      · change dist (Aq q₁ y) (Aq q y) < δu
        rw [dist_eq_norm]; exact (hAcl y).trans_le (min_le_left _ _)
      · change dist (Zq q₁ y) (Zq q y) < δu
        rw [dist_eq_norm]; exact (hZcl y).trans_le (min_le_left _ _)
    have hu := hδ hdist (mem_range_self y)
    have h0y := hmar₁ y
    change dist (p1nnIP Qf gf (f₁ y)) (p1nnIP Qf gf (q.1, y, Aq q y, Zq q y)) < m at hu
    rw [Real.dist_eq] at hu
    have hlt := (abs_lt.1 hu).2
    change 4 * m ≤ p1nnIP Qf gf (f₁ y) at h0y
    linarith
  · rw [norm_sub_rev]; exact (hAcl y).trans_le (min_le_right _ _)
  · rw [norm_sub_rev]; exact (hZcl y).trans_le (min_le_right _ _)

/-- **Near a base point over `x = 0`**: `|Z_q(y)| < ε` and `|A_q(y)| < ε` for all `y`, and the
margin is `≥ 2m`, for all `q` near `(κ₁, 0)`. -/
theorem p1nn_near_zero (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf) (hg : Continuous gf)
    {B : Set ℂ} (hBo : IsOpen B) (hBΛ : B ⊆ p1nnLamQ Qf)
    {X : ((ScBanach.const ℂ).prod EU) 0 → (p1nsX 2 As δs h0s hmonos) 0}
    (hXc : ContinuousOn X (famDom EU B))
    (hXr : ∀ q : ((ScBanach.const ℂ).prod EU) 0, q.1 ∈ B →
      IsRep (A := p1nsCst E3 As) (Aq q) (X q).2.1 ∧
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zq q y)) (X q).2.2.1)
    {κ₁ : ℂ} (hκ₁ : κ₁ ∈ B) {m : ℝ} (hm : 0 < m)
    (hmar₁ : ∀ y : S2, 4 * m ≤ p1nnIP Qf gf (κ₁, y, 0, 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 ((κ₁, 0) : ((ScBanach.const ℂ).prod EU) 0), q.1 ∈ B ∧
      (∀ y : S2, 2 * m ≤ p1nnIP Qf gf (q.1, y, Aq q y, Zq q y)) ∧
      ∀ y : S2, ‖Aq q y‖ < ε ∧ ‖Zq q y‖ < ε := by
  have hmar' : ∀ y : S2, 4 * m ≤ p1nnIP Qf gf (κ₁, y,
      Aq ((κ₁, 0) : ((ScBanach.const ℂ).prod EU) 0) y,
      Zq ((κ₁, 0) : ((ScBanach.const ℂ).prod EU) 0) y) := fun y => by
    rw [p1nnAq_zero, p1nnZq_zero]; exact hmar₁ y
  filter_upwards [p1nn_near_base hA δ h0 hmono hD hQ hg hBo hBΛ hXc hXr
    (q₁ := ((κ₁, 0) : ((ScBanach.const ℂ).prod EU) 0)) hκ₁ hm hmar' hε] with q hq
  refine ⟨hq.1, hq.2.1, fun y => ?_⟩
  have h := hq.2.2 y
  rw [p1nnAq_zero, p1nnZq_zero, sub_zero, sub_zero] at h
  exact h

/-- **Along the moved point of the transition**: for `G` continuous on `{‖x‖ < r}` and a base
point `x₁` there with `ι⁻¹(κ₀ + G x₁) ∈ B` and margin `≥ 4m`, for all `x` near `x₁` the parameter
`ι⁻¹(κ₀ + G x)` lies in `B`, the margin is `≥ 2m` and the moved sections are uniformly `ε`-close
to those at `x₁`. -/
theorem p1nn_moved_near (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf) (hg : Continuous gf)
    {B : Set ℂ} (hBo : IsOpen B) (hBΛ : B ⊆ p1nnLamQ Qf)
    {X : ((ScBanach.const ℂ).prod EU) 0 → (p1nsX 2 As δs h0s hmonos) 0}
    (hXc : ContinuousOn X (famDom EU B))
    (hXr : ∀ q : ((ScBanach.const ℂ).prod EU) 0, q.1 ∈ B →
      IsRep (A := p1nsCst E3 As) (Aq q) (X q).2.1 ∧
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zq q y)) (X q).2.2.1)
    (κ₀ : E2) {r : ℝ} {G : EU 0 → E2} (hGc : ContinuousOn G {x | ‖x‖ < r}) {x₁ : EU 0}
    (hx₁ : ‖x₁‖ < r) (hB₁ : t4zlR.symm (κ₀ + G x₁) ∈ B) {m : ℝ} (hm : 0 < m)
    (hmar₁ : ∀ y : S2, 4 * m ≤ p1nnIP Qf gf (t4zlR.symm (κ₀ + G x₁), y,
      Aq ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y, Zq ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₁, ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B ∧
      (∀ y : S2, 2 * m ≤ p1nnIP Qf gf (t4zlR.symm (κ₀ + G x), y,
        Aq ((t4zlR.symm (κ₀ + G x) : ℂ), x) y, Zq ((t4zlR.symm (κ₀ + G x) : ℂ), x) y)) ∧
      ∀ y : S2, ‖Aq ((t4zlR.symm (κ₀ + G x) : ℂ), x) y -
          Aq ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y‖ < ε ∧
        ‖Zq ((t4zlR.symm (κ₀ + G x) : ℂ), x) y - Zq ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁) y‖ < ε := by
  have hUo : IsOpen {x : EU 0 | ‖x‖ < r} := isOpen_lt continuous_norm continuous_const
  have hι : ContinuousAt (fun x : EU 0 =>
      (((t4zlR.symm (κ₀ + G x) : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0)) x₁ := by
    have hG1 : ContinuousAt G x₁ := hGc.continuousAt (hUo.mem_nhds hx₁)
    exact (((t4zlR.symm : E2 →L[ℝ] ℂ).continuous.continuousAt.comp
      (continuousAt_const.add hG1)).prodMk continuousAt_id)
  have h := hι.eventually (p1nn_near_base hA δ h0 hmono hD hQ hg hBo hBΛ hXc hXr
    (q₁ := ((t4zlR.symm (κ₀ + G x₁) : ℂ), x₁)) hB₁ hm hmar₁ hε)
  filter_upwards [h, hUo.mem_nhds hx₁] with x hx hxr
  exact ⟨hxr, hx⟩

end Near

/-! ## 4. Witness -/

/-- **Witness**: for `g = id` and `κ` with `Q_f(κ) = e₁` (`μ = id`) the margin at `A = Z = 0` is
`≥ 1 = 4 · (1/4)`, the hypothesis of `p1nn_near_zero` with `m = 1/4`. -/
theorem p1nn_near_witness {Qf : ℂ → S2} {κ : ℂ} (hQ : Qf κ = pt 1) (y : S2) :
    4 * (1 / 4 : ℝ) ≤ p1nnIP Qf id (κ, y, 0, 0) := by
  have hμ : ∀ y, p1nnMuQ Qf κ y = y := fun y => by
    rw [p1nnMuQ_eq (by rw [hQ]; exact p1nn_pt01.symm) (by rw [hQ]; exact p1nn_pt12)]
    have e := p1nnMu_one y
    convert e using 2
  have := p1nnIP_id hμ y
  linarith

end GWMemoir
