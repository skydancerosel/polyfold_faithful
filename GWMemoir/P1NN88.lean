import GWMemoir.P1NN85
import GWMemoir.P1NN22

/-!
# Two ghost-bubble charts of one stratum: the margin and the smallness of the moved sections, for
# a smooth family of Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.P1NN22` for the moved sections `A`, `Z` of `GWMemoir.P1NN83`, `GWMemoir.P1NN84`, along
the Möbius maps `M_{p(κ)}` of a family of triples `p : Pa → Conf₃`, `C^∞` on a set `Λ` of a
finite-dimensional parameter space `Pa`:

* `p1nf4_continuous_Aq`, `p1nf4_continuous_Zq`, `p1nf4Aq_zero`, `p1nf4Zq_zero`: `y ↦ A(y)`,
  `y ↦ Z(y)` are continuous and vanish at `x = 0`;
* `p1nf4IP`, **`continuousAt_p1nf4IP`**: the margin `1 + ⟪c(y), g(N K(M_{p(κ)} y, A, Z))⟫`,
  continuous where `κ ∈ Λ` and `K ≠ 0`;
* **`p1nf4_near_base`**, **`p1nf4_near_zero`**: if the margin is `≥ 4m` at `q₁`, then near `q₁`
  it is `≥ 2m`, and `A_q`, `Z_q` are uniformly `ε`-close to `A_{q₁}`, `Z_{q₁}` (to `0` at
  `x₁ = 0`);
* **`p1nf4_moved_near`**: the same along `q(x) = (κ(x), x)` for `κ` continuous on an open set;
* `p1nf4IP_zero`, `p1nf4IP_id`, `p1nf4_near_witness`: at `x = 0` the margin is
  `1 + ⟪c(y), g(M_{p(κ)} y)⟫`, `≥ 1` for `g = id` and `p(κ) = (e₀, e₁, e₂)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Continuity and vanishing of the moved sections -/

section Cont

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {cf : Pa → p1Conf3}

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **`y ↦ A(y)` is continuous.** -/
theorem p1nf4_continuous_Aq (q : ((ScBanach.const Pa).prod EU) 0) :
    Continuous (p1nf4Aq hA δ h0 hmono hD cf q) := by
  have hψ : Continuous p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff.continuous
  have h := hψ.smul (p1ns_continuous_incD (p1NEta_spec hA δ h0 hmono hD q.2).1)
  exact h.comp (p1nf4Mu cf q.1).continuous

/-- **`y ↦ Z(y)` is continuous.** -/
theorem p1nf4_continuous_Zq (q : ((ScBanach.const Pa).prod EU) 0) :
    Continuous (p1nf4Zq hA δ h0 hmono hD cf p1nnPhiB q) := by
  have hχ : Continuous p1nsChit := (contMDiff_p1nsCut _ _).continuous
  have hz := p1ns_zeta_continuous hχ (fun y hy => p1nsChit_eq_zero hy)
    (p1NEta_spec hA δ h0 hmono hD q.2).1
  have hzl : Continuous fun y : S2 =>
      p1nsZeta p1nsChit (p1NEta hA δ h0 hmono hD q.2) (Sum.inl y) :=
    hz.comp continuous_inl
  have hφ : Continuous fun y : S2 => p1nnPhiB y := p1nnPhiB.contMDiff.continuous
  have hμ := (p1nf4Mu cf q.1).continuous
  exact ((hφ.comp hμ).smul (hzl.comp hμ)).add
    ((continuous_const.sub (hφ.comp hμ)).smul continuous_const)

/-- At `x = 0`, `A = 0`. -/
lemma p1nf4Aq_zero (κ : Pa) (y : S2) :
    p1nf4Aq hA δ h0 hmono hD cf ((κ, 0) : ((ScBanach.const Pa).prod EU) 0) y = 0 := by
  change p1nsAf (p1NEta hA δ h0 hmono hD 0) _ = 0
  rw [p1NEta_zero hA δ h0 hmono hD, p1nsAf]
  change p1nsPsi _ • incD _ (0 : E2) = 0
  rw [map_zero, smul_zero]

/-- At `x = 0`, `Z = 0`. -/
lemma p1nf4Zq_zero (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (κ : Pa) (y : S2) :
    p1nf4Zq hA δ h0 hmono hD cf φ ((κ, 0) : ((ScBanach.const Pa).prod EU) 0) y = 0 := by
  have hz : ∀ w : S2, p1nsZeta p1nsChit (0 : Section E2 twoSpheres) (Sum.inl w) = 0 :=
    fun w => by
      change p1nsChit w • tangentCoordChange 𝓘(ℝ, E2) w (pt 2 : S2) w (0 : E2) = 0
      rw [map_zero, smul_zero]
  have hη0 : p1NEta hA δ h0 hmono hD 0 = 0 := p1NEta_zero hA δ h0 hmono hD
  simp only [p1nf4Zq, hη0]
  rw [hz, hz, smul_zero, smul_zero, add_zero]

end Cont

/-! ## 2. The margin as a function of the data -/

section IP

variable (cf : Pa → p1Conf3) (gf : S2 → S2)

/-- **The margin** `1 + ⟪c(y), g(N K(μ_κ y, A, Z))⟫` at `(κ, y, A, Z)`. -/
def p1nf4IP (w : Pa × S2 × E3 × E2) : ℝ :=
  1 + inner ℝ (p1lCen (w.2.1 : E3))
    ((gf (retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2)) : S2) : E3)

variable {cf gf} {Λ : Set Pa}

/-- **The margin is continuous** where `Q_f(κ) ≠ e₀, e₂` and `K ≠ 0`. -/
theorem continuousAt_p1nf4IP (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) (hg : Continuous gf)
    {w : Pa × S2 × E3 × E2} (hw : w.1 ∈ Λ)
    (hK : p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2 ≠ 0) :
    ContinuousAt (p1nf4IP cf gf) w := by
  have hp : ContinuousAt (fun w : Pa × S2 × E3 × E2 => (w.1, w.2.1)) w :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have hμ : ContinuousAt (fun w : Pa × S2 × E3 × E2 => p1nf4Mu cf w.1 w.2.1) w := by
    have h1 : ContinuousAt (fun q : Pa × S2 => p1Mob (cf q.1) q.2) (w.1, w.2.1) :=
      (contMDiffAt_p1nf4Mu hcf hw w.2.1).continuousAt
    exact ContinuousAt.comp (g := fun q : Pa × S2 => p1Mob (cf q.1) q.2)
      (f := fun w : Pa × S2 × E3 × E2 => (w.1, w.2.1)) h1 hp
  have hAZ : ContinuousAt (fun w : Pa × S2 × E3 × E2 => (w.2.2.1, w.2.2.2)) w :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
  have hKc : ContinuousAt (fun w : Pa × S2 × E3 × E2 =>
      p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2) w := by
    have h2 : ContinuousAt (fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2)
        (p1nf4Mu cf w.1 w.2.1, w.2.2.1, w.2.2.2) :=
      (contMDiffAt_p1nnKE _ _ _).continuousAt
    exact ContinuousAt.comp (g := fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2)
      (f := fun w : Pa × S2 × E3 × E2 => (p1nf4Mu cf w.1 w.2.1, w.2.2.1, w.2.2.2)) h2
      (hμ.prodMk hAZ)
  have hr : ContinuousAt retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2) :=
    (ncM_contMDiffAt_retr hK).continuousAt
  have hrK : ContinuousAt (fun w : Pa × S2 × E3 × E2 =>
      retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2)) w :=
    ContinuousAt.comp (g := retr)
      (f := fun w : Pa × S2 × E3 × E2 => p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2) hr hKc
  have hgK : ContinuousAt (fun w : Pa × S2 × E3 × E2 =>
      gf (retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2))) w :=
    ContinuousAt.comp (g := gf) (f := fun w : Pa × S2 × E3 × E2 =>
      retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2)) hg.continuousAt hrK
  have hY : ContinuousAt (fun w : Pa × S2 × E3 × E2 =>
      ((gf (retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2)) : S2) : E3)) w :=
    continuous_subtype_val.continuousAt.comp hgK
  have hC : ContinuousAt (fun w : Pa × S2 × E3 × E2 => p1lCen ((w.2.1 : S2) : E3)) w :=
    ContinuousAt.comp (g := p1lCen) (f := fun w : Pa × S2 × E3 × E2 => ((w.2.1 : S2) : E3))
      (contDiffAt_p1lCen w.2.1).continuousAt
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousAt
  exact continuousAt_const.add (hC.inner hY)

/-- **The margin at `A = Z = 0`** is `1 + ⟪c(y), g(μ_κ y)⟫`. -/
lemma p1nf4IP_zero (κ : Pa) (y : S2) :
    p1nf4IP cf gf (κ, y, 0, 0) =
      1 + inner ℝ (p1lCen (y : E3)) ((gf (p1nf4Mu cf κ y) : S2) : E3) := by
  rw [p1nf4IP]
  dsimp only
  rw [p1nnKE_zero, retr_coe]

/-- **For `g = id` and `μ = id` the margin at `A = Z = 0` is `≥ 1`.** -/
lemma p1nf4IP_id {κ : Pa} (hμ : ∀ y, p1nf4Mu cf κ y = y) (y : S2) :
    1 ≤ p1nf4IP cf id (κ, y, 0, 0) := by
  rw [p1nf4IP_zero, id, hμ]
  linarith [p1nn_inner_cen_nonneg y]

end IP

/-! ## 3. The open conditions near a base point -/

section Near

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {cf : Pa → p1Conf3} {gf : S2 → S2} {Λ : Set Pa}

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "Aq" => p1nf4Aq hA δ h0 hmono hD cf
local notation "Zq" => p1nf4Zq hA δ h0 hmono hD cf p1nnPhiB

/-- **The margin and the closeness of the moved sections near a base point**: for inputs `X`
continuous on `{κ ∈ B}` and representing `A_q`, `ι Z_q`, and a base point `q₁` with `κ₁ ∈ B` and
margin `≥ 4m`, for all `q` near `q₁`: `κ ∈ B`, the margin is `≥ 2m`, and `A_q`, `Z_q` are
uniformly `ε`-close to `A_{q₁}`, `Z_{q₁}`. -/
theorem p1nf4_near_base (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) (hg : Continuous gf)
    {B : Set Pa} (hBo : IsOpen B) (hBΛ : B ⊆ Λ)
    {X : ((ScBanach.const Pa).prod EU) 0 → (p1nsX 2 As δs h0s hmonos) 0}
    (hXc : ContinuousOn X (famDom EU B))
    (hXr : ∀ q : ((ScBanach.const Pa).prod EU) 0, q.1 ∈ B →
      IsRep (A := p1nsCst E3 As) (Aq q) (X q).2.1 ∧
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zq q y)) (X q).2.2.1)
    {q₁ : ((ScBanach.const Pa).prod EU) 0} (hq₁ : q₁.1 ∈ B) {m : ℝ} (hm : 0 < m)
    (hmar₁ : ∀ y : S2, 4 * m ≤ p1nf4IP cf gf (q₁.1, y, Aq q₁ y, Zq q₁ y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 q₁, q.1 ∈ B ∧ (∀ y : S2, 2 * m ≤ p1nf4IP cf gf (q.1, y, Aq q y, Zq q y)) ∧
      ∀ y : S2, ‖Aq q y - Aq q₁ y‖ < ε ∧ ‖Zq q y - Zq q₁ y‖ < ε := by
  have hdo : IsOpen (famDom EU B) := hBo.preimage continuous_fst
  have hq₁d : q₁ ∈ famDom EU B := hq₁
  obtain ⟨hX1₁, hX2₁⟩ := hXr q₁ hq₁
  -- uniform continuity on the compact set of the data at `q₁`
  set f₁ : S2 → Pa × S2 × E3 × E2 := fun y => (q₁.1, y, Aq q₁ y, Zq q₁ y) with hf₁def
  have hA₁c := p1nf4_continuous_Aq hA δ h0 hmono hD (cf := cf) q₁
  have hZ₁c := p1nf4_continuous_Zq hA δ h0 hmono hD (cf := cf) q₁
  have hf₁ : Continuous f₁ :=
    continuous_const.prodMk (continuous_id.prodMk (hA₁c.prodMk hZ₁c))
  have hK₁ : IsCompact (range f₁) := isCompact_range hf₁
  have hcK : ∀ k ∈ range f₁, ContinuousAt (p1nf4IP cf gf) k := by
    rintro _ ⟨y, rfl⟩
    have hn : ‖p1nnKE (p1nf4Mu cf q₁.1 y) (Aq q₁ y) (Zq q₁ y)‖ = 1 :=
      norm_p1nf4KE_act hA δ h0 hmono hD (cf := cf) q₁ y
    have hne : p1nnKE (p1nf4Mu cf q₁.1 y) (Aq q₁ y) (Zq q₁ y) ≠ 0 := by
      intro h0'
      rw [h0', norm_zero] at hn
      exact zero_ne_one hn
    exact continuousAt_p1nf4IP hcf hg (hBΛ hq₁) hne
  have hU := hK₁.uniformContinuousAt_of_continuousAt (p1nf4IP cf gf) hcK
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
  have ev4 : ∀ᶠ q : ((ScBanach.const Pa).prod EU) 0 in 𝓝 q₁, q.1 ∈ Metric.ball q₁.1 δu :=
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
  have hAc := p1nf4_continuous_Aq hA δ h0 hmono hD (cf := cf) q
  have hZc := p1nf4_continuous_Zq hA δ h0 hmono hD (cf := cf) q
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
    change dist (p1nf4IP cf gf (f₁ y)) (p1nf4IP cf gf (q.1, y, Aq q y, Zq q y)) < m at hu
    rw [Real.dist_eq] at hu
    have hlt := (abs_lt.1 hu).2
    change 4 * m ≤ p1nf4IP cf gf (f₁ y) at h0y
    linarith
  · rw [norm_sub_rev]; exact (hAcl y).trans_le (min_le_right _ _)
  · rw [norm_sub_rev]; exact (hZcl y).trans_le (min_le_right _ _)

/-- **Near a base point over `x = 0`**: `|Z_q(y)| < ε` and `|A_q(y)| < ε` for all `y`, and the
margin is `≥ 2m`, for all `q` near `(κ₁, 0)`. -/
theorem p1nf4_near_zero (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) (hg : Continuous gf)
    {B : Set Pa} (hBo : IsOpen B) (hBΛ : B ⊆ Λ)
    {X : ((ScBanach.const Pa).prod EU) 0 → (p1nsX 2 As δs h0s hmonos) 0}
    (hXc : ContinuousOn X (famDom EU B))
    (hXr : ∀ q : ((ScBanach.const Pa).prod EU) 0, q.1 ∈ B →
      IsRep (A := p1nsCst E3 As) (Aq q) (X q).2.1 ∧
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zq q y)) (X q).2.2.1)
    {κ₁ : Pa} (hκ₁ : κ₁ ∈ B) {m : ℝ} (hm : 0 < m)
    (hmar₁ : ∀ y : S2, 4 * m ≤ p1nf4IP cf gf (κ₁, y, 0, 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 ((κ₁, 0) : ((ScBanach.const Pa).prod EU) 0), q.1 ∈ B ∧
      (∀ y : S2, 2 * m ≤ p1nf4IP cf gf (q.1, y, Aq q y, Zq q y)) ∧
      ∀ y : S2, ‖Aq q y‖ < ε ∧ ‖Zq q y‖ < ε := by
  have hmar' : ∀ y : S2, 4 * m ≤ p1nf4IP cf gf (κ₁, y,
      Aq ((κ₁, 0) : ((ScBanach.const Pa).prod EU) 0) y,
      Zq ((κ₁, 0) : ((ScBanach.const Pa).prod EU) 0) y) := fun y => by
    rw [p1nf4Aq_zero, p1nf4Zq_zero]; exact hmar₁ y
  filter_upwards [p1nf4_near_base hA δ h0 hmono hD hcf hg hBo hBΛ hXc hXr
    (q₁ := ((κ₁, 0) : ((ScBanach.const Pa).prod EU) 0)) hκ₁ hm hmar' hε] with q hq
  refine ⟨hq.1, hq.2.1, fun y => ?_⟩
  have h := hq.2.2 y
  rw [p1nf4Aq_zero, p1nf4Zq_zero, sub_zero, sub_zero] at h
  exact h

/-- **Along a moved point**: for `κ_f` continuous on an open set `U` and a base point `x₁ ∈ U`
with `κ_f x₁ ∈ B` and margin `≥ 4m`, for all `x` near `x₁`: `x ∈ U`, `κ_f x ∈ B`, the margin is
`≥ 2m` and the moved sections are uniformly `ε`-close to those at `x₁`. -/
theorem p1nf4_moved_near (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
    (hg : Continuous gf) {B : Set Pa} (hBo : IsOpen B) (hBΛ : B ⊆ Λ)
    {X : ((ScBanach.const Pa).prod EU) 0 → (p1nsX 2 As δs h0s hmonos) 0}
    (hXc : ContinuousOn X (famDom EU B))
    (hXr : ∀ q : ((ScBanach.const Pa).prod EU) 0, q.1 ∈ B →
      IsRep (A := p1nsCst E3 As) (Aq q) (X q).2.1 ∧
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zq q y)) (X q).2.2.1)
    {U : Set (EU 0)} (hUo : IsOpen U) {κf : EU 0 → Pa} (hκc : ContinuousOn κf U) {x₁ : EU 0}
    (hx₁ : x₁ ∈ U) (hB₁ : κf x₁ ∈ B) {m : ℝ} (hm : 0 < m)
    (hmar₁ : ∀ y : S2, 4 * m ≤ p1nf4IP cf gf (κf x₁, y, Aq (κf x₁, x₁) y, Zq (κf x₁, x₁) y))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₁, x ∈ U ∧ κf x ∈ B ∧
      (∀ y : S2, 2 * m ≤ p1nf4IP cf gf (κf x, y, Aq (κf x, x) y, Zq (κf x, x) y)) ∧
      ∀ y : S2, ‖Aq (κf x, x) y - Aq (κf x₁, x₁) y‖ < ε ∧
        ‖Zq (κf x, x) y - Zq (κf x₁, x₁) y‖ < ε := by
  have hι : ContinuousAt (fun x : EU 0 =>
      ((κf x, x) : ((ScBanach.const Pa).prod EU) 0)) x₁ :=
    (hκc.continuousAt (hUo.mem_nhds hx₁)).prodMk continuousAt_id
  have h := hι.eventually (p1nf4_near_base hA δ h0 hmono hD hcf hg hBo hBΛ hXc hXr
    (q₁ := ((κf x₁, x₁) : ((ScBanach.const Pa).prod EU) 0)) hB₁ hm hmar₁ hε)
  filter_upwards [h, hUo.mem_nhds hx₁] with x hx hxr
  exact ⟨hxr, hx⟩

end Near

/-! ## 4. Witness -/

/-- **Witness**: for `g = id` and `κ` with `p(κ) = (e₀, e₁, e₂)` (`M_{p(κ)} = id`) the margin at
`A = Z = 0` is `≥ 1 = 4 · (1/4)`, the hypothesis of `p1nf4_near_zero` with `m = 1/4`. -/
theorem p1nf4_near_witness {cf : Pa → p1Conf3} {κ : Pa} (hc : cf κ = p1Std) (y : S2) :
    4 * (1 / 4 : ℝ) ≤ p1nf4IP cf id (κ, y, 0, 0) := by
  have hμ : ∀ y, p1nf4Mu cf κ y = y := fun y => by
    rw [p1nf4Mu_apply, hc]
    exact p1Mob_std y
  have := p1nf4IP_id hμ y
  linarith

end GWMemoir
