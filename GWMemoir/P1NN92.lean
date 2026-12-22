import GWMemoir.P1NN91
import GWMemoir.P1NN88
import GWMemoir.P1NN31

/-!
# Two ghost-bubble charts of one stratum: the main-sphere part up to any height below the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.P1NN85`–`P1NN91` represent the new section on the main sphere where the moved point has
height at most `h₁ = p1nnH1` (polar coordinate `3`).  Across `a = 0` the new section is taken from
Theorem 2.57 only from a polar coordinate `h` on, which has to be large; so the main-sphere part is
needed up to any height `H < 1`.  Here the cut-off `p1nnPhiB` of the reading near the node is
replaced by `p1ng1Phi H`, equal to `1` at height `≤ H` and vanishing near `e₂`, and the open
conditions (the margin, the bump of the parameter) are absorbed into the neighbourhood of a base
point.

* `p1ng1Phi H`: the cut-off; `p1ng1KE_act`, `norm_p1ng1KE_act`: the point `K` at the moved
  sections;
* `p1ng1_near_base`: the margin is an open condition;
* **`p1ng1_main`**: on a general input space `S` with sc-smooth `κ_f : S → Pa`,
  `σ : S → E_{u₀}`, near a base point with margin `≥ 4m` an sc-smooth `W` into the blocks of
  `p1NAtlas` representing `χ η'_s(inl ·) ⊔ 0` for the new section `η'_s` with domain map
  `M_{p(κ_f s)}` on the support of `χ`, where the moved height is `≤ H`;
* `p1ng1_main_witness`: the hypotheses on `H`, `χ` and the margin hold for `p = p1Std`, `g = id`,
  `η = 0`.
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

/-! ## 1. The cut-off -/

/-- The cut-off equal to `1` at height `≤ H` and to `0` at height `≥ (1 + H)/2`. -/
def p1ng1Phi (H : ℝ) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := p1nsCutS' H ((1 + H) / 2)

lemma p1ng1Phi_near {H : ℝ} (hH : H < 1) : ∀ᶠ y in 𝓝 (pt 2), p1ng1Phi H y = 0 := by
  have hc : Continuous p1nsHt := contMDiff_p1nsHt.continuous
  have hm : ∀ᶠ y in 𝓝 (pt 2), (1 + H) / 2 < p1nsHt y :=
    hc.continuousAt.eventually (lt_mem_nhds (by rw [p1nsHt_pt2]; linarith))
  filter_upwards [hm] with y hy
  change 1 - p1nsCut H ((1 + H) / 2) y = 0
  rw [p1nsCut_eq_one (by linarith) hy.le, sub_self]

lemma p1ng1Phi_eq_one {H : ℝ} (hH : H < 1) {y : S2} (hy : p1nsHt y ≤ H) : p1ng1Phi H y = 1 := by
  change 1 - p1nsCut H ((1 + H) / 2) y = 1
  rw [p1nsCut_eq_zero (by linarith) hy, sub_zero]

/-! ## 2. At the moved sections -/

section Act

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {cf : Pa → p1Conf3} {H : ℝ}

local notation "EU" => p1NEuSc hA δ h0 hmono hD

variable (cf H) in
/-- **The point `K(M y, A(y), Z(y))`** at `(κ, x)`, with the cut-off `p1ng1Phi H` in `Z`. -/
def p1ng1Kq (q : ((ScBanach.const Pa).prod EU) 0) (y : S2) : E3 :=
  p1nnKE (p1nf4Mu cf q.1 y) (p1nf4Aq hA δ h0 hmono hD cf q y)
    (p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) q y)

/-- Where the height of `M y` is `≤ H`, `K = ι ex_{M y} η(M y)`. -/
theorem p1ng1KE_act (hH : H < 1) (q : ((ScBanach.const Pa).prod EU) 0) {y : S2}
    (hy : p1nsHt (p1nf4Mu cf q.1 y) ≤ H) :
    p1ng1Kq hA δ h0 hmono hD cf H q y =
      ((p1NLoc.ex ⟨p1nf4Mu cf q.1 y,
        p1NEta hA δ h0 hmono hD q.2 (Sum.inl (p1nf4Mu cf q.1 y))⟩ : S2) : E3) := by
  unfold p1ng1Kq
  set y' := p1nf4Mu cf q.1 y with hy'
  set η := p1NEta hA δ h0 hmono hD q.2 with hη
  set G : E3 := ((p1NLoc.ex ⟨y', η (Sum.inl y')⟩ : S2) : E3) with hG
  have h1 : p1nsHt y' ≤ 4 / 5 → p1lG (p1lCen (y' : E3)) y' (p1nf4Aq hA δ h0 hmono hD cf q y) =
      G := fun h => by
    change p1lG (p1lCen (y' : E3)) y' (p1nsAf η y') = G
    rw [p1nsAf_far η h, hG, p1NLoc_ex_coe]
  have h2 : 1 / 2 ≤ p1nsHt y' →
      ((p1nnNk y' (p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) q y) : S2) : E3) = G := fun h => by
    have hZ := p1nf4Zq_far hA δ h0 hmono hD (p1ng1Phi H) q (p1ng1Phi_eq_one hH hy) (by linarith)
    rw [hG, hZ]
    have hs : y' ∈ (φ₂).source := p1ns_mem_source (p1ns_ne_neg_of_ht (by linarith))
    rw [p1NLoc_chart hs (p1ns_cen_eq h)]
    rfl
  unfold p1nnKE
  by_cases hlo : p1nsHt y' ≤ 4 / 5
  · by_cases hhi : 1 / 2 ≤ p1nsHt y'
    · rw [h1 hlo, h2 hhi, ← add_smul, sub_add_cancel, one_smul]
    · rw [p1nsTht, p1nsCut_eq_zero (by norm_num) (not_le.1 hhi).le, h1 hlo]; simp
  · rw [p1nsTht, p1nsCut_eq_one (by norm_num) (not_le.1 hlo).le,
      h2 (by linarith [not_le.1 hlo])]
    simp

/-- `|K| = 1` at the moved sections, for `4/5 ≤ H < 1`. -/
theorem norm_p1ng1KE_act (hH : H < 1) (hH4 : 4 / 5 ≤ H) (q : ((ScBanach.const Pa).prod EU) 0)
    (y : S2) : ‖p1ng1Kq hA δ h0 hmono hD cf H q y‖ = 1 := by
  by_cases hy : p1nsHt (p1nf4Mu cf q.1 y) ≤ H
  · rw [p1ng1KE_act hA δ h0 hmono hD hH q hy]
    exact norm_eq_of_mem_sphere _
  · have hθ : p1nsTht (p1nf4Mu cf q.1 y) = 1 :=
      p1nsCut_eq_one (by norm_num) (by linarith [not_le.1 hy])
    rw [p1ng1Kq, p1nnKE, hθ, sub_self, zero_smul, zero_add, one_smul]
    exact norm_eq_of_mem_sphere _

/-- `y ↦ Z(y)` is continuous, for every cut-off. -/
theorem p1ng1_continuous_Zq (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (q : ((ScBanach.const Pa).prod EU) 0) :
    Continuous (p1nf4Zq hA δ h0 hmono hD cf φ q) := by
  have hχ : Continuous p1nsChit := (contMDiff_p1nsCut _ _).continuous
  have hz := p1ns_zeta_continuous hχ (fun y hy => p1nsChit_eq_zero hy)
    (p1NEta_spec hA δ h0 hmono hD q.2).1
  have hzl : Continuous fun y : S2 =>
      p1nsZeta p1nsChit (p1NEta hA δ h0 hmono hD q.2) (Sum.inl y) :=
    hz.comp continuous_inl
  have hφ : Continuous fun y : S2 => φ y := φ.contMDiff.continuous
  have hμ := (p1nf4Mu cf q.1).continuous
  exact ((hφ.comp hμ).smul (hzl.comp hμ)).add
    ((continuous_const.sub (hφ.comp hμ)).smul continuous_const)

end Act

/-! ## 3. The margin near a base point -/

section Near

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {cf : Pa → p1Conf3} {gf : S2 → S2} {Λ : Set Pa} {H : ℝ} {d : ℕ}

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "Aq" => p1nf4Aq hA δ h0 hmono hD cf
local notation "Zq" => p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H)

/-- **The margin near a base point**: for inputs `X` continuous on `{κ ∈ B}` and representing
`A_q`, `ι Z_q`, and a base point `q₁` with `κ₁ ∈ B` and margin `≥ 4m`, the margin is `≥ 2m` for
all `q` near `q₁`. -/
theorem p1ng1_near_base (hH : H < 1) (hH4 : 4 / 5 ≤ H)
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) (hg : Continuous gf)
    {B : Set Pa} (hBo : IsOpen B) (hBΛ : B ⊆ Λ)
    {X : ((ScBanach.const Pa).prod EU) 0 → (p1nsX d As δs h0s hmonos) 0}
    (hXc : ContinuousOn X (famDom EU B))
    (hXr : ∀ q : ((ScBanach.const Pa).prod EU) 0, q.1 ∈ B →
      IsRep (A := p1nsCst E3 As) (Aq q) (X q).2.1 ∧
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zq q y)) (X q).2.2.1)
    {q₁ : ((ScBanach.const Pa).prod EU) 0} (hq₁ : q₁.1 ∈ B) {m : ℝ} (hm : 0 < m)
    (hmar₁ : ∀ y : S2, 4 * m ≤ p1nf4IP cf gf (q₁.1, y, Aq q₁ y, Zq q₁ y)) :
    ∀ᶠ q in 𝓝 q₁, ∀ y : S2, 2 * m ≤ p1nf4IP cf gf (q.1, y, Aq q y, Zq q y) := by
  have hdo : IsOpen (famDom EU B) := hBo.preimage continuous_fst
  have hq₁d : q₁ ∈ famDom EU B := hq₁
  obtain ⟨hX1₁, hX2₁⟩ := hXr q₁ hq₁
  set f₁ : S2 → Pa × S2 × E3 × E2 := fun y => (q₁.1, y, Aq q₁ y, Zq q₁ y) with hf₁def
  have hA₁c := p1nf4_continuous_Aq hA δ h0 hmono hD (cf := cf) q₁
  have hZ₁c := p1ng1_continuous_Zq hA δ h0 hmono hD (cf := cf) (p1ng1Phi H) q₁
  have hf₁ : Continuous f₁ :=
    continuous_const.prodMk (continuous_id.prodMk (hA₁c.prodMk hZ₁c))
  have hK₁ : IsCompact (range f₁) := isCompact_range hf₁
  have hcK : ∀ k ∈ range f₁, ContinuousAt (p1nf4IP cf gf) k := by
    rintro _ ⟨y, rfl⟩
    have hn : ‖p1nnKE (p1nf4Mu cf q₁.1 y) (Aq q₁ y) (Zq q₁ y)‖ = 1 :=
      norm_p1ng1KE_act hA δ h0 hmono hD (cf := cf) hH hH4 q₁ y
    have hne : p1nnKE (p1nf4Mu cf q₁.1 y) (Aq q₁ y) (Zq q₁ y) ≠ 0 := by
      intro h0'
      rw [h0', norm_zero] at hn
      exact zero_ne_one hn
    exact continuousAt_p1nf4IP hcf hg (hBΛ hq₁) hne
  have hU := hK₁.uniformContinuousAt_of_continuousAt (p1nf4IP cf gf) hcK
    (Metric.dist_mem_uniformity hm)
  obtain ⟨δe, hδe, hδ⟩ := Metric.mem_uniformity_dist.1 hU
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
  have ev4 : ∀ᶠ q : ((ScBanach.const Pa).prod EU) 0 in 𝓝 q₁, q.1 ∈ Metric.ball q₁.1 δe :=
    continuous_fst.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδe)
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
  have hZc := p1ng1_continuous_Zq hA δ h0 hmono hD (cf := cf) (p1ng1Phi H) q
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
  intro y
  have hdist : dist (f₁ y) (q.1, y, Aq q y, Zq q y) < δe := by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))
    · rw [dist_comm]; exact Metric.mem_ball.1 hq4
    · change dist y y < δe
      rw [dist_self]; exact hδe
    · change dist (Aq q₁ y) (Aq q y) < δe
      rw [dist_eq_norm]; exact hAcl y
    · change dist (Zq q₁ y) (Zq q y) < δe
      rw [dist_eq_norm]; exact hZcl y
  have hu := hδ hdist (mem_range_self y)
  have h0y := hmar₁ y
  change dist (p1nf4IP cf gf (f₁ y)) (p1nf4IP cf gf (q.1, y, Aq q y, Zq q y)) < m at hu
  rw [Real.dist_eq] at hu
  have hlt := (abs_lt.1 hu).2
  change 4 * m ≤ p1nf4IP cf gf (f₁ y) at h0y
  linarith

end Near

/-! ## 4. The main-sphere part near a base point -/

section Main

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cf : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) {H : ℝ} (hH : H < 1) (hH4 : 4 / 5 ≤ H)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- A smooth function on `ℝ^d` equal to `1` near a point of an open set and supported in it. -/
theorem p1ng1_exists_bump {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U) {p : Fin d → ℝ}
    (hp : p ∈ U) :
    ∃ ρ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ tsupport ρ ⊆ U ∧ ∀ᶠ l in 𝓝 p, ρ l = 1 := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU p hp
  let f : ContDiffBump p := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, ?_, ?_⟩
  · rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R / 2 < R; linarith)).trans hball
  · filter_upwards [Metric.ball_mem_nhds p (by positivity : (0 : ℝ) < R / 4)] with l hl
    exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hl)

include hG h1 hΛ hcf hH in
/-- The inputs `(κ, A, ι Z, 0)` as one sc-smooth map, with the cut-off `p1ng1Phi H`. -/
theorem p1ng1_exists_inputs {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ X : ((ScBanach.const Pa).prod EU) 0 →
          (p1nsX (Module.finrank ℝ Pa) As δs h0s hmonos) 0,
        IsScSmooth (famDom EU B) X ∧
        ∀ q : ((ScBanach.const Pa).prod EU) 0, q.1 ∈ B →
          ((X q).1 : Fin (Module.finrank ℝ Pa) → ℝ) = p1nf4Enc (Pa := Pa) q.1 ∧
          IsRep (A := p1nsCst E3 As) (p1nf4Aq hA δ h0 hmono hD cf q) (X q).2.1 ∧
          IsRep (A := p1nsCst E3 As)
            (fun y => p1nsI23 (p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) q y)) (X q).2.2.1 := by
  obtain ⟨B₁, hB₁o, hκ₁, hB₁Λ, XA, hXA, hXAr⟩ := p1nf4_exists_muInputs hA δ h0 hmono hD hG h1
    As δs h0s hmonos hΛ hcf hκ₀
  obtain ⟨B₂, hB₂o, hκ₂, -, XZ, hXZ, hXZr⟩ := p1nf4_exists_muZInputs hA δ h0 hmono hD hG h1
    As δs h0s hmonos hΛ hcf (p1ng1Phi H) (p1ng1Phi_near hH) hκ₀
  have hBo : IsOpen (B₁ ∩ B₂) := hB₁o.inter hB₂o
  have hd := isScDomain_famDom (X := EU) hBo
  have hs1 : IsScSmooth (famDom EU (B₁ ∩ B₂)) XA :=
    IsScSmooth.of_subset hd (fun q hq => hq.1) hXA
  have hs2' : IsScSmooth (famDom EU (B₁ ∩ B₂)) XZ :=
    IsScSmooth.of_subset hd (fun q hq => hq.2) hXZ
  have hs2 : IsScSmooth (famDom EU (B₁ ∩ B₂)) (fun q => p1nsJ δs h0s hmonos 0 (XZ q)) :=
    IsScSmooth.comp hd (isScDomain_univ _)
      ((p1nsJ (As := As) δs h0s hmonos).isScSmooth (isScDomain_univ _)) hs2'
      (mapsTo_univ _ _)
  have hs0 := (ScOperator.zeroOp ((ScBanach.const Pa).prod EU)
    (blocks (p1nsCst E3 As) δs h0s hmonos)).isScSmooth hd
  have hsl := (p1nf4EncOp Pa hA δ h0 hmono hD).isScSmooth hd
  refine ⟨B₁ ∩ B₂, hBo, ⟨hκ₁, hκ₂⟩, fun κ hκ => hB₁Λ hκ.1,
    scPair (p1nf4EncOp Pa hA δ h0 hmono hD 0) (scPair XA (scPair
      (fun q => p1nsJ δs h0s hmonos 0 (XZ q))
      (ScOperator.zeroOp ((ScBanach.const Pa).prod EU)
        (blocks (p1nsCst E3 As) δs h0s hmonos) 0))),
    hsl.scPair hd (hs1.scPair hd (hs2.scPair hd hs0)), fun q hq => ⟨?_, ?_, ?_⟩⟩
  · change p1nf4EncOp Pa hA δ h0 hmono hD 0 q = _
    rw [p1nf4EncOp_zero]
    rfl
  · exact hXAr q hq.1
  · exact p1nsJ_isRep (hXZr q hq.2)

include hG h1 As δs h0s hmonos hΛ hcf hH hH4 in
/-- **The main-sphere part of the new section near a base point.**  Let `κ_f : S → Pa` and
`σ : S → E_{u₀}` be continuous and sc-smooth on an open `U ∋ s₀`, `κ_f s₀ ∈ Λ`, with margin
`≥ 4m` at `s₀`.  Then there are an open `V`, `s₀ ∈ V ⊆ U`, and an sc-smooth `W` on `V` into the
blocks of `p1NAtlas` such that for every `s ∈ V`: `κ_f s ∈ Λ`, the margin at `s` is `≥ 2m`, and
`W(s)` represents `χ η'(inl ·) ⊔ 0` for every `η'` with
`η'(inl y) = ex_y⁻¹(g(ex_{M y} η_{σ s}(inl (M y))))`, `M = M_{p(κ_f s)}`, on the support of `χ`,
where the height of `M y` is `≤ H`. -/
theorem p1ng1_main {S : ScBanach} (GB : GlueData (p1nsCst E3 As)) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {m : ℝ} (hm : 0 < m)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσc : ContinuousOn σ U) (hσs : IsScSmooth U σ) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    (hκ₀ : κf s₀ ∈ Λ)
    (hmar : ∀ y : S2, 4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((gf (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s₀, σ s₀) y)) : S2) : E3))
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      ∃ W : S 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0, IsScSmooth V W ∧
        ∀ s ∈ V, κf s ∈ Λ ∧
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s, σ s) y)) : S2) : E3)) ∧
          ∀ η' : S2 → E2, (∀ y, χ y ≠ 0 → p1nsHt (p1nf4Mu cf (κf s) y) ≤ H ∧
              η' y = p1NLocInv y (gf (p1NLoc.ex ⟨p1nf4Mu cf (κf s) y,
                p1NEta hA δ h0 hmono hD (σ s) (Sum.inl (p1nf4Mu cf (κf s) y))⟩))) →
            IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => χ y • η' y)) (W s) := by
  have hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => p1nf4Mu cf q.1 q.2) (κ, y) :=
    fun κ hκ y => contMDiffAt_p1nf4Mu hcf hκ y
  obtain ⟨B, hBo, hB₀, hBΛ, X, hXs, hXr⟩ := p1ng1_exists_inputs hA δ h0 hmono hD hG h1 As δs h0s
    hmonos hΛ hcf hH hκ₀
  -- the bump of the parameter
  have hUo' : IsOpen ((p1nf4Enc (Pa := Pa)) '' B) :=
    (p1nf4Enc (Pa := Pa)).toHomeomorph.isOpenMap B hBo
  obtain ⟨ρ, hρ, hρs, hρ1⟩ := p1ng1_exists_bump hUo' (mem_image_of_mem _ hB₀)
  have hρΛ : tsupport ρ ⊆ p1nf4LamU Λ := fun l hl => by
    obtain ⟨κ, hκ, rfl⟩ := hρs hl
    change (p1nf4Enc (Pa := Pa)).symm (p1nf4Enc (Pa := Pa) κ) ∈ Λ
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hBΛ hκ
  set g := p1nf4Coef (N := fun κ y => p1nf4Mu cf κ y) As hNf hg hρ hρΛ hm
  have hd := isScDomain_famDom (X := EU) hBo
  have hSX : IsScSmooth (famDom EU B) (fun q => p1nsSB GB δs h0s hmonos g 0 (X q)) :=
    IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_p1nsSB GB δs h0s hmonos g isOpen_univ)
      hXs (mapsTo_univ _ _)
  obtain ⟨hVo, hVs⟩ := p1nf4_moved_comp_on hA δ h0 hmono hD hBo hSX hUo hκc hκs hσs
  set V₀ : Set (S 0) := {s | s ∈ U ∧ κf s ∈ B} with hV₀
  have hWs := isScSmooth_p1nnMain hA δ h0 hmono As δs h0s hmonos χ hχ hVo hVs
  -- the open conditions at `s₀`
  have hκat : ContinuousAt κf s₀ := hκc.continuousAt (hUo.mem_nhds hs₀)
  have hσat : ContinuousAt σ s₀ := hσc.continuousAt (hUo.mem_nhds hs₀)
  have hι : ContinuousAt (fun s : S 0 =>
      ((κf s, σ s) : ((ScBanach.const Pa).prod EU) 0)) s₀ := hκat.prodMk hσat
  have e1 : ∀ᶠ s in 𝓝 s₀, ∀ y : S2, 2 * m ≤ p1nf4IP cf gf (κf s, y,
      p1nf4Aq hA δ h0 hmono hD cf (κf s, σ s) y,
      p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) (κf s, σ s) y) :=
    hι.eventually (p1ng1_near_base hA δ h0 hmono hD hH hH4 hcf hg.continuous hBo hBΛ
      ((hXs 0).continuousOn_base) (fun q hq => (hXr q hq).2)
      (q₁ := ((κf s₀, σ s₀) : ((ScBanach.const Pa).prod EU) 0)) hB₀ hm hmar)
  have e2 : ∀ᶠ s in 𝓝 s₀, ρ (p1nf4Enc (κf s)) = 1 :=
    ((p1nf4Enc (Pa := Pa)).continuous.continuousAt.comp hκat).eventually hρ1
  have e3 : ∀ᶠ s in 𝓝 s₀, s ∈ V₀ := hVo.mem_nhds ⟨hs₀, hB₀⟩
  obtain ⟨V, hVsub, hVo', hs₀V⟩ := _root_.mem_nhds_iff.1 ((e1.and (e2.and e3)))
  refine ⟨V, hVo', hs₀V, fun s hs => (hVsub hs).2.2.1, _,
    IsScSmooth.of_subset (p1nsi_isScDomain hVo') (fun s hs => (hVsub hs).2.2) hWs,
    fun s hs => ?_⟩
  obtain ⟨hmar', hρ1', -, hsB⟩ := hVsub hs
  refine ⟨hBΛ hsB, hmar', fun η' hη' => ?_⟩
  obtain ⟨hXl, hX1, hX2⟩ := hXr (κf s, σ s) hsB
  have hK := fun y => norm_p1ng1KE_act hA δ h0 hmono hD (cf := cf) hH hH4 (κf s, σ s) y
  have t1 : ((κf s, σ s) : ((ScBanach.const Pa).prod EU) 0).1 = κf s := rfl
  have t2 : ∀ y, p1nf4Mu cf ((κf s, σ s) : ((ScBanach.const Pa).prod EU) 0).1 y =
      p1nf4Mu cf (κf s) y := fun y => by rw [t1]
  have hY := p1nf4_SB_isRep (N := fun κ y => p1nf4Mu cf κ y) (κ := κf s)
    (Af := p1nf4Aq hA δ h0 hmono hD cf (κf s, σ s))
    (Zf := p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) (κf s, σ s))
    (X := X (κf s, σ s)) GB hNf hg hρ hρΛ hm hXl hX1 hX2 hρ1'
    (fun y => by rw [← t2 y]; exact hK y) hmar'
  have hR := p1nnMain_isRep hA δ h0 hmono As δs h0s hmonos χ hχ h1 hχ1 hY
  have e : p1nseF0 (fun y => χ y • η' y) = p1nseF0 (fun y => χ y • p1NLocInv y
      (gf (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s, σ s) y)))) := by
    refine congrArg p1nseF0 (funext fun y => ?_)
    by_cases h : χ y = 0
    · rw [h, zero_smul, zero_smul]
    · obtain ⟨hy, he⟩ := hη' y h
      rw [he, p1ng1KE_act hA δ h0 hmono hD hH (κf s, σ s) hy, retr_coe]
  rw [e]
  exact hR

end Main

/-! ## 5. Witness -/

/-- **Witness**: for `p(κ) = (e₀, e₁, e₂)`, `g = id` and the zero section, the margin hypothesis of
`p1ng1_main` holds with `m = 1/4`, for every `H`; the cut-off `p1nnChiW` satisfies the hypotheses
on `χ` with `H = p1nnH1`. -/
theorem p1ng1_main_witness {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hD : P1NDense hA δ h0 hmono) (H : ℝ) {cf : Pa → p1Conf3} {κ : Pa} (hc : cf κ = p1Std) :
    (∀ y : S2, 4 * (1 / 4 : ℝ) ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((id (retr (p1ng1Kq hA δ h0 hmono hD cf H
        ((κ, 0) : ((ScBanach.const Pa).prod (p1NEuSc hA δ h0 hmono hD)) 0) y)) : S2) : E3)) ∧
      (4 / 5 : ℝ) ≤ p1nnH1 ∧ p1nnH1 < 1 ∧ (∀ᶠ y in 𝓝 (pt 2), p1nnChiW y = 0) ∧
      (∀ y, p1nsHt y < 19 / 20 → p1nnChiW y = 1) ∧
      ∀ y, p1nnChiW y ≠ 0 → p1nsHt (p1nf4Mu cf κ y) ≤ p1nnH1 := by
  obtain ⟨h1, h2, h3⟩ := p1nf4_chiW_witness hc
  refine ⟨fun y => ?_, p1nn_four_fifths_lt_h1.le, p1nnH1_lt_one, h1, h2, fun y hy => (h3 y hy).2⟩
  have h := p1nf4_near_witness hc y
  rw [p1ng1Kq, p1nf4Aq_zero, p1nf4Zq_zero]
  exact h

end GWMemoir
