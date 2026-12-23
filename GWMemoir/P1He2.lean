import GWMemoir.P1He1
import GWMemoir.P1CCa11

/-!
# The parts of the new section for a target map depending on the parameter and on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and Lemmas 3.14–3.17 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

The statements of `GWMemoir.P1NN92`, `P1MXa9` and `P1CCa11` with the change of the target
`g_{κ,y}` in place of one map `g`:

* `p1heIP`, **`p1he_near_base`**: the margin is an open condition;
* **`p1he_main`**: the main-sphere part;
* **`p1he_moved`**: `ξ ↦ G_{κ,·} ∘ ξ ∘ M_{c(κ)}` between two sc-operators, for the spheres of degree
  `0`; **`p1he_ghost`**: the part on the second sphere of a pair of spheres.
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

/-! ## 1. The margin -/

section IP

variable (cf : Pa → p1Conf3) (gf : Pa → S2 → S2 → S2)

/-- **The margin** `1 + ⟪c(y), g_{κ,y}(N K(μ_κ y, A, Z))⟫` at `(κ, y, A, Z)`. -/
def p1heIP (w : Pa × S2 × E3 × E2) : ℝ :=
  1 + inner ℝ (p1lCen (w.2.1 : E3))
    ((gf w.1 w.2.1 (retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2)) : S2) : E3)

variable {cf gf} {Λ : Set Pa}

/-- **The margin is continuous** at the points of `Λ` with `K ≠ 0`. -/
theorem p1he_continuousAt_IP (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
    (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w))
    {w : Pa × S2 × E3 × E2} (hw : w.1 ∈ Λ)
    (hK : p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2 ≠ 0) :
    ContinuousAt (p1heIP cf gf) w := by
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
  have hrK : ContinuousAt (fun w : Pa × S2 × E3 × E2 => (w.1, w.2.1,
      retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2))) w :=
    continuousAt_fst.prodMk (((continuous_fst.comp continuous_snd).continuousAt).prodMk
      (ContinuousAt.comp (g := retr) (f := fun w : Pa × S2 × E3 × E2 =>
        p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2) hr hKc))
  have hgK : ContinuousAt (fun w : Pa × S2 × E3 × E2 =>
      gf w.1 w.2.1 (retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2))) w :=
    ContinuousAt.comp (g := fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2)
      (f := fun w : Pa × S2 × E3 × E2 => (w.1, w.2.1,
        retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2))) (hg w.1 hw _ _).continuousAt hrK
  have hY : ContinuousAt (fun w : Pa × S2 × E3 × E2 =>
      ((gf w.1 w.2.1 (retr (p1nnKE (p1nf4Mu cf w.1 w.2.1) w.2.2.1 w.2.2.2)) : S2) : E3)) w :=
    continuous_subtype_val.continuousAt.comp hgK
  have hC : ContinuousAt (fun w : Pa × S2 × E3 × E2 => p1lCen ((w.2.1 : S2) : E3)) w :=
    ContinuousAt.comp (g := p1lCen) (f := fun w : Pa × S2 × E3 × E2 => ((w.2.1 : S2) : E3))
      (contDiffAt_p1lCen w.2.1).continuousAt
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousAt
  exact continuousAt_const.add (hC.inner hY)

end IP

section Near

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {cf : Pa → p1Conf3} {gf : Pa → S2 → S2 → S2} {Λ : Set Pa} {H : ℝ}
  {d : ℕ}

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "Aq" => p1nf4Aq hA δ h0 hmono hD cf
local notation "Zq" => p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H)

/-- **The margin near a base point**: for inputs `X` continuous on `{κ ∈ B}` and representing
`A_q`, `ι Z_q`, and a base point `q₁` with `κ₁ ∈ B` and margin `≥ 4m`, the margin is `≥ 2m` for
all `q` near `q₁`. -/
theorem p1he_near_base (hH : H < 1) (hH4 : 4 / 5 ≤ H)
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
    (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w))
    {B : Set Pa} (hBo : IsOpen B) (hBΛ : B ⊆ Λ)
    {X : ((ScBanach.const Pa).prod EU) 0 → (p1nsX d As δs h0s hmonos) 0}
    (hXc : ContinuousOn X (famDom EU B))
    (hXr : ∀ q : ((ScBanach.const Pa).prod EU) 0, q.1 ∈ B →
      IsRep (A := p1nsCst E3 As) (Aq q) (X q).2.1 ∧
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Zq q y)) (X q).2.2.1)
    {q₁ : ((ScBanach.const Pa).prod EU) 0} (hq₁ : q₁.1 ∈ B) {m : ℝ} (hm : 0 < m)
    (hmar₁ : ∀ y : S2, 4 * m ≤ p1heIP cf gf (q₁.1, y, Aq q₁ y, Zq q₁ y)) :
    ∀ᶠ q in 𝓝 q₁, ∀ y : S2, 2 * m ≤ p1heIP cf gf (q.1, y, Aq q y, Zq q y) := by
  have hdo : IsOpen (famDom EU B) := hBo.preimage continuous_fst
  have hq₁d : q₁ ∈ famDom EU B := hq₁
  obtain ⟨hX1₁, hX2₁⟩ := hXr q₁ hq₁
  set f₁ : S2 → Pa × S2 × E3 × E2 := fun y => (q₁.1, y, Aq q₁ y, Zq q₁ y) with hf₁def
  have hA₁c := p1nf4_continuous_Aq hA δ h0 hmono hD (cf := cf) q₁
  have hZ₁c := p1ng1_continuous_Zq hA δ h0 hmono hD (cf := cf) (p1ng1Phi H) q₁
  have hf₁ : Continuous f₁ :=
    continuous_const.prodMk (continuous_id.prodMk (hA₁c.prodMk hZ₁c))
  have hK₁ : IsCompact (range f₁) := isCompact_range hf₁
  have hcK : ∀ k ∈ range f₁, ContinuousAt (p1heIP cf gf) k := by
    rintro _ ⟨y, rfl⟩
    have hn : ‖p1nnKE (p1nf4Mu cf q₁.1 y) (Aq q₁ y) (Zq q₁ y)‖ = 1 :=
      norm_p1ng1KE_act hA δ h0 hmono hD (cf := cf) hH hH4 q₁ y
    have hne : p1nnKE (p1nf4Mu cf q₁.1 y) (Aq q₁ y) (Zq q₁ y) ≠ 0 := by
      intro h0'
      rw [h0', norm_zero] at hn
      exact zero_ne_one hn
    exact p1he_continuousAt_IP hcf hg (hBΛ hq₁) hne
  have hU := hK₁.uniformContinuousAt_of_continuousAt (p1heIP cf gf) hcK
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
  change dist (p1heIP cf gf (f₁ y)) (p1heIP cf gf (q.1, y, Aq q y, Zq q y)) < m at hu
  rw [Real.dist_eq] at hu
  have hlt := (abs_lt.1 hu).2
  change 4 * m ≤ p1heIP cf gf (f₁ y) at h0y
  linarith

end Near

/-! ## 2. The main-sphere part -/

section Main

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (h1B : ∀ j, B.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cf : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) {H : ℝ} (hH : H < 1) (hH4 : 4 / 5 ≤ H)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

include hG h1 h1B As δs h0s hmonos hΛ hcf hH hH4 in
/-- **The main-sphere part of the new section near a base point.**  Let `κ_f : S → Pa` and
`σ : S → E_{u₀}` be continuous and sc-smooth on an open `U ∋ s₀`, `κ_f s₀ ∈ Λ`, with margin
`≥ 4m` at `s₀`.  Then there are an open `V`, `s₀ ∈ V ⊆ U`, and an sc-smooth `W` on `V` into the
blocks of `p1NAtlas` such that for every `s ∈ V`: `κ_f s ∈ Λ`, the margin at `s` is `≥ 2m`, and
`W(s)` represents `χ η'(inl ·) ⊔ 0` for every `η'` with
`η'(inl y) = ex_y⁻¹(g_{κ_f s, y}(ex_{M y} η_{σ s}(inl (M y))))`, `M = M_{p(κ_f s)}`, on the
support of `χ`, where the height of `M y` is `≤ H`. -/
theorem p1he_main {S : ScBanach} (GB : GlueData (p1nsCst E3 As)) {gf : Pa → S2 → S2 → S2}
    (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w)) {m : ℝ} (hm : 0 < m)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσc : ContinuousOn σ U) (hσs : IsScSmooth U σ) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    (hκ₀ : κf s₀ ∈ Λ)
    (hmar : ∀ y : S2, 4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((gf (κf s₀) y (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s₀, σ s₀) y)) : S2) : E3))
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      ∃ W : S 0 → (blocks (p1NAtlas B hB) δ h0 hmono) 0, IsScSmooth V W ∧
        ∀ s ∈ V, κf s ∈ Λ ∧
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (κf s) y (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s, σ s) y)) : S2) : E3)) ∧
          ∀ η' : S2 → E2, (∀ y, χ y ≠ 0 → p1nsHt (p1nf4Mu cf (κf s) y) ≤ H ∧
              η' y = p1NLocInv y (gf (κf s) y (p1NLoc.ex ⟨p1nf4Mu cf (κf s) y,
                p1NEta hA δ h0 hmono hD (σ s) (Sum.inl (p1nf4Mu cf (κf s) y))⟩))) →
            IsRep (A := p1NAtlas B hB) (p1nseF0 (fun y => χ y • η' y)) (W s) := by
  have hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => p1nf4Mu cf q.1 q.2) (κ, y) :=
    fun κ hκ y => contMDiffAt_p1nf4Mu hcf hκ y
  obtain ⟨B', hBo, hB₀, hBΛ, X, hXs, hXr⟩ := p1ng1_exists_inputs hA δ h0 hmono hD hG h1 As δs h0s
    hmonos hΛ hcf hH hκ₀
  -- the bump of the parameter
  have hUo' : IsOpen ((p1nf4Enc (Pa := Pa)) '' B') :=
    (p1nf4Enc (Pa := Pa)).toHomeomorph.isOpenMap B' hBo
  obtain ⟨ρ, hρ, hρs, hρ1⟩ := p1ng1_exists_bump hUo' (mem_image_of_mem _ hB₀)
  have hρΛ : tsupport ρ ⊆ p1nf4LamU Λ := fun l hl => by
    obtain ⟨κ, hκ, rfl⟩ := hρs hl
    change (p1nf4Enc (Pa := Pa)).symm (p1nf4Enc (Pa := Pa) κ) ∈ Λ
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hBΛ hκ
  set g := p1heCoef (N := fun κ y => p1nf4Mu cf κ y) As hNf hg hρ hρΛ hm
  have hd := isScDomain_famDom (X := EU) hBo
  have hSX : IsScSmooth (famDom EU B') (fun q => p1nsSB GB δs h0s hmonos g 0 (X q)) :=
    IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_p1nsSB GB δs h0s hmonos g isOpen_univ)
      hXs (mapsTo_univ _ _)
  obtain ⟨hVo, hVs⟩ := p1nf4_moved_comp_on hA δ h0 hmono hD hBo hSX hUo hκc hκs hσs
  set V₀ : Set (S 0) := {s | s ∈ U ∧ κf s ∈ B'} with hV₀
  have hWs := isScSmooth_p1nnMain hB δ h0 hmono As δs h0s hmonos χ hχ hVo hVs
  -- the open conditions at `s₀`
  have hκat : ContinuousAt κf s₀ := hκc.continuousAt (hUo.mem_nhds hs₀)
  have hσat : ContinuousAt σ s₀ := hσc.continuousAt (hUo.mem_nhds hs₀)
  have hι : ContinuousAt (fun s : S 0 =>
      ((κf s, σ s) : ((ScBanach.const Pa).prod EU) 0)) s₀ := hκat.prodMk hσat
  have e1 : ∀ᶠ s in 𝓝 s₀, ∀ y : S2, 2 * m ≤ p1heIP cf gf (κf s, y,
      p1nf4Aq hA δ h0 hmono hD cf (κf s, σ s) y,
      p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) (κf s, σ s) y) :=
    hι.eventually (p1he_near_base hA δ h0 hmono hD hH hH4 hcf hg hBo hBΛ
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
  have hY := p1he_SB_isRep (N := fun κ y => p1nf4Mu cf κ y) (κ := κf s)
    (Af := p1nf4Aq hA δ h0 hmono hD cf (κf s, σ s))
    (Zf := p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) (κf s, σ s))
    (X := X (κf s, σ s)) GB hNf hg hρ hρΛ hm hXl hX1 hX2 hρ1'
    (fun y => by rw [← t2 y]; exact hK y) hmar'
  have hR := p1nnMain_isRep hB δ h0 hmono As δs h0s hmonos χ hχ h1B hχ1 hY
  have e : p1nseF0 (fun y => χ y • η' y) = p1nseF0 (fun y => χ y • p1NLocInv y
      (gf (κf s) y (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s, σ s) y)))) := by
    refine congrArg p1nseF0 (funext fun y => ?_)
    by_cases h : χ y = 0
    · rw [h, zero_smul, zero_smul]
    · obtain ⟨hy, he⟩ := hη' y h
      rw [he, p1ng1KE_act hA δ h0 hmono hD hH (κf s, σ s) hy, retr_coe]
  rw [e]
  exact hR

end Main

/-! ## 3. The spheres of degree `0` -/

section Moved

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) {Λ : Set Pa} (hΛ : IsOpen Λ) {cg : Pa → p1Conf3}
  (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ)

set_option maxHeartbeats 1600000 in
-- the composition of the sc-operators along the parameters is large
include hΛ hcg in
/-- **`ξ ↦ G_{κ,·} ∘ ξ ∘ M_{c(κ)}` along `s ↦ (κ(s), σ(s))`**, between two sc-operators. -/
theorem p1he_moved {S E₀ Z : ScBanach} (X : ScOperator E₀ (blocks (p1nsCst E2 As) δ h0 hmono))
    (Y : ScOperator (blocks (p1nsCst E2 As) δ h0 hmono) Z) {Gf : Pa → S2 → E2 → E2}
    (hGf : ∀ κ ∈ Λ, ∀ y v, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × E2 => Gf q.1 q.2.1 q.2.2) (κ, y, v))
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → E₀ 0} (hσs : IsScSmooth U σ)
    {s₀ : S 0} (hs₀ : s₀ ∈ U) (hκ₀ : κf s₀ ∈ Λ) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧ ∃ W : S 0 → Z 0, IsScSmooth V W ∧
      ∀ s ∈ V, κf s ∈ Λ ∧ ∃ ρ : (blocks (p1nsCst E2 As) δ h0 hmono) 0, W s = Y 0 ρ ∧
        ∀ ξ : S2 → E2, IsRep (A := p1nsCst E2 As) ξ (X 0 (σ s)) →
          IsRep (A := p1nsCst E2 As)
            (fun y => Gf (κf s) y (ξ (p1nf4Mu cg (κf s) y))) ρ := by
  obtain ⟨B, hBo, hB₀, hBΛ, Uf, hUf, hUr⟩ := p1nf4_exists_muFam hΛ hcg (p1nsCst E3 As) δ h0
    hmono hκ₀
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- the bump of the parameter
  have hUo' : IsOpen ((p1nf4Enc (Pa := Pa)) '' B) :=
    (p1nf4Enc (Pa := Pa)).toHomeomorph.isOpenMap B hBo
  obtain ⟨ρ, hρ, hρs, hρ1⟩ := p1ng1_exists_bump hUo' (mem_image_of_mem _ hB₀)
  have hρΛ : tsupport ρ ⊆ p1nf4LamU Λ := fun l hl => by
    obtain ⟨κ, hκ, rfl⟩ := hρs hl
    change (p1nf4Enc (Pa := Pa)).symm (p1nf4Enc (Pa := Pa) κ) ∈ Λ
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hBΛ hκ
  have hκat : ContinuousAt κf s₀ := hκc.continuousAt (hUo.mem_nhds hs₀)
  have hev : ∀ᶠ s in 𝓝 s₀, ρ (p1nf4Enc (κf s)) = 1 :=
    ((p1nf4Enc (Pa := Pa)).continuous.continuousAt.comp hκat).eventually hρ1
  obtain ⟨N, hN, hNo, hsN⟩ := _root_.mem_nhds_iff.1 hev
  set F : Pa → ScOperator E₀ (blocks (p1nsCst E3 As) δ h0 hmono) := fun κ =>
    (Uf κ).comp ((p1nsJ δ h0 hmono).comp X)
  have hFs : IsScSmooth (famDom E₀ B) (famMap F) := fun n =>
    (Neck.IsScFam.comp hBo (hUf n) (isScFam_const n B _)).isSck hBo
  set V : Set (S 0) := {s | s ∈ U ∧ κf s ∈ B} ∩ N with hV
  have hVo : IsOpen V := (hκc.isOpen_inter_preimage hUo hBo).inter hNo
  have hVd : IsScDomain S V := p1nsi_isScDomain hVo
  set ι : S 0 → ((ScBanach.const Pa).prod E₀) 0 := scPair κf σ with hι
  have hκV : IsScSmooth (F := ScBanach.const Pa) V κf :=
    IsScSmooth.of_subset hVd (fun x hx => hx.1.1) hκs
  have hιs : IsScSmooth V ι := IsScSmooth.scPair hVd hκV
    (IsScSmooth.of_subset hVd (fun x hx => hx.1.1) hσs)
  have hVs : IsScSmooth V fun s => famMap F (ι s) :=
    IsScSmooth.comp hVd (isScDomain_famDom hBo) hFs hιs fun x hx => hx.1.2
  have hlam : IsScSmooth (F := ScBanach.const (Fin (Module.finrank ℝ Pa) → ℝ)) V
      fun s => p1nf4Enc (κf s) := by
    have h1 : IsScSmooth (E := ScBanach.const Pa)
        (F := ScBanach.const (Fin (Module.finrank ℝ Pa) → ℝ)) univ
        (fun κ : Pa => p1nf4Enc κ) :=
      IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
        (p1nf4Enc (Pa := Pa)).contDiff.contDiffOn
    exact h1.comp hVd (isScDomain_univ _) hκV (mapsTo_univ _ _)
  let In : S 0 → (p1nsX (Module.finrank ℝ Pa) As δ h0 hmono) 0 :=
    fun s => (p1nf4Enc (κf s), (0, (famMap F (ι s), 0)))
  have h0s : IsScSmooth (F := blocks (p1nsCst E3 As) δ h0 hmono) V fun _ => 0 :=
    isScSmooth_const_of_mem_smooth hVd (Submodule.zero_mem _)
  have hIn : IsScSmooth (F := p1nsX (Module.finrank ℝ Pa) As δ h0 hmono) V In :=
    hlam.scPair hVd (h0s.scPair hVd (IsScSmooth.scPair hVd hVs h0s))
  set Co := p1heGhCoef As hGf hρ hρΛ with hCo
  have hsb := IsScSmooth.comp hVd (isScDomain_univ _)
    (isScSmooth_p1nsSB GB δ h0 hmono Co isOpen_univ) hIn (mapsTo_univ _ _)
  refine ⟨V, hVo, ⟨⟨hs₀, hB₀⟩, hsN⟩, fun s hs => hs.1.1,
    fun s => Y 0 (p1nsSB GB δ h0 hmono Co 0 (In s)),
    IsScSmooth.comp hVd (isScDomain_univ _) (Y.isScSmooth (isScDomain_univ _)) hsb
      (mapsTo_univ _ _), fun s hs => ⟨hBΛ hs.1.2, _, rfl, fun ξ hξ => ?_⟩⟩
  have hr1 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (ξ (p1nf4Mu cg (κf s) y)))
      (In s).2.2.1 := hUr (κf s) hs.1.2 _ _ (p1nsJ_isRep hξ)
  exact p1he_ghSB_isRep GB δ h0 hmono hGf hρ hρΛ (ξ := fun y => ξ (p1nf4Mu cg (κf s) y))
    (X := In s) rfl hr1 (hN hs.2)

end Moved

section Ghost

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (h1B : ∀ j, B.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU)
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cg : Pa → p1Conf3}
  (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ) {H : ℝ} (hH : H < 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

include hG h1 h1B As hΛ hcg hH in
/-- **The part on the second sphere**: near `s₀` an sc-smooth `W` into the blocks of `p1NAtlas`
representing `0 ⊔ χ η'` for every `η'` with `η'(y) = G_{κ_f s, y}(η_{σ s}(inr (M y)))`,
`M = M_{q(κ_f s)}`, on the support of `χ`, where the height of `M y` is `≤ H`. -/
theorem p1he_ghost {S : ScBanach} {Gf : Pa → S2 → E2 → E2}
    (hGf : ∀ κ ∈ Λ, ∀ y v, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × E2 => Gf q.1 q.2.1 q.2.2) (κ, y, v))
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσs : IsScSmooth U σ) {s₀ : S 0} (hs₀ : s₀ ∈ U) (hκ₀ : κf s₀ ∈ Λ)
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      ∃ W : S 0 → (blocks (p1NAtlas B hB) δ h0 hmono) 0, IsScSmooth V W ∧
        ∀ s ∈ V, κf s ∈ Λ ∧
          ∀ η' : S2 → E2, (∀ y, χ y ≠ 0 → p1nsHt (p1nf4Mu cg (κf s) y) ≤ H ∧
              η' y = Gf (κf s) y
                (p1NEta hA δ h0 hmono hD (σ s) (Sum.inr (p1nf4Mu cg (κf s) y)))) →
            IsRep (A := p1NAtlas B hB) (t4kkExt false (fun y => χ y • η' y)) (W s) := by
  obtain ⟨To, hTo⟩ := t4kk_transOut_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) false (p1ng1Phi H) (p1ng1Phi_near hH)
  obtain ⟨T, hT⟩ := t4kk_transIn_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 B) δ h0 hmono
    (p1nsCst_isStdNeck hB) false χ hχ
  obtain ⟨V, hVo, hsV, hVU, W, hWs, hW⟩ := p1he_moved As δ h0 hmono hΛ hcg
    ((To.comp (p1nsMul2 hA δ h0 hmono p1nn_cutZ_smooth p1nn_cutZ_zero)).comp
      (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp)
    ((p1nseMt hB δ h0 hmono contMDiff_p1nnTh p1nnTh_zero).comp T) hGf hUo hκc hκs hσs hs₀ hκ₀
  refine ⟨V, hVo, hsV, hVU, W, hWs, fun s hs => ?_⟩
  obtain ⟨hk, ρ, hρ, hρr⟩ := hW s hs
  refine ⟨hk, fun η' hη' => ?_⟩
  set η := p1NEta hA δ h0 hmono hD (σ s) with hη
  have hv : IsRep (A := p1NAtlas A hA) η (σ s).1 := (p1NEta_spec hA δ h0 hmono hD (σ s)).2.2.1
  have hr2 := hρr _ (hTo _ _ (p1ns_mul2_isRep hA δ h0 hmono p1nn_cutZ_smooth p1nn_cutZ_zero h1
    p1nn_cutZ_one hv))
  have hr4 := p1nseMt_isRep hB δ h0 hmono contMDiff_p1nnTh p1nnTh_zero h1B p1nnTh_one
    (hT _ _ hr2)
  rw [hρ]
  refine p1ns_isRep_congr ?_ hr4
  funext w
  rcases w with y | y
  · change p1nnTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (0 : E2) = 0
    rw [map_zero, smul_zero]
  · change χ y • Gf (κf s) y (p1ng1Phi H (p1nf4Mu cg (κf s) y) •
        η (Sum.inr (p1nf4Mu cg (κf s) y)) + (1 - p1ng1Phi H (p1nf4Mu cg (κf s) y)) •
        η (Sum.inr (pt 2))) = χ y • η' y
    by_cases hy : χ y = 0
    · rw [hy, zero_smul, zero_smul]
    · obtain ⟨hht, he⟩ := hη' y hy
      rw [he, p1ng1Phi_eq_one hH hht, one_smul, sub_self, zero_smul, add_zero]

end Ghost

end GWMemoir
