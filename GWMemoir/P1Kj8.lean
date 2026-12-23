import GWMemoir.P1Kj6
import GWMemoir.P1Kj7
import GWMemoir.P1Hf6

/-!
# The coordinate change between the memoir's chart and the twisted chart, one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.

* **`p1kj_two_lifts`**: families `G`, `H` of target maps on the two spheres, inverse to each other
  near the maps `W_b` and `W_y`, equal to one map each near the nodal points, with
  `W_y = G(W_b)`, give sc-smooth maps `(a, η) ↦ (a, X(a, η))` and back between the splicing cores,
  inverse to each other, with `W_{X(a, η)} = G(W_{η + b})` over the gluing parameter `a`;
* `P1kjSameMap`, `p1kj_formula`: the map of the twisted chart at `(a, X)` is the memoir's glueing
  `⊕_a exp_u(Θη)` in the chart `ψ` at the nodal value;
* **`p1kj_two_emb`**: the memoir's chart at `u` is an open sc-embedding into the twisted chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The data of a chart with smaller radii. -/
abbrev P1hfDat.cut (D : P1hfDat) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : P1hfDat :=
  { D with r := r, pos := hr, s := s, spos := hs }

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (h1 : ∀ j, A.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SS" => ScBanach.prod (ScBanach.const ℂ) EU
local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "𝐖" => p1kjW hA δ h0 hmono hD
local notation "π𝐬" => p1NProj hA δ h0 hmono hD hG hσ hβ
local notation "𝐎" => p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ

lemma mem_p1kjO {D : P1hfDat} {x : (SS) 0} : x ∈ 𝐎 D ↔
    ‖x.1‖ < saA1 hG ∧ π𝐬 x.1 x.2 = x.2 ∧ ‖x.2‖ < D.r ∧ ‖x.1‖ < D.s := by
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨a, b, c⟩ := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 h
    exact ⟨a, b, c, h'⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨(mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2 ⟨a, b, c⟩, d⟩

omit hA δ h0 hmono hD hG hσ h1 hδ0 hδ hW hβ in
lemma p1kj_pt0_ne : (pt 0 : S2) ≠ -pt 2 := pt_ne_neg 0

/-- A neighbourhood of `(0, 0)` contains a box. -/
lemma p1kj_box {V : Set ((SS) 0)} (hV : IsOpen V) (h : ((0 : ℂ), (0 : EU 0)) ∈ V) :
    ∃ ε > 0, ∀ x : (SS) 0, ‖x.1‖ < ε → ‖x.2‖ < ε → x ∈ V := by
  have hV' : V ∈ 𝓝 (0 : ℂ) ×ˢ 𝓝 (0 : EU 0) := by
    rw [← nhds_prod_eq]; exact hV.mem_nhds h
  obtain ⟨U₁, h1, U₂, h2, hU⟩ := mem_prod_iff.1 hV'
  obtain ⟨e₁, he₁, H1⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨e₂, he₂, H2⟩ := Metric.mem_nhds_iff.1 h2
  exact ⟨min e₁ e₂, lt_min he₁ he₂, fun x hx hx' => hU
    ⟨H1 (mem_ball_zero_iff.2 (hx.trans_le (min_le_left _ _))),
      H2 (mem_ball_zero_iff.2 (hx'.trans_le (min_le_right _ _)))⟩⟩

/-- The section vanishes at `e₀` iff `W_x` fixes `e₀`. -/
lemma p1kj_zero_iff (x : EU 0) : ηA x (Sum.inl (pt 0)) = 0 ↔ 𝐖 x (Sum.inl (pt 0)) = pt 0 := by
  have e : 𝐖 x (Sum.inl (pt 0)) = p1NLoc.ex ⟨pt 0, ηA x (Sum.inl (pt 0))⟩ := rfl
  rw [e]
  refine ⟨fun h => by rw [h]; exact p1NLoc.ex_zero _, fun h => ?_⟩
  have h1 : p1NLocInv (pt 0) (p1NLoc.ex ⟨pt 0, ηA x (Sum.inl (pt 0))⟩) = _ :=
    p1NLocInv_ex (pt 0) (ηA x (Sum.inl (pt 0)))
  have h2 : p1NLocInv (pt 0) (p1NLoc.ex ⟨pt 0, (0 : E2)⟩) = _ := p1NLocInv_ex (pt 0) (0 : E2)
  have h3 : p1NLoc.ex ⟨pt 0, (0 : E2)⟩ = pt 0 := p1NLoc.ex_zero _
  rw [h] at h1
  rw [h3] at h2
  exact h1.symm.trans h2

include hβ in
/-- Away from the neck related maps are related by `Gm`. -/
lemma p1kj_rel_pt0 {Gm Gg : S2 → S2 → S2} {a : ℂ} (ha : ‖a‖ < saA1 hG) {W W' : twoSpheres.S → S2}
    (h : P1kjRel β a Gm Gg W W') : W' (Sum.inl (pt 0)) = Gm (pt 0) (W (Sum.inl (pt 0))) := by
  by_cases e : a = 0
  · exact (h.1 e (pt 0)).1
  · have hm : a ∈ t4kΛ := ⟨e, saA1_half hG ha⟩
    have hy : p1nsHt (pt 0) ≤ 4 / 5 := by rw [p1nsHt_pt0]; norm_num
    have hs : p1heSide β a (pt 0) := by
      refine Or.inr (nodeSec_b_eq_one hβ ?_ ?_)
      · exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (p1ns_chi_ge
          (by exact p1kj_pt0_ne) hy))
      · have hR := Neck.four_lt_glLength hm.1 hm.2
        have he : Real.exp (-Real.pi * Neck.glLength a) ≤ Real.exp (-2 * Real.pi) :=
          Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
        have := p1ns_chi_ge (by exact p1kj_pt0_ne) hy
        linarith [p1ns_exp_lt]
    have k := (h.2 e (pt 0)).1 hs
    rwa [p1ns_gl_far hβ hm _ hy, p1ns_gl_far hβ hm _ hy] at k

section Lifts

variable {Gm Gg Hm Hg : S2 → S2 → S2}
  (hGm : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => Gm p.1 p.2)
  (hGg : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => Gg p.1 p.2)
  {g : S2 → S2} (hgm : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, Gm y w = g w)
  (hgg : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, Gg y w = g w)
  (hHm : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => Hm p.1 p.2)
  (hHg : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => Hg p.1 p.2)
  {h : S2 → S2} (hhm : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, Hm y w = h w)
  (hhg : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, Hg y w = h w)

set_option maxHeartbeats 1600000 in
-- both lifts and both compositions are treated at once
include h1 hδ hW hGm hGg hgm hgg hHm hHg hhm hhg in
/-- **The two lifts, inverse to each other.** -/
theorem p1kj_two_lifts {b y₀ : EU 0} (hb : b ∈ (EU).smooth)
    (hbc : Continuous fun y => incD (p1NFold y) (ηA b y))
    (hyc : Continuous fun y => incD (p1NFold y) (ηA y₀ y)) {r₀ : ℝ}
    (hN : P1hkNeck hA δ h0 hmono hD r₀) (hbr : ‖b‖ < r₀) {D : P1hfDat} (hDr : D.r ≤ r₀)
    (hyr : ‖y₀‖ < D.r) (hrm : ∀ y, 𝐖 y₀ (Sum.inl y) = Gm y (𝐖 b (Sum.inl y)))
    (hrg : ∀ y, 𝐖 y₀ (Sum.inr y) = Gg y (𝐖 b (Sum.inr y))) {ρ : ℝ} (hρ : 0 < ρ)
    (i1 : ∀ y z, dist z (𝐖 b (Sum.inl y)) < ρ → Hm y (Gm y z) = z)
    (i2 : ∀ y z, dist z (𝐖 b (Sum.inr y)) < ρ → Hg y (Gg y z) = z)
    (i3 : ∀ y z, dist z (𝐖 y₀ (Sum.inl y)) < ρ → Gm y (Hm y z) = z)
    (i4 : ∀ y z, dist z (𝐖 y₀ (Sum.inr y)) < ρ → Gg y (Hg y z) = z) :
    ∃ ε > 0, ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ ε → s ≤ ε →
      ∃ (V V' : Set ((SS) 0)) (F G : (SS) 0 → (SS) 0), IsOpen V ∧ IsScSmooth V F ∧ IsOpen V' ∧
        IsScSmooth V' G ∧ 𝐎 (D.cut hr hs) ⊆ V ∧ (∀ x ∈ 𝐎 (D.cut hr hs), F x ∈ 𝐎 D ∧ F x ∈ V') ∧
        (∀ y ∈ V', y ∈ 𝐎 D → G y ∈ 𝐎 (D.cut hr hs)) ∧ (∀ x ∈ 𝐎 (D.cut hr hs), G (F x) = x) ∧
        (∀ y ∈ V', y ∈ 𝐎 D → F (G y) = y) ∧ F ((0 : ℂ), (0 : EU 0)) = ((0 : ℂ), y₀) ∧
        (∀ x ∈ 𝐎 (D.cut hr hs), (F x).1 = x.1 ∧
          P1kjRel β x.1 Gm Gg (𝐖 (x.2 + b)) (𝐖 (F x).2)) ∧
        (ηA y₀ (Sum.inl (pt 0)) = 0 →
          (∀ x ∈ V, ηA x.2 (Sum.inl (pt 0)) = 0 → ηA (F x).2 (Sum.inl (pt 0)) = 0) ∧
          ∀ y ∈ V', ηA y.2 (Sum.inl (pt 0)) = 0 → ηA (G y).2 (Sum.inl (pt 0)) = 0) := by
  have hG1 : Gm (pt 1) (pt 1) = pt 1 := by
    have h := hrm (pt 1)
    rw [p1kjW_pt, p1kjW_pt] at h; exact h.symm
  have hH1 : Hm (pt 1) (pt 1) = pt 1 := by
    have h := i1 (pt 1) (pt 1) (by rw [p1kjW_pt, dist_self]; exact hρ)
    rwa [hG1] at h
  have hrm' : ∀ y, 𝐖 b (Sum.inl y) = Hm y (𝐖 y₀ (Sum.inl y)) := fun y => by
    rw [hrm, i1 y _ (by rw [dist_self]; exact hρ)]
  have hrg' : ∀ y, 𝐖 b (Sum.inr y) = Hg y (𝐖 y₀ (Sum.inr y)) := fun y => by
    rw [hrg, i2 y _ (by rw [dist_self]; exact hρ)]
  have h0s : (0 : EU 0) ∈ (EU).smooth := Submodule.zero_mem _
  obtain ⟨V₁, X₁, hV₁, h01, hX₁, hX₁0, H₁⟩ := p1kj_lift_core hA δ h0 hmono hD hG hσ h1 hδ0 hδ hW hβ
    hGm hGg hgm hgg hG1 hb h0s hN (x₀ := 0) (x₀' := y₀) (by rw [zero_add]; exact hbr) hyr
    (by rw [add_zero]; exact hyr.trans_le hDr) (by rw [add_zero, zero_add]; exact hrm)
    (by rw [add_zero, zero_add]; exact hrg) D.spos
  obtain ⟨V₂, X₂, hV₂, h02, hX₂, hX₂0, H₂⟩ := p1kj_lift_core hA δ h0 hmono hD hG hσ h1 hδ0 hδ hW hβ
    hHm hHg hhm hhg hH1 h0s hb hN (x₀ := y₀) (x₀' := 0)
    (by rw [add_zero]; exact hyr.trans_le hDr) (r' := 1) (by rw [norm_zero]; exact one_pos)
    (by rw [zero_add]; exact hbr) (by rw [add_zero, zero_add]; exact hrm')
    (by rw [add_zero, zero_add]; exact hrg') one_pos
  simp only [add_zero] at H₁ H₂
  set F := scPair (fun s : (SS) 0 => s.1) X₁ with hF
  set G := scPair (fun s : (SS) 0 => s.1) X₂ with hGd
  have hFv : ∀ s, F s = (s.1, X₁ s) := fun _ => rfl
  have hGv : ∀ s, G s = (s.1, X₂ s) := fun _ => rfl
  -- the maps near the centres
  obtain ⟨e₁, he₁, s₁, hs₁, C₁⟩ := p1kj_close (β := β) hβ (p1kjW_cont hA δ h0 hmono hD b)
    (p1kjW_node hA δ h0 hmono hD b) (p1kjW_src hA δ h0 hmono hD b) hρ
  obtain ⟨e₂, he₂, s₂, hs₂, C₂⟩ := p1kj_close (β := β) hβ (p1kjW_cont hA δ h0 hmono hD y₀)
    (p1kjW_node hA δ h0 hmono hD y₀) (p1kjW_src hA δ h0 hmono hD y₀) hρ
  obtain ⟨ra, hra, N₁⟩ := p1kj_W_near hA δ h0 hmono hD hbc he₁
  obtain ⟨rb, hrb, N₂⟩ := p1kj_W_near hA δ h0 hmono hD hyc he₂
  set N : Set ((SS) 0) := {s | ‖s.2 - y₀‖ < rb ∧ ‖s.1‖ < s₂} with hNd
  have hNo : IsOpen N :=
    (isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const)
  have hFc : ContinuousOn F V₁ := hX₁.isSc1.isSc0.continuousOn_base
  have hGc : ContinuousOn G V₂ := hX₂.isSc1.isSc0.continuousOn_base
  have hF0 : F ((0 : ℂ), (0 : EU 0)) = ((0 : ℂ), y₀) := by rw [hFv, hX₁0]
  have hVo : IsOpen (V₁ ∩ F ⁻¹' (V₂ ∩ N)) := hFc.isOpen_inter_preimage hV₁ (hV₂.inter hNo)
  obtain ⟨ε, hε, hbox⟩ := p1kj_box hA δ h0 hmono hD hVo ⟨h01, by
    rw [mem_preimage, hF0]
    exact ⟨h02, by change ‖y₀ - y₀‖ < rb; rw [sub_self, norm_zero]; exact hrb,
      by change ‖(0 : ℂ)‖ < s₂; rw [norm_zero]; exact hs₂⟩⟩
  refine ⟨min ε (min ra s₁), by positivity, fun r s hr hs hre hse => ?_⟩
  have hB : ∀ x : (SS) 0, ‖x.2‖ < r → ‖x.1‖ < s → x ∈ V₁ ∧ F x ∈ V₂ ∧ F x ∈ N ∧
      P1kjClose β (𝐖 b) ρ x.1 (𝐖 (x.2 + b)) := fun x hx hx' => by
    obtain ⟨k1, k2, k3⟩ := hbox x (hx'.trans_le (hse.trans (min_le_left _ _)))
      (hx.trans_le (hre.trans (min_le_left _ _)))
    refine ⟨k1, k2, k3, C₁ _ (hx'.trans_le (hse.trans ((min_le_right _ _).trans
      (min_le_right _ _)))) _ (p1kjW_src hA δ h0 hmono hD _) (N₁ _ (hx.trans_le
        (hre.trans ((min_le_right _ _).trans (min_le_left _ _)))))⟩
  -- the first composition
  have hGF : ∀ x ∈ 𝐎 (D.cut hr hs), G (F x) = x := fun x hx => by
    obtain ⟨m1, m2, m3, m4⟩ := (mem_p1kjO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx
    obtain ⟨k1, k2, -, k4⟩ := hB x m3 m4
    obtain ⟨-, -, -, -, -, a6, a7, -, a9⟩ := H₁ x k1
    obtain ⟨-, -, -, b4, b5, -, -, b8, b9⟩ := H₂ (F x) k2
    have hs := (a9.inv k4 i1 i2).unique b9
    have hp := p1kj_same_proj_eq hA δ h0 hmono hD hG hσ h1 hβ hN m1 a6 b5 a7 b8 hs
    have b4' : π𝐬 x.1 (X₂ (F x)) = X₂ (F x) := b4
    rw [map_add, map_add] at hp
    have hp' := add_right_cancel hp
    rw [m2, b4'] at hp'
    rw [hGv]
    exact Prod.ext rfl hp'.symm
  refine ⟨V₁, (V₂ ∩ G ⁻¹' {x | ‖x.2‖ < r ∧ ‖x.1‖ < s}) ∩ N, F, G, hV₁, hX₁,
    (hGc.isOpen_inter_preimage hV₂ ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const))).inter hNo,
    hX₂.of_subset (p1nsi_isScDomain ((hGc.isOpen_inter_preimage hV₂
      ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const))).inter hNo)) fun x hx => hx.1.1,
    fun x hx => ?_, fun x hx => ?_, fun y hy hyO => ?_, hGF, fun y hy hyO => ?_, hF0,
    fun x hx => ?_, fun hz => ?_⟩
  · obtain ⟨m1, m2, m3, m4⟩ := (mem_p1kjO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx
    exact (hB x m3 m4).1
  · obtain ⟨m1, m2, m3, m4⟩ := (mem_p1kjO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx
    obtain ⟨k1, k2, k3, -⟩ := hB x m3 m4
    obtain ⟨a1, -, a3, a4, -⟩ := H₁ x k1
    refine ⟨(mem_p1kjO hA δ h0 hmono hD hG hσ hδ0 hβ).2 ⟨m1, a4, a3, a1⟩, ⟨k2, ?_⟩, k3⟩
    rw [mem_preimage, hGF x hx]
    exact ⟨m3, m4⟩
  · obtain ⟨m1, -, -, -⟩ := (mem_p1kjO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hyO
    obtain ⟨-, -, -, b4, -⟩ := H₂ y hy.1.1
    exact (mem_p1kjO hA δ h0 hmono hD hG hσ hδ0 hβ).2 ⟨m1, b4, hy.1.2.1, hy.1.2.2⟩
  · obtain ⟨m1, m2, -, -⟩ := (mem_p1kjO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hyO
    obtain ⟨-, -, -, -, -, b6, b7, -, b9⟩ := H₂ y hy.1.1
    obtain ⟨k1, -⟩ := hB (G y) hy.1.2.1 hy.1.2.2
    obtain ⟨-, -, -, a4, a5, -, -, a8, a9⟩ := H₁ (G y) k1
    have hcl : P1kjClose β (𝐖 y₀) ρ y.1 (𝐖 y.2) := by
      have k := C₂ y.1 hy.2.2 (𝐖 (y.2 - y₀ + y₀)) (p1kjW_src hA δ h0 hmono hD _) (N₂ _ hy.2.1)
      rwa [sub_add_cancel] at k
    have hs := (b9.inv hcl i3 i4).unique a9
    have hp := p1kj_same_proj_eq hA δ h0 hmono hD hG hσ h1 hβ hN m1 b6 a5 b7 a8 hs
    have a4' : π𝐬 y.1 (X₁ (G y)) = X₁ (G y) := a4
    rw [m2, a4'] at hp
    rw [hFv]
    exact Prod.ext rfl hp.symm
  · obtain ⟨m1, m2, m3, m4⟩ := (mem_p1kjO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx
    obtain ⟨-, -, -, -, -, -, -, -, a9⟩ := H₁ x (hB x m3 m4).1
    exact ⟨rfl, a9⟩
  · have hz0 := (p1kj_zero_iff hA δ h0 hmono hD y₀).1 hz
    have hadd : ∀ x : EU 0, ηA x (Sum.inl (pt 0)) = 0 →
        𝐖 (x + b) (Sum.inl (pt 0)) = 𝐖 b (Sum.inl (pt 0)) := fun x hx => by
      change p1NLoc.ex ⟨_, ηA (x + b) (Sum.inl (pt 0))⟩ = p1NLoc.ex ⟨_, ηA b (Sum.inl (pt 0))⟩
      rw [p1NEta_add]
      change p1NLoc.ex ⟨_, ηA x (Sum.inl (pt 0)) + ηA b (Sum.inl (pt 0))⟩ = _
      rw [hx, zero_add]
    refine ⟨fun x hx hx0 => ?_, fun y hy hy0 => ?_⟩
    · obtain ⟨-, a2, -, -, -, -, -, -, a9⟩ := H₁ x hx
      refine (p1kj_zero_iff hA δ h0 hmono hD _).2 ?_
      have k := p1kj_rel_pt0 hG hβ a2 a9
      rw [hadd _ hx0, ← hrm, hz0] at k
      exact k
    · obtain ⟨-, a2, -, -, -, -, -, -, a9⟩ := H₂ y hy.1.1
      have k := p1kj_rel_pt0 hG hβ a2 a9
      have e0 := hrm' (pt 0)
      rw [hz0] at e0
      rw [(p1kj_zero_iff hA δ h0 hmono hD _).1 hy0, ← e0] at k
      have k' : ηA (X₂ y + b) (Sum.inl (pt 0)) = ηA b (Sum.inl (pt 0)) := by
        have h1 : p1NLocInv (pt 0) (p1NLoc.ex ⟨pt 0, ηA (X₂ y + b) (Sum.inl (pt 0))⟩) = _ :=
          p1NLocInv_ex (pt 0) (ηA (X₂ y + b) (Sum.inl (pt 0)))
        have h2 : p1NLocInv (pt 0) (p1NLoc.ex ⟨pt 0, ηA b (Sum.inl (pt 0))⟩) = _ :=
          p1NLocInv_ex (pt 0) (ηA b (Sum.inl (pt 0)))
        have k2 : p1NLoc.ex ⟨pt 0, ηA (X₂ y + b) (Sum.inl (pt 0))⟩ =
          p1NLoc.ex ⟨pt 0, ηA b (Sum.inl (pt 0))⟩ := k
        rw [k2] at h1
        exact h1.symm.trans h2
      rw [p1NEta_add] at k'
      exact add_eq_right.1 k'

end Lifts

/-! ## 2. The formula for the memoir's maps -/

/-- The target family of the memoir's map on both spheres. -/
lemma p1kj_M_eq {L : LocalAddition E2 S2} {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2}
    (b x : EU 0) :
    (∀ y, p1kjM L u Θ (ηA x) (Sum.inl y) = p1kjF L id (fun y => u (Sum.inl y))
      (fun y => Θ (Sum.inl y)) (fun y => ηA b (Sum.inl y)) y (𝐖 (x + b) (Sum.inl y))) ∧
    ∀ y, p1kjM L u Θ (ηA x) (Sum.inr y) = p1kjF L (fun _ => pt 2) (fun y => u (Sum.inr y))
      (fun y => Θ (Sum.inr y)) (fun y => ηA b (Sum.inr y)) y (𝐖 (x + b) (Sum.inr y)) := by
  have h : ∀ z, 𝐖 (x + b) z = p1NLoc.ex ⟨p1NFold z, ηA x z + ηA b z⟩ := fun z => by
    change p1NLoc.ex ⟨p1NFold z, ηA (x + b) z⟩ = _
    rw [p1NEta_add]; rfl
  constructor
  · intro y
    exact (p1kjF_ex (b := id) (u := fun y => u (Sum.inl y)) (Θ := fun y => Θ (Sum.inl y))
      (e := fun y => ηA b (Sum.inl y)) y _).symm.trans (congrArg (p1kjF L id _ _ _ y)
        (h (Sum.inl y)).symm)
  · intro y
    exact (p1kjF_ex (b := fun _ => pt 2) (u := fun y => u (Sum.inr y)) (Θ := fun y => Θ (Sum.inr y))
      (e := fun y => ηA b (Sum.inr y)) y _).symm.trans (congrArg (p1kjF L (fun _ => pt 2) _ _ _ y)
        (h (Sum.inr y)).symm)

/-- **The memoir's maps over the coordinate change**: over `a = 0` the map `A · ex(X)` is
`exp_u(Θη)`, over `a ≠ 0` it is the memoir's glueing `⊕_a exp_u(Θη)` in the chart `ψ`. -/
def P1kjSameMap (T : P1hdTw twoSpheres) (β : ℝ → ℝ) (L : LocalAddition E2 S2)
    (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2) (ψ : OpenPartialHomeomorph S2 E2)
    (a : ℂ) (η ζ : Section E2 twoSpheres) : Prop :=
  (a = 0 → p1hfMap0 T ζ = p1kjM L u Θ η) ∧
  (a ≠ 0 → p1hfGl T β a (p1NPre p1NLoc ζ) = p1kjGl ψ β a (p1kjM L u Θ η))

set_option maxHeartbeats 1000000 in
-- the glueing in the two charts and the twist are compared on both sides of the neck
include hβ in
/-- **The formula.** -/
theorem p1kj_formula {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {ψ : OpenPartialHomeomorph S2 E2} (hC : P1kjCen L u Θ ψ)
    (T : P1hdTw twoSpheres) {b : EU 0} {κ : E2}
    (hbc : Continuous fun y => incD (p1NFold y) (ηA b y))
    (cm : P1kjCmp L id (fun y => u (Sum.inl y)) (fun y => Θ (Sum.inl y))
      (fun y => ηA b (Sum.inl y)) {pt 2} (fun _ => ψ) (fun _ => κ))
    (cg : P1kjCmp L (fun _ => pt 2) (fun y => u (Sum.inr y)) (fun y => Θ (Sum.inr y))
        (fun y => ηA b (Sum.inr y)) {pt 2} (fun _ => ψ) (fun _ => κ))
    {Gm Gg : S2 → S2 → S2} {ρ : ℝ} (hρ : 0 < ρ)
    (gm : ∀ y z, dist z (𝐖 b (Sum.inl y)) < ρ → p1Mob (T.c (Sum.inl y)) (Gm y z) =
      p1kjF L id (fun y => u (Sum.inl y)) (fun y => Θ (Sum.inl y)) (fun y => ηA b (Sum.inl y)) y z)
    (gg : ∀ y z, dist z (𝐖 b (Sum.inr y)) < ρ → p1Mob (T.c (Sum.inr y)) (Gg y z) =
      p1kjF L (fun _ => pt 2) (fun y => u (Sum.inr y)) (fun y => Θ (Sum.inr y))
        (fun y => ηA b (Sum.inr y)) y z) :
    ∃ ε > 0, ∀ (a : ℂ) (x x' : EU 0), ‖a‖ < ε → ‖x‖ < ε →
      P1kjRel β a Gm Gg (𝐖 (x + b)) (𝐖 x') → P1kjSameMap T β L u Θ ψ a (ηA x) (ηA x') := by
  have hm := Finset.mem_singleton_self (pt 2 : S2)
  have hWn := p1kjW_node hA δ h0 hmono hD b
  obtain ⟨ρ₁, hρ₁, F₁⟩ := cm.F_near hm
  obtain ⟨ρ₂, hρ₂, F₂⟩ := cg.F_near hm
  have hκ : φ₂ (𝐖 b (Sum.inl (pt 2))) + κ ∈ ψ.target := by
    have h : φ₂ (𝐖 b (Sum.inl (pt 2))) = -κ := cm.c_node hm
    rw [h, neg_add_cancel, ← hC.chart.2]
    exact ψ.map_source hC.chart.1
  obtain ⟨e₁, he₁, s₁, hs₁, K₁⟩ := p1kj_gl_family (β := β) hβ (p1kjW_cont hA δ h0 hmono hD b) hWn
    (p1kjW_src hA δ h0 hmono hD b) hκ (ρ := min ρ₁ ρ₂) (lt_min hρ₁ hρ₂)
    (Fm := p1kjF L id (fun y => u (Sum.inl y)) (fun y => Θ (Sum.inl y)) fun y => ηA b (Sum.inl y))
    (Fg := p1kjF L (fun _ => pt 2) (fun y => u (Sum.inr y)) (fun y => Θ (Sum.inr y))
        fun y => ηA b (Sum.inr y))
    (F₁.mono fun y hy z hz => (hy z (hz.trans_le (min_le_left _ _))).2)
    (F₂.mono fun y hy z hz => (hy z (by
      have h := hz.trans_le (min_le_right _ _)
      rwa [hWn] at h)).2)
  obtain ⟨e₂, he₂, s₂, hs₂, K₂⟩ := p1kj_close (β := β) hβ (p1kjW_cont hA δ h0 hmono hD b) hWn
    (p1kjW_src hA δ h0 hmono hD b) hρ
  obtain ⟨s₃, hs₃, K₃⟩ := p1kj_twist hβ T
  obtain ⟨r, hr, N⟩ := p1kj_W_near hA δ h0 hmono hD hbc (lt_min (lt_min he₁ he₂) hρ)
  refine ⟨min (min s₁ s₂) (min s₃ r), by positivity, fun a x x' ha hx hR => ?_⟩
  have a1 := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have a2 := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have a3 := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have n := N x (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have n1 := fun z => (n z).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have n2 := fun z => (n z).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have n3 := fun z => (n z).trans_le (min_le_right _ _)
  obtain ⟨M₁, M₂⟩ := p1kj_M_eq hA δ h0 hmono hD (L := L) (u := u) (Θ := Θ) b x
  refine ⟨fun e => funext fun z => ?_, fun e => funext fun y => ?_⟩
  · have hz := hR.1 e
    rcases z with y | y
    · rw [M₁, ← gm y _ (n3 _), ← (hz y).1]; rfl
    · rw [M₂, ← gg y _ (n3 _), ← (hz y).2]; rfl
  · obtain ⟨k1, k2⟩ := K₁ a e a1 (𝐖 (x + b)) (p1kjM L u Θ (ηA x)) (p1kjW_src hA δ h0 hmono hD _) n1
      M₁ M₂ y
    obtain ⟨c1, c2⟩ := (K₂ a a2 _ (p1kjW_src hA δ h0 hmono hD _) n2).2 e y
    obtain ⟨t1, t2⟩ := K₃ a e a3 y
    obtain ⟨r1, r2⟩ := hR.2 e y
    by_cases hy : p1heSide β a y
    · rw [k1 hy, ← gm y _ (c1 hy), ← r1 hy, p1hfGl, t1 hy]
    · rw [k2 hy, ← gg _ _ (c2 hy), ← r2 hy, p1hfGl, t2 hy]

set_option maxHeartbeats 1000000 in
-- the families of both components are combined with the two lifts
include hG hσ h1 hδ0 hδ hW hβ in
/-- **The coordinate change between the memoir's chart and the twisted chart**, on open sets of the
sc-Banach space: sc-smooth maps `F`, `G` over the gluing parameter, inverse to each other on the
splicing cores, with `F(0, 0) = (0, y₀)`, such that the maps at `(a, η)` and `F(a, η)` agree.  If
`y₀` vanishes at `e₀`, then `F` and `G` preserve the sections vanishing at `e₀`. -/
theorem p1kj_two_amb {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {ψ : OpenPartialHomeomorph S2 E2} (hC : P1kjCen L u Θ ψ)
    {r₀ : ℝ} (hN : P1hkNeck hA δ h0 hmono hD r₀) {D : P1hfDat} (hDr : D.r ≤ r₀) {y₀ : EU 0}
    (hyr : ‖y₀‖ < D.r) (hu : ∀ z, p1Mob (D.A.c z) (𝐖 y₀ z) = u z) :
    ∃ ε > 0, ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ ε → s ≤ ε →
      ∃ (V V' : Set ((SS) 0)) (F G : (SS) 0 → (SS) 0), IsOpen V ∧ IsScSmooth V F ∧ IsOpen V' ∧
        IsScSmooth V' G ∧ 𝐎 (D.cut hr hs) ⊆ V ∧ (∀ x ∈ 𝐎 (D.cut hr hs), F x ∈ 𝐎 D ∧ F x ∈ V') ∧
        (∀ y ∈ V', y ∈ 𝐎 D → G y ∈ 𝐎 (D.cut hr hs)) ∧ (∀ x ∈ 𝐎 (D.cut hr hs), G (F x) = x) ∧
        (∀ y ∈ V', y ∈ 𝐎 D → F (G y) = y) ∧ F ((0 : ℂ), (0 : EU 0)) = ((0 : ℂ), y₀) ∧
        (∀ x ∈ 𝐎 (D.cut hr hs), (F x).1 = x.1 ∧
          P1kjSameMap D.A β L u Θ ψ x.1 (ηA x.2) (ηA (F x).2)) ∧
        (ηA y₀ (Sum.inl (pt 0)) = 0 →
          (∀ x ∈ V, ηA x.2 (Sum.inl (pt 0)) = 0 → ηA (F x).2 (Sum.inl (pt 0)) = 0) ∧
          ∀ y ∈ V', ηA y.2 (Sum.inl (pt 0)) = 0 → ηA (G y).2 (Sum.inl (pt 0)) = 0) := by
  have hm := Finset.mem_singleton_self (pt 2 : S2)
  have hTc : Continuous D.A.c := D.A.smooth.continuous
  -- the centre `y₀`
  have hus : ContMDiff 𝐈 𝐈 ∞ u := fun z => by
    rcases z with y | y
    · exact (hC.u_main.sumElim hC.u_ghost).congr (fun z => by rcases z with z | z <;> rfl) _
    · exact (hC.u_main.sumElim hC.u_ghost).congr (fun z => by rcases z with z | z <;> rfl) _
  have hys : ContMDiff 𝐈 𝐈 ∞ (𝐖 y₀) := by
    have e : 𝐖 y₀ = fun z => p1Mob (p1hdInv (D.A.c z)) (u z) := funext fun z => by
      rw [← hu z, p1Mob_p1hdInv, p1MobInv_p1Mob]
    rw [e]
    intro z
    exact ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
      (f := fun z => (p1hdInv (D.A.c z), u z)) z (contMDiff_p1Mob _)
      ((p1hdInv_smoothAt (D.A.smooth z)).prodMk (hus z))
  have hyc := (p1kj_smooth_pt hA δ h0 hmono hD hG hδ hys).2
  have hr₀ : 0 < r₀ := D.pos.trans_le hDr
  obtain ⟨b, κ, hb, hbr, hbc, cm, cg⟩ := p1kj_two_base hA δ h0 hmono hD hG hδ hC hr₀
  have hWn := p1kjW_node hA δ h0 hmono hD b
  -- the twist near the nodal points
  obtain ⟨c₀, hc₀⟩ := D.A.const _ (mem_singleton _)
  have t1 := (continuous_inl (X := S2) (Y := S2)).continuousAt.eventually
    (hc₀ (Sum.inl (pt 2)) (Sym2.mem_mk_left _ _))
  have t2 := (continuous_inr (X := S2) (Y := S2)).continuousAt.eventually
    (hc₀ (Sum.inr (pt 2)) (Sym2.mem_mk_right _ _))
  have t1' : D.A.c (Sum.inl (pt 2)) = c₀ := t1.self_of_nhds
  have t2' : D.A.c (Sum.inr (pt 2)) = c₀ := t2.self_of_nhds
  obtain ⟨ε₁, hε₁, M₁⟩ := cm.maps (t := fun y => D.A.c (Sum.inl y)) (D.A.smooth.comp ContMDiff.inl)
    fun p hp => by
      rw [Finset.mem_singleton.1 hp]
      filter_upwards [t1] with y hy using hy.trans t1'.symm
  obtain ⟨ε₂, hε₂, M₂⟩ := cg.maps (t := fun y => D.A.c (Sum.inr y)) (D.A.smooth.comp ContMDiff.inr)
    fun p hp => by
      rw [Finset.mem_singleton.1 hp]
      filter_upwards [t2] with y hy using hy.trans t2'.symm
  have hε' : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  obtain ⟨Gm, Hm, hGm, hHm, ⟨r₁, hr₁, m1, m2⟩, m3⟩ := M₁ _ hε' (min_le_left _ _)
  obtain ⟨Gg, Hg, hGg, hHg, ⟨r₂, hr₂, g1, g2⟩, g3⟩ := M₂ _ hε' (min_le_right _ _)
  have m3 := m3 _ hm
  have g3 := g3 _ hm
  have ecn : p1kjc (fun _ => pt 2) (fun y => ηA b (Sum.inr y)) (pt 2) =
      p1kjc id (fun y => ηA b (Sum.inl y)) (pt 2) := hWn.symm
  have et : D.A.c (Sum.inr (pt 2)) = D.A.c (Sum.inl (pt 2)) := t2'.trans t1'.symm
  rw [ecn, et, ← hC.node] at g3
  have hcm : ∀ y, p1kjc id (fun y => ηA b (Sum.inl y)) y = 𝐖 b (Sum.inl y) := fun _ => rfl
  have hcg : ∀ y, p1kjc (fun _ => pt 2) (fun y => ηA b (Sum.inr y)) y = 𝐖 b (Sum.inr y) :=
    fun _ => rfl
  have hrm : ∀ y, 𝐖 y₀ (Sum.inl y) = Gm y (𝐖 b (Sum.inl y)) := fun y => by
    refine p1Mob_injective (D.A.c (Sum.inl y)) ?_
    have h := (m1 y (𝐖 b (Sum.inl y)) (by rw [hcm, dist_self]; exact hr₁)).1
    exact (hu _).trans ((p1kjF_c y).symm.trans h.symm)
  have hrg : ∀ y, 𝐖 y₀ (Sum.inr y) = Gg y (𝐖 b (Sum.inr y)) := fun y => by
    refine p1Mob_injective (D.A.c (Sum.inr y)) ?_
    have h := (g1 y (𝐖 b (Sum.inr y)) (by rw [hcg, dist_self]; exact hr₂)).1
    exact (hu _).trans ((p1kjF_c y).symm.trans h.symm)
  -- uniform continuity of the twist
  obtain ⟨ρ₀, hρ₀, hU₁⟩ := p1hf_exists_mod D.A (lt_min hr₁ hr₂)
  have hU : ∀ z w, dist w (𝐖 y₀ z) < ρ₀ → dist (p1Mob (D.A.c z) w) (u z) < min r₁ r₂ :=
    fun z w hw => (congrArg (fun q => dist (p1Mob (D.A.c z) w) q < min r₁ r₂) (hu z)).mp
      (hU₁ z w _ hw)
  have hρ : 0 < min ρ₀ (min r₁ r₂) := by positivity
  obtain ⟨ε, hε, HL⟩ := p1kj_two_lifts hA δ h0 hmono hD hG hσ h1 hδ0 hδ hW hβ hGm hGg
    (g := p1kjg ψ κ (D.A.c (Sum.inl (pt 2))) (min ε₁ ε₂)
      (p1kjc id (fun y => ηA b (Sum.inl y)) (pt 2)))
    (m3.mono fun y hy w => (hy w).1) (g3.mono fun y hy w => (hy w).1) hHm hHg
    (h := p1kjgi ψ κ (D.A.c (Sum.inl (pt 2))) (min ε₁ ε₂) (u (Sum.inl (pt 2))))
    (m3.mono fun y hy w => (hy w).2) (g3.mono fun y hy w => (hy w).2) hb hbc hyc hN hbr hDr hyr
    hrm hrg hρ
    (fun y z hz => (m1 y z (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2)
    (fun y z hz => (g1 y z (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2)
    (fun y z hz => m2 y z ((hU _ _ (hz.trans_le (min_le_left _ _))).trans_le (min_le_left _ _)))
    fun y z hz => g2 y z ((hU _ _ (hz.trans_le (min_le_left _ _))).trans_le (min_le_right _ _))
  obtain ⟨ε', hε₀, HF⟩ := p1kj_formula hA δ h0 hmono hD hβ hC D.A hbc cm cg (lt_min hr₁ hr₂)
    (fun y z hz => (m1 y z (hz.trans_le (min_le_left _ _))).1)
    fun y z hz => (g1 y z (hz.trans_le (min_le_right _ _))).1
  refine ⟨min ε ε', lt_min hε hε₀, fun r s hr hs hre hse => ?_⟩
  obtain ⟨V, V', F, G, hV, hF, hV', hG', k1, k2, k3, k4, k5, k6, k7, k8⟩ := HL r s hr hs
    (hre.trans (min_le_left _ _)) (hse.trans (min_le_left _ _))
  refine ⟨V, V', F, G, hV, hF, hV', hG', k1, k2, k3, k4, k5, k6, fun x hx => ?_, k8⟩
  obtain ⟨-, -, n3, n4⟩ := (mem_p1kjO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hx
  obtain ⟨l1, l2⟩ := k7 x hx
  exact ⟨l1, HF _ _ _ (n4.trans_le (hse.trans (min_le_right _ _)))
    (n3.trans_le (hre.trans (min_le_right _ _))) l2⟩

include hG hσ h1 hδ0 hδ hW hβ in
/-- **The memoir's chart is an open sc-embedding into the twisted chart**, one node.  Let `u` be a
smooth centre with frame `Θ`, and `y₀` a point of the twisted chart `D` with `A · ex(y₀) = u`.  For
small radii there is an sc-diffeomorphism `τ` of the domain of the memoir's chart onto an open
subset of the domain of `D`, over the gluing parameter, with `τ(0, 0) = (0, y₀)`, such that the maps
at `(a, η)` and `τ(a, η)` agree. -/
theorem p1kj_two_emb {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {ψ : OpenPartialHomeomorph S2 E2} (hC : P1kjCen L u Θ ψ)
    {r₀ : ℝ} (hN : P1hkNeck hA δ h0 hmono hD r₀) {D : P1hfDat} (hDr : D.r ≤ r₀) {y₀ : EU 0}
    (hyr : ‖y₀‖ < D.r) (hu : ∀ z, p1Mob (D.A.c z) (𝐖 y₀ z) = u z) :
    ∃ ε > 0, ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ ε → s ≤ ε →
      ∃ (τ : p1hfOU hA δ h0 hmono hD hG hσ hδ0 hβ (D.cut hr hs) →
          p1hfOU hA δ h0 hmono hD hG hσ hδ0 hβ D)
        (g : p1hfOU hA δ h0 hmono hD hG hσ hδ0 hβ D →
          p1hfOU hA δ h0 hmono hD hG hσ hδ0 hβ (D.cut hr hs)),
        (p1hfPoly hA δ h0 hmono hD hG hσ hδ0 hβ (D.cut hr hs)).IsScDiffeoOn
          (p1hfPoly hA δ h0 hmono hD hG hσ hδ0 hβ D) τ g univ (τ '' univ) ∧
        (∀ q, q.down.1 = ((0 : ℂ), (0 : EU 0)) → (τ q).down.1 = ((0 : ℂ), y₀)) ∧
        ∀ q, (τ q).down.1.1 = q.down.1.1 ∧
          P1kjSameMap D.A β L u Θ ψ q.down.1.1 (ηA q.down.1.2) (ηA (τ q).down.1.2) := by
  obtain ⟨ε, hε, HL⟩ := p1kj_two_amb hA δ h0 hmono hD hG hσ h1 hδ0 hδ hW hβ hC hN hDr hyr hu
  refine ⟨ε, hε, fun r s hr hs hre hse => ?_⟩
  obtain ⟨V, V', F, G, hV, hF, hV', hG', k1, k2, k3, k4, k5, k6, k7, -⟩ := HL r s hr hs hre hse
  obtain ⟨τ, g, hτ, hd⟩ := p1kj_emb
    (p1hf_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ (D.cut hr hs))
    (p1hfO0 hA δ h0 hmono hD hG hσ hδ0 hβ (D.cut hr hs))
    (p1hf_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ D) (p1hfO0 hA δ h0 hmono hD hG hσ hδ0 hβ D)
    univ_prod_univ univ_prod_univ hV hF hV' hG' k1 k2 k3 k4 k5
  refine ⟨τ, g, hd, fun q hq => by rw [hτ, hq]; exact k6, fun q => ?_⟩
  rw [hτ]
  exact k7 _ q.down.2

end Two

end GWMemoir
