import GWMemoir.P1Kj15

/-!
# The two lifts on the chain, inverse to each other

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and Theorem
3.13, for the chain `A – B – C`.

* `mem_p1kjcO`, `p1kjc_box`: the points `((a₁, a₂), η)` of a chart with two nodes;
* **`p1kjc_two_lifts`**: target maps `G`, `H` on the three spheres, inverse to each other near the
  maps `U_b` and `U_y`, equal to one map near each node, with `U_y = G(U_b)`, give sc-smooth maps
  `(a, η) ↦ (a, X(a, η))` and back between the splicing cores, inverse to each other, with
  `U_{X(a, η)} = G(U_{η + b})` over the two gluing parameters.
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

section Chain

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)
local notation "π𝐜" => fun (a : ℂ × ℂ) => ntProj C hβ (p1ccrPar a)
local notation "𝐎" => p1hhO C hβ

lemma mem_p1kjcO {D : P1hhDat} {x : (ET) 0} : x ∈ 𝐎 D ↔
    ‖x.1‖ < ntSpA1 C ∧ π𝐜 x.1 x.2 = x.2 ∧ ‖x.2‖ < D.r ∧ ‖x.1‖ < min D.s (p1cuRho C) := by
  rw [lt_min_iff]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨a, b, c, d⟩ := (p1cuO_mem_iff C hβ).1 h
    exact ⟨a, b, c, h', d⟩
  · rintro ⟨a, b, c, h', d⟩
    exact ⟨(p1cuO_mem_iff C hβ).2 ⟨a, b, c, d⟩, h'⟩

omit hσ hs1 hL hW hβ in
/-- A neighbourhood of `(0, 0)` contains a box. -/
lemma p1kjc_box {V : Set ((ET) 0)} (hV : IsOpen V) (h : ((0 : ℂ × ℂ), (0 : (ntEuSc C) 0)) ∈ V) :
    ∃ ε > 0, ∀ x : (ET) 0, ‖x.1‖ < ε → ‖x.2‖ < ε → x ∈ V := by
  have hV' : V ∈ 𝓝 (0 : ℂ × ℂ) ×ˢ 𝓝 (0 : (ntEuSc C) 0) := by
    rw [← nhds_prod_eq]; exact hV.mem_nhds h
  obtain ⟨U₁, h1, U₂, h2, hU⟩ := mem_prod_iff.1 hV'
  obtain ⟨e₁, he₁, H1⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨e₂, he₂, H2⟩ := Metric.mem_nhds_iff.1 h2
  exact ⟨min e₁ e₂, lt_min he₁ he₂, fun x hx hx' => hU
    ⟨H1 (mem_ball_zero_iff.2 (hx.trans_le (min_le_left _ _))),
      H2 (mem_ball_zero_iff.2 (hx'.trans_le (min_le_right _ _)))⟩⟩

set_option maxHeartbeats 1600000 in
-- both lifts and both compositions are treated at once
include hσ hs1 hL hW in
/-- **The two lifts on the chain, inverse to each other.** -/
theorem p1kjc_two_lifts : ∃ r₀ > 0, ∀ {g₁ g₂ h₁ h₂ : S2 → S2} {GA GB GC HA HB HC : S2 → S2 → S2},
    P1kjcFam g₁ g₂ GA GB GC → P1kjcFam h₁ h₂ HA HB HC → ∀ {b y₀ : (ntEuSc C) 0},
    b ∈ (ntEuSc C).smooth → (Continuous fun y => incD (ntCentre3.fold y) (ntocEta C b y)) →
    (Continuous fun y => incD (ntCentre3.fold y) (ntocEta C y₀ y)) → ‖b‖ < r₀ →
    ∀ {D : P1hhDat}, D.r ≤ r₀ → ‖y₀‖ < D.r →
    (∀ y, p1cgCmp (p1ccUx y₀) 0 y = GA y (p1cgCmp (p1ccUx b) 0 y)) →
    (∀ y, p1cgCmp (p1ccUx y₀) 1 y = GB y (p1cgCmp (p1ccUx b) 1 y)) →
    (∀ y, p1cgCmp (p1ccUx y₀) 2 y = GC y (p1cgCmp (p1ccUx b) 2 y)) → ∀ {ρ : ℝ}, 0 < ρ →
    (∀ y z, dist z (p1cgCmp (p1ccUx b) 0 y) < ρ → HA y (GA y z) = z) →
    (∀ y z, dist z (p1cgCmp (p1ccUx b) 1 y) < ρ → HB y (GB y z) = z) →
    (∀ y z, dist z (p1cgCmp (p1ccUx b) 2 y) < ρ → HC y (GC y z) = z) →
    (∀ y z, dist z (p1cgCmp (p1ccUx y₀) 0 y) < ρ → GA y (HA y z) = z) →
    (∀ y z, dist z (p1cgCmp (p1ccUx y₀) 1 y) < ρ → GB y (HB y z) = z) →
    (∀ y z, dist z (p1cgCmp (p1ccUx y₀) 2 y) < ρ → GC y (HC y z) = z) →
    ∃ ε > 0, ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ ε → s ≤ ε →
      ∃ (V V' : Set ((ET) 0)) (F G : (ET) 0 → (ET) 0), IsOpen V ∧ IsScSmooth V F ∧ IsOpen V' ∧
        IsScSmooth V' G ∧ 𝐎 (D.cut hr hs) ⊆ V ∧ (∀ x ∈ 𝐎 (D.cut hr hs), F x ∈ 𝐎 D ∧ F x ∈ V') ∧
        (∀ y ∈ V', y ∈ 𝐎 D → G y ∈ 𝐎 (D.cut hr hs)) ∧ (∀ x ∈ 𝐎 (D.cut hr hs), G (F x) = x) ∧
        (∀ y ∈ V', y ∈ 𝐎 D → F (G y) = y) ∧
        F ((0 : ℂ × ℂ), (0 : (ntEuSc C) 0)) = ((0 : ℂ × ℂ), y₀) ∧
        ∀ x ∈ 𝐎 (D.cut hr hs), (F x).1 = x.1 ∧
          P1kjcRel β x.1 GA GB GC (p1ccUx (x.2 + b)) (p1ccUx (F x).2) := by
  obtain ⟨r₀, hr₀, HL⟩ := p1kjc_lift_core hσ hs1 hW hβ
  refine ⟨r₀, hr₀, fun {g₁ g₂ h₁ h₂ GA GB GC HA HB HC} HG HH {b y₀} hb hbc hyc hbr {D} hDr hyr
    rA rB rC {ρ} hρ i1 i2 i3 i4 i5 i6 => ?_⟩
  have rA' : ∀ y, p1cgCmp (p1ccUx b) 0 y = HA y (p1cgCmp (p1ccUx y₀) 0 y) := fun y => by
    rw [rA, i1 y _ (by rw [dist_self]; exact hρ)]
  have rB' : ∀ y, p1cgCmp (p1ccUx b) 1 y = HB y (p1cgCmp (p1ccUx y₀) 1 y) := fun y => by
    rw [rB, i2 y _ (by rw [dist_self]; exact hρ)]
  have rC' : ∀ y, p1cgCmp (p1ccUx b) 2 y = HC y (p1cgCmp (p1ccUx y₀) 2 y) := fun y => by
    rw [rC, i3 y _ (by rw [dist_self]; exact hρ)]
  have h0s : (0 : (ntEuSc C) 0) ∈ (ntEuSc C).smooth := Submodule.zero_mem _
  obtain ⟨V₁, X₁, hV₁, h01, hX₁, hX₁0, H₁⟩ := HL HG hb h0s (x₀ := 0) (x₀' := y₀)
    (by rw [zero_add]; exact hbr) (by rw [add_zero]; exact hyr.trans_le hDr)
    (by rw [add_zero, zero_add]; exact rA) (by rw [add_zero, zero_add]; exact rB)
    (by rw [add_zero, zero_add]; exact rC) (lt_min D.spos (p1cuRho_pos C)) hyr
  obtain ⟨V₂, X₂, hV₂, h02, hX₂, hX₂0, H₂⟩ := HL HH h0s hb (x₀ := y₀) (x₀' := 0)
    (by rw [add_zero]; exact hyr.trans_le hDr) (by rw [zero_add]; exact hbr)
    (by rw [add_zero, zero_add]; exact rA') (by rw [add_zero, zero_add]; exact rB')
    (by rw [add_zero, zero_add]; exact rC') one_pos (r' := 1) (by rw [norm_zero]; exact one_pos)
  simp only [add_zero] at H₁ H₂
  set F : (ET) 0 → (ET) 0 := fun s => (s.1, X₁ s) with hF
  set G : (ET) 0 → (ET) 0 := fun s => (s.1, X₂ s) with hGd
  have hFv : ∀ s, F s = (s.1, X₁ s) := fun _ => rfl
  have hGv : ∀ s, G s = (s.1, X₂ s) := fun _ => rfl
  -- the maps near the centres
  obtain ⟨e₁, he₁, s₁, hs₁, C₁⟩ := p1kjc_close C hβ b hρ
  obtain ⟨e₂, he₂, s₂, hs₂, C₂⟩ := p1kjc_close C hβ y₀ hρ
  obtain ⟨ra, hra, N₁⟩ := p1kjc_near C hL hbc he₁
  obtain ⟨rb, hrb, N₂⟩ := p1kjc_near C hL hyc he₂
  set N : Set ((ET) 0) := {s | ‖s.2 - y₀‖ < rb ∧ ‖s.1‖ < s₂} with hNd
  have hNo : IsOpen N :=
    (isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const)
  have hFc : ContinuousOn F V₁ := (hX₁ 0).continuousOn_base
  have hGc : ContinuousOn G V₂ := (hX₂ 0).continuousOn_base
  have hF0 : F ((0 : ℂ × ℂ), (0 : (ntEuSc C) 0)) = ((0 : ℂ × ℂ), y₀) := by rw [hFv, hX₁0]
  have hVo : IsOpen (V₁ ∩ F ⁻¹' (V₂ ∩ N)) := hFc.isOpen_inter_preimage hV₁ (hV₂.inter hNo)
  obtain ⟨ε, hε, hbox⟩ := p1kjc_box hVo ⟨h01, by
    rw [mem_preimage, hF0]
    exact ⟨h02, by change ‖y₀ - y₀‖ < rb; rw [sub_self, norm_zero]; exact hrb,
      by change ‖(0 : ℂ × ℂ)‖ < s₂; rw [norm_zero]; exact hs₂⟩⟩
  refine ⟨min ε (min ra s₁), by positivity, fun r s hr hs hre hse => ?_⟩
  have hB : ∀ x : (ET) 0, ‖x.2‖ < r → ‖x.1‖ < s → x ∈ V₁ ∧ F x ∈ V₂ ∧ F x ∈ N ∧
      P1kjcClose β (p1ccUx b) ρ x.1 (p1ccUx (x.2 + b)) := fun x hx hx' => by
    obtain ⟨k1, k2, k3⟩ := hbox x (hx'.trans_le (hse.trans (min_le_left _ _)))
      (hx.trans_le (hre.trans (min_le_left _ _)))
    exact ⟨k1, k2, k3, C₁ _ (hx'.trans_le (hse.trans ((min_le_right _ _).trans
      (min_le_right _ _)))) _ (N₁ _ (hx.trans_le
        (hre.trans ((min_le_right _ _).trans (min_le_left _ _)))))⟩
  -- the first composition
  have hGF : ∀ x ∈ 𝐎 (D.cut hr hs), G (F x) = x := fun x hx => by
    obtain ⟨m1, m2, m3, m4⟩ := (mem_p1kjcO hβ).1 hx
    obtain ⟨k1, k2, -, k4⟩ := hB x m3 (m4.trans_le (min_le_left _ _))
    obtain ⟨-, -, -, -, a9⟩ := H₁ x k1
    obtain ⟨-, -, -, b4, b9⟩ := H₂ (F x) k2
    have hs := (a9.inv k4 i1 i2 i3).unique b9
    have hp := p1kjc_same_proj_eq C hs1 hL hβ m1 hs
    have b4' : ntProj C hβ (p1ccrPar x.1) (X₂ (F x)) = X₂ (F x) := b4
    rw [map_add, map_add] at hp
    have hp' := add_right_cancel hp
    have m2' : ntProj C hβ (p1ccrPar x.1) x.2 = x.2 := m2
    rw [m2', b4'] at hp'
    rw [hGv]
    exact Prod.ext rfl hp'.symm
  have hV'o : IsOpen ((V₂ ∩ G ⁻¹' {x | ‖x.2‖ < r ∧ ‖x.1‖ < min s (p1cuRho C)}) ∩ N) :=
    (hGc.isOpen_inter_preimage hV₂ ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const))).inter hNo
  refine ⟨V₁, _, F, G, hV₁, hX₁, hV'o, hX₂.of_subset (p1nsi_isScDomain hV'o) fun x hx => hx.1.1,
    fun x hx => ?_, fun x hx => ?_, fun y hy hyO => ?_, hGF, fun y hy hyO => ?_, hF0,
    fun x hx => ?_⟩
  · obtain ⟨m1, m2, m3, m4⟩ := (mem_p1kjcO hβ).1 hx
    exact (hB x m3 (m4.trans_le (min_le_left _ _))).1
  · obtain ⟨m1, m2, m3, m4⟩ := (mem_p1kjcO hβ).1 hx
    obtain ⟨k1, k2, k3, -⟩ := hB x m3 (m4.trans_le (min_le_left _ _))
    obtain ⟨a1, -, a3, a4, -⟩ := H₁ x k1
    refine ⟨(mem_p1kjcO hβ).2 ⟨m1, a4, a3, a1⟩, ⟨k2, ?_⟩, k3⟩
    rw [mem_preimage, hGF x hx]
    exact ⟨m3, m4⟩
  · obtain ⟨m1, -, -, -⟩ := (mem_p1kjcO hβ).1 hyO
    obtain ⟨-, -, -, b4, -⟩ := H₂ y hy.1.1
    exact (mem_p1kjcO hβ).2 ⟨m1, b4, hy.1.2.1, hy.1.2.2⟩
  · obtain ⟨m1, m2, -, -⟩ := (mem_p1kjcO hβ).1 hyO
    obtain ⟨-, -, -, -, b9⟩ := H₂ y hy.1.1
    obtain ⟨k1, -⟩ := hB (G y) hy.1.2.1 (hy.1.2.2.trans_le (min_le_left _ _))
    obtain ⟨-, -, -, a4, a9⟩ := H₁ (G y) k1
    have hcl : P1kjcClose β (p1ccUx y₀) ρ y.1 (p1ccUx y.2) := by
      have k := C₂ y.1 hy.2.2 (y.2 - y₀ + y₀) (N₂ _ hy.2.1)
      rwa [sub_add_cancel] at k
    have hs := (b9.inv hcl i4 i5 i6).unique a9
    have hp := p1kjc_same_proj_eq C hs1 hL hβ m1 hs
    have a4' : ntProj C hβ (p1ccrPar y.1) (X₁ (G y)) = X₁ (G y) := a4
    have m2' : ntProj C hβ (p1ccrPar y.1) y.2 = y.2 := m2
    rw [m2', a4'] at hp
    rw [hFv]
    exact Prod.ext rfl hp.symm
  · obtain ⟨m1, m2, m3, m4⟩ := (mem_p1kjcO hβ).1 hx
    obtain ⟨-, -, -, -, a9⟩ := H₁ x (hB x m3 (m4.trans_le (min_le_left _ _))).1
    exact ⟨rfl, a9⟩

end Chain

end GWMemoir
