import GWMemoir.P1Ky14
import GWMemoir.P1BunR16

/-!
# The data at a smooth centre with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for the chain of three spheres.

* `p1ky_pre_smooth`: the map of a smooth point over two spheres is smooth if it is smooth near the
  nodal point; `p1ky_smooth_one`, `p1ky_smooth_two`, `p1ky_smooth_mid`: the maps at the two nodes of
  a smooth point of the chain are smooth;
* `p1ky_exists_rad`: the conditions `P1kyRad` hold at the two nodes for all small points;
* `p1kyR0`: a bound of the radii of the charts over `W`;
* **`P1kyCNd`**: the data of the memoir's bundle at a centre `u` with two nodes;
  **`P1kyCNd.amb`**: the coordinate change and the fibre maps; **`p1kyCNd_exists`**: every normalized
  smooth centre has these data.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck GWMemoir.Comp51

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The maps at the two nodes are smooth -/

/-- **The map of a smooth point over two spheres is smooth** if it is smooth near the nodal
point. -/
theorem p1ky_pre_smooth {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) {x : (p1NEuSc hA δ h0 hmono hD) 0}
    (hx : x ∈ (p1NEuSc hA δ h0 hmono hD).smooth)
    (h₁ : ContMDiffAt 𝐈 𝐈 ∞ (fun y => p1bxPre (p1NEta hA δ h0 hmono hD x) (Sum.inl y)) (pt 2))
    (h₂ : ContMDiffAt 𝐈 𝐈 ∞ (fun y => p1bxPre (p1NEta hA δ h0 hmono hD x) (Sum.inr y)) (pt 2)) :
    ContMDiff 𝐈 𝐈 ∞ (p1bxPre (p1NEta hA δ h0 hmono hD x) : twoSpheres.S → S2) := by
  have hs := p1NEta_spec hA δ h0 hmono hD x
  have hv : ∀ n, ∃ w : (blocks (p1NAtlas A hA) δ h0 hmono) n,
      (blocks (p1NAtlas A hA) δ h0 hmono).toBase n w = x.1 := fun n => by
    obtain ⟨w, hw⟩ := (p1NEuSc hA δ h0 hmono hD).mem_smooth_iff.1 hx n
    exact ⟨w.1, (ScBanach.ofSubspace_toBase_coe _ n w).symm.trans (congrArg Subtype.val hw)⟩
  intro z
  by_cases hz : z ∈ twoSpheres.nodalPts
  · rcases twoSpheres_nodal_cases hz with rfl | rfl
    · exact contMDiffAt_inl_iff.2 h₁
    · exact contMDiffAt_inr_iff.2 h₂
  · exact (contMDiff_p1NLocEx _).comp z (p1hi_smooth_sec (p1hi_at_two hA hG)
      (p1hi_cap_two (hA := hA) hG) contMDiff_p1NFold hs.1 hs.2.2.1 hv hz)

/-- The charts of the sphere are onto the plane. -/
lemma p1ky_target (z : S2) : (extChartAt 𝐈 z).target = univ := by
  rw [extChartAt_target, s2_chart_target]; simp

section Nodes

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) {y₀ : (ntEuSc C) 0} (hy : y₀ ∈ (ntEuSc C).smooth)
  (hs : ∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp (p1ccUx y₀) i))

lemma p1ky_near_ht {t : ℝ} (ht : t < 1) : ∀ᶠ y in 𝓝 (pt 2 : S2), t ≤ p1nsHt y := by
  filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually
    (lt_mem_nhds (by rw [p1nsHt_pt2]; exact ht : t < p1nsHt (pt 2)))] with y hy
  exact le_of_lt hy

include hs in
lemma p1ky_flip_smooth (i : Fin (chain3.k + 1)) :
    ContMDiff 𝐈 𝐈 ∞ fun y : S2 => p1ccUx y₀ (NTSph.comp chain3.k i (gwIso_R y)) :=
  (hs i).comp gwIso_R.contMDiff

include hy hs in
/-- The map at the first node is smooth. -/
theorem p1ky_smooth_one : ContMDiff 𝐈 𝐈 ∞
    (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 y₀)) : twoSpheres.S → S2) := by
  refine p1ky_pre_smooth _ _ (p1csA1_glueCharts C) (ScOperator.map_smooth (p1ccOA hσ) hy) ?_ ?_
  · exact ((hs 0) _).congr_of_eventuallyEq (Eventually.of_forall fun y => p1ccUx_OA_inl hσ y₀ y)
  · refine ((hs 1) _).congr_of_eventuallyEq ?_
    filter_upwards [p1ky_near_ht (t := -1 / 2) (by norm_num)] with y hy
    exact p1ccUx_OA_inr hσ y₀ hy

include hy hs in
/-- The map at the second node is smooth. -/
theorem p1ky_smooth_two : ContMDiff 𝐈 𝐈 ∞
    (p1bxPre (p1ccEt2 C (p1ccPB h1 y₀)) : twoSpheres.S → S2) := by
  refine p1ky_pre_smooth _ _ (p1csA2_glueCharts C) (Submodule.add_mem _
    (ScOperator.map_smooth (p1ccOB h1) hy) (p1ccCol_smooth C)) ?_ ?_
  · refine (p1ky_flip_smooth hs 1 _).congr_of_eventuallyEq ?_
    filter_upwards [p1ky_near_ht (t := 399 / 400) (by norm_num)] with y hy
    exact p1ccUx_PB_inl h1 y₀ hy
  · exact ((hs 2) _).congr_of_eventuallyEq (Eventually.of_forall fun y => p1ccUx_PB_inr h1 y₀ y)

/-- The map of `p1bucOC x` on the main sphere, near the nodal point. -/
lemma p1ky_OC_inl {y : S2} (h : 9 / 10 ≤ p1nsHt y) :
    p1bxPre (p1bucEt3 C (p1bucOC h1 0 y₀)) (Sum.inl y) =
      (φp).symm (φp y + ntocEta C y₀ (NTSph.comp chain3.k 2 y)) := by
  have hy : y ∈ (φp).source := p1ns_mem_source_pt2 (by linarith)
  rw [p1bucOC_eta]
  change p1NLoc.ex ⟨y, p1ccTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y
    (ntocEta C y₀ (NTSph.comp chain3.k 2 y))⟩ = _
  rw [p1NLoc_chart hy (p1lCen_eq_pt (by change 1 / 2 ≤ p1nsHt y; linarith)), p1ccTh_one h, one_smul,
    tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩, tangentCoordChange_self hy]

include hs in
lemma p1ky_eta_two : ContMDiff 𝐈 𝐈 ∞ fun y : S2 =>
    (ntocEta C y₀ (NTSph.comp chain3.k 2 y) : E2) := by
  have hT : (φp).target = univ := p1ky_target (pt 2)
  have e : ∀ y : S2, φp (p1ccUx y₀ (NTSph.comp chain3.k 2 y)) =
      ntocEta C y₀ (NTSph.comp chain3.k 2 y) := fun y => by
    rw [p1ccUx_gh _ (by decide), (φp).right_inv (by rw [hT]; trivial)]
  intro y
  have hm : p1ccUx y₀ (NTSph.comp chain3.k 2 y) ∈ (chartAt E2 (pt 2 : S2)).source := by
    rw [p1ccUx_gh _ (by decide), ← extChartAt_source 𝐈]
    exact (φp).map_target (by rw [hT]; trivial)
  exact ((contMDiffAt_extChartAt' hm).comp y ((hs 2) y)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (e y).symm)

include hy hs in
/-- The map at the second node with the two spheres exchanged is smooth. -/
theorem p1ky_smooth_mid : ContMDiff 𝐈 𝐈 ∞
    (p1bxPre (p1bucEt3 C (p1bucOC h1 0 y₀)) : twoSpheres.S → S2) := by
  refine p1ky_pre_smooth _ _ (p1buc3_A3_glue C) (ScOperator.map_smooth (p1bucOC h1) hy) ?_ ?_
  · have h2 : ContMDiffAt 𝐈 𝐈 ∞ (fun y : S2 => φp y + ntocEta C y₀ (NTSph.comp chain3.k 2 y))
        (pt 2) := (contMDiffAt_extChartAt' (mem_chart_source E2 _)).add (p1ky_eta_two hs _)
    have h3 : ContMDiff 𝐈 𝐈 ∞ (φp).symm :=
      contMDiff_extChartAt_symm (X := sphere3) p1ky_target (pt 2)
    refine ((h3 _).comp _ h2).congr_of_eventuallyEq ?_
    filter_upwards [p1ky_near_ht (t := 9 / 10) (by norm_num)] with y hy
    exact p1ky_OC_inl h1 hy
  · refine (p1ky_flip_smooth hs 1 _).congr_of_eventuallyEq ?_
    filter_upwards [p1ky_near_ht (t := -1 / 2) (by norm_num)] with y hy
    exact p1buc9_OC_inr h1 y₀ hy

/-! ## 2. The radii -/

/-- **The conditions `P1kyRad` hold at the two nodes for all small points.** -/
theorem p1ky_exists_rad : ∃ ρ > 0, ∀ y₀ : (ntEuSc C) 0, ‖y₀‖ < ρ →
    P1kyRad (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) (p1ccOA hσ 0 y₀) ∧
    P1kyRad (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) (p1ccPB h1 y₀) ∧
    P1kyRad (p1bucC3 C h1) (p1buc3_A3_std C) (p1bucD3 C) (p1bucOC h1 0 y₀) := by
  obtain ⟨As, hAs, hd⟩ := p1brc14_exists_atlas
  have small : ∀ {Y : ScBanach} (T : ScOperator (ntEuSc C) Y) {t : ℝ}, 0 < t →
      ∃ ρ > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < ρ → ‖T 0 x‖ < t := fun {Y} T {t} ht => by
    have hc : ContinuousAt (fun x : (ntEuSc C) 0 => T 0 x) 0 := (T 0).continuous.continuousAt
    obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.1 hc t ht
    refine ⟨ρ, hρ, fun x hx => ?_⟩
    have h2 := h (x := x) (by rwa [dist_zero_right])
    rwa [map_zero, dist_zero_right] at h2
  obtain ⟨t₁, ht₁, H₁⟩ := p1brc16_rad_N (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)
    (p1csA1_glueCharts C) (p1cc_s0A1 h1) hd
  obtain ⟨r, hr, -, ρ₂, hρ₂, H₂⟩ := p1brc16_rad_C C h1 hσ hd
  obtain ⟨t₃, ht₃, H₃⟩ := p1brc16_rad_N (p1buc3_A3_std C) C.δ C.h0 C.hmono (p1bucD3 C)
    (p1buc3_A3_glue C) (p1buc3_A3_s0 C h1) hd
  obtain ⟨ρ₁, hρ₁, L₁⟩ := small (p1ccOA hσ) ht₁
  obtain ⟨ρ₃, hρ₃, L₃⟩ := small (p1bucOC h1) ht₃
  refine ⟨min ρ₁ (min ρ₂ ρ₃), lt_min hρ₁ (lt_min hρ₂ hρ₃), fun y hy => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨a, b⟩ := H₁ _ (L₁ y (hy.trans_le (min_le_left _ _)))
    exact ⟨b, As, _, hAs, glSmall_pos 8, a⟩
  · obtain ⟨⟨a, b⟩, -⟩ := H₂ y (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨b, As, _, hAs, hr, a⟩
  · obtain ⟨a, b⟩ := H₃ _ (L₃ y (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    exact ⟨b, As, _, hAs, glSmall_pos 8, a⟩

end Nodes

/-! ## 3. The data at a centre -/

section Centre

variable (B : P1hiBase) (X : P1kwG)

/-- **A bound of the radii of the charts over `W`**: the coordinate change and the fibre maps, the
memoir's chart and the conditions at the nodes exist for the charts whose radius is at most this
number. -/
theorem p1ky_exists_R0 : ∃ r₀ > 0,
    (∀ {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
      {ψ₁ ψ₂ ψ₃ : OpenPartialHomeomorph S2 E2}, P1kjCenC L u Θ ψ₁ ψ₂ → ∀ {D : P1hhDat}, D.r ≤ r₀ →
      ∀ {y₀ : (ntEuSc B.CC) 0}, ‖y₀‖ < D.r → y₀ ∈ (ntEuSc B.CC).smooth →
      (∀ z, p1Mob (D.A.c z) (p1ccUx y₀ z) = u z) →
      ∀ {S₁ S₂ S₃ ε₁ ε₂ ε₃ : ℝ} {f₁ f₁' f₂ f₂' f₃ f₃' : E2 × E2 × ℝ → E2 →L[ℝ] E2},
      P1kyNod (p1bucC1 B.CC B.C_h1) (p1csA1_isStdNeck B.CC) (p1ccD1 B.CC) X (p1hhT1 D.A) ψ₁
        (p1ccOA B.C_hσ 0 y₀) S₁ ε₁ f₁ f₁' →
      P1kyNod (p1bucC2 B.CC B.C_h1) (p1csA2_isStdNeck B.CC) (p1ccD2 B.CC) X (p1hhT2 D.A) ψ₂
        (p1ccPB B.C_h1 y₀) S₂ ε₂ f₂ f₂' →
      P1kyNod (p1bucC3 B.CC B.C_h1) (p1buc3_A3_std B.CC) (p1bucD3 B.CC) X (p1kyT3 D.A) ψ₃
        (p1bucOC B.C_h1 0 y₀) S₃ ε₃ f₃ f₃' →
      ∃ (e : ℝ) (he : 0 < e), e ≤ D.r ∧ ∃ Φ x₁ G G' U U',
        P1kyAmb B.CC B.C_hσ B.C_h1 X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ D ε₁ ε₂ e he Φ x₁ G G' U U') ∧
    (∀ y₀ : (ntEuSc B.CC) 0, ‖y₀‖ < r₀ →
      P1kyRad (p1bucC1 B.CC B.C_h1) (p1csA1_isStdNeck B.CC) (p1ccD1 B.CC) (p1ccOA B.C_hσ 0 y₀) ∧
      P1kyRad (p1bucC2 B.CC B.C_h1) (p1csA2_isStdNeck B.CC) (p1ccD2 B.CC) (p1ccPB B.C_h1 y₀) ∧
      P1kyRad (p1bucC3 B.CC B.C_h1) (p1buc3_A3_std B.CC) (p1bucD3 B.CC)
        (p1bucOC B.C_h1 0 y₀)) ∧
    ∀ {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
      {Θ : chain3.X.S → E2 →L[ℝ] E2} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2},
      P1kjCenC L u Θ ψ₁ ψ₂ → ∀ {D : P1hhDat}, D.r ≤ r₀ → ∀ {y₀ : (ntEuSc B.CC) 0}, ‖y₀‖ < D.r →
      (∀ z, p1Mob (D.A.c z) (p1ccUx y₀ z) = u z) →
      ∃ ε > 0, ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ ε → s ≤ ε →
        ∃ (τ : p1kjOC B (D.cut hr hs) → p1kjOC B D) (g : p1kjOC B D → p1kjOC B (D.cut hr hs)),
          (p1kyPT B (D.cut hr hs)).IsScDiffeoOn (p1kyPT B D) τ g univ (τ '' univ) ∧
          ∀ q, (τ q).down.1.1 = q.down.1.1 ∧
            P1kjcSameMap D.A L u Θ ψ₁ ψ₂ q.down.1.1 (p1kjEC B q) (p1ccUx (τ q).down.1.2) := by
  obtain ⟨r₁, hr₁, H₁⟩ := p1ky_exists_amb (X := X) (hσ := B.C_hσ) (h1 := B.C_h1) B.C_hL
    (p1hi_ndtWt : P1ndtWt B.CC.δ 1 Real.pi)
  obtain ⟨r₂, hr₂, H₂⟩ := p1ky_exists_rad B.C_hσ B.C_h1
  obtain ⟨r₃, hr₃, H₃⟩ := p1kjc_two_emb B.C_hσ B.C_h1 B.C_hL
    (p1hi_ndtWt : P1ndtWt B.CC.δ 1 Real.pi)
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), @fun _ _ _ _ _ _ hC _ hD =>
    H₁ hC (hD.trans (min_le_left _ _)), fun y hy => H₂ y (hy.trans_le ((min_le_right _ _).trans
      (min_le_left _ _))), @fun _ _ _ _ _ hC _ hD _ hy hu => ?_⟩
  obtain ⟨ε, hε, H⟩ := H₃ hC (hD.trans ((min_le_right _ _).trans (min_le_right _ _))) hy hu
  refine ⟨ε, hε, fun r s hr hs h h' => ?_⟩
  obtain ⟨τ, g, hd, -, hτ⟩ := H r s hr hs h h'
  exact ⟨τ, g, hd, hτ⟩

/-- **The bound of the radii of the charts over `W`** of `GWMemoir.p1ky_exists_R0`. -/
def p1kyR0 : ℝ := (p1ky_exists_R0 B X).choose

theorem p1kyR0_pos : 0 < p1kyR0 B X := (p1ky_exists_R0 B X).choose_spec.1

/-- **The data of the memoir's bundle at a centre with two nodes**: `u = M_{A(z)} W_{y₀}(z)` lies in
the chart `D` over `W`, whose radius is at most `p1kyR0`, and `S₁`, `S₂` are heights above which `u`
lies in the charts `ψ₁`, `ψ₂` at the two nodal values. -/
structure P1kyCNd (u : chain3.X.S → S2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2)
    (y₀ : (ntEuSc B.CC) 0) (S₁ S₂ : ℝ) (D : P1hhDat) : Prop where
  small : D.r ≤ p1kyR0 B X
  ball : ‖y₀‖ < D.r
  eq : ∀ z, p1Mob (D.A.c z) (p1ccUx y₀ z) = u z
  st₁ : ∃ ε f f', P1kwSt (p1bucC1 B.CC B.C_h1) (p1csA1_isStdNeck B.CC) (p1ccD1 B.CC) X (p1hhT1 D.A)
    ψ₁ (p1ccOA B.C_hσ 0 y₀) S₁ ε f f'
  st₂ : ∃ ε f f', P1kwSt (p1bucC2 B.CC B.C_h1) (p1csA2_isStdNeck B.CC) (p1ccD2 B.CC) X (p1hhT2 D.A)
    ψ₂ (p1ccPB B.C_h1 y₀) S₂ ε f f'

variable {B X} {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {y₀ : (ntEuSc B.CC) 0} {S₁ S₂ : ℝ} {D : P1hhDat}

/-- **The coordinate change and the fibre maps at a centre with the data `P1kyCNd`.** -/
theorem P1kyCNd.amb (N : P1kyCNd B X u ψ₁ ψ₂ y₀ S₁ S₂ D) (hC : P1kjCenC L u Θ ψ₁ ψ₂) :
    ∃ ε₁ ε₂ f₁ f₁' f₂ f₂',
      P1kwSt (p1bucC1 B.CC B.C_h1) (p1csA1_isStdNeck B.CC) (p1ccD1 B.CC) X (p1hhT1 D.A)
        ψ₁ (p1ccOA B.C_hσ 0 y₀) S₁ ε₁ f₁ f₁' ∧
      P1kwSt (p1bucC2 B.CC B.C_h1) (p1csA2_isStdNeck B.CC) (p1ccD2 B.CC) X (p1hhT2 D.A)
        ψ₂ (p1ccPB B.C_h1 y₀) S₂ ε₂ f₂ f₂' ∧
      ∃ (e : ℝ) (he : 0 < e), e ≤ D.r ∧ ∃ Φ x₁ G G' U U',
        P1kyAmb B.CC B.C_hσ B.C_h1 X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ D ε₁ ε₂ e he Φ x₁ G G' U U' := by
  obtain ⟨-, H, HR, -⟩ := (p1ky_exists_R0 B X).choose_spec
  obtain ⟨ε₁, f₁, f₁', D₁⟩ := N.st₁
  obtain ⟨ε₂, f₂, f₂', D₂⟩ := N.st₂
  obtain ⟨R₁, R₂, R₃⟩ := HR y₀ (N.ball.trans_le N.small)
  have hs := fun i => p1kjc_y0_smooth hC.smooth D.A N.eq i
  have hy := p1ky_y0_mem hs
  have s₃ := p1ky_smooth_mid B.C_h1 hy hs
  obtain ⟨S₃, ε₃, f₃, f₃', D₃⟩ := p1kw_exists_st (C := p1bucC3 B.CC B.C_h1)
    («hA» := p1buc3_A3_std B.CC) («hD» := p1bucD3 B.CC) (X := X) (T := p1kyT3 D.A)
    (ψ := chartAt E2 (p1kwU (p1bucC3 B.CC B.C_h1) (p1buc3_A3_std B.CC) (p1bucD3 B.CC) (p1kyT3 D.A)
      (p1bucOC B.C_h1 0 y₀) (Sum.inl (pt 2)))) (y₀ := p1bucOC B.C_h1 0 y₀)
    (p1buc3_A3_s0 B.CC B.C_h1) (IsManifold.chart_mem_maximalAtlas _) s₃
    ⟨mem_chart_source E2 _, p1ngA_chart_self _⟩
  exact ⟨ε₁, ε₂, f₁, f₁', f₂, f₂', D₁, D₂, H hC N.small N.ball hy N.eq
    ⟨D₁, p1ky_smooth_one B.C_hσ hy hs, R₁⟩ ⟨D₂, p1ky_smooth_two B.C_h1 hy hs, R₂⟩ ⟨D₃, s₃, R₃⟩⟩

variable (B X) in
/-- **Every normalized smooth map on the chain has the data `P1kyCNd`.** -/
theorem p1kyCNd_exists (Q : P1hiExt B) (hC : P1kjCenC L u Θ ψ₁ ψ₂) (hcu : Continuous u) (m : Fin 3)
    {w₀ w₁ : S2} (hu : (⟨u, hcu⟩ : C(chain3.X.S, S2)) ∈ p1hiGoodC (B.CC.δ 0) w₀ w₁) :
    ∃ (D : P1hhDat) (_ : P1hhOK B.CC D) (_ : P1hiCc B D.r) (_ : Q.QC D) (y₀ : (ntEuSc B.CC) 0)
      (S₁ S₂ : ℝ), D.lab = p1cdTau m ∧ P1kyCNd B X u ψ₁ ψ₂ y₀ S₁ S₂ D := by
  obtain ⟨D, h, hc, hD, hq, hl, y₀, hy, he⟩ := p1kjc_exists_D B Q (p1kyR0_pos B X) m hu
  have hs := fun i => p1kjc_y0_smooth hC.smooth D.A he i
  have hm := p1ky_y0_mem hs
  have e₁ : p1kwU (p1bucC1 B.CC B.C_h1) (p1csA1_isStdNeck B.CC) (p1ccD1 B.CC) (p1hhT1 D.A)
      (p1ccOA B.C_hσ 0 y₀) (Sum.inl (pt 2)) = p1cgCmp u 0 (pt 2) :=
    (congrArg (p1Mob (p1hhCmp D.A 0 (pt 2))) (p1ccUx_OA_inl B.C_hσ y₀ (pt 2))).trans (he _)
  have e₂ : p1kwU (p1bucC2 B.CC B.C_h1) (p1csA2_isStdNeck B.CC) (p1ccD2 B.CC) (p1hhT2 D.A)
      (p1ccPB B.C_h1 y₀) (Sum.inl (pt 2)) = p1cgCmp u 2 (pt 2) := by
    have k := congrArg (p1Mob (p1hhCmp D.A 1 (rotS ntFlip (pt 2))))
      (p1ccUx_PB_inl B.C_h1 y₀ (y := pt 2) (by rw [p1nsHt_pt2]; norm_num))
    refine k.trans ?_
    rw [← p1cg_R_eq_flip, gwIso_R_pt2]
    exact (he _).trans hC.node₂
  obtain ⟨S₁, ε₁, f₁, f₁', D₁⟩ := p1kw_exists_st (C := p1bucC1 B.CC B.C_h1)
    («hA» := p1csA1_isStdNeck B.CC) («hD» := p1ccD1 B.CC) (X := X) (T := p1hhT1 D.A) (ψ := ψ₁)
    (y₀ := p1ccOA B.C_hσ 0 y₀) (p1cc_s0A1 B.C_h1) hC.atlas₁ (p1ky_smooth_one B.C_hσ hm hs)
    (by rw [e₁]; exact hC.chart₁)
  obtain ⟨S₂, ε₂, f₂, f₂', D₂⟩ := p1kw_exists_st (C := p1bucC2 B.CC B.C_h1)
    («hA» := p1csA2_isStdNeck B.CC) («hD» := p1ccD2 B.CC) (X := X) (T := p1hhT2 D.A) (ψ := ψ₂)
    (y₀ := p1ccPB B.C_h1 y₀) (p1cc_s0A2 B.C_h1) hC.atlas₂ (p1ky_smooth_two B.C_h1 hm hs)
    (by rw [e₂]; exact hC.chart₂)
  exact ⟨D, h, hc, hq, y₀, S₁, S₂, hl, hD, hy, he, ⟨ε₁, f₁, f₁', D₁⟩, ⟨ε₂, f₂, f₂', D₂⟩⟩

end Centre

end GWMemoir
