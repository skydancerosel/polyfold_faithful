import GWMemoir.P1CCa16

/-!
# The corner charts near two nodes: the conditions for the two neck steps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` near a stable map on the chain `A – B – C`.

* **`p1cc_exists_adm`**: a radius of the chart below which the sections at the two nodes satisfy the
  conditions of the neck steps;
* `p1cc_band₁`, `p1cc_band₂`: the relations on the bands `σ < s < σ + 1` from those away from the
  nodes; `p1cc_low₁`, `p1cc_low₂`: equality below the bands at the centre;
* **`p1cc_exists_near`**: the bounds of the heights under the domain maps near `a₁ = a₂ = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Adm

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

variable (C) in
/-- The sections near `0` are small on the ghost spheres. -/
lemma p1cc_exists_ghost {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < ρ →
    ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ y, ‖(ntocEta C x (NTSph.comp chain3.k v y) : E2)‖ < ε := by
  obtain ⟨K, hK, hb⟩ := p1prop11_ghost C
  refine ⟨ε / (K + 1), by positivity, fun x hx v hv y => (hb x v hv y).trans_lt ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hx
  nlinarith [norm_nonneg x]

include hσ hs1 in
/-- **The radius below which the sections at the two nodes satisfy the conditions of the neck
steps.** -/
theorem p1cc_exists_adm : ∃ ρ > 0, ∃ (N₁ : Set ((p1ccE1 C) 0)) (N₂ : Set ((p1ccE2 C) 0)),
    IsOpen N₁ ∧ IsOpen N₂ ∧
    (∀ v ∈ N₁, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt1 C v) ζ) ∧
    (∀ v ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt2 C v) ζ ∧
      ∀ z, ‖ζ z‖ ≤ 1 / 4) ∧
    ∀ x : (ntEuSc C) 0, ‖x‖ < ρ → p1ccOA hσ 0 x ∈ N₁ ∧ p1ccPB hs1 x ∈ N₂ ∧
      (∀ y, ‖(ntocEta C x (NTSph.comp chain3.k 1 y) : E2)‖ ≤ 1 / 4) ∧
      ∀ v : (p1ccE1 C) 0,
        (∀ y, p1ccEt1 C v (Sum.inl y) = p1ccEt1 C (p1ccOA hσ 0 x) (Sum.inl y)) →
        (∀ y, ‖(p1ccEt1 C v (Sum.inr y) : E2)‖ ≤ 1 / 4) →
        ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt1 C v) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4 := by
  have h1 := p1cc_s0A1 (C := C) hs1
  have h2 := p1cc_s0A2 (C := C) hs1
  obtain ⟨r₁, hr₁, H₁⟩ := p1ng1_exists_neck (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)
    fun j => (h1 j).ge
  obtain ⟨r₂, hr₂, H₂⟩ := p1cc_neck_near (p1csA2_isStdNeck C) (δ := C.δ) (h0 := C.h0)
    (hmono := C.hmono) (p1ccD2 C) (fun j => (h2 j).ge) (C.hδ 0) (p1ccCol_eta C)
  obtain ⟨r₃, hr₃, H₃⟩ := p1cc_neck_X (p1csA1_isStdNeck C) (δ := C.δ) (h0 := C.h0)
    (hmono := C.hmono) (p1ccD1 C) fun j => (h1 j).ge
  obtain ⟨r₄, hr₄, H₄⟩ := p1cc_exists_ghost C (ε := 1 / 4) (by norm_num)
  have c1 : ContinuousAt (fun x : (ntEuSc C) 0 => ‖p1ccOA hσ 0 x‖) 0 :=
    (p1ccOA hσ 0).continuous.norm.continuousAt
  have c2 : ContinuousAt (fun x : (ntEuSc C) 0 => ‖p1ccOB hs1 0 x‖) 0 :=
    (p1ccOB hs1 0).continuous.norm.continuousAt
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1
    ((c1.eventually (gt_mem_nhds (b := ‖p1ccOA hσ 0 (0 : (ntEuSc C) 0)‖) (a := min r₁ r₃) (by
      rw [map_zero, norm_zero]; exact lt_min hr₁ hr₃))).and
      (c2.eventually (gt_mem_nhds (b := ‖p1ccOB hs1 0 (0 : (ntEuSc C) 0)‖) (a := r₂)
        (by rw [map_zero, norm_zero]; exact hr₂))))
  refine ⟨min ρ r₄, lt_min hρ hr₄, {v | ‖v‖ < r₁}, {v | ‖v - p1ccCol C‖ < r₂},
    isOpen_lt continuous_norm continuous_const,
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const, fun v hv => ?_,
    fun v hv => ?_, fun x hx => ?_⟩
  · obtain ⟨ζ, hζ, -⟩ := H₁ v hv
    exact ⟨ζ, hζ⟩
  · obtain ⟨ζ, hζ, hζ'⟩ := H₂ _ hv
    rw [sub_add_cancel] at hζ
    exact ⟨ζ, hζ, hζ'⟩
  · obtain ⟨b1, b2⟩ := hb (by rw [dist_zero_right]; exact hx.trans_le (min_le_left _ _))
    refine ⟨b1.trans_le (min_le_left _ _), ?_,
      fun y => (H₄ x (hx.trans_le (min_le_right _ _)) 1 (by decide) y).le, fun v hl hr =>
        H₃ (p1ccOA hσ 0 x) v (b1.trans_le (min_le_right _ _)) hl hr⟩
    change ‖p1ccOB hs1 0 x + p1ccCol C - p1ccCol C‖ < r₂
    rw [add_sub_cancel_right]; exact b2

end Adm

/-! ## 2. The bands -/

section Band

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1) {g DA DB DC E : S2 → S2} {τ σ : ℝ} {x T x' : (ntEuSc C) 0}

/-- The relations on the band at the node `A ∼ B`. -/
lemma p1cc_band₁ (F : P1ccFar g DA DB DC τ x T) (h0 : 0 ≤ σ)
    (hτ : p1nsHt (p1ng1Pt (σ + 1) 0) ≤ τ) {X₁ : (p1ccE1 C) 0}
    (sA : ∀ y, p1NPre p1NLoc (p1ccEt1 C X₁) (Sum.inl y) = p1ccUx x (NTSph.comp chain3.k 0 y))
    (sB : ∀ y, -9 / 10 ≤ p1nsHt y →
      p1NPre p1NLoc (p1ccEt1 C X₁) (Sum.inr y) = p1ccUx x (NTSph.comp chain3.k 1 y))
    (htB : ∀ y, |p1nsHt (DB y) - p1nsHt y| < 1 / 1600) :
    P1mxBand g DA DB (p1ccEt1 C X₁) (p1ccEt1 C (p1ccOA hσ 0 T)) σ := by
  intro s hs t
  have h1 : p1nsHt (p1ng1Pt s t) ≤ τ := ((p1ng1_ht_pt_lt t 0).2 hs.2).le.trans hτ
  have h2 := p1cc_ht_pt (h0.trans hs.1.le) t
  have h3 := abs_lt.1 (htB (p1ng1Pt s t))
  refine ⟨?_, ?_⟩
  · rw [p1ccUx_OA_inl, sA]; exact F.A _ h1
  · rw [p1ccUx_OA_inr hσ T (by linarith), sB _ (by linarith)]
    exact F.B _ h1 (by linarith)

/-- The relations on the band at the node `B ∼ C`. -/
lemma p1cc_band₂ (F : P1ccFar g DA DB DC τ x T)
    (h0 : 1599 / 1600 ≤ p1nsHt (p1ng1Pt σ 0)) (hτ : p1nsHt (p1ng1Pt (σ + 1) 0) ≤ τ)
    (hc : ∀ y, E (gwIso_R y) = gwIso_R (DB y))
    (htE : ∀ y, |p1nsHt (E y) - p1nsHt y| < 1 / 1600) :
    P1mxBand g E DC (p1ccEt2 C (p1ccPB hs1 x)) (p1ccEt2 C (p1ccPB hs1 T)) σ := by
  intro s hs t
  have h1 : p1nsHt (p1ng1Pt s t) ≤ τ := ((p1ng1_ht_pt_lt t 0).2 hs.2).le.trans hτ
  have h2 : 1599 / 1600 < p1nsHt (p1ng1Pt s t) := h0.trans_lt ((p1ng1_ht_pt_lt 0 t).2 hs.1)
  have h3 := abs_lt.1 (htE (p1ng1Pt s t))
  refine ⟨?_, ?_⟩
  · rw [p1ccUx_PB_inl hs1 T (by linarith), p1ccUx_PB_inl hs1 x (by linarith),
      F.B _ (by rw [p1nsHt_R]; linarith) (by rw [p1nsHt_R]; linarith),
      ← gwIso_R_R (DB _), ← hc, gwIso_R_R]
  · rw [p1ccUx_PB_inr, p1ccUx_PB_inr]; exact F.C _ h1

/-- Equality below the band at the node `A ∼ B`. -/
lemma p1cc_low₁ (hτ : p1nsHt (p1ng1Pt σ 0) ≤ τ) (h9 : 9 / 10 ≤ τ)
    (hA : ∀ y, p1nsHt y ≤ τ →
      ntocEta C T (NTSph.comp chain3.k 0 y) = ntocEta C x' (NTSph.comp chain3.k 0 y))
    (hB : ∀ y, p1nsHt y ≤ τ → -τ ≤ p1nsHt y →
      ntocEta C T (NTSph.comp chain3.k 1 y) = ntocEta C x' (NTSph.comp chain3.k 1 y)) :
    P1mxLow (p1ccEt1 C (p1ccOA hσ 0 x')) (p1ccEt1 C (p1ccOA hσ 0 T)) σ := by
  intro y hy
  rw [p1ccOA_eta, p1ccOA_eta]
  refine ⟨hA y (hy.le.trans hτ), ?_⟩
  rw [p1ccZA_inr, p1ccZA_inr]
  by_cases h : p1nsHt y ≤ -9 / 10
  · rw [p1csTh1_zero h, zero_smul, zero_smul]
  · rw [hB y (hy.le.trans hτ) (by linarith [not_le.1 h])]

/-- Equality below the band at the node `B ∼ C`. -/
lemma p1cc_low₂ (hτ : p1nsHt (p1ng1Pt σ 0) ≤ τ)
    (hB : ∀ y, p1nsHt y ≤ τ → -τ ≤ p1nsHt y →
      ntocEta C T (NTSph.comp chain3.k 1 y) = ntocEta C x' (NTSph.comp chain3.k 1 y))
    (hC : ∀ y, p1nsHt y ≤ τ →
      ntocEta C T (NTSph.comp chain3.k 2 y) = ntocEta C x' (NTSph.comp chain3.k 2 y)) :
    P1mxLow (p1ccEt2 C (p1ccPB hs1 x')) (p1ccEt2 C (p1ccPB hs1 T)) σ := by
  intro y hy
  rw [p1ccPB_eta, p1ccPB_eta]
  constructor
  · refine congrArg (fun v : E2 => v + p1ccCe (Sum.inl y)) ?_
    rw [p1ccZB_inl, p1ccZB_inl]
    by_cases h : p1nsHt y ≤ 1 / 2
    · rw [p1ccTh_zero h, zero_smul, zero_smul]
    · rw [hB (gwIso_R y) (by rw [p1nsHt_R]; linarith [not_le.1 h])
        (by rw [p1nsHt_R]; linarith [hy.le.trans hτ])]
  · refine congrArg (fun v : E2 => v + p1ccCe (Sum.inr y)) ?_
    rw [p1ccZB_inr, p1ccZB_inr]
    exact hC y (hy.le.trans hτ)

/-- Equality of the values on the ghost spheres gives equality of the sections. -/
lemma p1cc_eta_of_Ux {v : Fin (chain3.k + 1)} {y : S2}
    (h : p1ccUx x (NTSph.comp chain3.k v y) = p1ccUx x' (NTSph.comp chain3.k v y)) :
    ntocEta C x (NTSph.comp chain3.k v y) = ntocEta C x' (NTSph.comp chain3.k v y) :=
  p1ng1_ex_inj (ntCentre3.fold (NTSph.comp chain3.k v y)) h

/-- A point of the chart is determined by its map. -/
lemma p1cc_eq_of_Ux (h : ∀ (v : Fin (chain3.k + 1)) y,
    p1ccUx x (NTSph.comp chain3.k v y) = p1ccUx x' (NTSph.comp chain3.k v y)) : x = x' :=
  p1ci_eta_inj C (funext fun z => by
    obtain ⟨v, y, rfl⟩ := NTSph.exists_comp z
    exact p1cc_eta_of_Ux (h v y))

/-- The section in terms of the map, on the ghost spheres. -/
lemma p1cc_phi_Ux (x : (ntEuSc C) 0) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (y : S2) :
    φp (p1ccUx x (NTSph.comp chain3.k v y)) = ntocEta C x (NTSph.comp chain3.k v y) := by
  rw [p1ccUx_gh x hv]
  exact (φp).right_inv (by rw [S2_target]; exact mem_univ _)

end Band

/-! ## 3. The domain maps near the centre -/

section Near

variable {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  (H : P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N)

include H in
/-- **The heights under `D_B` and `E` near the centre.** -/
theorem p1cc_exists_ht : ∀ᶠ q in 𝓝 ((0 : ℂ), ((0 : ℂ), AB)),
    (∀ y, |p1nsHt (p1Mob (p1ttCg K1 K2 Dm q) y) - p1nsHt y| < 1 / 1600) ∧
    ∀ y, |p1nsHt (p1Mob (p1ttCf L1 L2 Ep (p1ccSw q)) y) - p1nsHt y| < 1 / 1600 := by
  obtain ⟨-, -, cg⟩ := p1tt_families H.co1.k1_smooth H.co1.k2_smooth H.co1.dp_smooth
    H.co1.dm_smooth
  obtain ⟨-, cf, -⟩ := p1tt_families H.co2.k1_smooth H.co2.k2_smooth H.co2.dp_smooth
    H.co2.dm_smooth
  have h1 := p1cc_ht_near cg (H.la1 _ H.mem) (H.base_B H.mem rfl) (ε := 1 / 1600) (by norm_num)
  have h2 := p1cc_ht_near cf (H.la2 _ H.mem) (H.base_B' H.mem rfl) (ε := 1 / 1600) (by norm_num)
  exact h1.and (p1ccSw_contDiff.continuous.continuousAt.eventually h2)

include H in
/-- **The bounds of the heights below `τ` under the domain maps near the centre.** -/
theorem p1cc_exists_near {τ : ℝ} (hτ : τ < 1) : ∃ b : ℝ, ∀ᶠ q in 𝓝 ((0 : ℂ), ((0 : ℂ), AB)),
    ∀ y, p1nsHt y ≤ τ →
      p1nsHt (p1Mob (p1ttCf K1 K2 Dp q) y) < p1nsHt (p1ng1Pt b 0) ∧
      p1nsHt (p1Mob (p1ttCg K1 K2 Dm q) y) < p1nsHt (p1ng1Pt b 0) ∧
      p1nsHt (p1Mob (p1ttCf L1 L2 Ep (p1ccSw q)) y) < p1nsHt (p1ng1Pt b 0) ∧
      p1nsHt (p1Mob (p1ttCg L1 L2 Em (p1ccSw q)) y) < p1nsHt (p1ng1Pt b 0) := by
  obtain ⟨-, cf, cg⟩ := p1tt_families H.co1.k1_smooth H.co1.k2_smooth H.co1.dp_smooth
    H.co1.dm_smooth
  obtain ⟨-, cf', cg'⟩ := p1tt_families H.co2.k1_smooth H.co2.k2_smooth H.co2.dp_smooth
    H.co2.dm_smooth
  set q₀ : ℂ × p1ccPar := ((0 : ℂ), ((0 : ℂ), AB)) with hq₀
  have m1 := H.la1 _ H.mem
  have m2 := H.la2 _ H.mem
  obtain ⟨H₁, h₁, b₁⟩ := p1ng1_exists_height (f := p1Mob (p1ttCf K1 K2 Dp q₀))
    (p1nf4Mu (p1ttCf K1 K2 Dp) q₀).continuous (fun y hy => p1tt_cf_zero_pt2 rfl hy) hτ
  obtain ⟨H₂, h₂, b₂⟩ := p1ng1_exists_height (f := p1Mob (p1ttCg K1 K2 Dm q₀))
    (p1nf4Mu (p1ttCg K1 K2 Dm) q₀).continuous
    (fun y hy => by rwa [H.base_B H.mem rfl] at hy) hτ
  obtain ⟨H₃, h₃, b₃⟩ := p1ng1_exists_height (f := p1Mob (p1ttCf L1 L2 Ep (p1ccSw q₀)))
    (p1nf4Mu (p1ttCf L1 L2 Ep) (p1ccSw q₀)).continuous
    (fun y hy => by rwa [H.base_B' H.mem rfl] at hy) hτ
  obtain ⟨H₄, h₄, b₄⟩ := p1ng1_exists_height (f := p1Mob (p1ttCg L1 L2 Em (p1ccSw q₀)))
    (p1nf4Mu (p1ttCg L1 L2 Em) (p1ccSw q₀)).continuous
    (fun y hy => by
      rwa [H.base_C H.mem (by rw [show q₀.1 = 0 from rfl, sdnl_cZ_zero, zero_mul])] at hy) hτ
  obtain ⟨b, hb⟩ := p1ng1_exists_ht_gt (max_lt (max_lt h₁ h₂) (max_lt h₃ h₄))
  obtain ⟨hb12, hb34⟩ := max_lt_iff.1 hb
  obtain ⟨hb1, hb2⟩ := max_lt_iff.1 hb12
  obtain ⟨hb3, hb4⟩ := max_lt_iff.1 hb34
  have n1 := p1ng1_ht_near cf m1 (H' := τ) b₁
  have n2 := p1ng1_ht_near cg m1 (H' := τ) b₂
  have n3 := p1ccSw_contDiff.continuous.continuousAt.eventually
    (p1ng1_ht_near cf' m2 (H' := τ) b₃)
  have n4 := p1ccSw_contDiff.continuous.continuousAt.eventually
    (p1ng1_ht_near cg' m2 (H' := τ) b₄)
  refine ⟨b, ?_⟩
  filter_upwards [n1, n2, n3, n4] with q c1 c2 c3 c4 y hy
  exact ⟨(c1 y hy).trans hb1, (c2 y hy).trans hb2, (c3 y hy).trans hb3, (c4 y hy).trans hb4⟩

end Near

end GWMemoir
