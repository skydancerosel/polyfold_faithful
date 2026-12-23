import GWMemoir.P1Hd1
import GWMemoir.P1NP312Unif
import GWMemoir.P1Jc3
import GWMemoir.P1Prop25

/-!
# The charts at a twisted nodal centre: the maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12, for two spheres with one node, the main component of degree one and the other
of degree zero.  Let `u₀` be the identity on the main sphere and the constant `e₂` on the ghost
sphere, and `A` a smooth family of Möbius maps on the nodal domain, constant near the node
(`P1hdTw twoSpheres`).  The centre is `y ↦ M_{A(y)}(u₀(y))` and the maps of the chart are

* over `a = 0`: `y ↦ M_{A(y)}(exp_{u₀}(η)(y))` (`p1hfMap0`);
* over `a ≠ 0`: `y ↦ M_{C_a(y)}(⊕_a exp_{u₀}(η) (y))` (`p1hfGl`), read on the sphere model of `S_a`
  through `Ψ_a⁻¹` (`p1hfMapSa`).  Here `C_a` (`p1hfC`) is the family `A` transported to the glued
  sphere: `A` of the main sphere for `|χ(y)|² ≥ |c(a)|`, and `A` of the ghost sphere at the
  partner point `Θ_a(y)`, `χ(Θ_a y) = c(a)/χ(y)`, otherwise.

## Main statements

* `p1hf_isHlocNear`, `p1hf_isClassNear`: the classes `H³_loc` and `(3, δ)` are preserved by a
  smooth family of Möbius maps, constant near the point in the second case;
* `P1hfFlat A ρ`: `A` is constant, with the same value, on the discs `|χ| ≤ ρ` at the two points
  of the node; `p1hf_exists_flat`;
* `p1hfC_main`, `p1hfC_ghost`, `p1hfC_mid`: `C_a` on the three regions, if `e^{-π R(a)} ≤ ρ`;
  **`p1hfC_smooth`**: `C_a` is smooth;
* **`p1hf_reg0`**, **`p1hf_regSa`**: the twisted maps have the regularity of the objects;
* `p1hfMapSa_main`, `p1hfMapSa_ghost`, `p1hfMapSa_sigma`: the values at the marked points and at
  the image of the stabilization point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. A smooth family of Möbius maps keeps the classes -/

section Reg

variable {m : ℕ} {X : NodalSurface m}

/-- **The class `H³_loc` is preserved by a smooth family of Möbius maps.** -/
theorem p1hf_isHlocNear {c : X.S → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c) {w : X.S → S2}
    (hw : Continuous w) {x : X.S} (h : X.IsHlocNear (E := E2) 3 w x) :
    X.IsHlocNear (E := E2) 3 (fun y => p1Mob (c y) (w y)) x := by
  have hcw : Continuous fun y => p1Mob (c y) (w y) := by
    have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        fun y => ((c y, w y) : p1Conf3 × S2)) :=
      contMDiff_p1Mob.continuous.comp (hc.continuous.prodMk hw)
    exact h1
  refine p1jc_isHlocNear_of hcw.continuousAt ?_
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  set ψ := extChartAt 𝓘(ℝ, E2) (w x) with hψ
  set ψ' := extChartAt 𝓘(ℝ, E2) (p1Mob (c x) (w x)) with hψ'
  have hs := p1jc_sobInvHloc hw h
  have hk : SobInvHloc 3 (fun y => κ y) x :=
    p1nz_sobInvHloc_of_smooth (isOpen_extChartAt_source x) (mem_extChartAt_source x) fun y hy =>
      contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hy)
  have hp := p1nz_sobInvHloc_pair hk hs
  -- the smooth map of the pair
  set Q : E2 × E2 → S2 := fun z => p1Mob (c (κ.symm z.1)) (ψ.symm z.2) with hQ
  have hQs : ∀ z : E2 × E2, z.1 ∈ κ.target → ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ Q z := by
    intro z hz
    have hf : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (Prod.fst : E2 × E2 → E2) z :=
      contMDiffAt_iff_contDiffAt.2 contDiffAt_fst
    have hg : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (Prod.snd : E2 × E2 → E2) z :=
      contMDiffAt_iff_contDiffAt.2 contDiffAt_snd
    have h1 : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (fun z : E2 × E2 => κ.symm z.1) z :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z ((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hz)) hf
    have h2 : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (fun z : E2 × E2 => ψ.symm z.2) z :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z ((contMDiffOn_extChartAt_symm (w x)).contMDiffAt
        (by rw [S2_target]; exact univ_mem)) hg
    exact p1hd_mob_smoothAt (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z (hc _) h1) h2
  have hTo : IsOpen (κ.target ×ˢ (univ : Set E2)) :=
    (isOpen_extChartAt_target x).prod isOpen_univ
  have hUo : IsOpen ((κ.target ×ˢ (univ : Set E2)) ∩ Q ⁻¹' ψ'.source) :=
    ContinuousOn.isOpen_inter_preimage (fun z hz => (hQs z hz.1).continuousAt.continuousWithinAt)
      hTo (isOpen_extChartAt_source _)
  have e0 : ∀ y ∈ κ.source, w y ∈ ψ.source → Q (κ y, ψ (w y)) = p1Mob (c y) (w y) :=
    fun y hy hy' => by
      simp only [hQ]
      rw [κ.left_inv hy, ψ.left_inv hy']
  have hx0 : Q (κ x, ψ (w x)) = p1Mob (c x) (w x) :=
    e0 x (mem_extChartAt_source x) (mem_extChartAt_source _)
  have h1 := p1nz_sobInvHloc_smooth_comp hp hUo (T := fun z => ψ' (Q z))
    ⟨⟨mem_extChartAt_target x, mem_univ _⟩, by
      rw [mem_preimage]; rw [hx0]; exact mem_extChartAt_source _⟩
    fun z hz => contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hz.2))
      (hQs z hz.1.1))
  refine p1nz_sobInvHloc_congr h1 ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x,
    hw.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (w x))]
    with y hy hy'
  exact congrArg ψ' (e0 y hy hy')

/-- **The class `(k, δ)` at a nodal point depends only on the map near the point.** -/
theorem p1hf_isClassNear_congr {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {u v : X.S → S2} (hu : Continuous u)
    {x : X.S} (h : X.IsClassNear (E := E2) k δ u x) (he : u =ᶠ[𝓝 x] v) :
    X.IsClassNear (E := E2) k δ v x := by
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := h
  obtain ⟨S, hSo, h0S, hsS, hSt, hSs, hW, h0, hH'⟩ := p1jc_polar_data hu hφ hs hH
  -- far on the neck the two maps agree
  have h0t : (0 : ℂ) ∈ φ.target := hSt h0S
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), u (φ.symm z) = v (φ.symm z) := by
    have hc := φ.continuousAt_symm h0t
    rw [ContinuousAt, h0] at hc
    exact hc.eventually he
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ, ∀ s, s₁ ≤ s → Real.exp (-2 * Real.pi * s) < ε := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-2 * Real.pi * s)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
    exact (eventually_atTop.1 (h1.eventually (gt_mem_nhds hε)))
  set b := max (s₀ + 1) s₁ with hb
  have hb1 : s₀ + 1 ≤ b := le_max_left _ _
  have hb2 : s₁ ≤ b := le_max_right _ _
  have huv : ∀ p : ℝ × ℝ, b ≤ p.1 → u (X.polar φ p) = v (X.polar φ p) := fun p hp => by
    refine hball ?_
    rw [dist_zero_right]
    refine (norm_expPolar p).trans_lt ?_
    exact hs₁ _ (hb2.trans hp)
  have hux : u x = v x := he.self_of_nhds
  refine ⟨φ, hφ, b, fun p hp => ⟨(hs p (by linarith)).1, ?_⟩, fun ℓ => ?_⟩
  · rw [← huv p hp, ← hux]; exact (hs p (by linarith)).2
  · have h1 := (p1nz_recut_full hδ hSo h0S hb1 hsS
      (G := fun z => ℓ (extChartAt 𝓘(ℝ, E2) (u x) (u (φ.symm z)) -
        extChartAt 𝓘(ℝ, E2) (u x) (u (φ.symm 0))))
      (ℓ.continuous.comp_continuousOn (hW.sub continuousOn_const)) (hH' ℓ)).1
    refine memH_congr h1 (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p.1 ≤ b
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
    · have e := huv p (not_le.1 hp).le
      have e' : u (φ.symm (expPolar p)) = v (X.polar φ p) := e
      rw [e', h0, hux]

/-- **The class `(3, δ)` at a nodal point is preserved by a family of Möbius maps which is constant
near the point.** -/
theorem p1hf_isClassNear {δ : ℝ} (hδ : 0 ≤ δ) {c : X.S → p1Conf3} {w : X.S → S2}
    (hw : Continuous w) {x : X.S} (h : X.IsClassNear (E := E2) 3 δ w x) {c₀ : p1Conf3}
    (hc : ∀ᶠ y in 𝓝 x, c y = c₀) :
    X.IsClassNear (E := E2) 3 δ (fun y => p1Mob (c y) (w y)) x := by
  have hs := contMDiff_p1Mob_left c₀
  refine p1hf_isClassNear_congr hδ (hs.continuous.comp hw)
    (p1jc_isClassNear_comp le_rfl hδ hs hw h) ?_
  filter_upwards [hc] with y hy
  rw [hy]; rfl

end Reg

/-! ## 2. Twists which are constant on discs at the node -/

section Flat

/-- **The twist is constant on the discs `|χ| ≤ ρ`** at the two points of the node. -/
structure P1hfFlat (A : P1hdTw twoSpheres) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  main : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ ρ → A.c (Sum.inl y) = A.c (Sum.inl (pt 2))
  ghost : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ ρ → A.c (Sum.inr y) = A.c (Sum.inl (pt 2))

lemma P1hfFlat.mono {A : P1hdTw twoSpheres} {ρ ρ' : ℝ} (h : P1hfFlat A ρ) (h0 : 0 < ρ')
    (hle : ρ' ≤ ρ) : P1hfFlat A ρ' :=
  ⟨h0, fun y hy hρ => h.main y hy (hρ.trans hle), fun y hy hρ => h.ghost y hy (hρ.trans hle)⟩

lemma p1hf_node_mem : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ twoSpheres.nodes := rfl

/-- A neighbourhood of `e₂` contains a disc `|χ| ≤ ρ`. -/
lemma p1hf_exists_disc {U : Set S2} (hU : U ∈ 𝓝 (pt 2 : S2)) :
    ∃ ρ > 0, ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ ρ → y ∈ U := by
  have h2 : (pt 2 : S2) ∈ nodeU_chart.source :=
    (nodeSa_mem_chi_source_iff _).2 (pt_ne_neg 2)
  have e0 : nodeU_chart (pt 2 : S2) = 0 := by rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm]
  have ht : (0 : ℂ) ∈ nodeU_chart.target := e0 ▸ nodeU_chart.map_source h2
  have hc := nodeU_chart.continuousAt_symm ht
  rw [ContinuousAt, nodeSa_chi_symm_zero] at hc
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hc hU)
  refine ⟨ε / 2, half_pos hε, fun y hy h => ?_⟩
  have := hb (mem_ball_zero_iff.2 (lt_of_le_of_lt h (half_lt_self hε)))
  rwa [mem_preimage, nodeSa_chi_symm_chi hy] at this

/-- **Every twist is constant on small discs.** -/
theorem p1hf_exists_flat (A : P1hdTw twoSpheres) : ∃ ρ, P1hfFlat A ρ := by
  obtain ⟨c₀, h0⟩ := A.const _ p1hf_node_mem
  have h1 := h0 _ (Sym2.mem_mk_left _ _)
  have h2 := h0 _ (Sym2.mem_mk_right _ _)
  have e : A.c (Sum.inl (pt 2)) = c₀ := h1.self_of_nhds
  obtain ⟨ρ₁, hρ₁, H1⟩ := p1hf_exists_disc (continuous_inl.continuousAt.eventually h1)
  obtain ⟨ρ₂, hρ₂, H2⟩ := p1hf_exists_disc (continuous_inr.continuousAt.eventually h2)
  exact ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂,
    fun y hy h => (H1 y hy (h.trans (min_le_left _ _))).trans e.symm,
    fun y hy h => (H2 y hy (h.trans (min_le_right _ _))).trans e.symm⟩

end Flat

/-! ## 3. The twist on the glued sphere -/

section Glue

open Classical in
/-- **The twist on the glued sphere**: `A` of the main sphere for `|χ(y)|² ≥ |c(a)|` and at `-e₂`,
`A` of the ghost sphere at the partner point otherwise. -/
def p1hfC (A : P1hdTw twoSpheres) (a : ℂ) (y : S2) : p1Conf3 :=
  if y = -pt 2 ∨ ‖nodeSa_c a‖ ≤ ‖nodeU_chart y‖ ^ 2 then A.c (Sum.inl y)
  else A.c (Sum.inr (p1cgTheta a y))

/-- `|c(a)| ≤ (e^{-π R(a)})²`, strictly. -/
lemma p1hf_norm_c_lt (a : ℂ) : ‖nodeSa_c a‖ < Real.exp (-Real.pi * glLength a) ^ 2 := by
  rw [nodeSa_norm_c, ← Real.exp_nat_mul, Real.exp_lt_exp]
  push_cast
  nlinarith [Real.pi_pos]

/-- `|c(a)|/ρ ≤ e^{-2π(R/2 + 2)}` for `e^{-π R} ≤ ρ`: there the cut-off of the gluing vanishes. -/
lemma p1hf_c_div_le {a : ℂ} {ρ : ℝ} (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ) :
    ‖nodeSa_c a‖ / ρ ≤ Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (Real.exp_pos _) hρ
  rw [div_le_iff₀ hρ0, nodeSa_norm_c]
  calc Real.exp (-2 * Real.pi * (glLength a + 2)) =
      Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) * Real.exp (-Real.pi * glLength a) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hρ (Real.exp_pos _).le

lemma p1hf_c_div_lt {a : ℂ} {ρ : ℝ} (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ) :
    ‖nodeSa_c a‖ / ρ < ρ := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (Real.exp_pos _) hρ
  rw [div_lt_iff₀ hρ0]
  have := p1hf_norm_c_lt a
  have h2 : Real.exp (-Real.pi * glLength a) ^ 2 ≤ ρ ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hρ 2
  nlinarith

variable {A : P1hdTw twoSpheres} {ρ : ℝ} {a : ℂ}

lemma p1hf_theta_ne {y : S2} (h0 : nodeU_chart y ≠ 0) (hy : y ≠ -pt 2) :
    p1cgTheta a y ≠ -pt 2 := by
  rw [p1cgTheta_of a hy h0]; exact nodeSa_chi_symm_ne _

lemma p1hf_norm_theta {y : S2} (h0 : nodeU_chart y ≠ 0) (hy : y ≠ -pt 2) :
    ‖nodeU_chart (p1cgTheta a y)‖ = ‖nodeSa_c a‖ / ‖nodeU_chart y‖ := by
  rw [p1cgTheta_of a hy h0, nodeSa_chi_chi_symm, norm_div]

/-- Outside the disc `|χ| < |c(a)|/ρ` the twist is the one of the main sphere. -/
lemma p1hfC_main (hA : P1hfFlat A ρ) (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ) {y : S2}
    (h : y = -pt 2 ∨ ‖nodeSa_c a‖ / ρ ≤ ‖nodeU_chart y‖) : p1hfC A a y = A.c (Sum.inl y) := by
  unfold p1hfC
  split_ifs with h1
  · rfl
  · have hy : y ≠ -pt 2 := fun e => h1 (Or.inl e)
    have h2 : ‖nodeU_chart y‖ ^ 2 < ‖nodeSa_c a‖ := not_le.1 fun e => h1 (Or.inr e)
    have h3 := h.resolve_left hy
    have hc0 : 0 < ‖nodeSa_c a‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a)
    have hpos : 0 < ‖nodeU_chart y‖ := lt_of_lt_of_le (div_pos hc0 hA.pos) h3
    have h4 : ‖nodeU_chart y‖ ≤ ρ := by
      have := (p1hf_norm_c_lt a).trans_le (pow_le_pow_left₀ (Real.exp_pos _).le hρ 2)
      exact (pow_lt_pow_iff_left₀ hpos.le hA.pos.le two_ne_zero).1 (h2.trans this) |>.le
    have h0 := norm_pos_iff.1 hpos
    rw [hA.main y hy h4, hA.ghost _ (p1hf_theta_ne h0 hy)]
    rw [p1hf_norm_theta h0 hy, div_le_iff₀ hpos]
    rwa [div_le_iff₀ hA.pos, mul_comm] at h3

/-- On the disc `|χ| ≤ ρ` the twist is the one of the ghost sphere at the partner point. -/
lemma p1hfC_ghost (hA : P1hfFlat A ρ) {y : S2} (hy : y ≠ -pt 2) (h : ‖nodeU_chart y‖ ≤ ρ) :
    p1hfC A a y = A.c (Sum.inr (p1cgTheta a y)) := by
  unfold p1hfC
  split_ifs with h1
  · have h2 := h1.resolve_left hy
    have hc0 : 0 < ‖nodeSa_c a‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a)
    have hpos : 0 < ‖nodeU_chart y‖ := by
      rcases (norm_nonneg (nodeU_chart y)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h2; norm_num at h2; exact absurd h2 (nodeSa_c_ne_zero a)
    have h0 := norm_pos_iff.1 hpos
    rw [hA.main y hy h, hA.ghost _ (p1hf_theta_ne h0 hy)]
    rw [p1hf_norm_theta h0 hy, div_le_iff₀ hpos]
    nlinarith
  · rfl

/-- On the annulus `|c(a)|/ρ ≤ |χ| ≤ ρ` the twist is constant. -/
lemma p1hfC_mid (hA : P1hfFlat A ρ) (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ) {y : S2}
    (hy : y ≠ -pt 2) (h : ‖nodeSa_c a‖ / ρ ≤ ‖nodeU_chart y‖) (h' : ‖nodeU_chart y‖ ≤ ρ) :
    p1hfC A a y = A.c (Sum.inl (pt 2)) := by
  rw [p1hfC_main hA hρ (Or.inr h), hA.main y hy h']

lemma p1hf_isOpen_disc (ρ : ℝ) : IsOpen {y : S2 | y ≠ -pt 2 ∧ ‖nodeU_chart y‖ < ρ} := by
  convert p1ng_isOpen_disc (2 * ρ) using 1
  ext y
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hy => ?_
  rw [p1ng_norm_phi hy]; constructor <;> intro h <;> linarith

lemma p1hf_isOpen_far (ρ : ℝ) : IsOpen {y : S2 | y = -pt 2 ∨ ρ < ‖nodeU_chart y‖} := by
  convert (p1ng_isClosed_disc (2 * ρ)).isOpen_compl using 1
  ext y
  simp only [mem_ofPred_eq, mem_compl_iff, not_and_or, not_not, not_le]
  by_cases hy : y = -pt 2
  · simp [hy]
  · rw [p1ng_norm_phi hy]
    refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩ <;> linarith

lemma p1hf_theta_smooth (a : ℂ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1cgTheta a) :=
  (p1pqThAut a).smooth_φ

lemma p1hf_smooth_inl (A : P1hdTw twoSpheres) :
    ContMDiff 𝓘(ℝ, E2) p1I3 ∞ fun y : S2 => A.c (Sum.inl y : S22) := by
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y : S2 => (Sum.inl y : twoSpheres.S)) :=
    ContMDiff.inl (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (n := ∞)
  exact fun y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (M' := twoSpheres.S) y (A.smooth _) (h y)

lemma p1hf_smooth_inr (A : P1hdTw twoSpheres) :
    ContMDiff 𝓘(ℝ, E2) p1I3 ∞ fun y : S2 => A.c (Sum.inr y : S22) := by
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y : S2 => (Sum.inr y : twoSpheres.S)) :=
    ContMDiff.inr (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (n := ∞)
  exact fun y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (M' := twoSpheres.S) y (A.smooth _) (h y)

/-- **The twist on the glued sphere is smooth**, if the neck is thinner than the discs on which `A`
is constant. -/
theorem p1hfC_smooth (hA : P1hfFlat A ρ) (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ) :
    ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (p1hfC A a) := by
  intro y
  by_cases h : y = -pt 2 ∨ ‖nodeSa_c a‖ / ρ < ‖nodeU_chart y‖
  · refine (p1hf_smooth_inl A y).congr_of_eventuallyEq ?_
    filter_upwards [(p1hf_isOpen_far _).mem_nhds h] with z hz
    exact p1hfC_main hA hρ (hz.imp id le_of_lt)
  · have hy : y ≠ -pt 2 := fun e => h (Or.inl e)
    have h' : ‖nodeU_chart y‖ < ρ :=
      (not_lt.1 fun e => h (Or.inr e)).trans_lt (p1hf_c_div_lt hρ)
    have h1 : ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ (fun z => A.c (Sum.inr (p1cgTheta a z))) y :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z : S2 => A.c (Sum.inr z : S22))
        (f := p1cgTheta a) y (p1hf_smooth_inr A _) (p1hf_theta_smooth a y)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(p1hf_isOpen_disc ρ).mem_nhds ⟨hy, h'⟩] with z hz
    exact p1hfC_ghost hA hz.1 hz.2.le

end Glue

/-! ## 4. The maps of the chart -/

section Maps

/-- **The map over `a = 0`**: `y ↦ M_{A(y)}(exp_{u₀}(η)(y))`. -/
def p1hfMap0 (A : P1hdTw twoSpheres) (η : Section E2 twoSpheres) : twoSpheres.S → S2 :=
  A.act (p1NPre p1NLoc η)

/-- **The glued map** `y ↦ M_{C_a(y)}(⊕_a exp_{u₀}(η) (y))`. -/
def p1hfGl (A : P1hdTw twoSpheres) (β : ℝ → ℝ) (a : ℂ) (W : twoSpheres.S → S2) (y : S2) : S2 :=
  p1Mob (p1hfC A a y) (p1NGl β a W y)

/-- **The map over `a ≠ 0`** on the sphere model of `S_a`. -/
def p1hfMapSa (A : P1hdTw twoSpheres) (β : ℝ → ℝ) (a : ℂ) (η : Section E2 twoSpheres) (x : S2) :
    S2 := p1hfGl A β a (p1NPre p1NLoc η) (nodeSa_mobInv (nodeSa_c a) x)

lemma p1hf_mobStd (u : S2 → S2) : p1Mob p1Std ∘ u = u := funext fun y => p1Mob_std _

lemma p1hf_map0_std (η : Section E2 twoSpheres) :
    p1NMap0 p1NLoc p1Std η = p1NPre p1NLoc η := funext fun _ => p1Mob_std _

lemma p1hf_mapSa_std (β : ℝ → ℝ) (a : ℂ) (η : Section E2 twoSpheres) :
    p1NMapSa p1NLoc p1Std β a η =
      fun x => p1NGl β a (p1NPre p1NLoc η) (nodeSa_mobInv (nodeSa_c a) x) :=
  funext fun _ => p1Mob_std _

/-- **The maps over `a = 0` have the regularity of the objects.** -/
theorem p1hf_reg0 (A : P1hdTw twoSpheres) {d : ℝ} (hd : 0 ≤ d) {W : twoSpheres.S → S2}
    (h : P1NReg0 d W) : P1NReg0 d (A.act W) where
  continuous := A.act_continuous h.continuous
  nodal x hx := by
    obtain ⟨p, hp, hxp⟩ := hx
    exact p1hf_isClassNear hd h.continuous (h.nodal x ⟨p, hp, hxp⟩) (A.near hp hxp)
  regular x hx := p1hf_isHlocNear A.smooth h.continuous (h.regular x hx)
  matching := A.act_node p1hf_node_mem h.matching

variable {A : P1hdTw twoSpheres} {ρ : ℝ} {a : ℂ}

/-- The twist on the sphere model of `S_a` is smooth. -/
lemma p1hf_C_mobInv_smooth (hA : P1hfFlat A ρ) (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    ContMDiff 𝓘(ℝ, E2) p1I3 ∞ fun x => p1hfC A a (nodeSa_mobInv (nodeSa_c a) x) := by
  have e : (fun x => p1hfC A a (nodeSa_mobInv (nodeSa_c a) x)) =
      fun x => p1hfC A a (p1ngMobInv ha0 ha x) := funext fun x => by rw [p1ngMobInv_apply]
  rw [e]
  exact fun x => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) x (p1hfC_smooth hA hρ _)
    ((p1ngMobInv ha0 ha).contMDiff x)

/-- **The maps over `a ≠ 0` have the regularity of the objects**, if the untwisted maps have. -/
theorem p1hf_regSa (hA : P1hfFlat A ρ) (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ)
    {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {β : ℝ → ℝ} {η : Section E2 twoSpheres}
    (h : P1NRegSa a ha0 ha (p1NMapSa p1NLoc p1Std β a η)) :
    P1NRegSa a ha0 ha (p1hfMapSa A β a η) := by
  rw [p1hf_mapSa_std] at h
  have hc := p1hf_C_mobInv_smooth hA hρ ha0 ha
  constructor
  · have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        fun x => ((p1hfC A a (nodeSa_mobInv (nodeSa_c a) x),
          p1NGl β a (p1NPre p1NLoc η) (nodeSa_mobInv (nodeSa_c a) x)) : p1Conf3 × S2)) :=
      contMDiff_p1Mob.continuous.comp (hc.continuous.prodMk h.continuous)
    exact h1
  · intro x
    exact p1hf_isHlocNear (X := nodeSa_surf a ha0 ha) hc h.continuous (h.regular x)

/-! ## 5. The values at the marked points -/

lemma p1hf_exp_lt_half (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    Real.exp (-Real.pi * glLength a) < 1 / 2 := by
  have := p1ng_small_of p1nf_small ha0 ha
  linarith

lemma p1hf_norm_c_lt_one (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : ‖nodeSa_c a‖ < 1 := by
  have h1 := p1hf_norm_c_lt a
  have h2 := p1hf_exp_lt_half ha0 ha
  have h3 := Real.exp_pos (-Real.pi * glLength a)
  nlinarith

/-- At the points with `|χ| = 1` the twist is the one of the main sphere. -/
lemma p1hfC_unit (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {y : S2} (hy : ‖nodeU_chart y‖ = 1) :
    p1hfC A a y = A.c (Sum.inl y) :=
  if_pos (Or.inr (by rw [hy, one_pow]; exact (p1hf_norm_c_lt_one ha0 ha).le))

/-- On the circle `|χ| = |c(a)|` the twist is the one of the ghost sphere. -/
lemma p1hfC_circle (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {w : ℂ} (hw : ‖w‖ = ‖nodeSa_c a‖) :
    p1hfC A a (nodeU_chart.symm w) = A.c (Sum.inr (nodeU_chart.symm (nodeSa_c a / w))) := by
  have h1 := p1hf_norm_c_lt_one ha0 ha
  have hc0 : 0 < ‖nodeSa_c a‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a)
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ hc0)
  rw [p1hfC, if_neg, p1cgTheta_chi a hw0]
  rintro (h | h)
  · exact nodeSa_chi_symm_ne w h
  · rw [nodeSa_chi_chi_symm, hw] at h
    nlinarith

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

include hβ ha0 ha in
/-- The map over `a ≠ 0` at the marked point of the main sphere. -/
theorem p1hfMapSa_main (η : Section E2 twoSpheres) :
    p1hfMapSa A β a η (pt 0) = p1hfMap0 A η (Sum.inl (pt 0)) := by
  have h3 : nodeSa_mob (nodeSa_c a) (pt 0) = pt 0 := nodeSa_Psi_marked ha0 ha 0
  rw [p1hfMapSa, p1ng_mobInv_eq ha0 ha h3, p1hfGl, p1NGl_pt0 hβ ha0 ha,
    p1hfC_unit ha0 ha (by rw [nodeU_chart_pt0, norm_one])]
  rfl

include hβ ha0 ha in
/-- The map over `a ≠ 0` at the image `-e₂ = Ψ_a(e₁)` of the stabilization point. -/
theorem p1hfMapSa_sigma (η : Section E2 twoSpheres) :
    p1hfMapSa A β a η (-pt 2) = p1hfMap0 A η (Sum.inl (pt 1)) := by
  have h3 : nodeSa_mob (nodeSa_c a) (pt 1) = -pt 2 := nodeSa_Psi_marked ha0 ha 1
  rw [p1hfMapSa, p1ng_mobInv_eq ha0 ha h3, p1hfGl, p1NGl_of_far hβ a _ (Or.inr ?_),
    p1hfC_unit ha0 ha (by rw [nodeU_chart_pt1, Complex.norm_I])]
  · rfl
  · rw [p1np_norm_phi_pt1]
    have := p1ng_small_of p1nf_small ha0 ha
    linarith

variable {d : ℝ} {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2}

include hβ ha0 ha in
/-- The map over `a ≠ 0` at the first marked point of the ghost sphere. -/
theorem p1hfMapSa_ghost0 (hN : P1NGluNeck 1 d η ζ) :
    p1hfMapSa A β a η (pt 2) = p1hfMap0 A η (Sum.inr (pt 0)) := by
  have h3 : nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a * sig (pt 0))) = pt 2 :=
    nodeSa_Psi_marked ha0 ha 2
  rw [nodeSa_sig_pt0, mul_one] at h3
  rw [p1hfMapSa, p1ng_mobInv_eq ha0 ha h3, p1hfGl, p1hfC_circle ha0 ha rfl,
    p1NGl_ghost hβ p1NLoc_affine hN ha0 ha (p1ng_small_of p1nf_small ha0 ha) rfl,
    div_self (nodeSa_c_ne_zero a), nodeSa_chi_symm_one]
  rfl

include hβ ha0 ha in
/-- The map over `a ≠ 0` at the second marked point of the ghost sphere. -/
theorem p1hfMapSa_ghost1 (hN : P1NGluNeck 1 d η ζ) :
    p1hfMapSa A β a η (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) =
      p1hfMap0 A η (Sum.inr (pt 1)) := by
  have h3 : nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a * sig (pt 1))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c a)) := nodeSa_Psi_marked ha0 ha 3
  rw [nodeSa_sig_pt1] at h3
  have hn : ‖nodeSa_c a * -Complex.I‖ = ‖nodeSa_c a‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
  have hdiv : nodeSa_c a / (nodeSa_c a * -Complex.I) = Complex.I := by
    have hc := nodeSa_c_ne_zero a
    field_simp
    rw [Complex.I_sq]
  rw [p1hfMapSa, p1ng_mobInv_eq ha0 ha h3, p1hfGl, p1hfC_circle ha0 ha hn,
    p1NGl_ghost hβ p1NLoc_affine hN ha0 ha (p1ng_small_of p1nf_small ha0 ha) hn, hdiv,
    nodeSa_chi_symm_I]
  rfl

end Maps

end GWMemoir
