import GWMemoir.P1Kw10
import GWMemoir.P1Kj8

/-!
# The glued maps near a centre, and the data near the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.

Let `W_x = ex(η_x)` be the maps on the two spheres of the charts of `W`, and `y₀` a point with `W_{y₀}`
smooth.

* **`p1kw_near`**: for `x` near `y₀` and small `a` the glued map `⊕_a W_x` near the node takes values
  near the nodal value, on both sides of the neck; **`p1kw_close`**: it is uniformly near `W_{y₀}`;
* `p1kw_height`: a neighbourhood of `e₂` contains the points of large height;
* **`p1kw_exists_Nb`**: the data `GWMemoir.P1kwNb` near the node exist, for all large heights.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open GWMemoir.Neck (glLength glTwist stdCutoff isCutoff_stdCutoff eventually_le_glLength)

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Neighbourhoods of `e₂` -/

/-- **The points of large height are near `e₂`.** -/
lemma p1kw_height {p : S2 → Prop} (h : ∀ᶠ y in 𝓝 (pt 2 : S2), p y) :
    ∃ S₁ : ℝ, 1 ≤ S₁ ∧ ∀ S, S₁ ≤ S → ∀ z, p1nnHs S < p1nsHt z → p z := by
  obtain ⟨U, hU, hUo, hU2⟩ := _root_.mem_nhds_iff.1 h
  have hc : IsCompact Uᶜ := hUo.isClosed_compl.isCompact
  have hlt : ∀ z ∈ Uᶜ, ∃ n : ℕ, p1nsHt z < p1nnHs n := fun z hz => by
    have h1 : z ≠ pt 2 := fun e => hz (e ▸ hU2)
    by_cases h2 : z = -pt 2
    · refine ⟨1, ?_⟩
      rw [h2, p1nsHt_neg_two]
      push_cast
      linarith [p1bx11_Hs1]
    have h3 : nodeU_chart z ≠ 0 := fun h0 => h1 ((nodeSa_chi_eq_zero_iff h2).1 h0)
    obtain ⟨q, rfl, -⟩ := p1bz11_exists_PS h2 h3
    obtain ⟨n, hn⟩ := exists_nat_gt q.1
    exact ⟨n, by rw [p1bx17_ht_PS]; exact p1nnHs_strictMono hn⟩
  obtain ⟨t, ht⟩ := hc.elim_directed_cover (fun n : ℕ => {z : S2 | p1nsHt z < p1nnHs n})
    (fun n => isOpen_lt p1bx17_cont continuous_const) (fun z hz => mem_iUnion.2 (hlt z hz))
    (Monotone.directed_le fun m n hmn z (hz : p1nsHt z < _) =>
      hz.trans_le (p1nnHs_mono' (Nat.cast_le.2 hmn)))
  refine ⟨max 1 t, le_max_left _ _, fun S hS z hz => hU ?_⟩
  by_contra hzU
  have h1 : p1nsHt z < p1nnHs t := ht hzU
  exact absurd (h1.trans_le (p1nnHs_mono' ((le_max_right _ _).trans hS))) (not_lt.2 hz.le)

/-! ## 2. The glued maps near a centre -/

section Near

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {δ : ℕ → ℝ}
  {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hA : IsStdNeck A) (hD : P1NDense hA δ h0 hmono)
  (hs1 : ∀ j, A.s0 j = 1)

local notation "EA" => p1NEuSc hA δ h0 hmono hD
local notation "ηA" => p1NEta hA δ h0 hmono hD

include hs1 in
/-- **The glued maps near the node.** -/
theorem p1kw_near (y₀ : (EA) 0) {O : Set E2} (hO : IsOpen O)
    (h₀ : φp (p1bxPre (ηA y₀) (Sum.inr (pt 2))) ∈ O) : ∃ S₁ : ℝ, 1 ≤ S₁ ∧ ∀ S, S₁ ≤ S →
      ∃ ρ > 0, ∀ᶠ x in 𝓝 y₀, P1bxSmN δ h0 hmono hA hD x → ∀ a : ℂ, ‖a‖ < ρ →
        (∀ y ∈ p1bxWp a, p1nnHs S < p1nsHt y → p1bucPm a (p1bxPre (ηA x)) y ∈ (φp).source ∧
          φp (p1bucPm a (p1bxPre (ηA x)) y) ∈ O) ∧
        ∀ w ∈ p1bxWm a, p1nnHs S < p1nsHt w → p1bucMm a (p1bxPre (ηA x)) w ∈ (φp).source ∧
          φp (p1bucMm a (p1bxPre (ηA x)) w) ∈ O := by
  obtain ⟨S₀, hS₀, H⟩ := p1he_exists_nbhd hA δ h0 hmono hD (fun j => (hs1 j).ge) hO y₀ h₀
  have eS : ∀ S, S₀ + 1 ≤ S → ∀ z, p1nnHs S < p1nsHt z → p1nsHt (p1ng1Pt S₀ 0) < p1nsHt z :=
    fun S hS z hz => by
      rw [p1ng1Pt, p1nsHt_polar]
      exact (p1nnHs_mono' (by simpa using hS)).trans_lt hz
  refine ⟨S₀ + 1, by linarith, fun S hS => ?_⟩
  obtain ⟨ρ, hρ, hl⟩ := Metric.eventually_nhds_iff.1 (eventually_le_glLength (2 * S + 8))
  refine ⟨min ρ (1 / 2), lt_min hρ (by norm_num), ?_⟩
  filter_upwards [H] with x hx hN a ha
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨ζ, d, hζ, -⟩ := hN
  have ha2 : ‖a‖ < 1 / 2 := ha.trans_le (min_le_right _ _)
  have hR : a ≠ 0 → 2 * S + 8 ≤ glLength a := fun h =>
    hl (by rw [dist_zero_right]; exact ha.trans_le (min_le_left _ _)) h
  -- the middle of the neck
  have mid : ∀ y, a ≠ 0 → zyB a y ≠ 0 → zyB a y ≠ 1 → p1NGl stdCutoff a (p1bxPre (ηA x)) y ∈
      (φp).source ∧ φp (p1NGl stdCutoff a (p1bxPre (ηA x)) y) ∈ O := fun y h h0 h1 => by
    obtain ⟨p, rfl, l1, l2⟩ := p1kw_mid (hR h) h0 h1
    have k := x3 stdCutoff isCutoff_stdCutoff a d ζ hζ (p.1 - 1) (by linarith) (by linarith) p.2
    rwa [p1ng1Pt, show ((p.1 - 1 + 1, p.2) : ℝ × ℝ) = p from Prod.ext (by ring) rfl] at k
  refine ⟨fun y hy hh => ?_, fun w hw hh => ?_⟩
  · by_cases h : a = 0 ∨ zyB a y = 1
    · rw [p1buc6_mfar h]; exact x2 y (eS S hS y hh)
    · obtain ⟨h1, h2⟩ := not_or.1 h
      rw [p1buc6_Pm1 h1]
      exact mid y h1 (hy.resolve_left h1) h2
  · by_cases h : a = 0 ∨ zyB a (t4kI a w) = 0
    · rw [p1buc6_mfar' ha2 (p1bxPre_inr_source _ w) h]
      exact ⟨p1bxPre_inr_source _ w, x1 w (eS S hS w hh)⟩
    · obtain ⟨h1, h2⟩ := not_or.1 h
      rw [p1buc6_Mm1 h1]
      exact mid _ h1 h2 (hw.resolve_left h1)

variable (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi)

include hs1 hG hδ in
/-- **The glued maps are uniformly near the centre.** -/
theorem p1kw_close (y₀ : (EA) 0)
    (hy₀ : ContMDiff 𝐈 𝐈 ∞ (p1bxPre (ηA y₀) : twoSpheres.S → S2)) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ᶠ x in 𝓝 y₀, P1bxSmN δ h0 hmono hA hD x → ∀ a : ℂ, ‖a‖ < ρ →
      (∀ y ∈ p1bxWp a, dist (p1bucPm a (p1bxPre (ηA x)) y) (p1bxPre (ηA y₀) (Sum.inl y)) < ε) ∧
      ∀ w ∈ p1bxWm a, dist (p1bucMm a (p1bxPre (ηA x)) w) (p1bxPre (ηA y₀) (Sum.inr w)) < ε := by
  set q₀ := p1bxPre (ηA y₀) (Sum.inr (pt 2)) with hq₀
  have hnode : p1bxPre (ηA y₀) (Sum.inl (pt 2)) = q₀ := p1kjW_node hA δ h0 hmono hD y₀
  set O : Set E2 := {v | dist ((φp).symm v) q₀ < ε / 2} with hO
  have hOo : IsOpen O := isOpen_lt (p1kw_symm_smooth.continuous.dist continuous_const)
    continuous_const
  have hOr : ∀ {q : S2}, q ∈ (φp).source → φp q ∈ O → dist q q₀ < ε / 2 := fun {q} hq hqO => by
    have h : dist ((φp).symm (φp q)) q₀ < ε / 2 := hqO
    rwa [(φp).left_inv hq] at h
  obtain ⟨S₁, hS₁, H₁⟩ := p1kw_near hA hD hs1 y₀ hOo (by
    change dist ((φp).symm (φp q₀)) q₀ < ε / 2
    rw [(φp).left_inv (p1bxPre_inr_source _ _), dist_self]; linarith)
  have hcl := hy₀.continuous.comp (continuous_inl (X := S2) (Y := S2))
  have hcr := hy₀.continuous.comp (continuous_inr (X := S2) (Y := S2))
  obtain ⟨S₂, hS₂, H₂⟩ := p1kw_height (p := fun z =>
      dist (p1bxPre (ηA y₀) (Sum.inl z)) q₀ < ε / 2 ∧
        dist (p1bxPre (ηA y₀) (Sum.inr z)) q₀ < ε / 2) (by
    have k1 : ∀ᶠ z in 𝓝 (pt 2 : S2), dist (p1bxPre (ηA y₀) (Sum.inl z)) q₀ < ε / 2 :=
      (hcl.dist continuous_const).continuousAt.eventually (gt_mem_nhds (by
        change dist (p1bxPre (ηA y₀) (Sum.inl (pt 2))) q₀ < ε / 2
        rw [hnode, dist_self]; linarith))
    have k2 : ∀ᶠ z in 𝓝 (pt 2 : S2), dist (p1bxPre (ηA y₀) (Sum.inr z)) q₀ < ε / 2 :=
      (hcr.dist continuous_const).continuousAt.eventually (gt_mem_nhds (by
        change dist q₀ q₀ < ε / 2
        rw [dist_self]; linarith))
    exact k1.and k2)
  set S := max S₁ S₂ with hS
  obtain ⟨ρ, hρ, H⟩ := H₁ S (le_max_left _ _)
  obtain ⟨ρ', hρ', hb⟩ := p1bx17_small_b S
  obtain ⟨r, hr, hC⟩ := p1kj_W_near hA δ h0 hmono hD
    (p1kj_smooth_pt hA δ h0 hmono hD hG hδ hy₀).2 hε
  have hC' : ∀ᶠ x in 𝓝 y₀, ∀ z, dist (p1bxPre (ηA x) z) (p1bxPre (ηA y₀) z) < ε := by
    filter_upwards [Metric.ball_mem_nhds y₀ hr] with x hx z
    have h := hC (x - y₀) (by rwa [mem_ball_iff_norm] at hx) z
    rwa [sub_add_cancel] at h
  refine ⟨min (min ρ ρ') (1 / 2), lt_min (lt_min hρ hρ') (by norm_num), ?_⟩
  filter_upwards [H, hC'] with x hx hxC hN a ha
  have ha2 : ‖a‖ < 1 / 2 := ha.trans_le (min_le_right _ _)
  have ha1 : ‖a‖ < ρ := ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ha3 : ‖a‖ < ρ' := ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨x1, x2⟩ := hx hN a ha1
  refine ⟨fun y hy => ?_, fun w hw => ?_⟩
  · by_cases hh : p1nnHs S < p1nsHt y
    · obtain ⟨k1, k2⟩ := x1 y hy hh
      have k3 := (H₂ S (le_max_right _ _) y hh).1
      calc _ ≤ dist _ q₀ + dist q₀ _ := dist_triangle _ q₀ _
        _ < ε / 2 + ε / 2 := add_lt_add (hOr k1 k2) (by rw [dist_comm]; exact k3)
        _ = ε := by ring
    · rw [p1buc6_mfar (or_iff_not_imp_left.2 fun h => (hb a ⟨h, ha2⟩ ha3).1 y (not_lt.1 hh))]
      exact hxC _
  · by_cases hh : p1nnHs S < p1nsHt w
    · obtain ⟨k1, k2⟩ := x2 w hw hh
      have k3 := (H₂ S (le_max_right _ _) w hh).2
      calc _ ≤ dist _ q₀ + dist q₀ _ := dist_triangle _ q₀ _
        _ < ε / 2 + ε / 2 := add_lt_add (hOr k1 k2) (by rw [dist_comm]; exact k3)
        _ = ε := by ring
    · rw [p1buc6_mfar' ha2 (p1bxPre_inr_source _ w)
        (or_iff_not_imp_left.2 fun h => (hb a ⟨h, ha2⟩ ha3).2 w (not_lt.1 hh))]
      exact hxC _

end Near

/-! ## 3. The data near the node -/

/-- **The data near the node exist, for all large heights.** -/
theorem p1kw_exists_Nb (T : P1hdTw twoSpheres) {ψ : OpenPartialHomeomorph S2 E2}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) {u : twoSpheres.S → S2}
    (hu₁ : Continuous fun y : S2 => u (Sum.inl y)) (hu₂ : Continuous fun y : S2 => u (Sum.inr y))
    (hn : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)))
    (hs : u (Sum.inl (pt 2)) ∈ ψ.source ∧ ψ (u (Sum.inl (pt 2))) = 0) :
    T.c (Sum.inr (pt 2)) = T.c (Sum.inl (pt 2)) ∧
    ∃ r > 0, ∃ S₁ : ℝ, 1 ≤ S₁ ∧ ∀ S, S₁ ≤ S → P1kwNb T ψ S (T.c (Sum.inl (pt 2))) r u := by
  obtain ⟨c₀, hc₀⟩ := T.const _ (mem_singleton _)
  have t1 := (continuous_inl (X := S2) (Y := S2)).continuousAt.eventually
    (hc₀ (Sum.inl (pt 2)) (Sym2.mem_mk_left _ _))
  have t2 := (continuous_inr (X := S2) (Y := S2)).continuousAt.eventually
    (hc₀ (Sum.inr (pt 2)) (Sym2.mem_mk_right _ _))
  have t1' : T.c (Sum.inl (pt 2)) = c₀ := t1.self_of_nhds
  have t2' : T.c (Sum.inr (pt 2)) = c₀ := t2.self_of_nhds
  refine ⟨t2'.trans t1'.symm, ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ψ.open_target 0 (by
    rw [← hs.2]; exact ψ.map_source hs.1)
  set V : Set S2 := ψ.source ∩ ψ ⁻¹' (Metric.ball 0 r) with hV
  have hVo : IsOpen V := ψ.isOpen_inter_preimage isOpen_ball
  have hV0 : u (Sum.inl (pt 2)) ∈ V := ⟨hs.1, by
    change ψ (u (Sum.inl (pt 2))) ∈ Metric.ball (0 : E2) r
    rw [hs.2]; exact Metric.mem_ball_self hr⟩
  have e1 : ∀ᶠ y in 𝓝 (pt 2 : S2), u (Sum.inl y) ∈ V := hu₁.continuousAt.eventually
    (hVo.mem_nhds hV0)
  have e2 : ∀ᶠ y in 𝓝 (pt 2 : S2), u (Sum.inr y) ∈ V := hu₂.continuousAt.eventually
    (hVo.mem_nhds (by change u (Sum.inr (pt 2)) ∈ V; rw [← hn]; exact hV0))
  obtain ⟨S₁, hS₁, H⟩ := p1kw_height ((t1.and t2).and (e1.and e2))
  refine ⟨r, hr, S₁, hS₁, fun S hS => ⟨hS₁.trans hS, hψ, fun z hz => ?_, hb, fun z hz => ?_⟩⟩
  · rw [t1']; exact (H S hS z hz).1
  · exact ⟨(H S hS z hz).2.1, (H S hS z hz).2.2⟩

end GWMemoir
