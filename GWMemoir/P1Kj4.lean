import GWMemoir.P1Kj2
import GWMemoir.P1He14
import GWMemoir.P1Cls7Sup
import GWMemoir.NTBundleG6Cut

/-!
# Glueing of maps in the chart at the nodal value

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 2.51: the memoir glues the maps `exp_u(η)` in the chart `ψ` at the nodal value `u(x)`.
On the sphere model of the glued surface of one node, for a map `W` of the two spheres:

* `p1kjGl ψ β a W`: the map `W` on the main sphere where the cut-off is `1`, `W` on the second
  sphere where it is `0`, and `ψ⁻¹(β ψ(W(z)) + (1 - β) ψ(W(z')))` on the neck;
* `p1kj_gl_side`, `p1kj_gl_not`: the same formulas for `p1NGl`, the glueing in the chart `φ` at `e₂`;
* `P1kjRel β a Gm Gg W W'`: over the gluing parameter `a` the map `W'` is obtained from `W` by the
  target maps `Gm_y` on the main and `Gg_y` on the second sphere;
* **`p1kj_close`**: the glued map is close to the centre on both sides of the neck;
* **`p1kj_gl_family`**: if `F_y = ψ⁻¹(φ + κ)` near the nodal points, then the glueing in `ψ` of
  `F(W)` is `F` of the glueing in `φ` of `W`: the two conventions agree;
* `p1kj_twist`: the twist of the glued map on the two sides of the neck.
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

/-! ## 1. Translation of sections -/

section Transl

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

lemma p1kj_inv_self (q : S2) : p1NLocInv q q = 0 := by
  have h := p1NLocInv_ex q 0
  have e : p1NLocEx ⟨q, 0⟩ = q := p1NLoc.ex_zero q
  exact (congrArg (p1NLocInv q) e).symm.trans h

lemma p1kj_self_img (q : S2) : q ∈ p1NLocImg q := by
  have e : p1NLocEx ⟨q, 0⟩ = q := p1NLoc.ex_zero q
  exact (congrArg (fun z => z ∈ p1NLocImg q) e).mp (p1NLocEx_mem_img q 0)

/-- **Uniform continuity of `v ↦ ex(q, v + η₀)`** over a compact space: if `ex(q(y), v)` is near
`q(y)`, then `ex(q(y), v + η₀(y))` is near `ex(q(y), η₀(y))`. -/
theorem p1kj_transl {q : Y → S2} (hq : Continuous q) {η₀ : Y → E2}
    (hη : Continuous fun y => incD (q y) (η₀ y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, ∀ (y : Y) (v : E2), dist (p1NLoc.ex ⟨q y, v⟩) (q y) < e →
      dist (p1NLoc.ex ⟨q y, v + η₀ y⟩) (p1NLoc.ex ⟨q y, η₀ y⟩) < ε := by
  set Ψ : Y × S2 → S2 := fun p => p1NLoc.ex ⟨q p.1, p1NLocInv (q p.1) p.2 + η₀ p.1⟩ with hΨ
  have hex : ∀ (y : Y), ContinuousAt Ψ (y, q y) := fun y => by
    have hV : ContinuousAt (fun p : Y × S2 => p1hk1V ((q p.1 : E3), (p.2 : E3))) (y, q y) := by
      have hm : q y ∈ p1NLocImg (q y) := p1kj_self_img _
      refine ContinuousAt.comp (g := p1hk1V) (p1hk1V_smooth hm).continuousAt ?_
      exact ((continuous_subtype_val.comp (hq.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousAt
    have h1 : ContinuousAt (fun p : Y × S2 => ((q p.1, p1hk1V ((q p.1 : E3), (p.2 : E3)) +
        incD (q p.1) (η₀ p.1)) : S2 × E3)) (y, q y) :=
      (hq.comp continuous_fst).continuousAt.prodMk (hV.add (hη.comp continuous_fst).continuousAt)
    have h2 : Continuous fun p : S2 × E3 => p1NLoc.ex ⟨p.1, retrD p.1 p.2⟩ := by
      have h3 : ContMDiff (𝐈.prod 𝓘(ℝ, E3)) 𝐈.tangent ∞ fun p : S2 × E3 =>
          (⟨p.1, retrD p.1 p.2⟩ : TangentBundle 𝐈 S2) := fun p =>
        p1kj_tot contMDiffAt_fst contMDiffAt_snd
      exact (contMDiff_p1NLocEx.comp h3).continuous
    refine (ContinuousAt.comp (g := fun p : S2 × E3 => p1NLoc.ex ⟨p.1, retrD p.1 p.2⟩)
      h2.continuousAt h1).congr (Eventually.of_forall fun p => ?_)
    change p1NLoc.ex ⟨q p.1, retrD (q p.1) _⟩ = p1NLoc.ex ⟨q p.1, _⟩
    rw [map_add, retrD_incD]; rfl
  have h0 : ∀ y, Ψ (y, q y) = p1NLoc.ex ⟨q y, η₀ y⟩ := fun y => by
    rw [hΨ]; simp only [p1kj_inv_self, zero_add]
  have hloc : ∀ y : Y, ∃ e > 0, ∀ᶠ y' in 𝓝 y, ∀ z, dist z (q y') < e →
      dist (Ψ (y', z)) (p1NLoc.ex ⟨q y', η₀ y'⟩) < ε := fun y => by
    have h1 : ∀ᶠ p : Y × S2 in 𝓝 (y, q y), dist (Ψ p) (p1NLoc.ex ⟨q y, η₀ y⟩) < ε / 2 := by
      have := (hex y).eventually (ball_mem_nhds _ (half_pos hε))
      rwa [h0 y] at this
    have h2 : ∀ᶠ y' in 𝓝 y, dist (p1NLoc.ex ⟨q y', η₀ y'⟩) (p1NLoc.ex ⟨q y, η₀ y⟩) < ε / 2 := by
      have h3 : ContinuousAt (fun y' => Ψ (y', q y')) y :=
        ContinuousAt.comp (g := Ψ) (hex y) (continuous_id.prodMk hq).continuousAt
      have := h3.eventually (ball_mem_nhds _ (half_pos hε))
      simp only [h0] at this
      exact this
    rw [nhds_prod_eq] at h1
    obtain ⟨pa, hpa, pb, hpb, h3⟩ := eventually_prod_iff.1 h1
    obtain ⟨e, he, h4⟩ := Metric.eventually_nhds_iff.1 hpb
    refine ⟨e / 2, half_pos he, ?_⟩
    filter_upwards [hpa, h2, hq.continuousAt.eventually (ball_mem_nhds _ (half_pos he))]
      with y' a1 a2 a3 z hz
    have h5 : dist z (q y) < e := by
      have : dist (q y') (q y) < e / 2 := a3
      linarith [dist_triangle z (q y') (q y)]
    have h6 := h3 a1 (h4 h5)
    have h7 := dist_triangle_right (Ψ (y', z)) (p1NLoc.ex ⟨q y', η₀ y'⟩) (p1NLoc.ex ⟨q y, η₀ y⟩)
    linarith
  choose e he h using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => {y' | ∀ z, dist z (q y') < e y →
      dist (Ψ (y', z)) (p1NLoc.ex ⟨q y', η₀ y'⟩) < ε}) fun y _ => h y
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨1, one_pos, fun y => (hY.false y).elim⟩
  have hne : t.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (ht (mem_univ y₀))
    exact ⟨y, hy⟩
  refine ⟨t.inf' hne e, (Finset.lt_inf'_iff hne).2 fun y _ => he y, fun y v hv => ?_⟩
  obtain ⟨y', hy', h1⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  have h2 := h1 _ (hv.trans_le (Finset.inf'_le e hy'))
  have h3 : p1NLocInv (q y) (p1NLoc.ex ⟨q y, v⟩) = v := p1NLocInv_ex _ _
  rw [hΨ] at h2
  simpa only [h3] using h2

end Transl

/-! ## 2. The glued maps on the two sides of the neck -/

section Glue

variable {β : ℝ → ℝ} {a : ℂ} {W W' : twoSpheres.S → S2} {y : S2}

/-- The weight of the main sphere at a point. -/
abbrev p1kjB (β : ℝ → ℝ) (a : ℂ) (y : S2) : ℝ := nodeSec_b β (glLength a) (nodeU_chart y)

/-- **The glueing of `W` in the chart `ψ`** (Definition 3.9, Proposition 2.51). -/
def p1kjGl (ψ : OpenPartialHomeomorph S2 E2) (β : ℝ → ℝ) (a : ℂ) (W : twoSpheres.S → S2) (y : S2) :
    S2 :=
  open Classical in
  if p1heSide β a y then W (Sum.inl y)
  else if p1kjB β a y = 0 then W (Sum.inr (p1ng1Inv (nodeSa_c a) y))
  else ψ.symm (p1kjB β a y • ψ (W (Sum.inl y)) +
    (1 - p1kjB β a y) • ψ (W (Sum.inr (p1ng1Inv (nodeSa_c a) y))))

lemma p1kj_gl_side (h : p1heSide β a y) : p1NGl β a W y = W (Sum.inl y) := if_pos h

lemma p1kj_gl_not (h : ¬ p1heSide β a y) : p1NGl β a W y = (φ₂).symm
    (p1kjB β a y • φ₂ (W (Sum.inl y)) +
      (1 - p1kjB β a y) • φ₂ (W (Sum.inr (p1ng1Inv (nodeSa_c a) y)))) := by
  refine (if_neg h).trans (congrArg _ ?_)
  have h1 : y ≠ -pt 2 := fun e => h (Or.inl e)
  by_cases h2 : nodeU_chart y = 0
  · have h3 : y = pt 2 := by
      rw [← nodeSa_chi_symm_chi h1, h2, nodeSa_chi_symm_zero]
    have hb : p1kjB β a y = 0 := by rw [p1kjB, h2, nodeSec_b, if_pos rfl]
    rw [nodeSec_G, if_neg h1, if_pos h2, hb, zero_smul, zero_add, sub_zero, one_smul, h3,
      p1he_inv_pt2]
  · rw [nodeSec_G, if_neg h1, if_neg h2, p1ng1_inv_of _ h1 h2]

variable (β) in
/-- **`W'` is obtained from `W` by the target maps** over the gluing parameter `a`: pointwise for
`a = 0`, on the two sides of the neck of the glued maps for `a ≠ 0`. -/
def P1kjRel (a : ℂ) (Gm Gg : S2 → S2 → S2) (W W' : twoSpheres.S → S2) : Prop :=
  (a = 0 → ∀ y, W' (Sum.inl y) = Gm y (W (Sum.inl y)) ∧ W' (Sum.inr y) = Gg y (W (Sum.inr y))) ∧
  (a ≠ 0 → ∀ y, (p1heSide β a y → p1NGl β a W' y = Gm y (p1NGl β a W y)) ∧
    (¬ p1heSide β a y → p1NGl β a W' y = Gg (p1ng1Inv (nodeSa_c a) y) (p1NGl β a W y)))

variable (β) in
/-- The glued map is `r`-close to `c` on both sides of the neck. -/
def P1kjClose (c : twoSpheres.S → S2) (r : ℝ) (a : ℂ) (W : twoSpheres.S → S2) : Prop :=
  (a = 0 → ∀ z, dist (W z) (c z) < r) ∧
  (a ≠ 0 → ∀ y, (p1heSide β a y → dist (p1NGl β a W y) (c (Sum.inl y)) < r) ∧
    (¬ p1heSide β a y → dist (p1NGl β a W y) (c (Sum.inr (p1ng1Inv (nodeSa_c a) y))) < r))

variable (hβ : IsCutoff β)

include hβ in
/-- Where the weight is not `0` the partner point lies in a small disc. -/
lemma p1kj_partner_disc (h : ¬ p1heSide β a y) (hb : p1kjB β a y ≠ 0) :
    p1ng1Inv (nodeSa_c a) y ≠ -pt 2 ∧
      ‖nodeU_chart (p1ng1Inv (nodeSa_c a) y)‖ ≤ Real.exp (-Real.pi * glLength a) := by
  have h1 : y ≠ -pt 2 := fun e => h (Or.inl e)
  have h2 : nodeU_chart y ≠ 0 := fun e => hb (by rw [p1kjB, e, nodeSec_b, if_pos rfl])
  have h3 : Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) < ‖nodeU_chart y‖ := by
    by_contra h4; exact hb (nodeSec_b_eq_zero hβ (not_lt.1 h4))
  rw [p1ng1_inv_of _ h1 h2, nodeSa_chi_chi_symm, norm_div, nodeSa_norm_c]
  refine ⟨nodeSa_chi_symm_ne _, ?_⟩
  rw [div_le_iff₀ (norm_pos_iff.2 h2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3.le (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

/-- A convex combination of two points of a ball. -/
lemma p1kj_comb {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {v w q : E2} {d : ℝ} (hv : ‖v - q‖ < d)
    (hw : ‖w - q‖ < d) : ‖b • v + (1 - b) • w - q‖ < d := by
  have h := (convex_ball q d) (mem_ball_iff_norm.2 hv) (mem_ball_iff_norm.2 hw) hb.1
    (sub_nonneg.2 hb.2) (by ring)
  exact mem_ball_iff_norm.1 h

/-- **Small data at the node**: for `δ > 0` the values near the nodal point have readings `δ`-close
to the reading of the nodal value. -/
lemma p1kj_node_read {ψ : S2 → E2} {c : twoSpheres.S → S2} (hc : Continuous c)
    (hcn : c (Sum.inl (pt 2)) = c (Sum.inr (pt 2))) (hψ : ContinuousAt ψ (c (Sum.inl (pt 2))))
    {d : ℝ} (hd : 0 < d) : ∃ e > 0, ∃ s > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < s → ∀ y : S2,
      y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ Real.exp (-Real.pi * glLength a) → ∀ w,
        (dist w (c (Sum.inl y)) < e ∨ dist w (c (Sum.inr y)) < e) →
        ‖ψ w - ψ (c (Sum.inl (pt 2)))‖ < d ∧ dist w (c (Sum.inl (pt 2))) < d := by
  have h1 : ∀ᶠ w in 𝓝 (c (Sum.inl (pt 2))), ‖ψ w - ψ (c (Sum.inl (pt 2)))‖ < d ∧
      dist w (c (Sum.inl (pt 2))) < d := by
    refine Filter.Eventually.and ?_ (ball_mem_nhds _ hd)
    have := hψ.eventually (ball_mem_nhds _ hd)
    filter_upwards [this] with w hw using mem_ball_iff_norm.1 hw
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have h3 : ∀ᶠ y in 𝓝 (pt 2 : S2), dist (c (Sum.inl y)) (c (Sum.inl (pt 2))) < e / 2 ∧
      dist (c (Sum.inr y)) (c (Sum.inl (pt 2))) < e / 2 := by
    refine Filter.Eventually.and
      ((hc.comp continuous_inl).continuousAt.eventually (ball_mem_nhds _ (half_pos he))) ?_
    have := (hc.comp continuous_inr).continuousAt (x := (pt 2 : S2))
    have h4 := this.eventually (ball_mem_nhds _ (half_pos he))
    filter_upwards [h4] with y hy
    have h5 : dist (c (Sum.inr y)) (c (Sum.inr (pt 2))) < e / 2 := hy
    rwa [← hcn] at h5
  obtain ⟨ρ, hρ, h4⟩ := p1hf_exists_disc h3
  obtain ⟨s, hs, h5⟩ := p1he_exists_thin hρ
  refine ⟨e / 2, half_pos he, s, hs, fun a ha0 ha y hy hyr w hw => h2 ?_⟩
  obtain ⟨a1, a2⟩ := h4 y hy (hyr.trans (h5 a ha0 ha))
  rcases hw with hw | hw
  · linarith [dist_triangle w (c (Sum.inl y)) (c (Sum.inl (pt 2)))]
  · linarith [dist_triangle w (c (Sum.inr y)) (c (Sum.inl (pt 2)))]

include hβ in
/-- **The glued map of a map near `c` is near `c`** on both sides of the neck, for small `a`. -/
theorem p1kj_close {c : twoSpheres.S → S2} (hc : Continuous c)
    (hcn : c (Sum.inl (pt 2)) = c (Sum.inr (pt 2))) (hcs : ∀ y, c (Sum.inr y) ∈ (φ₂).source)
    {r : ℝ} (hr : 0 < r) : ∃ e > 0, ∃ s > 0, ∀ a : ℂ, ‖a‖ < s → ∀ W : twoSpheres.S → S2,
      (∀ y, W (Sum.inr y) ∈ (φ₂).source) → (∀ z, dist (W z) (c z) < e) → P1kjClose β c r a W := by
  set q := c (Sum.inl (pt 2)) with hq
  have hqs : q ∈ (φ₂).source := by rw [hcn]; exact hcs _
  have h1 : ∀ᶠ v in 𝓝 (φ₂ q), dist ((φ₂).symm v) q < r / 2 := by
    have h2 : ContinuousAt (φ₂).symm (φ₂ q) := (contMDiff_s2_symm (pt 2)).continuous.continuousAt
    have h3 := h2.eventually (ball_mem_nhds _ (half_pos hr))
    rw [(φ₂).left_inv hqs] at h3
    exact h3
  obtain ⟨d, hd, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨e, he, s, hs, h3⟩ := p1kj_node_read (ψ := φ₂) hc hcn (continuousAt_extChartAt' hqs) hd
  obtain ⟨e', he', s', hs', h4⟩ := p1kj_node_read (ψ := φ₂) hc hcn (continuousAt_extChartAt' hqs)
    (half_pos hr)
  refine ⟨min r e, lt_min hr he, min s s', lt_min hs hs', fun a ha W hWs hW =>
    ⟨fun _ z => (hW z).trans_le (min_le_left _ _), fun ha0 y => ⟨fun hy => ?_, fun hy => ?_⟩⟩⟩
  · rw [p1kj_gl_side hy]; exact (hW _).trans_le (min_le_left _ _)
  · rw [p1kj_gl_not hy]
    obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ le_rfl hy
    by_cases hb : p1kjB β a y = 0
    · rw [hb, zero_smul, zero_add, sub_zero, one_smul, (φ₂).left_inv (hWs _)]
      exact (hW _).trans_le (min_le_left _ _)
    · obtain ⟨z1, z2⟩ := p1kj_partner_disc hβ hy hb
      have a1 := h3 a ha0 (ha.trans_le (min_le_left _ _)) y y1 y2 _
        (Or.inl ((hW (Sum.inl y)).trans_le (min_le_right _ _)))
      have a2 := h3 a ha0 (ha.trans_le (min_le_left _ _)) _ z1 z2 _
        (Or.inr ((hW (Sum.inr _)).trans_le (min_le_right _ _)))
      have a3 := h4 a ha0 (ha.trans_le (min_le_right _ _)) _ z1 z2 _
        (Or.inr (by rw [dist_self]; exact he'))
      have a4 := h2 (mem_ball_iff_norm.2
        (p1kj_comb (nodeSec_b_mem hβ (glLength a) (nodeU_chart y)) a1.1 a2.1))
      have a5 := a3.2
      have := dist_triangle_right ((φ₂).symm (p1kjB β a y • φ₂ (W (Sum.inl y)) +
        (1 - p1kjB β a y) • φ₂ (W (Sum.inr (p1ng1Inv (nodeSa_c a) y)))))
        (c (Sum.inr (p1ng1Inv (nodeSa_c a) y))) q
      linarith

include hβ in
/-- **The two glueing conventions agree**: if the families `F` are `ψ⁻¹(φ + κ)` near the nodal
points, then the glueing in `ψ` of the maps `F_y(W(y))` is `F` applied to the glueing of `W` in the
chart `φ`. -/
theorem p1kj_gl_family {c : twoSpheres.S → S2} (hc : Continuous c)
    (hcn : c (Sum.inl (pt 2)) = c (Sum.inr (pt 2))) (hcs : ∀ y, c (Sum.inr y) ∈ (φ₂).source)
    {ψ : OpenPartialHomeomorph S2 E2} {κ : E2} (hκ : φ₂ (c (Sum.inl (pt 2))) + κ ∈ ψ.target)
    {Fm Fg : S2 → S2 → S2} {ρ : ℝ} (hρ : 0 < ρ)
    (hFm : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ z, dist z (c (Sum.inl (pt 2))) < ρ →
      Fm y z = ψ.symm (φ₂ z + κ))
    (hFg : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ z, dist z (c (Sum.inl (pt 2))) < ρ →
      Fg y z = ψ.symm (φ₂ z + κ)) :
    ∃ e > 0, ∃ s > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < s → ∀ W W' : twoSpheres.S → S2,
      (∀ y, W (Sum.inr y) ∈ (φ₂).source) → (∀ z, dist (W z) (c z) < e) →
      (∀ y, W' (Sum.inl y) = Fm y (W (Sum.inl y))) → (∀ y, W' (Sum.inr y) = Fg y (W (Sum.inr y))) →
      ∀ y, (p1heSide β a y → p1kjGl ψ β a W' y = Fm y (p1NGl β a W y)) ∧
        (¬ p1heSide β a y → p1kjGl ψ β a W' y =
          Fg (p1ng1Inv (nodeSa_c a) y) (p1NGl β a W y)) := by
  set q := c (Sum.inl (pt 2)) with hq
  have hqs : q ∈ (φ₂).source := by rw [hcn]; exact hcs _
  -- the target of `ψ`
  have t1 : ∀ᶠ v in 𝓝 (φ₂ q), v + κ ∈ ψ.target ∧ dist ((φ₂).symm v) q < ρ := by
    refine Filter.Eventually.and
      ((continuous_id.add continuous_const).continuousAt.eventually (ψ.open_target.mem_nhds hκ)) ?_
    have h2 : ContinuousAt (φ₂).symm (φ₂ q) := (contMDiff_s2_symm (pt 2)).continuous.continuousAt
    have h3 := h2.eventually (ball_mem_nhds _ hρ)
    rw [(φ₂).left_inv hqs] at h3
    exact h3
  obtain ⟨d, hd, t2⟩ := Metric.eventually_nhds_iff.1 t1
  obtain ⟨e, he, s, hs, h3⟩ := p1kj_node_read (ψ := φ₂) hc hcn (continuousAt_extChartAt' hqs)
    (lt_min hd hρ)
  obtain ⟨ρ', hρ', h4⟩ := p1hf_exists_disc (hFm.and hFg)
  obtain ⟨s', hs', h5⟩ := p1he_exists_thin hρ'
  refine ⟨e, he, min s s', lt_min hs hs', fun a ha0 ha W W' hWs hW h1 h2 y =>
    ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · rw [p1kj_gl_side hy, p1kjGl, if_pos hy, h1]
  · obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ le_rfl hy
    rw [p1kj_gl_not hy, p1kjGl, if_neg hy]
    by_cases hb : p1kjB β a y = 0
    · rw [if_pos hb, hb, zero_smul, zero_add, sub_zero, one_smul, (φ₂).left_inv (hWs _), h2]
    · rw [if_neg hb]
      obtain ⟨z1, z2⟩ := p1kj_partner_disc hβ hy hb
      have a0 := ha.trans_le (min_le_left s s')
      have a1 := h3 a ha0 a0 y y1 y2 _ (Or.inl (hW (Sum.inl y)))
      have a2 := h3 a ha0 a0 _ z1 z2 _ (Or.inr (hW (Sum.inr _)))
      have a5 := h5 a ha0 (ha.trans_le (min_le_right _ _))
      have b1 := (h4 y y1 (y2.trans a5)).1 _ (a1.2.trans_le (min_le_right _ _))
      have b2 := (h4 _ z1 (z2.trans a5)).2 _ (a2.2.trans_le (min_le_right _ _))
      have c1 := t2 (mem_ball_iff_norm.2 (a1.1.trans_le (min_le_left _ _)))
      have c2 := t2 (mem_ball_iff_norm.2 (a2.1.trans_le (min_le_left _ _)))
      have c3 := t2 (mem_ball_iff_norm.2 (p1kj_comb (nodeSec_b_mem hβ (glLength a) (nodeU_chart y))
        (a1.1.trans_le (min_le_left _ _)) (a2.1.trans_le (min_le_left _ _))))
      rw [(h4 _ z1 (z2.trans a5)).2 _ c3.2, h1, h2, b1, b2, ψ.right_inv c1.1, ψ.right_inv c2.1,
        p1ng_phi_symm]
      congr 1
      module

/-- **The twist of the glued map on the two sides of the neck.** -/
theorem p1kj_twist (hβ : IsCutoff β) (T : P1hdTw twoSpheres) : ∃ s > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < s →
    ∀ y, (p1heSide β a y → p1hfC T a y = T.c (Sum.inl y)) ∧
      (¬ p1heSide β a y → p1hfC T a y = T.c (Sum.inr (p1ng1Inv (nodeSa_c a) y))) := by
  obtain ⟨ρ, hT⟩ := p1hf_exists_flat T
  obtain ⟨s, hs, h⟩ := p1he_exists_thin hT.pos
  refine ⟨s, hs, fun a ha0 ha y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨z1, z2⟩ := p1he_side_disc hβ (h a ha0 ha) hy
    refine p1hfC_main hT (h a ha0 ha) ?_
    have := p1he_inv_far (a := a) z1 z2
    rwa [p1he_inv_inv] at this
  · obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ (h a ha0 ha) hy
    rw [p1hfC_ghost hT y1 y2, p1he_theta]

end Glue

/-! ## 3. Algebra of the relation -/

section Alg

variable {β : ℝ → ℝ} {a : ℂ} {W W' W₁ W₁' : twoSpheres.S → S2} {Gm Gg Hm Hg : S2 → S2 → S2}
  {c : twoSpheres.S → S2} {r : ℝ}

/-- The relation determines `W'`, over `a`. -/
def P1kjSame (β : ℝ → ℝ) (a : ℂ) (W W' : twoSpheres.S → S2) : Prop :=
  (a = 0 → W = W') ∧ (a ≠ 0 → p1NGl β a W = p1NGl β a W')

lemma P1kjSame.symm (h : P1kjSame β a W W') : P1kjSame β a W' W :=
  ⟨fun e => (h.1 e).symm, fun e => (h.2 e).symm⟩

lemma P1kjSame.trans (h : P1kjSame β a W W') (h' : P1kjSame β a W' W₁) : P1kjSame β a W W₁ :=
  ⟨fun e => (h.1 e).trans (h'.1 e), fun e => (h.2 e).trans (h'.2 e)⟩

lemma P1kjRel.congr (h : P1kjRel β a Gm Gg W W') (h₁ : P1kjSame β a W W₁)
    (h₂ : P1kjSame β a W' W₁') : P1kjRel β a Gm Gg W₁ W₁' :=
  ⟨fun e => by rw [← h₁.1 e, ← h₂.1 e]; exact h.1 e,
    fun e => by rw [← h₁.2 e, ← h₂.2 e]; exact h.2 e⟩

/-- Two maps with the same image under the target maps agree. -/
lemma P1kjRel.unique (h : P1kjRel β a Gm Gg W W') (h' : P1kjRel β a Gm Gg W W₁) :
    P1kjSame β a W' W₁ := by
  refine ⟨fun e => funext fun z => ?_, fun e => funext fun y => ?_⟩
  · rcases z with y | y
    · exact (h.1 e y).1.trans (h'.1 e y).1.symm
    · exact (h.1 e y).2.trans (h'.1 e y).2.symm
  · by_cases hy : p1heSide β a y
    · exact ((h.2 e y).1 hy).trans ((h'.2 e y).1 hy).symm
    · exact ((h.2 e y).2 hy).trans ((h'.2 e y).2 hy).symm

/-- **The inverse relation**, for families which are inverse to each other near `c`. -/
lemma P1kjRel.inv (h : P1kjRel β a Gm Gg W W') (hc : P1kjClose β c r a W)
    (hm : ∀ y z, dist z (c (Sum.inl y)) < r → Hm y (Gm y z) = z)
    (hg : ∀ y z, dist z (c (Sum.inr y)) < r → Hg y (Gg y z) = z) : P1kjRel β a Hm Hg W' W := by
  refine ⟨fun e y => ?_, fun e y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := h.1 e y
    rw [h1, h2, hm _ _ (hc.1 e _), hg _ _ (hc.1 e _)]
    exact ⟨rfl, rfl⟩
  · rw [(h.2 e y).1 hy, hm _ _ ((hc.2 e y).1 hy)]
  · rw [(h.2 e y).2 hy, hg _ _ ((hc.2 e y).2 hy)]

end Alg

end GWMemoir
