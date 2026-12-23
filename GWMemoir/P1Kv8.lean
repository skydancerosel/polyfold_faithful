import GWMemoir.P1Kv7

/-!
# The coordinate change for a space of sections

Let `f : S → S²` and `A : S → PSL(2, ℂ)` be smooth on a surface `S`, and `E` an sc-Banach space of
sections `η_x` of `f*TS²` which has superposition operators with two arguments: for every smooth
`n(z, p, v)`, zero for `z` near the nodal points and for `p = v = 0`, the map
`(x, x') ↦ n(z, η_x(z), η_{x'}(z))` is an sc-smooth map `E × E → E`.  With the functions `n`, `m` of
`p1kv_geo` this gives sc-smooth `N`, `M : E × E → E`, such that for `y` near a given `y₀`, with the
centre `u = A · ex(η_y)` and the frame `Θ` of `P1Kv5`,

  `exp_u(Θ η_e) = A · ex(η_{X(y, e)})`,  `exp_u(Θ η_{Y(y, x)}) = A · ex(η_x)`,

`X(y, e) = y + e + N(y, e)`, `Y(y, x) = x - y + M(y, x - y)`, on balls whose radius does not depend
on `y`.

* **`p1kv_ops`**: this statement;
* `p1kv_small`: a tangent vector is small if its exponential image is near the base point.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- A tangent vector is small if its exponential image is near the base point. -/
theorem p1kv_small {ε : ℝ} (hε : 0 < ε) : ∃ e > 0, ∀ (q : S2) (v : E2),
    dist (p1NLoc.ex ⟨q, v⟩) q < e → ‖incD q v‖ < ε := by
  have h0 : ∀ q : S2, ContinuousAt (fun p : S2 × S2 => ‖p1hk1V ((p.1 : E3), (p.2 : E3))‖) (q, q) ∧
      p1hk1V ((q : E3), (q : E3)) = 0 := fun q => by
    refine ⟨(ContinuousAt.comp (g := p1hk1V) (f := fun p : S2 × S2 => ((p.1 : E3), (p.2 : E3)))
      (x := (q, q)) (p1hk1V_smooth (p1kj_self_img q)).continuousAt
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousAt).norm, ?_⟩
    rw [p1kv_V_eq, p1kj_inv_self, map_zero]
  have hloc : ∀ q : S2, ∃ e > 0, ∀ᶠ q' : S2 in 𝓝 q, ∀ w : S2, dist w q' < e →
      ‖p1hk1V ((q' : E3), (w : E3))‖ < ε := fun q => by
    have h1 := (h0 q).1.eventually (gt_mem_nhds (a := ε) (by
      change ‖p1hk1V ((q : E3), (q : E3))‖ < ε
      rw [(h0 q).2, norm_zero]; exact hε))
    rw [nhds_prod_eq] at h1
    obtain ⟨pa, hpa, pb, hpb, h3⟩ := eventually_prod_iff.1 h1
    obtain ⟨e, he, h4⟩ := Metric.eventually_nhds_iff.1 hpb
    refine ⟨e / 2, half_pos he, ?_⟩
    filter_upwards [hpa, ball_mem_nhds q (half_pos he)] with q' a1 a2 w hw
    refine h3 a1 (h4 ?_)
    have a3 : dist q' q < e / 2 := a2
    linarith [dist_triangle w q' q]
  choose e he h using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun q => {q' | ∀ w, dist w q' < e q →
      ‖p1hk1V ((q' : E3), (w : E3))‖ < ε}) fun q _ => h q
  have hne : t.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (ht (mem_univ (pt 0)))
    exact ⟨y, hy⟩
  refine ⟨t.inf' hne e, (Finset.lt_inf'_iff hne).2 fun y _ => he y, fun q v hv => ?_⟩
  obtain ⟨y', hy', h1⟩ := mem_iUnion₂.1 (ht (mem_univ q))
  have h2 := h1 _ (hv.trans_le (Finset.inf'_le e hy'))
  have h3 : p1NLocInv q (p1NLoc.ex ⟨q, v⟩) = v := p1NLocInv_ex _ _
  rwa [p1kv_V_eq, h3] at h2

section Ops

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  [T2Space S] [CompactSpace S]
  {f : S → S2} (hf : ContMDiff 𝐈 𝐈 ∞ f) {A : S → p1Conf3} (hA : ContMDiff 𝐈 p1I3 ∞ A)
  {L : LocalAddition E2 S2} {E : ScBanach} {η : E 0 → S → E2}

/-- **The superposition operators with two arguments.** -/
def P1kvSup (f : S → S2) (F : Finset S) (η : E 0 → S → E2) : Prop :=
  ∀ n : S × (E3 × E3) → E3, ContMDiff (𝐈.prod 𝓘(ℝ, E3 × E3)) 𝓘(ℝ, E3) ∞ n →
    (∀ z₀ ∈ F, ∀ᶠ z in 𝓝 z₀, ∀ w, n (z, w) = 0) → (∀ z, n (z, (0, 0)) = 0) →
    ∃ N : (E.prod E) 0 → E 0, IsScSmooth univ N ∧ ∀ (q : (E.prod E) 0) z, η (N q) z =
      retrD (f z) (n (z, (incD (f z) (η q.1 z), incD (f z) (η q.2 z))))

variable (hadd : ∀ x x' z, η (x + x') z = η x z + η x' z)
  (hinj : ∀ x x', η x = η x' → x = x')
  (hcont : ∀ x, Continuous fun z => incD (f z) (η x z))
  (hsmall : ∀ ε > 0, ∃ r > 0, ∀ x, ‖x‖ < r → ∀ z, ‖incD (f z) (η x z)‖ < ε)

set_option maxHeartbeats 1000000 in
-- the two operators and the two relations are treated at once
include hf hA hadd hinj hcont hsmall in
/-- **The coordinate change on a space of sections**, with radii which do not depend on the
centre. -/
theorem p1kv_ops (hL : P1kvInvd L) (F : Finset S) (hsup : P1kvSup f F η) {y₀ : E 0}
    (hF : ∀ z₀ ∈ F, f z₀ = pt 2 ∧ ∃ c₀, (∀ᶠ z in 𝓝 z₀, A z = c₀) ∧
      P1kjAff L (p1kvPsi (p1hdInv c₀)
        (φ₂ (p1Mob (p1hdInv c₀) (p1kvB f A z₀ (incD (f z₀) (η y₀ z₀))))))) :
    ∃ N M : (E.prod E) 0 → E 0, IsScSmooth univ N ∧ IsScSmooth univ M ∧
      N (y₀, 0) = 0 ∧ M (y₀, 0) = 0 ∧ (∀ z₀ ∈ F, ∀ᶠ z in 𝓝 z₀, ∀ q, η (N q) z = 0) ∧
      (∀ z (q : (E.prod E) 0), η q.1 z = 0 → η q.2 z = 0 → η (N q) z = 0 ∧ η (M q) z = 0) ∧
      ∃ ρ > 0, ∀ y, ‖y - y₀‖ < ρ →
        (∀ e, ‖e‖ < ρ → ∀ z, L.ex ⟨p1kvB f A z (incD (f z) (η y z)),
          p1kvTh f A z (η y z) (η e z)⟩ = p1kvB f A z (incD (f z) (η (p1kvX N y e) z))) ∧
        ∀ x, ‖x - y‖ < ρ → p1kvX N y (p1kvY M y x) = x := by
  obtain ⟨n, m, hn, hm, hnz, hn0, ρ, hρ, H⟩ := p1kv_geo hf hA hL F (hcont y₀) hF
  obtain ⟨N, hN, eN⟩ := hsup n hn (fun z₀ hz₀ => (hnz z₀ hz₀).mono fun z h w => (h w).1)
    fun z => (hn0 z).1
  obtain ⟨M, hM, eM⟩ := hsup m hm (fun z₀ hz₀ => (hnz z₀ hz₀).mono fun z h w => (h w).2)
    fun z => (hn0 z).2
  have h00 : ∀ z (q : (E.prod E) 0), η q.1 z = 0 → η q.2 z = 0 → η (N q) z = 0 ∧ η (M q) z = 0 :=
    fun z q h1 h2 => by
      rw [eN, eM, h1, h2, map_zero, (hn0 z).1, (hn0 z).2, map_zero]; exact ⟨rfl, rfl⟩
  have hsub : ∀ x x' z, η (x - x') z = η x z - η x' z := fun x x' z => by
    have := hadd (x - x') x' z
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  obtain ⟨r, hr, hr'⟩ := hsmall ρ hρ
  have cM : Continuous fun p : E 0 × E 0 => M (p.1, p.2) :=
    (continuousOn_univ.1 hM.isSc1.isSc0.continuousOn_base).comp
      (continuous_fst.prodMk continuous_snd)
  have hη0 : ∀ z, η 0 z = 0 := fun z => by
    have := hadd 0 0 z
    rw [add_zero] at this
    exact left_eq_add.1 this
  have rel1 : ∀ y e, ‖y - y₀‖ < r → (∀ z, ‖incD (f z) (η e z)‖ < ρ) → ∀ z,
      L.ex ⟨p1kvB f A z (incD (f z) (η y z)), p1kvTh f A z (η y z) (η e z)⟩ =
        p1kvB f A z (incD (f z) (η (p1kvX N y e) z)) := fun y e hy he z => by
    have h1 := (H z (η y z) (η e z) (by
      have := hr' _ hy z
      rwa [hsub, map_sub] at this) (he z)).1
    refine h1.trans ?_
    rw [p1kvX, hadd, hadd, eN]
  have rel2 : ∀ y x, ‖y - y₀‖ < r → ‖x - y‖ < r → ∀ z,
      L.ex ⟨p1kvB f A z (incD (f z) (η y z)), p1kvTh f A z (η y z) (η (p1kvY M y x) z)⟩ =
        p1kvB f A z (incD (f z) (η x z)) := fun y x hy hx z => by
    have h1 := (H z (η y z) (η (x - y) z) (by
      have := hr' _ hy z
      rwa [hsub, map_sub] at this) (hr' _ hx z)).2
    have e1 : η (p1kvY M y x) z = η (x - y) z + retrD (f z) (m (z, (incD (f z) (η y z),
        incD (f z) (η (x - y) z)))) := by rw [p1kvY, hadd, eM]
    have e2 : η y z + η (x - y) z = η x z := by rw [hsub]; abel
    rw [e2] at h1
    rw [e1]; exact h1
  have hM0 : M (y₀, 0) = 0 := by
    have h1 : p1kvY M y₀ y₀ = 0 := hinj _ _ (funext fun z => by
      refine (p1kv_ex_inj hf hA hL (z := z) (p := η y₀ z) ?_).trans (hη0 z).symm
      refine (rel2 y₀ y₀ (by rw [sub_self, norm_zero]; exact hr)
        (by rw [sub_self, norm_zero]; exact hr) z).trans ?_
      rw [map_zero]; exact (L.ex_zero _).symm)
    rwa [p1kvY, sub_self, zero_add] at h1
  have hN0 : N (y₀, 0) = 0 := by
    have h1 : p1kvX N y₀ 0 = y₀ := hinj _ _ (funext fun z => by
      have k := rel1 y₀ 0 (by rw [sub_self, norm_zero]; exact hr)
        (fun z => by rw [hη0, map_zero, norm_zero]; exact hρ) z
      rw [hη0, map_zero] at k
      exact (p1kvB_inj' ((L.ex_zero _).symm.trans k)).symm)
    rw [p1kvX, add_zero] at h1
    exact add_eq_left.1 h1
  have hvM : ∃ l > 0, ∀ y v, ‖y - y₀‖ < l → ‖v‖ < l → ∀ z,
      ‖incD (f z) (η (v + M (y, v)) z)‖ < ρ := by
    obtain ⟨l, hl, h⟩ := p1kv_near2 (f := fun p : E 0 × E 0 => p.2 + M (p.1, p.2))
      (continuous_snd.add cM) (y₀ := y₀) (z₀ := 0) (w := 0) (by
        change (0 : E 0) + M (y₀, 0) = 0; rw [hM0, add_zero]) hr
    refine ⟨l, hl, fun y v hy hv => hr' _ ?_⟩
    have := h y v hy (by rwa [sub_zero])
    rwa [sub_zero] at this
  obtain ⟨l, hl, hl'⟩ := hvM
  refine ⟨N, M, hN, hM, hN0, hM0, fun z₀ hz₀ => (hnz z₀ hz₀).mono fun z h q => by
    rw [eN, (h _).1, map_zero],
    h00, min r l, lt_min hr hl, fun y hy => ⟨fun e he => ?_, fun x hx => ?_⟩⟩
  · exact rel1 y e (hy.trans_le (min_le_left _ _)) (hr' _ (he.trans_le (min_le_left _ _)))
  · refine hinj _ _ (funext fun z => ?_)
    have h1 := rel1 y (p1kvY M y x) (hy.trans_le (min_le_left _ _))
      (hl' _ _ (hy.trans_le (min_le_right _ _)) (hx.trans_le (min_le_right _ _))) z
    exact p1kvB_inj' (h1.symm.trans (rel2 y x (hy.trans_le (min_le_left _ _))
      (hx.trans_le (min_le_left _ _)) z))

end Ops

end GWMemoir
