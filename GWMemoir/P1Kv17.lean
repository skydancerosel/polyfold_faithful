import GWMemoir.P1Kv16
import GWMemoir.P1Kj23

/-!
# Charts at a given map on the chain, with equal poles at the two nodes

Let `u` be a normalized map on the chain `A – B – C`.  There is a twisted chart `D` with
`u = A · ex(η_y)`, `‖y‖ < D.r`, such that, if `u` takes the same value at the two nodes, then the
Möbius maps `A_1`, `A_2` of the twist at the two nodes satisfy `A_1(-e₂) = A_2(-e₂)`: on the sphere
`B` the twist of the approximation has values in the rotations, which commute with the antipodal
map, and the change of the centre multiplies it near the nodes by translations with the fixed point
`-e₂`.

* `p1kvc_appr`, `p1kvc_centres`: the approximation and the centres, with this property;
* **`p1kvc_exists_D`**: the charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "𝕊" => p1jcSph jStd

/-- A rotation commutes with the antipodal map. -/
lemma p1kv_rot_neg {c : p1Conf3} (h : P1hdIsRot c) (w : S2) : p1Mob c (-w) = -p1Mob c w := by
  obtain ⟨R, -, hR⟩ := h
  rw [hR, hR]
  exact Subtype.ext (by
    rw [rotS_coe]
    change R (-(w : E3)) = -((rotS R w : S2) : E3)
    rw [map_neg, rotS_coe])

/-- The translation `A_{e₂, v}` fixes `-e₂`. -/
lemma p1kv_tr_pole (v : E2) : p1Mob (p1hiA (pt 2) v) (-pt 2) = -pt 2 := by
  have hc : p1lCen (pt 2) = ((pt 2 : S2) : E3) := p1lCen_eq_pt (by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (pt 2 : S2)]; norm_num)
  rw [p1hiA_apply]
  refine Subtype.ext ?_
  rw [p1hiT_coe (norm_p1lCen _) (inner_p1hiW _ v), hc]
  exact p1hiF_neg (norm_eq_of_mem_sphere (pt 2)) _

section Chain

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

/-- The pole condition, on the sphere `B`. -/
lemma p1kvPole_iff (T : P1hdTw chain3.X) : P1kvPole T ↔
    p1Mob (T.c (NTSph.comp chain3.k 1 (pt 2))) (-pt 2) =
      p1Mob (T.c (NTSph.comp chain3.k 1 (-pt 2))) (-pt 2) := by
  obtain ⟨-, -, -, -, e1, e2⟩ := p1kjc_twist_near T
  unfold P1kvPole
  rw [e1, ← e2]; rfl

include hσ in
/-- **The approximation on the chain** `p1hi_appr_chain`, with equal poles. -/
theorem p1kvc_appr {u : chain3.X.S → S2} {d : ℝ} (hreg : P1jcReg chain3.X 3 d u) (hd : 0 < d)
    (hd' : d ≤ 2 * Real.pi) (hm : ∀ x y, s(x, y) ∈ chain3.X.nodes → u x = u y)
    (hA0 : chain3.X.area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA)
    (hA1 : chain3.X.area omS2 u (NTSph.comp chain3.k 1 (pt 0)) = 0)
    (hA2 : chain3.X.area omS2 u (NTSph.comp chain3.k 2 (pt 0)) = 0) :
    ∃ K : Set p1Conf3, IsCompact K ∧ ∀ e > 0, ∃ B : P1hdTw chain3.X, (∀ y, B.c y ∈ K) ∧
      (∀ y, dist (u y) (B.act ntCentre3.fold y) < e) ∧
      (∀ l, B.act ntCentre3.fold (C.σ l) = u (C.σ l)) ∧
      (u (NTSph.comp chain3.k 1 (pt 2)) = u (NTSph.comp chain3.k 1 (-pt 2)) → P1kvPole B) := by
  classical
  have hm1 : u (NTSph.comp chain3.k 0 (pt 2)) = u (NTSph.comp chain3.k 1 (pt 2)) :=
    hm _ _ (by rw [chain3_nodes]; exact Or.inl rfl)
  have hm2 : u (NTSph.comp chain3.k 1 (-pt 2)) = u (NTSph.comp chain3.k 2 (pt 2)) :=
    hm _ _ (by rw [chain3_nodes]; exact Or.inr rfl)
  obtain ⟨c₀, hc₀r, hc₀⟩ := p1hd_exists_rot (pt 2) (u (NTSph.comp chain3.k 0 (pt 2)))
  refine ⟨_, p1hd_isCompact_mul c₀, fun e he => ?_⟩
  set e' := min e 1 with he'
  have he'0 : 0 < e' := lt_min he one_pos
  have hc : ∀ v : Fin (chain3.k + 1), Continuous fun y => u (NTSph.comp chain3.k v y) := fun v =>
    hreg.continuous.comp (NTSph.continuous_comp _ v)
  obtain ⟨v₀, hv₀, hv₀d, hv₀2, hv₀0, hv₀1⟩ := p1hi_approx_main (hc 0) hc₀ he'0
  obtain ⟨v₁, hv₁, hv₁d, hv₁e⟩ := p1hi_approx_ghost (hc 1) {pt 2, -pt 2} he'0
  obtain ⟨v₂, hv₂, hv₂d, hv₂e⟩ := p1hi_approx_ghost (hc 2) {pt 2} he'0
  let w : Fin 3 → S2 → S2 := ![v₀, v₁, v₂]
  have hws : ∀ v, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (w v) := fun v => by
    fin_cases v
    exacts [hv₀, hv₁, hv₂]
  have hwd : ∀ (v : Fin 3) y, dist (u (NTSph.comp chain3.k v y)) (w v y) < e' := fun v y => by
    rw [dist_comm]
    fin_cases v
    exacts [hv₀d y, hv₁d y, hv₂d y]
  let V : chain3.X.S → S2 := fun y => w (NTSph.proj chain3.k y).1 (NTSph.proj chain3.k y).2
  have hVc : ∀ (v : Fin 3) y, V (NTSph.comp chain3.k v y) = w v y := fun v y =>
    congrArg (fun q : Fin 3 × S2 => w q.1 q.2) (NTSph.proj_comp (k := chain3.k) v y)
  have hVs : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 V y := fun y => by
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
    refine (NTSph.contMDiffAt_comp_iff chain3.k v _ z).2 ?_
    refine ((hws v z).of_le (by simp)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun y => hVc v y
  have hVd : ∀ y, dist (u y) (V y) < e' := fun y => by
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
    exact (congrArg (dist (u _)) (hVc v z)).le.trans_lt (hwd v z)
  have harea : ∀ v : Fin 3, (𝕊).area omS2 (w v) (pt 0) =
      chain3.X.area omS2 u (NTSph.comp chain3.k v (pt 0)) := fun v => by
    have := p1hi_area_chain hVs hreg hd hd' (fun y => (hVd y).trans_le (min_le_right _ _)) v (pt 0)
    rwa [funext (hVc v)] at this
  have n1 := hv₁e (pt 2) (by simp)
  have n1' := hv₁e (-pt 2) (by simp)
  obtain ⟨B, hB, -, hB0, hB1⟩ := p1hd_twist_chain (u := w) hws ((harea 0).trans hA0)
    ((harea 1).trans hA1) ((harea 2).trans hA2) (c₀ := c₀) hv₀2
    (n1.mono fun y hy => hy.trans (hm1.symm.trans hc₀.symm))
    (n1'.mono fun y hy => hy.trans n1'.self_of_nhds.symm)
    ((hv₂e (pt 2) (by simp)).mono fun y hy => hy.trans (hm2.symm.trans n1'.self_of_nhds.symm))
  refine ⟨B, fun y => ?_, fun y => ?_, fun l => ?_, fun hval => ?_⟩
  · obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
    by_cases hv : v = 0
    · subst hv; obtain ⟨ρ, hρ, h⟩ := hB0 z; exact ⟨ρ, hρ, Or.inl h⟩
    · obtain ⟨ρ, hρ, h⟩ := hB1 v hv z; exact ⟨ρ, hρ, Or.inr h⟩
  · obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
    have h1 : B.act ntCentre3.fold (NTSph.comp chain3.k v z) = w v z := hB v z
    exact (congrArg (dist (u _)) h1).le.trans_lt ((hwd v z).trans_le (min_le_left _ _))
  · obtain ⟨e₁, hσ⟩ := hσ
    rw [hσ]
    change B.act ntCentre3.fold (ntSig3 (Fin.cast e₁ l)) = u (ntSig3 (Fin.cast e₁ l))
    generalize Fin.cast e₁ l = i
    fin_cases i
    · exact (hB 0 (pt 0)).trans hv₀0
    · exact (hB 0 (pt 1)).trans hv₀1
  · -- the two rotations have the same value at `e₂`
    have hrot : ∀ z : S2, P1hdIsRot (B.c (NTSph.comp chain3.k 1 z)) := fun z => by
      obtain ⟨ρ, hρ, h⟩ := hB1 1 (by decide) z
      have h' : B.c (NTSph.comp chain3.k 1 z) = p1hdMul ρ c₀ := h
      rw [h']; exact hρ.mul hc₀r
    have hval' : ∀ z : S2, p1Mob (B.c (NTSph.comp chain3.k 1 z)) (pt 2) = v₁ z := fun z => by
      have h1 : p1Mob (B.c (NTSph.comp chain3.k 1 z)) (ntCentre3.fold (NTSph.comp chain3.k 1 z)) =
        v₁ z := hB 1 z
      have h2 : ntCentre3.fold (NTSph.comp chain3.k 1 z) = pt 2 := p1kjcBs_ghost (by decide) z
      rwa [h2] at h1
    refine (p1kvPole_iff B).2 ?_
    rw [p1kv_rot_neg (hrot _), p1kv_rot_neg (hrot _), hval', hval', n1.self_of_nhds,
      n1'.self_of_nhds, hval]

/-- The change of the centre keeps the poles. -/
theorem p1kvc_recentre (B : P1hdTw chain3.X) (x : (ntEuSc C) 0) :
    ∃ K : Set p1Conf3, IsCompact K ∧ ∀ ε > 0, ∃ (S : P1hdTw chain3.X) (y : (ntEuSc C) 0), ‖y‖ < ε ∧
      (∀ z, S.c z ∈ K) ∧ S.act (fun z => p1NLoc.ex ⟨ntCentre3.fold z, ntocEta C y z⟩) =
        (B.act fun z => p1NLoc.ex ⟨ntCentre3.fold z, ntocEta C x z⟩) ∧
      (P1kvPole B → P1kvPole S) := by
  obtain ⟨K, hK, h⟩ := p1hi_twist_cpt (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    ntCentre3.contMDiff_fold chain3.chartsOnto (nt_discsInCharts C) B (‖x‖ + 1)
  refine ⟨K, hK, fun ε hε => ?_⟩
  obtain ⟨x', hx', hf⟩ := p1hi_dense_tree C x (lt_min hε one_pos)
  obtain ⟨hc, -, hr, -⟩ := ntocEta_spec C x'
  refine ⟨B.mul hf.tw, x - x', hx'.trans_le (min_le_left _ _), h _ x'.1 hf hc hr ?_, ?_,
    fun hP => ?_⟩
  · have h1 := norm_sub_norm_le x' x
    rw [norm_sub_rev] at h1
    have h2 := hx'.trans_le (min_le_right _ _)
    change ‖x'‖ ≤ _
    linarith
  · have e : ntocEta C (x - x') = fun y => ntocEta C x y - ntocEta C x' y := by
      have h1 : ntKEta C (x - x') + ntKEta C x' = ntKEta C x := by
        rw [← ntKEta_add, sub_add_cancel]
      rw [p1hi_eta_eq, p1hi_eta_eq, p1hi_eta_eq, ← h1]
      funext y
      exact (add_sub_cancel_right _ _).symm
    rw [e]
    exact p1hi_shift B hf (ntocEta C x)
  · rw [p1kvPole_iff] at hP ⊢
    have key : ∀ z : S2, p1Mob ((B.mul hf.tw).c (NTSph.comp chain3.k 1 z)) (-pt 2) =
        p1Mob (B.c (NTSph.comp chain3.k 1 z)) (-pt 2) := fun z => by
      change p1Mob (p1hdMul _ (p1hiA (ntCentre3.fold (NTSph.comp chain3.k 1 z)) _)) _ = _
      have h2 : ntCentre3.fold (NTSph.comp chain3.k 1 z) = pt 2 := p1kjcBs_ghost (by decide) z
      rw [p1Mob_p1hdMul, h2, p1kv_tr_pole]
    rw [key, key, hP]

include hσ in
/-- **The centres near a map on the chain**, with equal poles. -/
theorem p1kvc_centres {u : chain3.X.S → S2} (hreg : P1jcReg chain3.X 3 (C.δ 0) u)
    (hm : ∀ x y, s(x, y) ∈ chain3.X.nodes → u x = u y)
    (hA0 : chain3.X.area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA)
    (hA1 : chain3.X.area omS2 u (NTSph.comp chain3.k 1 (pt 0)) = 0)
    (hA2 : chain3.X.area omS2 u (NTSph.comp chain3.k 2 (pt 0)) = 0) :
    ∃ K : Set p1Conf3, IsCompact K ∧ ∀ ε > 0, ∃ (S : P1hdTw chain3.X) (y : (ntEuSc C) 0), ‖y‖ < ε ∧
      (∀ z, S.c z ∈ K) ∧ S.act (fun z => p1NLoc.ex ⟨ntCentre3.fold z, ntocEta C y z⟩) = u ∧
      (u (NTSph.comp chain3.k 1 (pt 2)) = u (NTSph.comp chain3.k 1 (-pt 2)) → P1kvPole S) := by
  obtain ⟨K, hK, h1⟩ := p1kvc_appr C hσ hreg C.hδ0 (C.hδ 0).le hm hA0 hA1 hA2
  obtain ⟨e, he, h2⟩ := p1hi_near_img hK
  obtain ⟨B, hB, hd, hv, hP⟩ := h1 e he
  obtain ⟨x, hx⟩ := p1hi_tree C ntocStd_ntCentre3 (p1hi_act_reg B.inv C.h0 hreg hm)
    (h2 B ntCentre3.fold u hB hd) fun l => by
      have h3 := congrFun (B.inv_act_act ntCentre3.fold) (C.σ l)
      change p1Mob _ (B.act ntCentre3.fold (C.σ l)) = _ at h3
      rw [hv] at h3
      exact h3
  have h4 : B.act (fun z => p1NLoc.ex ⟨ntCentre3.fold z, ntocEta C x z⟩) = u := by
    rw [funext hx, B.act_inv_act]
  obtain ⟨K', hK', h5⟩ := p1kvc_recentre C B x
  refine ⟨K', hK', fun ε hε => ?_⟩
  obtain ⟨S, y, hy, hS, h6, h7⟩ := h5 ε hε
  exact ⟨S, y, hy, hS, h6.trans h4, fun hu => h7 (hP hu)⟩

end Chain

/-- **A normalized map on the chain lies in a chart of the family over `a = 0`, with equal poles at
the two nodes** if the nodal values agree. -/
theorem p1kvc_exists_D (B : P1hiBase) (Q : P1hiExt B) (m : Fin 3) {w₀ w₁ : S2}
    {u : C(chain3.X.S, S2)} (hu : u ∈ p1hiGoodC (B.CC.δ 0) w₀ w₁) :
    ∃ D : P1hhDat, P1hhOK B.CC D ∧ P1hiCc B D.r ∧ Q.QC D ∧ D.lab = p1cdTau m ∧
      ∃ y : (ntEuSc B.CC) 0, ‖y‖ < D.r ∧ D.A.act (p1hhU B.CC y) = u ∧
        (u (NTSph.comp chain3.k 1 (pt 2)) = u (NTSph.comp chain3.k 1 (-pt 2)) → P1kvPole D.A) := by
  obtain ⟨rC, hrC, hCc⟩ := p1hi_exists_Cc B
  have qC := (p1hiSmC_of_rad B.CC (Q := fun r => P1hiCc B r) hrC fun r _ h => hCc r h).and _ Q.smC
  obtain ⟨r₁, hr₁, hQ⟩ := qC
  have hst : P1csgStab B.CC := by obtain ⟨e, hσ⟩ := B.C_hσ; exact p1corner_stab e hσ
  have he : ∀ (S : P1hdTw chain3.X) (y : (ntEuSc B.CC) 0), S.act (p1hhU B.CC y) =
      S.act fun z => p1NLoc.ex ⟨ntCentre3.fold z, ntocEta B.CC y z⟩ := fun S y => by
    unfold p1hhU; rw [B.C_hL]; rfl
  obtain ⟨hreg, hm, hA0, hA1, hA2, hl0, hl1, hval, -⟩ := hu
  obtain ⟨K, hK, hcen⟩ := p1kvc_centres B.CC B.C_hσ hreg hm hA0 hA1 hA2
  obtain ⟨r₀, hr₀, hok⟩ := p1hi_ok_unifC B.CC B.C_hL hst hreg hA0 hA1 hA2 hl0 hl1 hval hK
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  obtain ⟨S, y, hy, hS, hSu, hP⟩ := hcen _ hr
  obtain ⟨s₁, s₀, hs₀, hok⟩ := hok S hS y (hy.trans_le (min_le_left _ _)) ((he S y).trans hSu)
    (p1cdTau m)
  obtain ⟨s₂, hs₂, hq⟩ := hQ _ (hok _ s₀ hr hs₀ (min_le_left _ _) le_rfl) (min_le_right _ _)
  have hs : 0 < min s₀ s₂ := lt_min hs₀ hs₂
  obtain ⟨q1, q2⟩ := hq (min s₀ s₂) hs (min_le_right _ _) (min_le_left _ _)
  exact ⟨_, hok (min r₀ r₁) (min s₀ s₂) hr hs (min_le_left _ _) (min_le_left _ _), q1, q2, rfl,
    y, hy,
    (he S y).trans hSu, hP⟩

end GWMemoir
