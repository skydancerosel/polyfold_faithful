import GWMemoir.P1Hi7

/-!
# Twisted centres near a stable map on a tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.  A stable map
`u` on two spheres or on the chain of three spheres, with the area `∫ ω` on the main sphere and `0` on
the others, is approximated by twisted centres `B · u₀` with the same values at the slice points `e₀`,
`e₁`, for twists with values in one compact set.  Hence `u = S · ex_{u₀}(η_y)` with `y` as small as one
likes and `S` in one compact set.

* **`p1hi_approx_germs`**: smooth approximation of a map of the sphere with a prescribed germ at each
  point of a finite set; `p1hi_approx_main`, `p1hi_approx_ghost`;
* `P1hiAppr C u`: approximation by twisted centres with values in a compact set;
  **`p1hi_centres_of`**: then `u = S · ex_{u₀}(η_y)`, `‖y‖ < ε`, `S` in one compact set;
* **`p1hi_appr_two`**, **`p1hi_appr_chain`**: the approximation for two spheres and for the chain.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "𝕊" => p1jcSph jStd

/-! ## 1. Approximation with germs -/

/-- **Smooth approximation of a map of the sphere with prescribed germs** `G_p` at the points `p` of
a finite set. -/
theorem p1hi_approx_germs {f : S2 → S2} (hf : Continuous f) (P : Finset S2) (G : S2 → S2 → S2)
    (hG : ∀ p ∈ P, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (G p)) (hGp : ∀ p ∈ P, G p p = f p) {ε : ℝ}
    (hε : 0 < ε) : ∃ v : S2 → S2, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v ∧
      (∀ y, dist (v y) (f y) < ε) ∧ ∀ p ∈ P, ∀ᶠ y in 𝓝 p, v y = G p y := by
  classical
  obtain ⟨U, hU, hd⟩ := P.finite_toSet.t2_separation
  let R : S2 → S2 := fun y => if h : ∃ p ∈ P, y ∈ U p then G h.choose y else f y
  have hR : ∀ p ∈ P, ∀ y ∈ U p, R y = G p y := fun p hp y hy => by
    have h : ∃ p ∈ P, y ∈ U p := ⟨p, hp, hy⟩
    have e : h.choose = p := by
      by_contra hne
      exact (Set.disjoint_left.1 (hd (Finset.mem_coe.2 h.choose_spec.1) (Finset.mem_coe.2 hp) hne))
        h.choose_spec.2 hy
    change (if h : ∃ p ∈ P, y ∈ U p then G h.choose y else f y) = _
    rw [dif_pos h, e]
  have hRe : ∀ p ∈ P, ∀ᶠ y in 𝓝 p, R y = G p y := fun p hp => by
    filter_upwards [(hU p).2.mem_nhds (hU p).1] with y hy using hR p hp y hy
  obtain ⟨v, h1, h2, h3⟩ := p1hi_approx hf (R := R) P (fun p hp => by
      filter_upwards [(hRe p hp).eventually_nhds] with y hy
      exact (hG p hp y).congr_of_eventuallyEq hy)
    (fun p hp => (hR p hp p (hU p).1).trans (hGp p hp)) hε
  exact ⟨v, h1, h2, fun p hp => ((h3 p hp).and (hRe p hp)).mono fun y hy => hy.1.trans hy.2⟩

/-- **Approximation on the main sphere**: a Möbius map near `e₂`, the same values at `e₀`, `e₁`. -/
theorem p1hi_approx_main {f : S2 → S2} (hf : Continuous f) {c₀ : p1Conf3}
    (hc : p1Mob c₀ (pt 2) = f (pt 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : S2 → S2, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v ∧ (∀ y, dist (v y) (f y) < ε) ∧
      (∀ᶠ y in 𝓝 (pt 2 : S2), v y = p1Mob c₀ y) ∧ v (pt 0) = f (pt 0) ∧ v (pt 1) = f (pt 1) := by
  classical
  obtain ⟨v, h1, h2, h3⟩ := p1hi_approx_germs hf {pt 0, pt 1, pt 2}
    (fun p => if p = pt 2 then p1Mob c₀ else fun _ => f p)
    (fun p _ => by
      by_cases h : p = pt 2
      · rw [if_pos h]; exact (p1MobAut c₀).smooth_φ
      · rw [if_neg h]; exact contMDiff_const)
    (fun p _ => by
      by_cases h : p = pt 2
      · rw [if_pos h, h]; exact hc
      · rw [if_neg h]) hε
  refine ⟨v, h1, h2, ?_, ?_, ?_⟩
  · filter_upwards [h3 (pt 2) (by simp)] with y hy
    rwa [if_pos rfl] at hy
  · have := (h3 (pt 0) (by simp)).self_of_nhds
    rwa [if_neg pt0_ne_pt2] at this
  · have := (h3 (pt 1) (by simp)).self_of_nhds
    rwa [if_neg p1hi_ne12] at this

/-- **Approximation on the other spheres**: constant near the points of a finite set. -/
theorem p1hi_approx_ghost {f : S2 → S2} (hf : Continuous f) (P : Finset S2) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : S2 → S2, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v ∧ (∀ y, dist (v y) (f y) < ε) ∧
      ∀ p ∈ P, ∀ᶠ y in 𝓝 p, v y = f p :=
  p1hi_approx_germs hf P (fun p _ => f p) (fun _ _ => contMDiff_const) (fun _ _ => rfl) hε

/-! ## 2. From the approximation to the charts -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The approximation by twisted centres**: twists `B` with values in one compact set, `B · c` as
near to `u` as one likes and equal to `u` at the stabilization points of the chart. -/
def P1hiAppr (u : T.X.S → S2) : Prop :=
  ∃ K : Set p1Conf3, IsCompact K ∧ ∀ e > 0, ∃ B : P1hdTw T.X, (∀ y, B.c y ∈ K) ∧
    (∀ y, dist (u y) (B.act c.fold y) < e) ∧ ∀ l, B.act c.fold (C.σ l) = u (C.σ l)

/-- The twists preserve the regularity and the matching condition. -/
theorem p1hi_act_reg (A : P1hdTw T.X) {d : ℝ} (hd : 0 ≤ d) {u : T.X.S → S2}
    (h : P1jcReg T.X 3 d u) (hm : ∀ x y, s(x, y) ∈ T.X.nodes → u x = u y) :
    NTOCReg d (A.act u) where
  continuous := A.act_continuous h.continuous
  nodal x hx := by
    obtain ⟨p, hp, hxp⟩ := hx
    exact p1hf_isClassNear hd h.continuous (h.nodal p hp x hxp) (A.near hp hxp)
  regular x hx := p1hf_isHlocNear A.smooth h.continuous
    (h.regular x fun p hp hxp => hx ⟨p, hp, hxp⟩)
  matching x y hxy := A.act_node hxy (hm x y hxy)

/-- **Every map which is approximated by twisted centres is `S · ex_c(η_y)`** with `y ∈ E_c` as small
as one likes, for twists `S` with values in one compact set. -/
theorem p1hi_centres_of (hstd : NTOCStd c) {u : T.X.S → S2} (hreg : P1jcReg T.X 3 (C.δ 0) u)
    (hm : ∀ x y, s(x, y) ∈ T.X.nodes → u x = u y) (h : P1hiAppr C u) :
    ∃ K : Set p1Conf3, IsCompact K ∧ ∀ ε > 0, ∃ (S : P1hdTw T.X) (y : (ntEuSc C) 0), ‖y‖ < ε ∧
      (∀ z, S.c z ∈ K) ∧ S.act (fun z => p1NLoc.ex ⟨c.fold z, ntocEta C y z⟩) = u := by
  obtain ⟨K, hK, h1⟩ := h
  obtain ⟨e, he, h2⟩ := p1hi_near_img hK
  obtain ⟨B, hB, hd, hv⟩ := h1 e he
  obtain ⟨x, hx⟩ := p1hi_tree C hstd (p1hi_act_reg B.inv C.h0 hreg hm) (h2 B c.fold u hB hd)
    fun l => by
      have h3 := congrFun (B.inv_act_act c.fold) (C.σ l)
      change p1Mob _ (B.act c.fold (C.σ l)) = _ at h3
      rw [hv] at h3
      exact h3
  have h4 : B.act (fun z => p1NLoc.ex ⟨c.fold z, ntocEta C x z⟩) = u := by
    rw [funext hx, B.act_inv_act]
  obtain ⟨K', hK', h5⟩ := p1hi_recentre_tree C B x
  refine ⟨K', hK', fun ε hε => ?_⟩
  obtain ⟨S, y, hy, hS, h6⟩ := h5 ε hε
  exact ⟨S, y, hy, hS, h6.trans h4⟩

end Tree

/-! ## 3. Two spheres -/

/-- A map on `twoSpheres` of class `(3, δ)` read on the tree of two spheres. -/
lemma p1hi_reg_tree2 {u : S22 → S2} {d : ℝ} (h : P1jcReg twoSpheres 3 d u) :
    P1jcReg sphTree2.X 3 d u :=
  ⟨h.1, fun p hp => h.2 p (by rw [← p1nb_nodes]; exact hp),
    fun x hx => h.3 x fun p hp => hx p (by rw [p1nb_nodes]; exact hp)⟩

/-- **The approximation on two spheres**, with the slice points `e₀`, `e₁`. -/
theorem p1hi_appr_two (C : NTChart sphTree2 ntCentre2) (hσ : ∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e)
    {u : S22 → S2} {d : ℝ} (hreg : P1jcReg twoSpheres 3 d u) (hd : 0 < d) (hd' : d ≤ 2 * Real.pi)
    (hm : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)))
    (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA)
    (hghost : twoSpheres.area omS2 u (Sum.inr (pt 0)) = 0) : P1hiAppr C u := by
  classical
  obtain ⟨c₀, -, hc₀⟩ := p1hd_exists_rot (pt 2) (u (Sum.inl (pt 2)))
  refine ⟨_, p1hd_isCompact_mul c₀, fun e he => ?_⟩
  set e' := min e 1 with he'
  have he'0 : 0 < e' := lt_min he one_pos
  obtain ⟨v₁, hv₁, hv₁d, hv₁2, hv₁0, hv₁1⟩ := p1hi_approx_main (f := fun y => u (Sum.inl y))
    (hreg.continuous.comp continuous_inl) hc₀ he'0
  obtain ⟨v₂, hv₂, hv₂d, hv₂e⟩ := p1hi_approx_ghost (f := fun y => u (Sum.inr y))
    (hreg.continuous.comp continuous_inr) {pt 2} he'0
  let v : S22 → S2 := Sum.elim v₁ v₂
  have hvd : ∀ y, dist (u y) (v y) < e' := by
    rintro (y | y)
    · rw [dist_comm]; exact hv₁d y
    · rw [dist_comm]; exact hv₂d y
  have hvs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v := ContMDiff.sumElim hv₁ hv₂
  have hv1 : ∀ y : S22, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y := fun y => (hvs y).of_le (by simp)
  have harea : ∀ z : twoSpheres.S, twoSpheres.area omS2 u z = twoSpheres.area omS2 v z :=
    fun z => p1hf_area_near hreg hd hd' z hv1 (fun y _ => (hvd y).trans_le (min_le_right _ _))
      fun y hy z' hz' => p1hf_nodal_eq _ z y z' hy hz'
  obtain ⟨B, hB, -, hB1, hB2⟩ := p1hd_twist_tree2 (u := v) hv₁ hv₂
    ((p1hf_area_inl hv1 (pt 0)).symm.trans ((harea _).symm.trans hmain))
    ((p1hf_area_inr hv1 (pt 0)).symm.trans ((harea _).symm.trans hghost)) (c₀ := c₀) hv₁2
    ((hv₂e (pt 2) (by simp)).mono fun y hy => hy.trans (hm.symm.trans hc₀.symm))
  have hB' : ∀ y : S22, B.act ntCentre2.fold y = v y := fun y => by
    rw [ntCentre2_fold]; exact hB y
  refine ⟨B, fun y => ?_, fun y => ?_, fun l => ?_⟩
  · rcases (y : S22) with y | y
    · obtain ⟨ρ, hρ, h⟩ := hB1 y; exact ⟨ρ, hρ, Or.inl h⟩
    · obtain ⟨ρ, hρ, h⟩ := hB2 y; exact ⟨ρ, hρ, Or.inr h⟩
  · exact (congrArg (dist (u y)) (hB' y)).le.trans_lt ((hvd y).trans_le (min_le_left _ _))
  · obtain ⟨e₁, hσ⟩ := hσ
    rw [hσ]
    refine (hB' _).trans ?_
    change v (p1trcSig (Fin.cast e₁ l)) = u (p1trcSig (Fin.cast e₁ l))
    generalize Fin.cast e₁ l = i
    fin_cases i
    · exact hv₁0
    · exact hv₁1

/-! ## 4. The chain of three spheres -/

/-- The area on a component of the chain of a map which is `C¹`. -/
lemma p1hi_area_chain {v : chain3.X.S → S2} (hv : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y)
    {u : chain3.X.S → S2} {d : ℝ} (hreg : P1jcReg chain3.X 3 d u) (hd : 0 < d)
    (hd' : d ≤ 2 * Real.pi) (hn : ∀ y, dist (u y) (v y) < 1) (i : Fin (chain3.k + 1)) (y : S2) :
    (𝕊).area omS2 (fun z => v (NTSph.comp chain3.k i z)) y =
      chain3.X.area omS2 u (NTSph.comp chain3.k i y) :=
  (p1hh_area_v hv i y).symm.trans (p1hh_area_near hreg hd hd' _ hv fun y _ => hn y).symm

/-- **The approximation on the chain**, with the slice points `e₀`, `e₁` of the main sphere. -/
theorem p1hi_appr_chain (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    {u : chain3.X.S → S2} {d : ℝ} (hreg : P1jcReg chain3.X 3 d u) (hd : 0 < d)
    (hd' : d ≤ 2 * Real.pi) (hm : ∀ x y, s(x, y) ∈ chain3.X.nodes → u x = u y)
    (hA0 : chain3.X.area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA)
    (hA1 : chain3.X.area omS2 u (NTSph.comp chain3.k 1 (pt 0)) = 0)
    (hA2 : chain3.X.area omS2 u (NTSph.comp chain3.k 2 (pt 0)) = 0) : P1hiAppr C u := by
  classical
  have hm1 : u (NTSph.comp chain3.k 0 (pt 2)) = u (NTSph.comp chain3.k 1 (pt 2)) :=
    hm _ _ (by rw [chain3_nodes]; exact Or.inl rfl)
  have hm2 : u (NTSph.comp chain3.k 1 (-pt 2)) = u (NTSph.comp chain3.k 2 (pt 2)) :=
    hm _ _ (by rw [chain3_nodes]; exact Or.inr rfl)
  obtain ⟨c₀, -, hc₀⟩ := p1hd_exists_rot (pt 2) (u (NTSph.comp chain3.k 0 (pt 2)))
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
  have n1' := (hv₁e (-pt 2) (by simp))
  obtain ⟨B, hB, -, hB0, hB1⟩ := p1hd_twist_chain (u := w) hws ((harea 0).trans hA0)
    ((harea 1).trans hA1) ((harea 2).trans hA2) (c₀ := c₀) hv₀2
    ((hv₁e (pt 2) (by simp)).mono fun y hy => hy.trans (hm1.symm.trans hc₀.symm))
    (n1'.mono fun y hy => hy.trans n1'.self_of_nhds.symm)
    ((hv₂e (pt 2) (by simp)).mono fun y hy => hy.trans (hm2.symm.trans n1'.self_of_nhds.symm))
  refine ⟨B, fun y => ?_, fun y => ?_, fun l => ?_⟩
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

end GWMemoir
