import GWMemoir.P1Prop29

/-!
# Limits of glued points in the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, for the family
`P1GData2`: the statement `P1pqChart` of `GWMemoir.P1Prop28` for the corner charts `C_{s,j}`.

A sequence of glued points of `C_{s,j}` near a point over `a₁ = 0` or `a₂ = 0` has, along an
ultrafilter, limits `(a₁, a₂)` of the parameters and a weak limit `x` of the sections.  The
splicing projection `π_{(a₁,a₂)} x` is a point of the chart over `(a₁, a₂)` with the same glued
maps as `x` (`p1ij_gl10_proj`, `p1pq_gl01_proj`), and `GWMemoir.P1Prop29` identifies the limit.

## Main results

* `p1pq_gl01_proj`: the splicing projection keeps the glued maps of type `01`;
* **`p1pq_chart_C`**, **`p1pq_chart`**: `P1pqChart` for the corner charts, and for every chart with
  nodal points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The splicing projection and the glued maps of type `01` -/

section Proj

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C)

include h1 ha in
/-- **The splicing projection keeps the glued map of type `01`** (`a₁ = 0`, `a₂ ≠ 0`). -/
theorem p1pq_gl01_proj (ha₁ : a.1 = 0) (ha₂ : a.2 ≠ 0) (v : (ntEuSc C) 0) (t : twoSpheres.S) :
    p1cgGl01 (ntExp ntCentre3 p1NLoc (ntocEta C (ntProj C hβ (p1ccrPar a) v))) β a.2 t =
      p1cgGl01 (ntExp ntCentre3 p1NLoc (ntocEta C v)) β a.2 t := by
  have ha₂h : ‖a.2‖ < 1 / 2 := p1ci_half₂ C ha
  have hoff : ∀ {y : chain3.X.S}, y ∉ ntpcCaps C p1ccrGG →
      ntocEta C (ntProj C hβ (p1ccrPar a) v) y = ntocEta C v y := fun {y} hy => by
    refine p1ij_off C h1 hβ a v fun j hj => ?_
    rcases p1ij_node_cases C h1 j with rfl | rfl
    · exact absurd ha₁ hj
    · exact hy
  have hexp : ∀ {y : chain3.X.S}, y ∉ ntpcCaps C p1ccrGG →
      ntExp ntCentre3 p1NLoc (ntocEta C (ntProj C hβ (p1ccrPar a) v)) y =
        ntExp ntCentre3 p1NLoc (ntocEta C v) y := fun {y} hy => by
    unfold ntExp; rw [hoff hy]
  rcases t with z | y
  · refine hexp fun h => ?_
    rcases p1ij_mem_caps1 C h1 h with h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · by_cases hd : nodeSa_disc (gwIso_R y)
    · rw [p1cg01_neck (p1cgRead_loc _), p1cg01_neck (p1cgRead_loc _)]
      congr 1
      obtain ⟨hc, hm, hr, -⟩ := ntocEta_spec C v
      obtain ⟨hc', hm', hr', -⟩ := ntocEta_spec C (ntProj C hβ (p1ccrPar a) v)
      have hg := p1ij_glue_proj C hβ (p1ci_norm_par C ha) (j := p1ccrGG) ha₂ v hc hc' hm hm' hr hr'
      rw [p1ci_pair1 C h1, p1ci_pair1 C h1] at hg
      exact p1ij_G_eq hβ ha₂ ha₂h hg hd fun z hz _ => p1ij_offC C h1 hβ a v (Or.inr hz)
    · have hfar : gwIso_R y = -pt 2 ∨
          Real.exp (-Real.pi * glLength a.2) ≤ ‖nodeU_chart (gwIso_R y)‖ := by
        by_cases hn : gwIso_R y = -pt 2
        · exact Or.inl hn
        · exact Or.inr ((p1cg_exp_le ha₂ ha₂h).trans (not_le.1 fun h => hd ⟨hn, h⟩).le)
      rw [p1cgGl01_inr, p1cgGl01_inr, p1cg_gl_far hβ a.2 _ hfar, p1cg_gl_far hβ a.2 _ hfar]
      refine hexp fun h => ?_
      rcases p1ij_mem_caps1 C h1 h with h | h
      · rw [p1cg_flip_flip] at h; exact hd h.2
      · exact absurd h.1 (by decide)

/-- **`(a, x) ↦ π_a x` is continuous** on `‖a‖ < a₁(C)`. -/
lemma p1pq_proj_continuousAt (o : (ℂ × ℂ) × (ntEuSc C) 0) (ho : ‖o.1‖ < ntSpA1 C) :
    ContinuousAt (fun x : (ℂ × ℂ) × (ntEuSc C) 0 => ntProj C hβ (p1ccrPar x.1) x.2) o := by
  have h : ContinuousOn (fun p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0 =>
      ntProj C hβ p.1 p.2) (parU (Fin chain3.k → ℂ) (ntEuSc C) (ntSpA1 C)) :=
    (ntProj_isScSmooth C hβ 0).isSc0.continuousOn_base
  have hopen : IsOpen (parU (Fin chain3.k → ℂ) (ntEuSc C) (ntSpA1 C)) :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 := h.continuousAt (x := (p1ccrPar o.1, o.2)) (hopen.mem_nhds (p1ci_norm_par C ho))
  have hc : Continuous fun x : (ℂ × ℂ) × (ntEuSc C) 0 =>
      ((p1ccrPar x.1, x.2) : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0) :=
    (p1ccrPar.continuous.comp continuous_fst).prodMk continuous_snd
  exact ContinuousAt.comp (f := fun x : (ℂ × ℂ) × (ntEuSc C) 0 =>
    ((p1ccrPar x.1, x.2) : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0)) h2 hc.continuousAt

end Proj

/-! ## 2. The objects of the corner charts -/

section Obj

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (τ : Equiv.Perm (Fin 3)) (q : p1coO C r)

lemma p1pq_heq_u {n : ℕ} {d : ℝ} {α α' : StableMap omS2 n 3 d} (h : α = α') : HEq α.u α'.u := by
  subst h; exact HEq.rfl

lemma p1pq_CObjF_u00 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) :
    HEq (p1CObjF hR hβ q τ).u (p1CMapE00 C κ q.1.2) :=
  p1pq_heq_u (p1CObj_of_00 hR hβ q h₁ h₂)

lemma p1pq_CObjF_u10 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 = 0) :
    HEq (p1CObjF hR hβ q τ).u (p1CMapE10 C κ β q.1.1.1 q.1.2) :=
  p1pq_heq_u (p1CObj_of_10 hR hβ q h₁ h₂)

lemma p1pq_CObjF_u01 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0) :
    HEq (p1CObjF hR hβ q τ).u (p1CMapE01 C κ β q.1.1.2 q.1.2) :=
  p1pq_heq_u (p1CObj_of_01 hR hβ q h₁ h₂)

end Obj

/-! ## 3. The charts `C_{s,j}` -/

section C

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (s : Fin 3) (j : Fin nC)

/-- **The object of a glued point of `C_{s,j}`** as a marked sphere. -/
lemma p1pq_read_C (q : (p1g2Psi D (.C s j)).O) (hq : P1g10CGl D s j q) :
    P1pqRead ((p1g2Psi D (.C s j)).obj q).1
      (p1CMap11 D.CC.L (D.κC s j) stdCutoff q.down.1.1.1 q.down.1.1.2 (ntocEta D.CC q.down.1.2))
      (p1cdW (nodeSa_c q.down.1.1.1) (nodeSa_c q.down.1.1.2) ∘ p1cdLab (p1cdTau s)) :=
  ⟨_, p1cst_obj_ne (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) (p1cuPt q.down) hq.1 hq.2⟩

/-- **The facts at a section `x` of norm `< r`**: continuity, and the values at `e₀, e₁`. -/
lemma p1pq_factsC {x : (ntEuSc D.CC) 0} (hx : ‖x‖ < D.rC s j) :
    Continuous (ntExp ntCentre3 p1NLoc (ntocEta D.CC x)) ∧
      p1cgCmp (ntExp ntCentre3 p1NLoc (ntocEta D.CC x)) 0 (pt 0) = pt 0 ∧
      p1cgCmp (ntExp ntCentre3 p1NLoc (ntocEta D.CC x)) 0 (pt 1) = pt 1 := by
  have hL := D.hL
  have h1 := ((D.hRC s j).obj x hx).1.continuous
  have h2 := (D.hDC s j).2 x hx
  unfold p1CMapE00 at h1
  rw [hL] at h1 h2
  refine ⟨?_, (h2.main _ (Or.inl rfl) _).2 rfl, (h2.main _ (Or.inr rfl) _).2 rfl⟩
  refine ((contMDiff_p1MobInv_left (D.κC s j)).continuous.comp h1).congr fun y => ?_
  exact p1MobInv_p1Mob _ _

/-- **The limit of glued points with nodal limit of the parameters**: a point `q` over the limit
`(a₁, a₂)` whose section is `π_{(a₁,a₂)} w`, `w` the weak limit. -/
lemma p1pq_keyC (l : Ultrafilter ℕ) (p : ℕ → (p1g2Psi D (.C s j)).O)
    (q : (p1g2Psi D (.C s j)).O) (hp : ∀ n, P1g10CGl D s j (p n)) (hq : ¬ P1g10CGl D s j q)
    (ha : Tendsto (fun n => p1p15PC D s j (p n)) l (𝓝 (p1p15PC D s j q)))
    {w : (ntEuSc D.CC) 0} (hw : ‖w‖ < D.rC s j) (hv : P1pqWk l (fun n => (p n).down.1.2) w)
    (hqw : q.down.1.2 = ntProj D.CC isCutoff_stdCutoff (p1ccrPar q.down.1.1) w) :
    P1pqNod l (p1pqCorU (D.κC s j) stdCutoff (fun n => (p n).down.1.1.1)
        (fun n => (p n).down.1.1.2) fun n => (p n).down.1.2)
      (p1pqCorW s (fun n => (p n).down.1.1.1) fun n => (p n).down.1.1.2)
      ((p1g2Psi D (.C s j)).obj q).1 := by
  obtain ⟨huc, hA0, hA1⟩ := p1pq_factsC D s j hw
  have h₁ : Tendsto (fun n => (p n).down.1.1.1) l (𝓝 q.down.1.1.1) :=
    (continuous_fst.tendsto _).comp ha
  have h₂ : Tendsto (fun n => (p n).down.1.1.2) l (𝓝 q.down.1.1.2) :=
    (continuous_snd.tendsto _).comp ha
  have hvr : ∀ n, ‖(p n).down.1.2‖ ≤ D.rC s j := fun n => (p1cu_lt_r (p n).down).le
  have hh₂ : ∀ n, ‖(p n).down.1.1.2‖ < 1 / 2 := fun n => p1co_half₂ (p1cuPt (p n).down)
  have hA := p1cu_lt_spA1 q.down
  have hobj : ((p1g2Psi D (.C s j)).obj q).1 =
    p1CObjF (D.hRC s j) isCutoff_stdCutoff (p1cuPt q.down) (p1cdTau s) := rfl
  by_cases hq₁ : q.down.1.1.1 = 0
  · by_cases hq₂ : q.down.1.1.2 = 0
    · have hq0 : q.down.1.1 = 0 := Prod.ext hq₁ hq₂
      have hqw' : q.down.1.2 = w := by
        rw [hqw, hq0, map_zero, ntProj_zero]
      rw [hq₁] at h₁
      rw [hq₂] at h₂
      refine p1pq_cor_00 D.hL (D.κC s j) isCutoff_stdCutoff (fun n => (hp n).1)
        (fun n => (hp n).2) hh₂ hvr hv huc hA0 hA1 s h₁ h₂ ?_ ?_
      · rw [hobj]; exact p1CObjF_dom_00 _ _ _ _ hq₁ hq₂
      · rw [hobj, ← hqw']; exact p1pq_CObjF_u00 _ _ _ _ hq₁ hq₂
    · rw [hq₁] at h₁
      refine p1pq_cor_01 D.hL (D.κC s j) isCutoff_stdCutoff (fun n => (hp n).1)
        (fun n => (hp n).2) hh₂ hvr hv huc hA0 hA1 s hq₂ (p1co_half₂ (p1cuPt q.down)) h₁ h₂
        (w' := q.down.1.2) (fun t => ?_) ?_ ?_
      · rw [hqw]; exact p1pq_gl01_proj D.CC D.hC1 isCutoff_stdCutoff hA hq₁ hq₂ w t
      · rw [hobj]; exact p1CObjF_dom_01 _ _ _ _ hq₁ hq₂
      · rw [hobj]; exact p1pq_CObjF_u01 _ _ _ _ hq₁ hq₂
  · have hq₂ : q.down.1.1.2 = 0 := by
      by_contra h; exact hq ⟨hq₁, h⟩
    rw [hq₂] at h₂
    refine p1pq_cor_10 D.hL (D.κC s j) isCutoff_stdCutoff (fun n => (hp n).1)
      (fun n => (hp n).2) hvr hv huc hA0 hA1 s hq₁ (p1co_half₁ (p1cuPt q.down)) h₁ h₂
      (w' := q.down.1.2) (fun t => ?_) ?_ ?_
    · rw [hqw]; exact p1ij_gl10_proj D.CC D.hC1 isCutoff_stdCutoff hA hq₁ w hq₂ t
    · rw [hobj]; exact p1CObjF_dom_10 _ _ _ _ hq₁ hq₂
    · rw [hobj]; exact p1pq_CObjF_u10 _ _ _ _ hq₁ hq₂

/-- **The limits in the corner charts `C_{s,j}`.** -/
theorem p1pq_chart_C : P1pqChart D (.C s j) := by
  have hPv : Continuous fun x : (p1g2Psi D (.C s j)).O => (x.down.1.2 : (ntEuSc D.CC) 0) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown)
  constructor
  · intro l p q hp hpq hq
    refine ⟨_, _, fun n => p1pq_read_C D s j (p n) (hp n),
      p1pq_keyC D s j l p q hp hq (((p1p15_continuous_PC D s j).tendsto q).comp hpq)
        (p1cu_lt_r q.down) (p1pq_wk_of_tendsto ((hPv.tendsto q).comp hpq))
        (p1cu_core q.down).symm⟩
  · intro o ho
    have hoA := p1cu_lt_spA1 o.down
    have hor := p1cu_lt_r o.down
    have hoρ := p1cu_lt_rho o.down
    -- a radius on which the projection stays in the ball
    have hcont := p1pq_proj_continuousAt D.CC isCutoff_stdCutoff (o.down.1.1, o.down.1.2) hoA
    have hev : ∀ᶠ x in 𝓝 ((o.down.1.1, o.down.1.2) : (ℂ × ℂ) × (ntEuSc D.CC) 0),
        ‖ntProj D.CC isCutoff_stdCutoff (p1ccrPar x.1) x.2‖ < D.rC s j ∧
          ‖x.1‖ < ntSpA1 D.CC ∧ ‖x.1‖ < p1cuRho D.CC ∧ ‖x.2‖ < D.rC s j := by
      have e := p1cu_core o.down
      refine (hcont.norm.eventually_lt_const (by dsimp only; rw [e]; exact hor)).and
        ((continuous_fst.norm.continuousAt.eventually_lt_const hoA).and
          ((continuous_fst.norm.continuousAt.eventually_lt_const hoρ).and
            (continuous_snd.norm.continuousAt.eventually_lt_const hor)))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨{x | dist (p1p15PC D s j x) (p1p15PC D s j o) < ε / 2 ∧
      dist x.down.1.2 o.down.1.2 < ε / 2}, ?_, ⟨?_, ?_⟩, fun l p hpV hp => ?_⟩
    · exact (isOpen_lt ((p1p15_continuous_PC D s j).dist continuous_const) continuous_const).inter
        (isOpen_lt (hPv.dist continuous_const) continuous_const)
    · rw [dist_self]; positivity
    · rw [dist_self]; positivity
    refine ⟨_, _, fun n => p1pq_read_C D s j (p n) (hp n), ?_⟩
    have hvr : ∀ n, ‖(p n).down.1.2‖ ≤ D.rC s j := fun n => (p1cu_lt_r (p n).down).le
    obtain ⟨a, haε, ha⟩ := p1pq_param_lim (l := l) (x := fun n => p1p15PC D s j (p n))
      (c := p1p15PC D s j o) (ε := ε / 2) fun n => (hpV n).1.le
    obtain ⟨w, hv⟩ := p1pq_WL_ntEu D.CC l (fun n => (p n).down.1.2) _ hvr
    have hwo : ‖w - o.down.1.2‖ ≤ ε / 2 :=
      p1pq_weak_norm (x := fun n => (p n).down.1.2 - o.down.1.2)
        (fun n => by rw [← dist_eq_norm]; exact (hpV n).2.le) fun f => by
          simp only [map_sub]; exact (hv f).sub_const _
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hball (y := (a, w)) (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by linarith [haε], by rw [dist_eq_norm]; linarith⟩)
    by_cases ha0 : a.1 ≠ 0 ∧ a.2 ≠ 0
    · left
      have hh := hb3.trans_le (p1cuRho_le_half D.CC)
      rw [Prod.norm_def, max_lt_iff] at hh
      exact p1pq_cor_11 D.hL (D.κC s j) isCutoff_stdCutoff (fun n => (hp n).1)
        (fun n => (hp n).2) hvr hv (p1pq_factsC D s j hb4).1 s ha0.1 hh.1 ha0.2 hh.2
        ((continuous_fst.tendsto _).comp ha) ((continuous_snd.tendsto _).comp ha)
    · right
      let q : (p1g2Psi D (.C s j)).O := ULift.up
        ⟨((a, ntProj D.CC isCutoff_stdCutoff (p1ccrPar a) w) :
          (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0),
        (p1cuO_mem_iff D.CC isCutoff_stdCutoff).2 ⟨hb2, congrArg (fun T => T w)
          (ntProj_idem D.CC isCutoff_stdCutoff (p1ci_norm_par D.CC hb2)), hb1, hb3⟩⟩
      exact ⟨q, p1pq_keyC D s j l p q hp ha0 ha hb4 hv rfl⟩

end C

/-- **The limits in every chart with nodal points.** -/
theorem p1pq_chart {nN nT nC : ℕ} (D : P1GData2 nN nT nC) {i : P1GIdx nN nT nC} (hi : i ≠ .sm) :
    P1pqChart D i := by
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact p1pq_chart_N D s j
  | T j => exact p1pq_chart_T D j
  | C s j => exact p1pq_chart_C D s j

end GWMemoir
