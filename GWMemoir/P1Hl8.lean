import GWMemoir.P1Hl6
import GWMemoir.P1Hl7
import GWMemoir.P1Hh6

/-!
# The condition of the closure theorem for the charts at the twisted chains of three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (p. 84), for the
charts `((a₁, a₂), x) ↦ p1hhObj h ((a₁, a₂), x)` of `GWMemoir.P1Hh4`, `GWMemoir.P1Hh6`.

* `p1hl_hh_lim`: let `((a₁ⁿ, a₂ⁿ), x_n)` be points of `O` with `a₁ⁿ, a₂ⁿ ≠ 0`,
  `(a₁ⁿ, a₂ⁿ) → a` and `x_n ⇀ w`; then the object at `(a, π_a w)` is the limit of the objects at
  `((a₁ⁿ, a₂ⁿ), x_n)`;
* `p1hl_hh_ball`: near a point of `O` the points `(a, π_a w)` are in `O` and near the point;
* **`p1hl_hh`**: the charts satisfy `P1hlChart`, at the points with two nodes, with one node and
  without nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

section Chart

variable {C : NTChart chain3 ntCentre3} {β : ℝ → ℝ} {hβ : IsCutoff β} {D : P1hhDat}
  (h : P1hhOK C D)

local notation "OO" => p1hhO C hβ D

/-- The conditions of a point of `O`. -/
lemma p1hl_hh_mem {q : (parDom (ℂ × ℂ) (ntEuSc C)) 0} :
    q ∈ p1hhO C hβ D ↔ (‖q.1‖ < ntSpA1 C ∧ ntProj C hβ (p1ccrPar q.1) q.2 = q.2 ∧ ‖q.2‖ < D.r ∧
      ‖q.1‖ < p1cuRho C) ∧ ‖q.1‖ < D.s := by
  change (q ∈ p1cuO C hβ D.r ∧ ‖q.1‖ < D.s) ↔ _
  rw [p1cuO_mem_iff C hβ]

/-- **The object of a glued point** as a marked sphere. -/
lemma p1hl_hh_read (q : OO) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) :
    P1pqRead (p1hhObj h q) (p1hhMap11 D.A β q.1.1.1 q.1.1.2 (p1hhU C q.1.2))
      (p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) ∘ p1cdLab D.lab) :=
  ⟨(p1cdW_injective (p1cdPar_c h₁ (p1hh_half₁ q)) (p1cdPar_c h₂ (p1hh_half₂ q))).comp
    (p1cdLab D.lab).injective, p1hhObj_dom_u_11 h q h₁ h₂⟩

/-- **The points without nodes** are those with `a₁, a₂ ≠ 0`. -/
lemma p1hl_hh_nodes (q : OO) :
    (p1hhObj h q).dom.nodes = ∅ ↔ q.1.1.1 ≠ 0 ∧ q.1.1.2 ≠ 0 := by
  constructor
  · intro hn
    by_contra hc
    by_cases h₁ : q.1.1.1 = 0
    · by_cases h₂ : q.1.1.2 = 0
      · rw [(p1hhObj_dom_u_00 h q h₁ h₂).1] at hn
        exact (Set.eq_empty_iff_forall_notMem.1 hn) _ p1cd00_node0
      · rw [(p1hhObj_dom_u_01 h q h₁ h₂).1] at hn
        exact Set.singleton_ne_empty _ hn
    · have h₂ : q.1.1.2 = 0 := by_contra fun h₂ => hc ⟨h₁, h₂⟩
      rw [(p1hhObj_dom_u_10 h q h₁ h₂).1] at hn
      exact Set.singleton_ne_empty _ hn
  · rintro ⟨h₁, h₂⟩
    rw [(p1hhObj_dom_u_11 h q h₁ h₂).1]
    rfl

/-- A map with positive area at the points of the first sphere is not constant on it. -/
lemma p1hl_two_ne {u : twoSpheres.S → S2}
    (ha : ∀ y : S2, twoSpheres.area omS2 u (Sum.inl y) = p1soA) :
    ∃ z z', u (Sum.inl z) ≠ u (Sum.inl z') := by
  by_contra hc
  push Not at hc
  have h1 := ha (pt 0)
  rw [p1pq_area_zero twoSpheres u (A := range (Sum.inl : S2 → S22)) (q := u (Sum.inl (pt 0)))
    isClopen_range_inl (mem_range_self _) (by rintro _ ⟨y, rfl⟩; exact hc y (pt 0))] at h1
  exact p1soA_pos.ne h1

/-- The facts of the maps `exp_{u₀}(η_x)`. -/
lemma p1hl_hh_facts (hL : C.L = p1NLoc) {κ e ε : ℝ} (hR : P1hhRad C D κ e ε) {x : (ntEuSc C) 0}
    (hx : ‖x‖ < D.r) :
    Continuous (p1hhU C x) ∧ (p1cgCmp (p1hhU C x) 0 (pt 2) = p1cgCmp (p1hhU C x) 1 (pt 2) ∧
      p1cgCmp (p1hhU C x) 1 (-pt 2) = p1cgCmp (p1hhU C x) 2 (pt 2)) ∧
      P1cgAvoid (1 / 2) (p1hhU C x) ∧ p1cgCmp (p1hhU C x) 0 (pt 0) = pt 0 ∧
        p1cgCmp (p1hhU C x) 0 (pt 1) = pt 1 := by
  refine ⟨?_, p1cg_matching_nodes (p1cg_ntExp_matching C.L (ntocEta_spec C x).2.1), ?_,
    hR.slice hx 0 (by decide), hR.slice hx 1 (by decide)⟩
  · have h1 := (hR.rad.obj x hx).1.continuous
    rw [p1CMapE00, p1hh_map00_std] at h1
    exact h1
  · unfold p1hhU
    rw [hL]
    exact p1cgAvoid_loc _

/-- **The object at `(a, π_a w)` is the limit of the objects at `((a₁ⁿ, a₂ⁿ), x_n)`** for
`(a₁ⁿ, a₂ⁿ) → a`, `x_n ⇀ w`. -/
theorem p1hl_hh_lim (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) {l : Ultrafilter ℕ} {p : ℕ → OO}
    (hp : ∀ n, (p n).1.1.1 ≠ 0 ∧ (p n).1.1.2 ≠ 0) {q : OO} {w : (ntEuSc C) 0} (hw : ‖w‖ < D.r)
    (ha : Tendsto (fun n => (p n).1.1) l (𝓝 q.1.1)) (hv : P1pqWk l (fun n => (p n).1.2) w)
    (hq : q.1.2 = ntProj C hβ (p1ccrPar q.1.1) w) :
    P1hlLim l (fun n => p1hhObj h (p n)) (p1hhObj h q) := by
  obtain ⟨κ, e, ε, hR⟩ := id h
  have hU : ∀ x, p1hhU C x = ntExp ntCentre3 p1NLoc (ntocEta C x) := fun x => by
    unfold p1hhU; rw [hL]
  have hth₁ : ∀ n, Real.exp (-Real.pi * glLength (p n).1.1.1) ≤ p1hfRho D.s₁ := fun n =>
    hR.exp_le (hp n).1 (p1hh_lt₁ (p n))
  have hth₂ : ∀ n, Real.exp (-Real.pi * glLength (p n).1.1.2) ≤ p1hfRho D.s₁ := fun n =>
    hR.exp_le (hp n).2 (p1hh_lt₂ (p n))
  have hvr : ∀ n, ‖(p n).1.2‖ ≤ D.r := fun n => (p1hh_norm_lt (p n)).le
  have hu : P1pqU l (fun n => p1hhU C (p n).1.2) (p1hhU C w) := by
    simp only [hU]
    exact p1pq_chain_conv hvr hv
  obtain ⟨huc, ⟨hm₁, hm₂⟩, hav, hA0, hA1⟩ := p1hl_hh_facts hL hR hw
  have ha₁ : Tendsto (fun n => (p n).1.1.1) l (𝓝 q.1.1.1) := (continuous_fst.tendsto _).comp ha
  have ha₂ : Tendsto (fun n => (p n).1.1.2) l (𝓝 q.1.1.2) := (continuous_snd.tendsto _).comp ha
  have hA := ((p1hl_hh_mem (C := C)).1 q.2).1.1
  refine P1hlLim.of (fun n => p1hl_hh_read h (p n) (hp n).1 (hp n).2) ?_
  by_cases hq₁ : q.1.1.1 = 0
  · by_cases hq₂ : q.1.1.2 = 0
    · right
      have hq0 : q.1.1 = 0 := Prod.ext hq₁ hq₂
      have hqw : q.1.2 = w := by rw [hq, hq0, map_zero, ntProj_zero]
      rw [hq₁] at ha₁
      rw [hq₂] at ha₂
      obtain ⟨g1, g2⟩ := p1hhObj_dom_u_00 h q hq₁ hq₂
      rw [hqw] at g2
      refine p1hl_cor_00 hR.flat hβ (fun n => (hp n).1) (fun n => p1hh_half₁ (p n)) hth₁
        (fun n => (hp n).2) (fun n => p1hh_half₂ (p n)) hth₂ hu huc hm₁ hm₂ hav hA0 hA1 D.lab
        ha₁ ha₂ ?_ g1 g2
      by_contra hc
      push Not at hc
      have h3 := (p1hh_obj_area00 hR hw (pt 0)).1
      rw [p1pq_area_zero chain3.X (D.A.act (p1hhU C w)) (A := range (NTSph.comp chain3.k 0))
        (q := D.A.act (p1hhU C w) (NTSph.comp chain3.k 0 (pt 0))) (ntoc_isClopen_range chain3.k 0)
        (mem_range_self _) (by rintro _ ⟨y, rfl⟩; exact hc y (pt 0))] at h3
      exact p1soA_pos.ne h3
    · right
      rw [hq₁] at ha₁
      obtain ⟨g1, g2⟩ := p1hhObj_dom_u_01 h q hq₁ hq₂
      have e1 : p1hhMap01 D.A β q.1.1.2 (p1hhU C q.1.2) =
          p1hhMap01 D.A β q.1.1.2 (p1hhU C w) := funext fun t => by
        have := p1pq_gl01_proj C h1 hβ hA hq₁ hq₂ w t
        rw [← hq, ← hU, ← hU] at this
        exact congrArg (p1Mob _) this
      rw [e1] at g2
      exact p1hl_cor_01 hR.flat hβ (fun n => (hp n).1) (fun n => p1hh_half₁ (p n)) hth₁
        (fun n => (hp n).2) (fun n => p1hh_half₂ (p n)) hth₂ hu huc hm₁ hav hA0 hA1 D.lab
        hq₂ (p1hh_half₂ q) (hR.exp_le hq₂ (p1hh_lt₂ q)) ha₁ ha₂
        (p1hl_two_ne fun y => (p1hh_obj_area01 hR hβ hw hq₂ (p1hh_half₂ q) (p1hh_lt₂ q) y).1)
        g1 g2
  · by_cases hq₂ : q.1.1.2 = 0
    · right
      rw [hq₂] at ha₂
      obtain ⟨g1, g2⟩ := p1hhObj_dom_u_10 h q hq₁ hq₂
      have e1 : p1hhMap10 D.A β q.1.1.1 (p1hhU C q.1.2) =
          p1hhMap10 D.A β q.1.1.1 (p1hhU C w) := funext fun t => by
        have := p1ij_gl10_proj C h1 hβ hA hq₁ w hq₂ t
        rw [← hq, ← hU, ← hU] at this
        exact congrArg (p1Mob _) this
      rw [e1] at g2
      exact p1hl_cor_10 hR.flat hβ (fun n => (hp n).1) (fun n => p1hh_half₁ (p n)) hth₁
        (fun n => (hp n).2) hth₂ hu huc hm₂ hav hA0 hA1 D.lab
        hq₁ (p1hh_half₁ q) (hR.exp_le hq₁ (p1hh_lt₁ q)) ha₁ ha₂
        (p1hl_two_ne fun y => (p1hh_obj_area10 hR hβ hw hq₁ (p1hh_half₁ q) (p1hh_lt₁ q) y).1)
        g1 g2
    · left
      have hr := p1hl_hh_read h q hq₁ hq₂
      have e1 : p1hhMap11 D.A β q.1.1.1 q.1.1.2 (p1hhU C q.1.2) =
          p1hhMap11 D.A β q.1.1.1 q.1.1.2 (p1hhU C w) := funext fun t => by
        have := p1ij_gl11_proj C h1 hβ hA hq₁ w hq₂ t
        rw [← hq, ← hU, ← hU] at this
        exact congrArg (p1Mob _) this
      rw [e1] at hr
      exact p1hl_cor_11 hR.flat hβ (fun n => (hp n).1) (fun n => p1hh_half₁ (p n)) hth₁
        (fun n => (hp n).2) hth₂ hu huc hav D.lab
        hq₁ (p1hh_half₁ q) (hR.exp_le hq₁ (p1hh_lt₁ q)) hq₂ (p1hh_half₂ q)
        (hR.exp_le hq₂ (p1hh_lt₂ q)) ha₁ ha₂ hr

omit h in
/-- **Near a point of `O`** the points `(a, π_a w)` are in `O`, and near the point. -/
theorem p1hl_hh_ball (o : OO) {N : Set OO} (hN : N ∈ 𝓝 o) : ∃ ε > 0,
    ∀ (a : ℂ × ℂ) (w : (ntEuSc C) 0), ‖a - o.1.1‖ ≤ ε → ‖w - o.1.2‖ ≤ ε →
      ‖w‖ < D.r ∧ ∃ q ∈ N, q.1.1 = a ∧ q.1.2 = ntProj C hβ (p1ccrPar a) w := by
  obtain ⟨N', hN', hNN⟩ := mem_nhds_subtype _ _ _ |>.1 hN
  obtain ⟨⟨m1, m2, m3, m4⟩, m5⟩ := (p1hl_hh_mem (C := C)).1 o.2
  let F : (ℂ × ℂ) × (ntEuSc C) 0 → (ℂ × ℂ) × (ntEuSc C) 0 :=
    fun x => (x.1, ntProj C hβ (p1ccrPar x.1) x.2)
  let o' : (ℂ × ℂ) × (ntEuSc C) 0 := o.1
  have hF : ContinuousAt F o' :=
    continuous_fst.continuousAt.prodMk (p1pq_proj_continuousAt C hβ o' m1)
  have hFo : F o' = o' := Prod.ext rfl m2
  have c1 : Continuous fun x : (ℂ × ℂ) × (ntEuSc C) 0 => ‖x.1‖ := continuous_fst.norm
  have hrn : {x : (ℂ × ℂ) × (ntEuSc C) 0 | ‖x.2‖ < D.r} ∈ 𝓝 o' :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds m3
  have hall := inter_mem (inter_mem ((isOpen_lt c1 continuous_const).mem_nhds m1)
      (inter_mem ((isOpen_lt c1 continuous_const).mem_nhds m4)
        ((isOpen_lt c1 continuous_const).mem_nhds m5)))
    (inter_mem hrn (hF.preimage_mem_nhds (by rw [hFo]; exact inter_mem hrn hN')))
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hall
  refine ⟨ε, hε, fun a w ha hw => ?_⟩
  have hx : ((a, w) : (ℂ × ℂ) × (ntEuSc C) 0) ∈ closedBall o' ε := by
    rw [mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_le ha hw
  obtain ⟨⟨g1, g2, g3⟩, g5, g6, g7⟩ := hball hx
  exact ⟨g5, ⟨F (a, w), (p1hl_hh_mem (C := C)).2 ⟨⟨g1,
    DFunLike.congr_fun (ntProj_idem C hβ (p1ci_norm_par C g1)) w, g6, g2⟩, g3⟩⟩, hNN g7, rfl, rfl⟩

/-- **The charts at the twisted chains of three spheres satisfy the condition of the closure
theorem**, at every point: the objects of `O`. -/
theorem p1hl_hh (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) :
    P1hlChart fun q : OO => p1hhObj h q := fun o => by
  have c1 : Continuous fun x : OO => x.1.1 := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun x : OO => x.1.2 := continuous_snd.comp continuous_subtype_val
  constructor
  · refine ⟨univ, isOpen_univ, mem_univ _, fun l p _ hp hpq => ?_⟩
    obtain ⟨⟨-, m2, m3, -⟩, -⟩ := (p1hl_hh_mem (C := C)).1 o.2
    exact p1hl_hh_lim h h1 hL (fun n => (p1hl_hh_nodes h _).1 (hp n)) m3
      ((c1.tendsto _).comp hpq) (p1pq_wk_of_tendsto ((c2.tendsto _).comp hpq)) m2.symm
  · intro N hN
    obtain ⟨ε, hε, hb⟩ := p1hl_hh_ball o hN
    refine ⟨{x | ‖x.1.1 - o.1.1‖ < ε ∧ ‖x.1.2 - o.1.2‖ < ε},
      (isOpen_lt (c1.sub continuous_const).norm continuous_const).inter
          (isOpen_lt (c2.sub continuous_const).norm continuous_const), by simpa using hε,
      fun l p hpV hp => ?_⟩
    obtain ⟨a, haε, ha⟩ := p1pq_param_lim (l := l) (x := fun n => (p n).1.1) (c := o.1.1)
      (ε := ε) fun n => by rw [dist_eq_norm]; exact (hpV n).1.le
    obtain ⟨w, hwε, hv⟩ := p1hl_wk_ball (p1hl_WL_ntEu C l) fun n => (hpV n).2.le
    rw [dist_eq_norm] at haε
    obtain ⟨hw, q, hqN, rfl, hq⟩ := hb a w haε hwε
    exact ⟨q, hqN, p1hl_hh_lim h h1 hL (fun n => (p1hl_hh_nodes h _).1 (hp n)) hw ha hv hq⟩
  · have hd := (p1ohThin_C hβ C D.r).dense
    have h2 : Topology.IsOpenEmbedding fun x : OO => (ULift.up.{1} (p1hhOld x)) :=
      Homeomorph.ulift.symm.isOpenEmbedding.comp (p1hh_isOpen_old C hβ D)
    exact closure_mono (fun q hq => (p1hl_hh_nodes h q).2 hq) (hd.preimage h2.isOpenMap o)

/-- The same for the object map of the uniformizer `p1hhUnif`. -/
theorem p1hl_hh_map (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) :
    P1hlChart (p1hhMap C hβ h) := fun z =>
  P1hlAt.comp_openEmbedding (f := ULift.down) Homeomorph.ulift.isOpenEmbedding
    (p1hl_hh h h1 hL z.down)

end Chart

end GWMemoir
