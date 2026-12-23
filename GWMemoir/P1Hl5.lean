import GWMemoir.P1Hl4
import GWMemoir.P1Ori17

/-!
# The condition of the closure theorem for the charts at the twisted centres with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (p. 84), for the
charts `(a, η) ↦ p1hfObj h (a, η)` of `GWMemoir.P1Hf3`, `GWMemoir.P1Hf5`.

* `p1hl_hf_lim`: let `(a_n, η_n)` be points of `O` with `a_n ≠ 0`, `a_n → a` and `η_n ⇀ w` weakly;
  then the object at `(a, π_a w)` is the limit of the objects at `(a_n, η_n)`.  The point `(a, π_a
  w)`
  replaces `(a, w)`: the glued maps are equal (`p1hl_gl_proj`);
* `p1hl_hf_ball`: near a point of `O` the points `(a, π_a w)` are in `O` and near the point, for all
  `w` in a small ball;
* **`p1hl_hf`**: the charts satisfy `P1hlChart`, at the points with nodes and at the points without.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

variable {l : Ultrafilter ℕ}

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {D : P1hfDat} (h : P1hfOK hA δ h0 hmono hD D)

local notation "ηη" => p1NEta hA δ h0 hmono hD

local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D

/-- **The object of a glued point** as a marked sphere. -/
lemma p1hl_hf_read (x : OO) (ha0 : x.1.1 ≠ 0) :
    P1pqRead (p1hfObj h x) (p1hfMapSa D.A β x.1.1 (ηη x.1.2))
      (nodeSaMarkM x.1.1 (p1pqZN D.lab) fun _ => p1nm_markedTwo_core _) := by
  have hah := p1hf_a_half x
  have h' := p1hfObj_ne_dom_u h x ha0
  have e : nodeSaMarkM x.1.1 (p1pqZN D.lab) (fun i => p1nm_markedTwo_core _) =
      nodeSa_marked x.1.1 ∘ p1NLab D.lab := funext fun i => nodeSaMarkM_of_eq ha0 hah rfl
  rw [e]
  exact ⟨_, h'⟩

/-- The points of `O` without nodes. -/
lemma p1hl_hf_ne (x : OO) (hx : (p1hfObj h x).dom.nodes = ∅) : x.1.1 ≠ 0 := fun ha0 => by
  have h1 := (p1hf_dom h x).1 ha0
  rw [hx, ncard_empty] at h1
  exact absurd h1 (by norm_num)

/-- The map over `a = 0` is not constant on the first sphere. -/
lemma p1hl_hf_nonconst {w : (p1NEuSc hA δ h0 hmono hD) 0} (hδ0 : 0 < δ 0) {κ e ε : ℝ}
    (hR : P1hfRad hA δ h0 hmono hD D κ e ε) (hw : ‖w‖ < D.r) :
    ∃ y y', p1hfMap0 D.A (ηη w) (Sum.inl y) ≠ p1hfMap0 D.A (ηη w) (Sum.inl y') := by
  by_contra hc
  push Not at hc
  have h1 := (p1hf_obj_area0 hR hδ0 hw).1 (pt 0)
  rw [p1pq_area_zero twoSpheres (p1hfMap0 D.A (ηη w))
    (A := range (Sum.inl : S2 → S22)) (q := p1hfMap0 D.A (ηη w) (Sum.inl (pt 0)))
    isClopen_range_inl (mem_range_self _) (by rintro _ ⟨y, rfl⟩; exact hc y (pt 0))] at h1
  exact p1soA_pos.ne h1

/-- **The object at `(a, π_a w)` is the limit of the objects at `(a_n, η_n)`** for `a_n → a`,
`η_n ⇀ w`. -/
theorem p1hl_hf_lim (h1 : ∀ j, A.s0 j = 1) {p : ℕ → OO} (hp : ∀ n, (p n).1.1 ≠ 0) {q : OO}
    {w : (p1NEuSc hA δ h0 hmono hD) 0} (hw : ‖w‖ < D.r)
    (ha : Tendsto (fun n => (p n).1.1) l (𝓝 q.1.1)) (hv : P1pqWk l (fun n => (p n).1.2) w)
    (hq : q.1.2 = p1NProj hA δ h0 hmono hD hG hσ hβ q.1.1 w) :
    P1hlLim l (fun n => p1hfObj h (p n)) (p1hfObj h q) := by
  obtain ⟨κ, e, ε, hR⟩ := id h
  have hth : ∀ n, Real.exp (-Real.pi * glLength (p n).1.1) ≤ p1hfRho D.s₁ := fun n =>
    hR.exp_le (hp n) (p1hf_a_lt (p n))
  have hvr : ∀ n, ‖(p n).1.2‖ ≤ D.r := fun n => (p1hf_norm_lt (p n)).le
  refine P1hlLim.of (fun n => p1hl_hf_read h (p n) (hp n)) ?_
  by_cases ha0 : q.1.1 = 0
  · right
    rw [ha0] at ha hq
    rw [p1NProj_zero] at hq
    have hz := p1hfObj_of_zero h q ha0
    refine p1hl_tw_zero (T := D.A) hδ0 hβ hR.rad hR.flat hp (fun n => p1hf_a_half (p n)) hth hvr hv
      hw (z := fun _ => p1pqZN D.lab) (fun _ i => p1nm_markedTwo_core _)
      (z₀ := p1pqZN D.lab) (markedTwo_injective.comp (p1NLab D.lab).injective)
      (p1pq_markN D.lab l) ha (p1pq_oneN D.lab) (p1hl_hf_nonconst hδ0 hR hw)
      (hn := fun i => twoSpheres.marked_not_nodal _) ?_ ?_
    · rw [hz]; rfl
    · rw [hz, ← hq]; exact HEq.rfl
  · left
    have hmem := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 q.2.1
    refine p1hl_tw_ne (T := D.A) hδ0 hβ hR.rad hR.flat hp (fun n => p1hf_a_half (p n)) hth hvr hv
      hw (z := fun _ => p1pqZN D.lab) (fun _ i => p1nm_markedTwo_core _)
      (z₀ := p1pqZN D.lab) (markedTwo_injective.comp (p1NLab D.lab).injective)
      (p1pq_markN D.lab l) ha0 (p1hf_a_half q) (hR.exp_le ha0 (p1hf_a_lt q)) ha
      (fun i => p1nm_markedTwo_core _) ?_
    have hr := p1hl_hf_read h q ha0
    have hqr := p1hf_norm_lt q
    rw [hq] at hr hqr
    obtain ⟨ζ₁, hN⟩ := (hR.rad.glu w hw).neck
    obtain ⟨ζ₂, hN'⟩ := (hR.rad.glu _ hqr).neck
    have eq1 : p1hfMapSa D.A β q.1.1 (ηη (p1NProj hA δ h0 hmono hD hG hσ hβ q.1.1 w)) =
        p1hfMapSa D.A β q.1.1 (ηη w) := funext fun y =>
      congrArg (p1Mob _) (p1hl_gl_proj hA hβ h1 ha0 hmem.1 w hN hN' _)
    rw [eq1] at hr
    exact hr

/-- **Near a point of `O`** the points `(a, π_a w)` are in `O`, and near the point. -/
theorem p1hl_hf_ball (o : OO) {N : Set OO} (hN : N ∈ 𝓝 o) : ∃ ε > 0,
    ∀ (a : ℂ) (w : (p1NEuSc hA δ h0 hmono hD) 0), ‖a - o.1.1‖ ≤ ε → ‖w - o.1.2‖ ≤ ε →
      ‖w‖ < D.r ∧ ∃ q ∈ N, q.1.1 = a ∧ q.1.2 = p1NProj hA δ h0 hmono hD hG hσ hβ a w := by
  obtain ⟨N', hN', hNN⟩ := mem_nhds_subtype _ _ _ |>.1 hN
  have hmem := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 o.2.1
  let F : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →
      ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 := fun x =>
    (x.1, p1NProj hA δ h0 hmono hD hG hσ hβ x.1 x.2)
  have hUo : IsOpen {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 |
      ‖x.1‖ < saA1 hG} := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hF2 : ContinuousAt (fun x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 =>
      p1NProj hA δ h0 hmono hD hG hσ hβ x.1 x.2) o.1 :=
    ((p1NProj_isScSmooth hA δ h0 hmono hD hG hσ hδ0 hβ 0).isSc0.continuousOn_base).continuousAt
      (hUo.mem_nhds hmem.1)
  have hF : ContinuousAt F o.1 := continuous_fst.continuousAt.prodMk hF2
  have hFo : F o.1 = o.1 := Prod.ext rfl hmem.2.1
  have hrn : {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 | ‖x.2‖ < D.r} ∈ 𝓝 o.1 :=
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hmem.2.2
  have hsn : {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 | ‖x.1‖ < D.s} ∈ 𝓝 o.1 :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds (p1hf_a_lt o)
  have hall := inter_mem (inter_mem (hUo.mem_nhds hmem.1) hsn)
    (inter_mem hrn (hF.preimage_mem_nhds (by rw [hFo]; exact inter_mem hrn hN')))
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hall
  refine ⟨ε, hε, fun a w ha hw => ?_⟩
  have hx : ((a, w) : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) ∈
      closedBall o.1 ε := by
    rw [mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_le ha hw
  obtain ⟨⟨g1, g2⟩, g3, g4, g5⟩ := hball hx
  have hmO : F (a, w) ∈ p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D :=
    ⟨(mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2 ⟨g1,
      DFunLike.congr_fun (p1NProj_idem hA δ h0 hmono hD hG hσ hβ g1) w, g4⟩, g2⟩
  exact ⟨g3, ⟨F (a, w), hmO⟩, hNN g5, rfl, rfl⟩

/-- The points without nodes are dense. -/
lemma p1hl_hf_dense : Dense {q : OO | q.1.1 ≠ 0} := by
  have h1 := (p1ohThin_N hβ hA δ h0 hmono hD hG hσ hδ0 D.r).dense
  have h2 : Topology.IsOpenEmbedding fun x : OO => (ULift.up.{1} (p1hfOld x)) :=
    Homeomorph.ulift.symm.isOpenEmbedding.comp (p1hf_isOpen_old hA δ h0 hmono hD hG hσ hδ0 hβ D)
  exact h1.preimage h2.isOpenMap

/-- **The charts at the twisted centres with one node satisfy the condition of the closure
theorem**, at every point: the objects of `O`. -/
theorem p1hl_hf (h1 : ∀ j, A.s0 j = 1) :
    P1hlChart (p1hfObj (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) h) := fun o => by
  constructor
  · refine ⟨univ, isOpen_univ, mem_univ _, fun l p _ hp hpq => ?_⟩
    have h2 : Tendsto (fun n => (p n).1) l (𝓝 o.1) := (continuous_subtype_val.tendsto o).comp hpq
    refine p1hl_hf_lim h h1 (fun n => p1hl_hf_ne h _ (hp n)) (p1hf_norm_lt o)
      ((continuous_fst.tendsto _).comp h2) (p1pq_wk_of_tendsto ((continuous_snd.tendsto _).comp h2))
      ?_
    exact ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 o.2.1).2.1.symm
  · intro N hN
    obtain ⟨ε, hε, hb⟩ := p1hl_hf_ball o hN
    refine ⟨{x | ‖x.1.1 - o.1.1‖ < ε ∧ ‖x.1.2 - o.1.2‖ < ε},
      (isOpen_lt ((continuous_fst.comp continuous_subtype_val).sub continuous_const).norm
        continuous_const).inter (isOpen_lt ((continuous_snd.comp continuous_subtype_val).sub
          continuous_const).norm continuous_const), by simpa using hε, fun l p hpV hp => ?_⟩
    obtain ⟨a, haε, ha⟩ := p1pq_param_lim (l := l) (x := fun n => (p n).1.1) (c := o.1.1) (ε := ε)
      fun n => by rw [dist_eq_norm]; exact (hpV n).1.le
    obtain ⟨w, hwε, hv⟩ := p1hl_wk_ball (p1pq_WL_NEu (hA := hA) (δ := δ) (h0 := h0)
      (hmono := hmono) (hD := hD) l) fun n => (hpV n).2.le
    rw [dist_eq_norm] at haε
    obtain ⟨hw, q, hqN, rfl, hq⟩ := hb a w haε hwε
    exact ⟨q, hqN, p1hl_hf_lim h h1 (fun n => p1hl_hf_ne h _ (hp n)) hw ha hv hq⟩
  · exact closure_mono (fun q hq => (p1hf_dom h q).2 hq) (p1hl_hf_dense o)

/-- The same for the object map on `ULift O`, the objects of the uniformizer `p1hfUnif`. -/
theorem p1hl_hf_map (h1 : ∀ j, A.s0 j = 1) :
    P1hlChart (p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h) := fun z =>
  P1hlAt.comp_openEmbedding (f := ULift.down) Homeomorph.ulift.isOpenEmbedding
    (p1hl_hf h h1 z.down)

end Chart

end GWMemoir
