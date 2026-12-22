import GWMemoir.P1Prop30
import GWMemoir.P1Ori17

/-!
# The closure condition at nodal points for nodal targets

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, for the family
`P1GData2`: the statement `P1p15NodZ` of `GWMemoir.P1Prop15`.

* **Glued targets near the limit** (`P1p19NodZG`).  Let `q_n → q` be glued points of `Ψ_{i'}` with
  `q` over the nodal strata, and `p_n` points of a small neighbourhood `U` of `o` in `Ψ_i` with
  `Ψ_i(p_n) ≅ Ψ_{i'}(q_n)`.  Then `p_n` is glued.  By `p1pq_chart` the objects of `q_n` have the
  limit `Ψ_{i'}(q)`, and those of `p_n` have a limit with one component or a limit `Ψ_i(p*)`.  By
  the uniqueness of limits (`p1pq_nod_T0`, `p1pq_nod_nod`) the first case is excluded and
  `Ψ_i(p*) ≅ Ψ_{i'}(q)`.
* **Nodal targets near the limit** (`P1p19NodZZ`).  Let `Ψ_i(p) ≅ Ψ_{i'}(q')` with `p ∈ U` and `q'`
  near `q`.  The transition map `τ` of the charts near `p` is continuous with `τ(p) = q'`, and the
  glued points are dense; a glued point `p'` near `p` has `p' ∈ U`, and `τ(p')` is a glued point
  near `q` with `Ψ_i(p') ≅ Ψ_{i'}(τ(p'))`.  This is excluded by the first part.

## Main results

* `p1pq_gl_iff`: isomorphic objects are both glued or both not;
* **`p1pq_nodZG`**: `P1p19NodZG D` for every `D : P1GData2`;
* `p1pq_dense_gl`: the glued points are dense in every chart;
* **`p1pq_nodZZ`**, **`p1pq_nodZ`**: `P1p19NodZZ D` and `P1p15NodZ D` from the transition inputs
  `P1G2TransIn D`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-! ## 1. Glued points and nodes -/

/-- The domain of the object of a glued point has no nodes. -/
lemma p1pq_nodes_gl {i : P1GIdx nN nT nC} (hi : i ≠ .sm) {q : (p1g2Psi D i).O}
    (hq : P1p12Gl D i q) : ((p1g2Psi D i).obj q).1.dom.nodes = ∅ := by
  have key : ∀ {α : StableMap omS2 3 3 (D.CT.δ 0)} {U w}, P1pqRead α U w → α.dom.nodes = ∅ := by
    rintro α U w ⟨hw, hd, -⟩
    rw [hd]; rfl
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact key (p1pq_read_N D s j q hq)
  | T j => exact key (p1pq_read_T D j q hq)
  | C s j => exact key (p1pq_read_C D s j q hq)

/-- The object of a point which is not glued is isomorphic to no object without nodes. -/
lemma p1pq_isEmpty_nodal {i : P1GIdx nN nT nC} {q : (p1g2Psi D i).O} (hq : ¬ P1p12Gl D i q)
    {α : StableMap omS2 3 3 (D.CT.δ 0)} (hα : α.dom.nodes = ∅) :
    IsEmpty (StableMap.Iso ((p1g2Psi D i).obj q).1 α) := by
  cases i with
  | sm => exact absurd trivial hq
  | N s j =>
    exact p1nst_isEmpty_zero s (D.hRN s j) q.down (not_not.1 hq) hα
  | T j =>
    exact p1tst_isEmpty_zero (p1pq_lamT D j q) (D.hRT j) (p1tstX q) (not_not.1 hq) hα
  | C s j =>
    refine p1cst_isEmpty_zero (D.hRC s j) isCutoff_stdCutoff (p1cdTau s) (p1cuPt q.down) ?_ hα
    by_contra h
    push Not at h
    exact hq h

/-- **Isomorphic objects are both glued or both not.** -/
lemma p1pq_gl_of_iso {i i' : P1GIdx nN nT nC} (hi' : i' ≠ .sm) {p : (p1g2Psi D i).O}
    {q : (p1g2Psi D i').O}
    (f : StableMap.Iso ((p1g2Psi D i).obj p).1 ((p1g2Psi D i').obj q).1)
    (hq : P1p12Gl D i' q) : P1p12Gl D i p := by
  by_contra hp
  exact (p1pq_isEmpty_nodal D hp (p1pq_nodes_gl D hi' hq)).false f

/-! ## 2. Glued targets near the limit -/

/-- **`P1p19NodZG` for every family `D`**, with no further input. -/
theorem p1pq_nodZG : P1p19NodZG D := by
  intro i i' hm o _ ho
  obtain ⟨hi, hi'⟩ := p1g2_ne_sm_of_meet hm
  obtain ⟨V, hV, hoV, hlim⟩ := (p1pq_chart D hi).nbhd o ho
  refine ⟨V, hV, hoV, fun q hqS hE => ?_⟩
  have hq : ¬ P1p12Gl D i' q := fun h => hqS (Or.inr h)
  have : SecondCountableTopology (p1g2Psi D i').O := p1g2_hSC D i'
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨qs, hqs, hP⟩ := Filter.exists_seq_forall_of_frequently hne
  have hex : ∀ n, P1p12Gl D i' (qs n) ∧ ∃ p ∈ V, Nonempty
      (StableMap.Iso ((p1g2Psi D i).obj p).1 ((p1g2Psi D i').obj (qs n)).1) := fun n => by
    have h' := hP n
    push Not at h'
    obtain ⟨hg, p, hp, h''⟩ := h'
    exact ⟨hg, p, hp, h''⟩
  choose hqg ps hpV hiso using hex
  have hpg : ∀ n, P1p12Gl D i (ps n) := fun n =>
    p1pq_gl_of_iso D hi' (hiso n).some (hqg n)
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hql : Tendsto qs l (𝓝 q) := hqs.mono_left (by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)
  obtain ⟨U', w', hR', hN'⟩ := (p1pq_chart D hi').at_pt l qs q hqg hql hq
  obtain ⟨U, w, hR, hN⟩ := hlim l ps hpV hpg
  have hχ := fun n => p1pq_read_iso (hR n) (hR' n) (hiso n).some
  choose χ hU hw using hχ
  rcases hN with ⟨⟨Q⟩⟩ | ⟨p, hN⟩
  · obtain ⟨hU2, hw2⟩ := p1pq_rev hU hw
    exact p1pq_nod_T0 (χ := fun n => (χ n).symm) hN' Q hU2 hw2
  · exact (hE p).false (p1pq_nod_nod hN hN' hU hw).some

/-! ## 3. The glued points are dense -/

/-- **The glued points are dense in every chart.** -/
theorem p1pq_dense_gl (i : P1GIdx nN nT nC) : Dense {q : (p1g2Psi D i).O | P1p12Gl D i q} := by
  cases i with
  | sm => exact dense_univ.mono fun _ _ => trivial
  | N s j =>
    exact (p1ohThin_N isCutoff_stdCutoff D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      (D.rN s j)).dense
  | T j =>
    refine (p1ohThin_T isCutoff_stdCutoff D.CT (D.hΛo j) (D.κT j) (D.rT j) (D.ρT j)).dense.mono
      fun q hq => ?_
    exact hq _
  | C s j => exact (p1ohThin_C isCutoff_stdCutoff D.CC (D.rC s j)).dense

/-! ## 4. Nodal targets near the limit -/

variable {D}

/-- **`P1p19NodZZ` from the transitions.** -/
theorem p1pq_nodZZ (In : P1G2TransIn D) : P1p19NodZZ D := by
  intro i i' hm o hoV ho
  obtain ⟨U, hU, hoU, hcl⟩ := p1pq_nodZG D i i' hm o hoV ho
  have hi' := (p1g2_ne_sm_of_meet hm).2
  have hii : i ≠ i' := by
    rintro rfl
    cases i <;> simp [P1gMeet2] at hm
  refine ⟨U, hU, hoU, fun q hqS hE => ?_⟩
  obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.1 (hcl q hqS hE)
  filter_upwards [hWo.mem_nhds hqW] with q' hq' _ p hp
  refine ⟨fun f => ?_⟩
  obtain ⟨V, τ, g, hV, hpV, hτ, hiso, hd⟩ := p1g2_hL In i i' hii (t4gTr p q' f)
  replace hpV : p ∈ V := hpV
  replace hτ : τ p = q' := hτ
  have hc : ContinuousAt τ p := hd.isScSmoothOn.continuousOn.continuousAt (hV.mem_nhds hpV)
  have hev : ∀ᶠ x in 𝓝 p, x ∈ V ∧ x ∈ U ∧ τ x ∈ W :=
    (hV.eventually_mem hpV).and ((hU.eventually_mem hp).and
      (hc.eventually (by rw [hτ]; exact hWo.mem_nhds hq')))
  obtain ⟨x, hxg, hxV, hxU, hxW⟩ :=
    ((mem_closure_iff_frequently.1 (p1pq_dense_gl D i p)).and_eventually hev).exists
  obtain ⟨f'⟩ := hiso x hxV
  exact (hW _ hxW (p1pq_gl_of_iso D (p1g2_ne_sm_of_meet hm).1 f'.symm hxg) x hxU).false f'

/-- **`P1p15NodZ` from the transitions**: the closure condition at nodal points for nodal targets
holds on every family `D` with the local transition properties `P1G2TransIn D`. -/
theorem p1pq_nodZ (In : P1G2TransIn D) : P1p15NodZ D :=
  p1p19_nodZ (p1pq_nodZZ In) (p1pq_nodZG D)

end GWMemoir
