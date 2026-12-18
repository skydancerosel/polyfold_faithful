import GWMemoir.P1Glob2Final
import GWMemoir.P1CptMain4

/-!
# Covering families `P1GData2`: the smooth chart, and the corner charts against `N_s`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps), Theorem 3.13 (p. 70), for the families of charts `P1GData2`
(`GWMemoir.P1Glob2Data`) of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

**Covering.**  `P1G2Cover D`: every configuration `p ∈ (S²)³` is the triple of marked values
(`p1cmObjEv`) of an object of some chart of the family.  The smooth chart takes exactly the
values in `Conf₃` (`p1g2_cover_conf`, `p1g2_sm_ev_mem`), so a family covers iff its nodal
charts reach every configuration with two equal values (`p1g2_cover_iff`).

**The corner charts meet the ghost-bubble charts.**  The evaluation radius of a corner chart is
the radius `εC` with `P1esCRad` (all three values within `εC` of `M_κ(e₂)`, for every labelling,
`p1es_C_ev`).  `GWMemoir.P1EvSep` separates `N_s` from a corner chart when
`2εN + 2εC ≤ d(c₀, c₂)` (`p1es_N_C_empty`).  If this held for every pair `(N_{s,j}, C_{s',j'})`
with `s' ≠ p1NMain s`, no family with a ghost-bubble chart would cover
(**`p1g2_not_cover_of_NC_sep`**): with `M_{s'} = sup_j εC(s', j)`, take the labelling `m₀`
with the least `M` and the stratum `s₀` with `p1NMain s₀ = m₀`.  The bound for the pairs
`(N_{s₀,j}, C_{s',j'})`, `s' ≠ m₀`, gives `2 max_{s'} M_{s'} ≤ d(c₀, c₂) − 2εN` on `N_{s₀}`; a
configuration `(x, y, y)` (the value `x` at the label `m₀`) with
`d(x, y) = max(2εT, 2 max M, 0)` is then reached by no chart: not by `Ψ_sm` (two equal values),
not by `N_{s₀}` (`d(x, y)` is too small), not by `N_s`, `s ≠ s₀` (its main label carries a
value equal to a ghost value), not by `T` or a corner chart (`d(x, y)` is too large).  So in a
covering family `P1GData2` the pairs `(N_{s,j}, C_{s',j'})` (every `s'`) are among the pairs that
may meet (`P1gMeet2`), and the transition inputs `offNC` are asked for all of them.

**A covering family.**  The case split `p1cpt_cover_all` of `(S²)³` and the chart-level families
`p1ce_N_obj_ev`, `p1cet_T_obj_ev`, `p1cec_corner` give, for every configuration, a nodal chart
object with these marked values, at a centre depending on the configuration (`(p_k, e_m, q)` for
`N_s`, `(e_i, e_j, q)` at `D₁₂₃` and at the corners).  A family with finitely many centres
covers once each nodal chart at a fixed centre `c` also contains objects isomorphic to the
centre objects at the centres `c'` near `c` (a Möbius map `g` near the identity fixing the
stabilization point, read as a section `exp⁻¹(g ∘ u₀)` of the chart); with that, compactness of
`(S²)³` gives the finite family.  This step is not formalized here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Points of `S²` at a given distance -/

/-- **Two points of `S²` at every distance `t ∈ [0, 2]`** (the sphere is connected). -/
lemma p1g2_exists_dist {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : ∃ x y : S2, dist x y = t := by
  have hr : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num
  have hc := (isConnected_sphere hr (0 : E3) zero_le_one).isPreconnected
  set a : E3 := EuclideanSpace.single 0 1
  have ha : a ∈ sphere (0 : E3) 1 := by simp [a]
  have hb : -a ∈ sphere (0 : E3) 1 := by simp [a]
  have hf : ContinuousOn (fun v : E3 => dist a v) (sphere (0 : E3) 1) :=
    (continuous_const.dist continuous_id).continuousOn
  have h := hc.intermediate_value ha hb hf
  have e0 : dist a a = 0 := dist_self a
  have e2 : dist a (-a) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ a, norm_smul]
    simp [a]
  rw [e0, e2] at h
  obtain ⟨v, hv, hd⟩ := h ⟨h0, h2⟩
  exact ⟨⟨a, ha⟩, ⟨v, hv⟩, hd⟩

/-- Two points of `S²` are at distance `≤ 2`. -/
lemma p1g2_dist_le_two (x y : S2) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  have hx : ‖(x : E3)‖ = 1 := by simp
  have hy : ‖(y : E3)‖ = 1 := by simp
  linarith [norm_sub_le (x : E3) y]

lemma p1g2_two_others (m : Fin 3) : ∃ a b : Fin 3, a ≠ m ∧ b ≠ m ∧ a ≠ b := by
  revert m; decide

lemma p1g2_main_surj (m : Fin 3) : ∃ s, p1NMain s = m := by
  revert m; decide

lemma p1g2_objEv_eq {k : ℕ} {δ : ℝ} {o : StableMap omS2 3 k δ} {f : Fin 3 → S2}
    (h : p1cmObjEv o = (f 0, f 1, f 2)) (i : Fin 3) : o.u (o.dom.marked i) = f i := by
  simp only [p1cmObjEv, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## 2. Covering -/

section Cover

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The family covers the configurations**: every `p ∈ (S²)³` is the triple of marked values of
an object of some chart. -/
def P1G2Cover : Prop :=
  ∀ p : S2 × S2 × S2, ∃ (i : P1GIdx nN nT nC) (z : (p1g2Psi D i).O),
    p1cmObjEv ((p1g2Psi D i).obj z).1 = p

/-- The values of an object of the smooth chart: `Ψ_sm(p, ξ)` takes `pᵢ` at `eᵢ`. -/
lemma p1g2_sm_ev (z : (p1g2Psi D .sm).O) (i : Fin 3) :
    ((p1g2Psi D .sm).obj z).1.u (((p1g2Psi D .sm).obj z).1.dom.marked i) = p1Pt z.1 i :=
  congrFun (congrArg ULift.down
    (p1SmUnif_ev D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d z)) i

/-- **The values of an object of the smooth chart are three distinct points.** -/
theorem p1g2_sm_ev_mem (z : (p1g2Psi D .sm).O) :
    p1cmObjEv ((p1g2Psi D .sm).obj z).1 ∈ p1Conf3 := by
  have e : p1cmObjEv ((p1g2Psi D .sm).obj z).1 = z.1.1 := by
    simp only [p1cmObjEv, p1g2_sm_ev]
    rfl
  rw [e]
  exact z.1.2

/-- **The smooth chart covers `Conf₃`**: every triple of distinct points is the triple of values
of `Ψ_sm(p, 0)`. -/
theorem p1g2_cover_conf (p : S2 × S2 × S2) (hp : p ∈ p1Conf3) :
    ∃ z : (p1g2Psi D .sm).O, p1cmObjEv ((p1g2Psi D .sm).obj z).1 = p := by
  let z : (p1g2Psi D .sm).O := (⟨p, hp⟩, ULift.up ⟨0, Metric.mem_ball_self D.rSm_pos⟩)
  refine ⟨z, ?_⟩
  simp only [p1cmObjEv, p1g2_sm_ev D z]
  rfl

/-- **A family covers iff its nodal charts reach every configuration with two equal values.** -/
theorem p1g2_cover_iff : P1G2Cover D ↔ ∀ p : S2 × S2 × S2, p ∉ p1Conf3 →
    ∃ (i : P1GIdx nN nT nC) (_ : i ≠ .sm) (z : (p1g2Psi D i).O),
      p1cmObjEv ((p1g2Psi D i).obj z).1 = p := by
  constructor
  · intro H p hp
    obtain ⟨i, z, hz⟩ := H p
    cases i with
    | sm => exact absurd (hz ▸ p1g2_sm_ev_mem D z) hp
    | _ => exact ⟨_, by simp, z, hz⟩
  · intro H p
    by_cases hp : p ∈ p1Conf3
    · obtain ⟨z, hz⟩ := p1g2_cover_conf D p hp
      exact ⟨.sm, z, hz⟩
    · obtain ⟨i, -, z, hz⟩ := H p hp
      exact ⟨i, z, hz⟩

/-! ## 3. The values on the nodal charts -/

/-- The values of an object of `N_{s,j}`: within `εN` of `c₀` at the main label, of `c₂` at the
other two. -/
lemma p1g2_N_ev (s : Fin 3) (j : Fin nN) (z : (p1g2Psi D (.N s j)).O) (i : Fin 3) :
    dist (((p1g2Psi D (.N s j)).obj z).1.u (((p1g2Psi D (.N s j)).obj z).1.dom.marked i))
      (if i = p1NMain s then p1Pt (D.cN s j) 0 else p1Pt (D.cN s j) 2) < D.εN :=
  p1es_N_ev D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff s
    (D.hRN s j) (D.hSN s j) D.h1 (D.hEN s j) z i

/-- The values of an object of `T_j`: within `εT` of `c₂`. -/
lemma p1g2_T_ev (j : Fin nT) (z : (p1g2Psi D (.T j)).O) (i : Fin 3) :
    dist (((p1g2Psi D (.T j)).obj z).1.u (((p1g2Psi D (.T j)).obj z).1.dom.marked i))
      (p1Mob (D.cT j) (pt 2)) < D.εT :=
  p1es_T_ev D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.hRT j) (D.hST j) D.hE D.hT1 (D.hΛo j)
    (D.hκT j) (D.hρT j) (D.hET j) z i

/-- The values of an object of `C_{s,j}`, under an evaluation radius `ε` of the corner chart:
within `ε` of `M_κ(e₂)`. -/
lemma p1g2_C_ev (s : Fin 3) (j : Fin nC) {ε : ℝ}
    (hC : P1esCRad D.CC (D.κC s j) (p1cdTau s) (D.rC s j) ε) (z : (p1g2Psi D (.C s j)).O)
    (l : Fin 3) :
    dist (((p1g2Psi D (.C s j)).obj z).1.u (((p1g2Psi D (.C s j)).obj z).1.dom.marked l))
      (p1Mob (D.κC s j) (pt 2)) < ε :=
  p1es_C_ev D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j) (p1cdTau s) hC z l

/-! ## 4. The evaluation does not keep `N_s` apart from the corner charts in a covering family -/

/-- **With the evaluation condition of `p1es_N_C_empty` for the pairs `(N_{s,j}, C_{s',j'})`,
`s' ≠ p1NMain s`, a family with a ghost-bubble chart does not cover**: for corner evaluation
radii `εC s j` (`P1esCRad`) with `2εN + 2εC(s', j') ≤ d(c₀, c₂)` at every centre of `N_{s,j}`,
`s' ≠ p1NMain s`, some configuration `(x, y, y)` (up to the order of the labels) is the triple of
values of no object of the family. -/
theorem p1g2_not_cover_of_NC_sep (hN : 0 < nN) (εC : Fin 3 → Fin nC → ℝ)
    (hEC : ∀ s j, P1esCRad D.CC (D.κC s j) (p1cdTau s) (D.rC s j) (εC s j))
    (hsep : ∀ s j s' j', p1NMain s ≠ s' →
      2 * D.εN + 2 * εC s' j' ≤ dist (p1Pt (D.cN s j) 0) (p1Pt (D.cN s j) 2)) :
    ¬ P1G2Cover D := by
  intro hcov
  set j₀ : Fin nN := ⟨0, hN⟩
  have hεN : 0 < D.εN := lt_of_le_of_lt dist_nonneg
    (p1g2_N_ev D 0 j₀ (Classical.arbitrary (p1g2Psi D (.N 0 j₀)).O) 0)
  -- the distances `d_j` of the centres
  set dN : Fin 3 → Fin nN → ℝ := fun s j => dist (p1Pt (D.cN s j) 0) (p1Pt (D.cN s j) 2)
    with hdN
  have hd0 : ∀ s j, 0 ≤ dN s j - 2 * D.εN := fun s j => by
    have := D.hdNN s j; change 2 * D.εN + 2 * D.εN ≤ dN s j at this; linarith
  -- the largest corner radius of each labelling
  set M : Fin 3 → ℝ := fun s' => ⨆ j, εC s' j with hM
  have hεM : ∀ s' j, εC s' j ≤ M s' := fun s' j => le_ciSup (Finite.bddAbove_range _) j
  obtain ⟨m₀, hm₀⟩ := Finite.exists_min M
  obtain ⟨m₁, hm₁⟩ := Finite.exists_max M
  obtain ⟨s₀, hs₀⟩ := p1g2_main_surj m₀
  have hMne : ∀ s', s' ≠ m₀ → ∀ j, 2 * M s' ≤ dN s₀ j - 2 * D.εN := fun s' hs' j => by
    have hle : M s' ≤ (dN s₀ j - 2 * D.εN) / 2 :=
      Real.iSup_le (fun j' => by
        have := hsep s₀ j s' j' (hs₀ ▸ Ne.symm hs')
        change 2 * D.εN + 2 * εC s' j' ≤ dN s₀ j at this
        linarith) (by linarith [hd0 s₀ j])
    linarith
  have hMall : ∀ s' j, 2 * M s' ≤ dN s₀ j - 2 * D.εN := fun s' j => by
    by_cases hs' : s' = m₀
    · obtain ⟨a, -, ha, -, -⟩ := p1g2_two_others m₀
      have := hMne a ha j
      have := hm₀ a
      rw [hs']
      linarith
    · exact hMne s' hs' j
  -- the distance of the configuration
  set t : ℝ := max (max (2 * D.εT) (2 * M m₁)) 0 with ht
  have ht0 : 0 ≤ t := le_max_right _ _
  have htT : 2 * D.εT ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have htC : ∀ s' j', 2 * εC s' j' ≤ t := fun s' j' => by
    have := hεM s' j'
    have := hm₁ s'
    have : 2 * M m₁ ≤ t := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have htd : ∀ j, t ≤ dN s₀ j - 2 * D.εN := fun j => by
    refine max_le (max_le ?_ (hMall m₁ j)) (hd0 s₀ j)
    have := D.hdNT s₀ j
    change 2 * D.εN + 2 * D.εT ≤ dN s₀ j at this
    linarith
  have ht2 : t ≤ 2 := by
    have := htd j₀
    have := p1g2_dist_le_two (p1Pt (D.cN s₀ j₀) 0) (p1Pt (D.cN s₀ j₀) 2)
    change t ≤ dN s₀ j₀ - 2 * D.εN at *
    linarith
  obtain ⟨x, y, hxy⟩ := p1g2_exists_dist ht0 ht2
  -- the configuration: `x` at the label `m₀`, `y` at the two others
  set f : Fin 3 → S2 := fun i => if i = m₀ then x else y with hf
  have fm : f m₀ = x := if_pos rfl
  have fo : ∀ i, i ≠ m₀ → f i = y := fun i hi => if_neg hi
  obtain ⟨a, b, ha, hb, hab⟩ := p1g2_two_others m₀
  obtain ⟨i, z, hz⟩ := hcov (f 0, f 1, f 2)
  have hv := p1g2_objEv_eq hz
  cases i with
  | sm =>
    have e : p1Pt z.1 a = p1Pt z.1 b := by
      rw [← p1g2_sm_ev D z a, ← p1g2_sm_ev D z b, hv a, hv b, fo a ha, fo b hb]
    exact hab (p1Pt_injective z.1 e)
  | N s j =>
    by_cases hs : s = s₀
    · subst hs
      have h1 := p1g2_N_ev D s j z m₀
      have h2 := p1g2_N_ev D s j z a
      rw [hv, fm, if_pos hs₀.symm] at h1
      rw [hv, fo a ha, if_neg (hs₀ ▸ ha)] at h2
      have tri := dist_triangle4 (p1Pt (D.cN s j) 0) x y (p1Pt (D.cN s j) 2)
      rw [dist_comm] at h1
      have := htd j
      change t ≤ dN s j - 2 * D.εN at this
      change dN s j ≤ _ at tri
      linarith
    · have hm : p1NMain s ≠ m₀ := hs₀ ▸ p1es_main_ne hs
      obtain ⟨g, hg, hg₀⟩ := p1es_exists_third hm
      have h1 := p1g2_N_ev D s j z (p1NMain s)
      have h2 := p1g2_N_ev D s j z g
      rw [hv, fo _ hm, if_pos rfl] at h1
      rw [hv, fo g hg₀, if_neg hg] at h2
      have tri := dist_triangle (p1Pt (D.cN s j) 0) y (p1Pt (D.cN s j) 2)
      rw [dist_comm] at h1
      have := D.hdNN s j
      linarith
  | T j =>
    have h1 := p1g2_T_ev D j z m₀
    have h2 := p1g2_T_ev D j z a
    rw [hv, fm] at h1
    rw [hv, fo a ha] at h2
    have := p1es_dist_lt_two h1 h2
    linarith
  | C s' j' =>
    have h1 := p1g2_C_ev D s' j' (hEC s' j') z m₀
    have h2 := p1g2_C_ev D s' j' (hEC s' j') z a
    rw [hv, fm] at h1
    rw [hv, fo a ha] at h2
    have := p1es_dist_lt_two h1 h2
    have := htC s' j'
    linarith

end Cover

end GWMemoir
