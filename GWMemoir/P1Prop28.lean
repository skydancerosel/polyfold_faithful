import GWMemoir.P1Prop27
import GWMemoir.P1Prop19

/-!
# Limits of glued points in the charts `N_{s,j}` and `T_j`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, for the family
`P1GData2`.  `P1pqChart D i` states for the chart `Ψ_i`, with sequences of glued points `p_n` read
as stable maps `(S², w_n, U_n)`:

* if `p_n → q` with `q` nodal, the limit of `(S², w_n, U_n)` is the object of `q`;
* every nodal point `o` has a neighbourhood `V` such that every sequence in `V` has a limit with
  one component or a limit which is the object of a nodal point of the chart.

It is proved here for the charts with one node, from the weak compactness of the balls of `E_{u₀}`
(`p1pq_WL_NEu`) and the limits of the glued maps (`p1pq_one_zero`, `p1pq_one_ne`).

## Main results

* `P1pqChart`; **`p1pq_chart_N`**, **`p1pq_chart_T`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The limits of sequences of glued points of the chart `Ψ_i`.** -/
structure P1pqChart (i : P1GIdx nN nT nC) : Prop where
  at_pt : ∀ (l : Ultrafilter ℕ) (p : ℕ → (p1g2Psi D i).O) (q : (p1g2Psi D i).O),
    (∀ n, P1p12Gl D i (p n)) → Tendsto p l (𝓝 q) → ¬ P1p12Gl D i q →
      ∃ (U : ℕ → S2 → S2) (w : ℕ → Fin 3 → S2),
        (∀ n, P1pqRead ((p1g2Psi D i).obj (p n)).1 (U n) (w n)) ∧
          P1pqNod l U w ((p1g2Psi D i).obj q).1
  nbhd : ∀ o : (p1g2Psi D i).O, ¬ P1p12Gl D i o → ∃ V : Set (p1g2Psi D i).O, IsOpen V ∧ o ∈ V ∧
    ∀ (l : Ultrafilter ℕ) (p : ℕ → (p1g2Psi D i).O), (∀ n, p n ∈ V) →
      (∀ n, P1p12Gl D i (p n)) → ∃ (U : ℕ → S2 → S2) (w : ℕ → Fin 3 → S2),
        (∀ n, P1pqRead ((p1g2Psi D i).obj (p n)).1 (U n) (w n)) ∧
          (Nonempty (P1pqT0 l U w) ∨ ∃ q, P1pqNod l U w ((p1g2Psi D i).obj q).1)

/-- A sequence in a ball of a finite-dimensional space has a limit in the closed ball. -/
lemma p1pq_param_lim {l : Ultrafilter ℕ} {P : Type*} [MetricSpace P] [ProperSpace P] {x : ℕ → P}
    {c : P} {ε : ℝ} (h : ∀ n, dist (x n) c ≤ ε) :
    ∃ y, dist y c ≤ ε ∧ Tendsto x l (𝓝 y) := by
  obtain ⟨y, hy, hx⟩ := p1pq_lim_of_mem (l := l) (isCompact_closedBall c ε) h
  exact ⟨y, hy, hx⟩

/-! ## 1. The charts `N_{s,j}` -/

section N

variable (s : Fin 3) (j : Fin nN)

/-- The marked points of `N_s` on the nodal domain. -/
abbrev p1pqZN (s : Fin 3) : Fin 3 → S22 := fun i => markedTwo (p1NLab s i)

lemma p1pq_markN (l : Ultrafilter ℕ) : P1pqMarks l (fun _ => p1pqZN s) (p1pqZN s) := by
  intro i
  have h : ∀ k : Fin 4, (∃ y₀ : S2, y₀ ≠ pt 2 ∧ markedTwo k = Sum.inl y₀) ∨
      ∃ y₀ : S2, y₀ ≠ pt 2 ∧ markedTwo k = Sum.inr y₀ := by
    have h02 : (pt 0 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
    have h12 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
    intro k
    fin_cases k
    · exact Or.inl ⟨_, h02, rfl⟩
    · exact Or.inl ⟨_, h12, rfl⟩
    · exact Or.inr ⟨_, h02, rfl⟩
    · exact Or.inr ⟨_, h12, rfl⟩
  rcases h (p1NLab s i) with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
  · exact Or.inl ⟨fun _ => y, y, hy, tendsto_const_nhds, e, fun _ => e⟩
  · exact Or.inr ⟨fun _ => y, y, hy, tendsto_const_nhds, e, fun _ => e⟩

lemma p1pq_oneN (i i' : Fin 3) (y y' : S2) (h : p1pqZN s i = Sum.inl y)
    (h' : p1pqZN s i' = Sum.inl y') : i = i' := by
  have key : ∀ k : Fin 4, k ≠ 1 → ∀ y : S2, markedTwo k = Sum.inl y → k = 0 := by
    intro k hk y hy
    fin_cases k
    · rfl
    · exact absurd rfl hk
    · exact absurd hy Sum.inr_ne_inl
    · exact absurd hy Sum.inr_ne_inl
  exact (p1NLab s).injective ((key _ (p1NLab_ne_one s i) y h).trans
    (key _ (p1NLab_ne_one s i') y' h').symm)

/-- **The object of a glued point of `N_{s,j}`** as a marked sphere. -/
lemma p1pq_read_N (x : (p1g2Psi D (.N s j)).O) (ha0 : x.down.1.1 ≠ 0) :
    P1pqRead ((p1g2Psi D (.N s j)).obj x).1
      (p1NMapSa p1NLoc (D.cN s j) stdCutoff x.down.1.1
        (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2))
      (nodeSaMarkM x.down.1.1 (p1pqZN s) fun _ => p1nm_markedTwo_core _) := by
  have hah := p1nst_half _ _ _ _ _ _ _ _ _ x.down
  have h := p1nst_obj_ne s (D.hRN s j) x.down ha0
  have e : nodeSaMarkM x.down.1.1 (p1pqZN s) (fun i => p1nm_markedTwo_core _) =
      nodeSa_marked x.down.1.1 ∘ p1NLab s :=
    funext fun i => nodeSaMarkM_of_eq ha0 hah rfl
  rw [e]
  exact ⟨_, h⟩

/-- **The limits in the charts `N_{s,j}`.** -/
theorem p1pq_chart_N : P1pqChart D (.N s j) := by
  -- the limit at a point over `a = 0`
  have key : ∀ (l : Ultrafilter ℕ) (p : ℕ → (p1g2Psi D (.N s j)).O) (q : (p1g2Psi D (.N s j)).O)
      (hp : ∀ n, (p n).down.1.1 ≠ 0), Tendsto (fun n => (p n).down.1.1) l (𝓝 0) →
      P1pqWk l (fun n => (p n).down.1.2) q.down.1.2 → q.down.1.1 = 0 →
      P1pqNod l (p1pqOneU stdCutoff (D.cN s j) (fun n => (p n).down.1.1) fun n => (p n).down.1.2)
        (fun n => nodeSaMarkM (p n).down.1.1 (p1pqZN s) fun i => p1nm_markedTwo_core _)
        ((p1g2Psi D (.N s j)).obj q).1 := by
    intro l p q hp ha hv hq
    have hmem := fun x : (p1g2Psi D (.N s j)).O =>
      ((mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
        isCutoff_stdCutoff).1 x.down.2).2.2
    have hobj : ((p1g2Psi D (.N s j)).obj q).1 = p1nfObj s (D.hRN s j) q.down := rfl
    have hz := p1nfObj_of_zero s (D.hRN s j) q.down hq
    refine p1pq_one_zero D.CT.hδ0 isCutoff_stdCutoff (D.hRN s j) hp
      (fun n => p1nst_half _ _ _ _ _ _ _ _ _ (p n).down) (fun n => (hmem (p n)).le) hv (hmem q)
      (z := fun _ => p1pqZN s) (fun _ i => p1nm_markedTwo_core _)
      (z₀ := p1pqZN s) (markedTwo_injective.comp (p1NLab s).injective)
      (p1pq_markN s l) ha (p1pq_oneN s) (hn := fun i => twoSpheres.marked_not_nodal _) ?_ ?_
    · rw [hobj, hz]; rfl
    · rw [hobj, hz]; exact HEq.rfl
  constructor
  · intro l p q hp hpq hq
    have hq0 : q.down.1.1 = 0 := by
      by_contra h; exact hq h
    have h1 : Tendsto (fun n => (p n).down.1) l (𝓝 q.down.1) :=
      ((continuous_subtype_val.comp continuous_uliftDown).tendsto q).comp hpq
    have h2 : Tendsto (fun n => (p n).down.1.1) l (𝓝 0) := by
      rw [← hq0]; exact (continuous_fst.tendsto _).comp h1
    exact ⟨_, _, fun n => p1pq_read_N D s j (p n) (hp n),
      key l p q hp h2 (p1pq_wk_of_tendsto ((continuous_snd.tendsto _).comp h1)) hq0⟩
  · intro o ho
    have ho0 : p1p15PN D s j o = 0 := by
      by_contra h; exact ho h
    have hor : p1p15NuN D s j o < D.rN s j :=
      ((mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
        isCutoff_stdCutoff).1 o.down.2).2.2
    obtain ⟨r', hr1, hr2⟩ := exists_between hor
    obtain ⟨hV, hoV⟩ := p1p15_isOpen_U (p1p15_continuous_PN D s j) (p1p15_continuous_NuN D s j)
      (o := o) (ε := 1 / 4) (by norm_num) hr1
    refine ⟨_, hV, hoV, fun l p hpV hp => ?_⟩
    refine ⟨p1pqOneU stdCutoff (D.cN s j) (fun n => (p n).down.1.1) fun n => (p n).down.1.2, _,
      fun n => p1pq_read_N D s j (p n) (hp n), ?_⟩
    have hvr : ∀ n, ‖(p n).down.1.2‖ ≤ r' := fun n => le_of_lt (hpV n).2
    obtain ⟨a, haε, ha⟩ := p1pq_param_lim (l := l) (x := fun n => p1p15PN D s j (p n))
      (c := p1p15PN D s j o) (ε := 1 / 4) fun n => le_of_lt (hpV n).1
    obtain ⟨v, hv⟩ := p1pq_WL_NEu (hA := D.hA) (δ := D.CT.δ) (h0 := D.CT.h0)
      (hmono := D.CT.hmono) (hD := D.hDN) l (fun n => (p n).down.1.2) r' hvr
    have hvn : ‖v‖ < D.rN s j := (p1pq_weak_norm hvr hv).trans_lt hr2
    by_cases h0 : a = 0
    · rw [h0] at ha
      right
      have hmO : ((0 : ℂ), v) ∈ p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
          isCutoff_stdCutoff (D.rN s j) :=
        (mem_p1NO _ _ _ _ _ _ _ _ _).2 ⟨by rw [norm_zero]; exact saA1_pos D.hG, by
          rw [p1NProj_zero], hvn⟩
      exact ⟨ULift.up ⟨_, hmO⟩, key l p _ hp ha hv rfl⟩
    · left
      have hah : ‖a‖ < 1 / 2 := by
        rw [ho0, dist_zero_right] at haε
        linarith
      exact p1pq_one_ne D.CT.hδ0 isCutoff_stdCutoff (D.hRN s j) hp
        (fun n => p1nst_half _ _ _ _ _ _ _ _ _ (p n).down) (fun n => (hvr n).trans hr2.le) hv hvn
        (z := fun _ => p1pqZN s) (fun _ i => p1nm_markedTwo_core _)
        (markedTwo_injective.comp (p1NLab s).injective) (fun i => p1nm_markedTwo_core _)
        (p1pq_markN s l) h0 hah ha

end N

/-! ## 2. The charts `T_j` -/

section T

/-- The marked points at `D₁₂₃` on the nodal domain. -/
abbrev p1pqZT (l' κ : ℂ) : Fin 3 → S22 := fun i => p1TripMarked l' κ (p1TripLab i)

lemma p1pq_markT {l' : ℂ} (l : Ultrafilter ℕ) {κ : ℕ → ℂ} {κ₀ : ℂ} (hκ : Tendsto κ l (𝓝 κ₀))
    (h : P1TripLam l' κ₀) : P1pqMarks l (fun n => p1pqZT l' (κ n)) (p1pqZT l' κ₀) := by
  have hl := p1tco_lam_ne_zero h
  have hk : κ₀ ≠ 0 := h.1
  intro i
  right
  fin_cases i
  · exact ⟨fun _ => nodeU_chart.symm l', _, p1td_chi_symm_ne_pt2 hl, tendsto_const_nhds, rfl,
      fun _ => rfl⟩
  · exact ⟨fun _ => -pt 2, _, (pt_ne_neg 2).symm, tendsto_const_nhds, rfl, fun _ => rfl⟩
  · exact ⟨fun n => nodeU_chart.symm (l' * κ n), nodeU_chart.symm (l' * κ₀),
      p1td_chi_symm_ne_pt2 (mul_ne_zero hl hk),
      (p1pq_continuous_chi_symm.tendsto _).comp (hκ.const_mul l'), rfl, fun _ => rfl⟩

lemma p1pq_oneT (l' κ : ℂ) (i i' : Fin 3) (y y' : S2) (h : p1pqZT l' κ i = Sum.inl y)
    (_ : p1pqZT l' κ i' = Sum.inl y') : i = i' := by
  exfalso
  fin_cases i <;> exact absurd h Sum.inr_ne_inl

variable (j : Fin nT)

/-- The parameter condition at a point of `T_j`. -/
lemma p1pq_lamT (q : (p1g2Psi D (.T j)).O) : P1TripLam (D.lT j) (D.κT j + p1propTl D j q) :=
  p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
    (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
    (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
    (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q

/-- **The object of a glued point of `T_j`** as a marked sphere. -/
lemma p1pq_read_T (q : (p1g2Psi D (.T j)).O) (ha0 : p1propTa D j q ≠ 0) :
    P1pqRead ((p1g2Psi D (.T j)).obj q).1
      (p1NMapSa p1NLoc (D.cT j) stdCutoff (p1propTa D j q)
        (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
          (p1nbIncl D.CT D.hle q.down.1.2)))
      (nodeSaMarkM (p1propTa D j q) (p1pqZT (D.lT j) (D.κT j + p1propTl D j q))
        fun _ => p1TripMarked_core (p1pq_lamT D j q) _) :=
  ⟨_, ((p1TripObjF_dom_ne (p1pq_lamT D j q) (D.hRT j) (p1tstX q) ha0).trans
    (p1TripDomSaF_eq_sph _ _ (p1pq_lamT D j q))),
    (p1TripObj_ne_dom_u (p1pq_lamT D j q) (D.hRT j) (p1tstX q) ha0).2⟩

/-- **The limits in the charts `T_j`.** -/
theorem p1pq_chart_T : P1pqChart D (.T j) := by
  -- the inclusion into `E_{u₀}`
  let J : (ntEuSc D.CT) 0 →L[ℝ] (p1NEuSc (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
      (p1nb_dense D.CT)) 0 :=
    LinearMap.mkContinuous
      { toFun := p1nbIncl D.CT D.hle
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 fun x => by
          rw [one_mul]; exact (p1nb_norm_incl D.CT D.hle x).le
  have hJ : ∀ x, J x = p1nbIncl D.CT D.hle x := fun _ => rfl
  have hmem : ∀ x : (p1g2Psi D (.T j)).O, ‖x.down.1.2‖ < D.rT j := fun x =>
    ((ntO_mem_iff D.CT isCutoff_stdCutoff).1
      ((p1tuO_mem_iff D.CT isCutoff_stdCutoff).1 x.down.2.1).2.1).2.2
  have hhalf : ∀ x : (p1g2Psi D (.T j)).O, ‖p1propTa D j x‖ < 1 / 2 := fun x =>
    p1to_half (p1tstX x)
  have key : ∀ (l : Ultrafilter ℕ) (p : ℕ → (p1g2Psi D (.T j)).O) (q : (p1g2Psi D (.T j)).O)
      (hp : ∀ n, p1propTa D j (p n) ≠ 0), Tendsto (fun n => p1propTa D j (p n)) l (𝓝 0) →
      Tendsto (fun n => p1propTl D j (p n)) l (𝓝 (p1propTl D j q)) →
      P1pqWk l (fun n => (p n).down.1.2) q.down.1.2 → p1propTa D j q = 0 →
      P1pqNod l (p1pqOneU stdCutoff (D.cT j) (fun n => p1propTa D j (p n))
          fun n => p1nbIncl D.CT D.hle (p n).down.1.2)
        (fun n => nodeSaMarkM (p1propTa D j (p n)) (p1pqZT (D.lT j) (D.κT j + p1propTl D j (p n)))
          fun i => p1TripMarked_core (p1pq_lamT D j (p n)) _)
        ((p1g2Psi D (.T j)).obj q).1 := by
    intro l p q hp ha hk hv hq
    have hd := p1TripObjF_dom_zero (p1pq_lamT D j q) (D.hRT j) (p1tstX q) hq
    have hu := (p1TripObj_zero_dom_u (p1pq_lamT D j q) (D.hRT j) (p1tstX q) hq).2
    exact p1pq_one_zero D.CT.hδ0 isCutoff_stdCutoff (D.hRT j) hp (fun n => hhalf (p n))
      (fun n => (p1nb_norm_incl D.CT D.hle _).trans_le (hmem (p n)).le) (p1pq_wk_comp hv J)
      ((p1nb_norm_incl D.CT D.hle _).trans_lt (hmem q))
      (fun n i => p1TripMarked_core (p1pq_lamT D j (p n)) _)
      ((p1TripMarked_adm_lam (p1pq_lamT D j q)).inj.comp p1TripLab.injective)
      (p1pq_markT l (hk.const_add _) (p1pq_lamT D j q)) ha (p1pq_oneT _ _)
      (hn := fun i => (p1TripMarked_adm_lam (p1pq_lamT D j q)).not_nodal _) hd hu
  constructor
  · intro l p q hp hpq hq
    have hq0 : p1propTa D j q = 0 := by
      by_contra h; exact hq h
    have h2 : Tendsto (fun n => p1propTa D j (p n)) l (𝓝 0) := by
      rw [← hq0]; exact ((p1prop_continuous_Ta D j).tendsto q).comp hpq
    have h3 : Tendsto (fun n => (p n).down.1.2) l (𝓝 q.down.1.2) :=
      ((continuous_snd.comp (p1prop_continuous_Tv D j)).tendsto q).comp hpq
    exact ⟨_, _, fun n => p1pq_read_T D j (p n) (hp n),
      key l p q hp h2 (((p1prop_continuous_Tl D j).tendsto q).comp hpq) (p1pq_wk_of_tendsto h3)
        hq0⟩
  · intro o ho
    have ho0 : p1propTa D j o = 0 := by
      by_contra h; exact ho h
    have hoΛ : D.κT j + p1propTl D j o ∈ D.ΛT j :=
      ((p1tuO_mem_iff D.CT isCutoff_stdCutoff).1 o.down.2.1).1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (D.hΛo j) _ hoΛ
    obtain ⟨r', hr1, hr2⟩ := exists_between (hmem o)
    refine ⟨{x | ‖p1propTa D j x‖ < 1 / 4 ∧ dist (p1propTl D j x) (p1propTl D j o) < ε / 2 ∧
      ‖x.down.1.2‖ < r'}, ?_, ⟨?_, ?_, hr1⟩, fun l p hpV hp => ?_⟩
    · exact (isOpen_lt (p1prop_continuous_Ta D j).norm continuous_const).inter
        ((isOpen_lt ((p1prop_continuous_Tl D j).dist continuous_const) continuous_const).inter
          (isOpen_lt (p1p15_continuous_NuT D j) continuous_const))
    · rw [ho0, norm_zero]; norm_num
    · rw [dist_self]; positivity
    refine ⟨p1pqOneU stdCutoff (D.cT j) (fun n => p1propTa D j (p n))
      (fun n => p1nbIncl D.CT D.hle (p n).down.1.2), _,
      fun n => p1pq_read_T D j (p n) (hp n), ?_⟩
    have hvr : ∀ n, ‖(p n).down.1.2‖ ≤ r' := fun n => le_of_lt (hpV n).2.2
    obtain ⟨a, haε, ha⟩ := p1pq_param_lim (l := l) (x := fun n => p1propTa D j (p n))
      (c := 0) (ε := 1 / 4) fun n => by rw [dist_zero_right]; exact (hpV n).1.le
    obtain ⟨k, hkε, hk⟩ := p1pq_param_lim (l := l) (x := fun n => p1propTl D j (p n))
      (c := p1propTl D j o) (ε := ε / 2) fun n => (hpV n).2.1.le
    have hkΛ : D.κT j + k ∈ D.ΛT j := hball (by
      rw [mem_ball, dist_add_left]; linarith)
    have hWL : P1pqWL l ((ntEuSc D.CT) 0) :=
      p1pq_WL_sub (p1pq_WL_blocks (l := l) D.CT.A D.CT.δ D.CT.h0 D.CT.hmono)
        ((blocks D.CT.A D.CT.δ D.CT.h0 D.CT.hmono).levelSub (ntEu D.CT) 0)
        ((blocks D.CT.A D.CT.δ D.CT.h0 D.CT.hmono).isClosed_levelSub
          (nt_isScSubspace_Eu D.CT).isClosed 0)
    obtain ⟨v, hv⟩ := hWL (fun n => (p n).down.1.2) r' hvr
    have hvn : ‖v‖ < D.rT j := (p1pq_weak_norm hvr hv).trans_lt hr2
    by_cases h0 : a = 0
    · rw [h0] at ha
      right
      let q : (p1g2Psi D (.T j)).O := ULift.up ⟨(((k, 0), v) :
        (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) 0),
        ⟨(p1tuO_mem_iff D.CT isCutoff_stdCutoff).2 ⟨hkΛ,
          (ntO_mem_iff D.CT isCutoff_stdCutoff).2
            ⟨by simpa using ntSpA1_pos D.CT, ntProj_zero D.CT isCutoff_stdCutoff _, hvn⟩,
          by simpa using saA1_pos (p1nb_glueCharts D.CT)⟩, by simpa using D.hρT j⟩⟩
      exact ⟨q, key l p q hp ha hk hv rfl⟩
    · left
      rw [dist_zero_right] at haε
      have hlam : P1TripLam (D.lT j) (D.κT j + k) := D.hΛT j hkΛ
      exact p1pq_one_ne D.CT.hδ0 isCutoff_stdCutoff (D.hRT j) hp (fun n => hhalf (p n))
        (fun n => (p1nb_norm_incl D.CT D.hle _).trans_le (hmem (p n)).le) (p1pq_wk_comp hv J)
        ((p1nb_norm_incl D.CT D.hle _).trans_lt hvn)
        (fun n i => p1TripMarked_core (p1pq_lamT D j (p n)) _)
        ((p1TripMarked_adm_lam hlam).inj.comp p1TripLab.injective)
        (fun i => p1TripMarked_core hlam _)
        (p1pq_markT l (hk.const_add _) hlam) h0 (by linarith) ha

end T

end GWMemoir
