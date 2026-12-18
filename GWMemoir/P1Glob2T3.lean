import GWMemoir.P1Glob2Trans

/-!
# Theorem 3.22 for the family `P1GData2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, read against
the 2021 book, Definition 19.4.1 (v1) and Proposition 19.4.7, for the family of charts
`P1GData2` (`GWMemoir.P1Glob2Data`) with its transition inputs `P1G2TransIn`
(`GWMemoir.P1Glob2Trans`).

As for `P1GData` (`GWMemoir.P1GlobT3`), Theorem 3.22 is the closure condition
`T4gClosedAt Ψ_i Ψ_{i'} U` for all pairs `i ≠ i'` near every point
(`t4g_theorem_3_22_iff_closed`), and it is reduced through the chart maps `τ_i : V_i → O_sm` to
the points off the overlaps `V_i` with the smooth chart.  The pairs of nodal charts kept apart by
the evaluation have no isomorphic objects (`p1g2_isEmpty_of_not_meet`); the other pairs of
distinct nodal charts are `P1gMeet2`:

* `(N_{s,j}, N_{s,j'})`, `j ≠ j'`;
* `(N_{s,j}, C_{s',j'})` and `(C_{s',j'}, N_{s,j})`, every `s'`;
* `(T_j, T_{j'})`, `j ≠ j'`; `(T_j, C_{s,j'})` and `(C_{s,j'}, T_j)`;
* `(C_{s,j}, C_{s',j'})`, `(s, j) ≠ (s', j')`.

## Main results

* `P1gMeet2`, **`p1g2_isEmpty_of_not_meet`**;
* `P1G2Proper` (`ends`, `smAt`, `nodal`); **`p1g2_closed`**;
* **`p1g2_theorem_3_22`**, **`p1g2_proper_of_theorem_3_22`**, **`p1g2_theorem_3_22_iff_proper`**,
  **`p1g2_t3_metrizable`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Pairs of nodal charts that may meet -/

section Meet

variable {nN nT nC : ℕ}

/-- **The pairs of distinct nodal charts not kept apart by the evaluation conditions of
`P1GData2`**: `(N_{s,j}, N_{s,j'})`, `j ≠ j'`; `(N_{s,j}, C_{s',j'})` and its reverse;
`(T_j, T_{j'})`, `j ≠ j'`; `(T_j, C_{s,j'})` and its reverse; `(C_{s,j}, C_{s',j'})`,
`(s, j) ≠ (s', j')`. -/
def P1gMeet2 : P1GIdx nN nT nC → P1GIdx nN nT nC → Prop
  | .N s j, .N s' j' => s = s' ∧ j ≠ j'
  | .N _ _, .C _ _ => True
  | .C _ _, .N _ _ => True
  | .T j, .T j' => j ≠ j'
  | .T _, .C _ _ => True
  | .C _ _, .T _ => True
  | .C s j, .C s' j' => ¬ (s = s' ∧ j = j')
  | _, _ => False

lemma p1g2_ne_sm_of_meet {i i' : P1GIdx nN nT nC} (h : P1gMeet2 i i') : i ≠ .sm ∧ i' ≠ .sm := by
  cases i <;> cases i' <;> simp_all [P1gMeet2]

/-- **Distinct nodal charts of the same kind, or a corner chart with any nodal chart, meet**
(`P1gMeet2` holds unless the pair is `(N_s, N_{s'})`, `s ≠ s'`, or `(N, T)`, `(T, N)`). -/
lemma p1g2_meet_of {i i' : P1GIdx nN nT nC} (hii : i ≠ i') (hi : i ≠ .sm) (hi' : i' ≠ .sm)
    (hNN : ∀ s j s' j', i = .N s j → i' = .N s' j' → s = s')
    (hNT : ∀ s j j', ¬ (i = .N s j ∧ i' = .T j') ∧ ¬ (i = .T j' ∧ i' = .N s j)) :
    P1gMeet2 i i' := by
  cases i with
  | sm => exact absurd rfl hi
  | N s j =>
    cases i' with
    | sm => exact absurd rfl hi'
    | N s' j' =>
      have e := hNN s j s' j' rfl rfl
      exact ⟨e, fun e' => hii (by rw [e, e'])⟩
    | T j' => exact absurd ⟨rfl, rfl⟩ (hNT s j j').1
    | C _ _ => trivial
  | T j =>
    cases i' with
    | sm => exact absurd rfl hi'
    | N s' j' => exact absurd ⟨rfl, rfl⟩ (hNT s' j' j).2
    | T j' => exact fun e => hii (by rw [e])
    | C _ _ => trivial
  | C s j =>
    cases i' with
    | sm => exact absurd rfl hi'
    | N _ _ => trivial
    | T _ => trivial
    | C s' j' => exact fun ⟨e, e'⟩ => hii (by rw [e, e'])

variable (D : P1GData2 nN nT nC)

/-- **Two distinct nodal charts that are not `P1gMeet2` have no isomorphic objects**
(`p1g2_isEmpty_NN`, `p1g2_isEmpty_NT`). -/
theorem p1g2_isEmpty_of_not_meet {i i' : P1GIdx nN nT nC} (hii : i ≠ i') (hi : i ≠ .sm)
    (hi' : i' ≠ .sm) (hm : ¬ P1gMeet2 i i') :
    ∀ z z', IsEmpty (StableMap.Iso ((p1g2Psi D i).obj z).1 ((p1g2Psi D i').obj z').1) := by
  cases i with
  | sm => exact absurd rfl hi
  | N s j =>
    cases i' with
    | sm => exact absurd rfl hi'
    | N s' j' =>
      have hss : s ≠ s' := fun e => hm ⟨e, fun e' => hii (by rw [e, e'])⟩
      exact p1g2_isEmpty_NN D hss j j'
    | T j' => exact p1g2_isEmpty_NT D s j j'
    | C s' j' => exact absurd trivial hm
  | T j =>
    cases i' with
    | sm => exact absurd rfl hi'
    | N s' j' => exact p1g2_isEmpty_symm D (p1g2_isEmpty_NT D s' j' j)
    | T j' => exact absurd (fun e => hii (by rw [e])) hm
    | C s' j' => exact absurd trivial hm
  | C s j =>
    cases i' with
    | sm => exact absurd rfl hi'
    | N s' j' => exact absurd trivial hm
    | T j' => exact absurd trivial hm
    | C s' j' => exact absurd (fun ⟨e, e'⟩ => hii (by rw [e, e'])) hm

end Meet

/-! ## 2. The closure condition for every pair -/

section Proper

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **Properness of the family at the points off the smooth overlaps** (`V_i = p1g2V D i`), as
`P1GProper` (`GWMemoir.P1GlobT3`) with the pairs `P1gMeet2`:

* `ends`: for every nodal chart `Ψ_i`, every point of `O_sm` has an open neighbourhood `U` with
  `T4gClosedAt Ψ_sm Ψ_i U`;
* `smAt`: every point of `O_i \ V_i` has an open neighbourhood `U` with `T4gClosedAt Ψ_i Ψ_sm U`;
* `nodal`: for `P1gMeet2 i i'`, every point of `O_i \ V_i` has an open neighbourhood `U` with
  `T4gClosedOff Ψ_i Ψ_{i'} V_{i'} U`.

`p1g2_theorem_3_22_iff_proper`: given the transition inputs, this is equivalent to Theorem
3.22. -/
structure P1G2Proper : Prop where
  ends : ∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
    o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U
  smAt : ∀ i, i ≠ .sm → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ∃ U : Set (p1g2Psi D i).O,
    IsOpen U ∧ o ∈ U ∧ T4gClosedAt (p1g2Psi D i) (p1g2Psi D .sm) U
  nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U

/-- **The closure condition for every pair of distinct charts**, from the transition inputs (the
chart maps into the smooth chart) and `P1G2Proper`. -/
theorem p1g2_closed (In : P1G2TransIn D) (P : P1G2Proper D) :
    ∀ i i', i ≠ i' → ∀ o : (p1g2Psi D i).O, ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D i) (p1g2Psi D i') U := by
  intro i i' hii o
  have hc := p1g2_chartTo D In
  by_cases hi : i = .sm
  · subst hi
    exact P.ends i' (Ne.symm hii) o
  by_cases hi' : i' = .sm
  · subst hi'
    obtain ⟨g, H⟩ := hc i hi
    by_cases ho : o ∈ p1g2V D i
    · obtain ⟨N, hNo, hoN, -, hN⟩ := H.exists_nbhd ho isOpen_univ (mem_univ _)
      exact ⟨_, H.continuousOn.isOpen_inter_preimage H.isOpen hNo, ⟨ho, hoN⟩,
        H.closedAt_of_closure hN⟩
    · exact P.smAt i hi o ho
  by_cases hm : P1gMeet2 i i'
  · obtain ⟨g, H⟩ := hc i hi
    obtain ⟨g', H'⟩ := hc i' hi'
    by_cases ho : o ∈ p1g2V D i
    · obtain ⟨U₀, hU₀, hoU₀, hE⟩ := P.ends i' hi' (p1nstTau (p1g2Psi D i) (p1g2Psi D .sm) o)
      obtain ⟨N, hNo, hoN, -, hN⟩ := H.exists_nbhd ho hU₀ hoU₀
      exact ⟨_, H.continuousOn.isOpen_inter_preimage H.isOpen (hNo.inter hU₀),
        ⟨ho, hoN, hoU₀⟩, t4g_closedAt_pair_of_mem H H' hN hE⟩
    · obtain ⟨U, hU, hoU, hS⟩ := P.smAt i hi o ho
      obtain ⟨U', hU', hoU', hN⟩ := P.nodal i i' hm o ho
      exact ⟨U ∩ U', hU.inter hU', ⟨hoU, hoU'⟩, t4g_closedAt_pair_of_off H' hS hN⟩
  · exact ⟨univ, isOpen_univ, mem_univ _,
      t4g_closedAt_of_isEmpty (p1g2_isEmpty_of_not_meet D hii hi hi' hm)⟩

/-- **Memoir Theorem 3.22 for the family `P1GData2`**, from the transition inputs and
`P1G2Proper`. -/
theorem p1g2_theorem_3_22 (In : P1G2TransIn D) (P : P1G2Proper D) :
    Theorem_3_22 (p1g2UC D) (p1g2TD D In) :=
  t4g_theorem_3_22_of_closed (p1g2_hG D) (p1g2_hL In) (p1g2_closed D In P) _

/-- **`P1G2Proper` from Theorem 3.22**: no condition beyond Theorem 3.22 is assumed. -/
theorem p1g2_proper_of_theorem_3_22 (In : P1G2TransIn D)
    (h : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) : P1G2Proper D := by
  have hcl := t4g_closed_of_theorem_3_22 (p1g2_hG D) (p1g2_hL In) _ h
  refine ⟨fun i _ o => hcl .sm i o, fun i _ o _ => hcl i .sm o, fun i i' _ o _ => ?_⟩
  obtain ⟨U, hU, hoU, hc⟩ := hcl i i' o
  exact ⟨U, hU, hoU, hc.off⟩

/-- **Theorem 3.22 for the family is `P1G2Proper`**, given the transition inputs. -/
theorem p1g2_theorem_3_22_iff_proper (In : P1G2TransIn D) :
    Theorem_3_22 (p1g2UC D) (p1g2TD D In) ↔ P1G2Proper D :=
  ⟨p1g2_proper_of_theorem_3_22 D In, p1g2_theorem_3_22 D In⟩

/-- **`Z` is `T₃` and metrizable**, from the transition inputs and `P1G2Proper`. -/
theorem p1g2_t3_metrizable (In : P1G2TransIn D) (P : P1G2Proper D) :
    @T3Space _ ((basicOf _ (p1g2TD D In)).natTop (p1g2_hasClassUniformizers D)) ∧
      @MetrizableSpace _ ((basicOf _ (p1g2TD D In)).natTop (p1g2_hasClassUniformizers D)) :=
  ⟨((p1g2_theorem_3_22_iff D In).2.1 (p1g2_theorem_3_22 D In P)),
    ((p1g2_theorem_3_22_iff D In).1.1 (p1g2_theorem_3_22 D In P))⟩

end Proper

end GWMemoir
