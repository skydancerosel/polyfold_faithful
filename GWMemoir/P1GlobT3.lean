import GWMemoir.P1GlobT3Gen
import GWMemoir.P1GlobFinal

/-!
# Theorem 3.22 for the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 and Theorem 1.12
(p. 9), read against the 2021 book, Definition 19.4.1 (v1) and Proposition 19.4.7, for the family
of charts `P1GData` (`GWMemoir.P1GlobData`) with its transition inputs `P1GTransIn`
(`GWMemoir.P1GlobTrans`).

By `GWMemoir.P1GlobT3Gen`, Theorem 3.22 for the family is the closure condition
`T4gClosedAt Ψ_i Ψ_{i'} U` for all pairs `i ≠ i'` near every point (`t4g_theorem_3_22_iff_closed`).
Here it is reduced, through the chart maps `τ_i : V_i → O_sm` of the nodal charts into the
smooth chart (`p1g_chartTo`, `V_i = p1gV D i` the points whose objects are isomorphic to objects
of `Ψ_sm`), to statements at the points off these overlaps:

* pairs of nodal charts kept apart by the separation conditions of `P1GData` have no isomorphic
  objects (`p1g_isEmpty_of_not_meet`, from `p1crs_N_N2_isEmpty`, `p1crs_N_T_isEmpty`,
  `p1crs_N_C_isEmpty`, `p1crs_C_C_isEmpty`); the other pairs are `P1gMeet`;
* at a point `o ∈ V_i` the condition for `(Ψ_i, Ψ_sm)` holds on `V_i ∩ τ_i⁻¹ N` with
  `cl N ⊆ τ_i(V_i)`, and for `(Ψ_i, Ψ_{i'})` it follows from the condition for `(Ψ_sm, Ψ_{i'})`
  (`t4g_closedAt_pair_of_mem`);
* at a point `o ∉ V_i` the condition for `(Ψ_i, Ψ_{i'})` at targets in `V_{i'}` follows from the
  condition for `(Ψ_i, Ψ_sm)` (`t4g_closedAt_pair_of_off`).

What is left is `P1GProper D`:

* `ends`: for every nodal chart `Ψ_i`, every point of `O_sm` has a neighbourhood `U` such that
  the points of `O_i` whose objects are isomorphic to objects `Ψ_sm(U)` accumulate only at points
  of `V_i` (in the torus case this was the end of the cross-ratio, `T4gEnd`);
* `smAt`: at every point of `O_i \ V_i` the closure condition for `(Ψ_i, Ψ_sm)`;
* `nodal`: for the pairs `P1gMeet i i'`, at every point of `O_i \ V_i`, the closure condition for
  `(Ψ_i, Ψ_{i'})` at the targets in `O_{i'} \ V_{i'}`.

## Main results

* `P1gMeet`, **`p1g_isEmpty_of_not_meet`**;
* `P1GProper`; **`p1g_closed`**: the closure condition for every pair;
* **`p1g_theorem_3_22`**: Theorem 3.22 for the family from `P1GTransIn` and `P1GProper`;
  **`p1g_proper_of_theorem_3_22`**, **`p1g_theorem_3_22_iff_proper`**: `P1GProper` is equivalent
  to Theorem 3.22 (no condition beyond Theorem 3.22 is assumed); **`p1g_t3_metrizable`**: `Z` is
  `T₃` and metrizable;
* **`memoir_theorem_1_12_p1_of_proper`**: Theorem 1.12 for the polyfold from the charts with
  `P1GProper` in place of Theorem 3.22;
* witnesses: **`p1g_proper_nil`** (`P1GProper` for every family with the smooth chart alone),
  **`p1g_theorem_3_22_nil`**, **`p1g_exists_data_proper`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. Pairs of nodal charts that may meet -/

section Meet

variable {nN nT nC : ℕ}

/-- **The pairs of nodal charts not kept apart by the separation conditions of `P1GData`**:
`(N_{s,j}, N_{s,j'})`, `j ≠ j'`; `(N_{s,j}, C_{p1NMain s, j'})` and its reverse;
`(T_j, T_{j'})`, `j ≠ j'`; `(T_j, C_{s,j'})` and its reverse; `(C_{s,j}, C_{s,j'})`, `j ≠ j'`. -/
def P1gMeet : P1GIdx nN nT nC → P1GIdx nN nT nC → Prop
  | .N s j, .N s' j' => s = s' ∧ j ≠ j'
  | .N s _, .C s' _ => p1NMain s = s'
  | .C s _, .N s' _ => p1NMain s' = s
  | .T j, .T j' => j ≠ j'
  | .T _, .C _ _ => True
  | .C _ _, .T _ => True
  | .C s j, .C s' j' => s = s' ∧ j ≠ j'
  | _, _ => False

variable (D : P1GData nN nT nC)

/-- `(N_{s,j}, N_{s',j'})`, `s ≠ s'`: no isomorphic objects (`P1crsFarV`). -/
theorem p1g_isEmpty_NN {s s' : Fin 3} (hss : s ≠ s') (j j' : Fin nN)
    (z : (p1gPsi D (.N s j)).O) (z' : (p1gPsi D (.N s' j')).O) :
    IsEmpty (StableMap.Iso ((p1gPsi D (.N s j)).obj z).1 ((p1gPsi D (.N s' j')).obj z').1) :=
  p1crs_N_N2_isEmpty (hA := D.hA) (δ := D.CT.δ) (h0 := D.CT.h0) (hmono := D.CT.hmono)
    (hD := D.hDN) (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff)
    (hβ' := isCutoff_stdCutoff) (h := D.hRN s j) (h' := D.hRN s' j') (hF := D.hFNN s s' j j' hss)
    (h1 := D.h1) (hS := D.hSN s j) (hS' := D.hSN s' j') hss z z'

/-- `(N_{s,j}, T_{j'})`: no isomorphic objects (`P1crsFarV`, `P1crsGhostFar`). -/
theorem p1g_isEmpty_NT (s : Fin 3) (j : Fin nN) (j' : Fin nT)
    (z : (p1gPsi D (.N s j)).O) (z' : (p1gPsi D (.T j')).O) :
    IsEmpty (StableMap.Iso ((p1gPsi D (.N s j)).obj z).1 ((p1gPsi D (.T j')).obj z').1) :=
  p1crs_N_T_isEmpty (C := D.CT) (hle := D.hle) (hβ' := isCutoff_stdCutoff) (hΛ := D.hΛT j')
    (hΛK := D.hΛK j') (hR' := D.hRT j') (hS' := D.hST j') (hE := D.hE) (hT1 := D.hT1)
    (hΛo := D.hΛo j') (hκ := D.hκT j') (hρ := D.hρT j') (hA := D.hA) (hD := D.hDN) (hG := D.hG)
    (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff) (h1 := D.h1) (s := s)
    (h := D.hRN s j) (hS := D.hSN s j) (hF := D.hFNT s j j') z z'

/-- `(N_{s,j}, C_{s',j'})`, `s' ≠ p1NMain s`: no isomorphic objects (`P1crsFarV`). -/
theorem p1g_isEmpty_NC {s s' : Fin 3} (hm : p1NMain s ≠ s') (j : Fin nN) (j' : Fin nC)
    (z : (p1gPsi D (.N s j)).O) (z' : (p1gPsi D (.C s' j')).O) :
    IsEmpty (StableMap.Iso ((p1gPsi D (.N s j)).obj z).1 ((p1gPsi D (.C s' j')).obj z').1) :=
  p1crs_N_C_isEmpty (C := D.CC) (hβ' := isCutoff_stdCutoff) (hR := D.hRC s' j')
    (hDC := D.hDC s' j') (hA := D.hA) (hD := D.hDN) (hG := D.hG) (hσ := D.hσ)
    (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff) (s := s) (h := D.hRN s j)
    (hF := D.hFNC s j s' j' hm) (hC1 := D.hC1) (hL := D.hL) (h1 := D.h1) (hS := D.hSN s j) hm z z'

/-- `(C_{s,j}, C_{s',j'})`, `s ≠ s'`: no isomorphic objects (`P1crsFar`). -/
theorem p1g_isEmpty_CC {s s' : Fin 3} (hss : s ≠ s') (j j' : Fin nC)
    (z : (p1gPsi D (.C s j)).O) (z' : (p1gPsi D (.C s' j')).O) :
    IsEmpty (StableMap.Iso ((p1gPsi D (.C s j)).obj z).1 ((p1gPsi D (.C s' j')).obj z').1) :=
  p1crs_C_C_isEmpty (C := D.CC) (h1 := D.hC1) (hL := D.hL) (hR := D.hRC s j)
    (hR' := D.hRC s' j') (hD := D.hDC s j) (hD' := D.hDC s' j') (hβ := isCutoff_stdCutoff)
    (hβ' := isCutoff_stdCutoff) (hF := D.hFCC s s' j j' hss) hss z z'

lemma p1g_isEmpty_symm {i i' : P1GIdx nN nT nC}
    (h : ∀ z z', IsEmpty (StableMap.Iso ((p1gPsi D i).obj z).1 ((p1gPsi D i').obj z').1)) :
    ∀ z z', IsEmpty (StableMap.Iso ((p1gPsi D i').obj z).1 ((p1gPsi D i).obj z').1) :=
  fun z z' => ⟨fun f => (h z' z).false f.symm⟩

/-- **Two distinct nodal charts that are not `P1gMeet` have no isomorphic objects.** -/
theorem p1g_isEmpty_of_not_meet {i i' : P1GIdx nN nT nC} (hii : i ≠ i') (hi : i ≠ .sm)
    (hi' : i' ≠ .sm) (hm : ¬ P1gMeet i i') :
    ∀ z z', IsEmpty (StableMap.Iso ((p1gPsi D i).obj z).1 ((p1gPsi D i').obj z').1) := by
  cases i with
  | sm => exact absurd rfl hi
  | N s j =>
    cases i' with
    | sm => exact absurd rfl hi'
    | N s' j' =>
      have hss : s ≠ s' := fun e => hm ⟨e, fun e' => hii (by rw [e, e'])⟩
      exact p1g_isEmpty_NN D hss j j'
    | T j' => exact p1g_isEmpty_NT D s j j'
    | C s' j' => exact p1g_isEmpty_NC D hm j j'
  | T j =>
    cases i' with
    | sm => exact absurd rfl hi'
    | N s' j' => exact p1g_isEmpty_symm D (p1g_isEmpty_NT D s' j' j)
    | T j' => exact absurd (fun e => hii (by rw [e])) hm
    | C s' j' => exact absurd trivial hm
  | C s j =>
    cases i' with
    | sm => exact absurd rfl hi'
    | N s' j' => exact p1g_isEmpty_symm D (p1g_isEmpty_NC D hm j' j)
    | T j' => exact absurd trivial hm
    | C s' j' =>
      have hss : s ≠ s' := fun e => hm ⟨e, fun e' => hii (by rw [e, e'])⟩
      exact p1g_isEmpty_CC D hss j j'

end Meet

/-! ## 2. The closure condition for every pair -/

section Proper

variable {nN nT nC : ℕ} (D : P1GData nN nT nC)

/-- **Properness of the family at the points off the smooth overlaps** (with `V_i = p1gV D i`,
the points of `O_i` whose objects are isomorphic to objects of `Ψ_sm`):

* `ends`: for every nodal chart `Ψ_i`, every point of `O_sm` has an open neighbourhood `U` with
  `T4gClosedAt Ψ_sm Ψ_i U`: the points of `O_i` isomorphic to points of `U` accumulate only in
  `V_i`;
* `smAt`: every point of `O_i \ V_i` has an open neighbourhood `U` with `T4gClosedAt Ψ_i Ψ_sm U`;
* `nodal`: for `P1gMeet i i'`, every point of `O_i \ V_i` has an open neighbourhood `U` with
  `T4gClosedOff Ψ_i Ψ_{i'} V_{i'} U` (the closure condition at the targets in `O_{i'} \ V_{i'}`).

`p1g_theorem_3_22_iff_proper`: given the transition inputs, this is equivalent to Theorem 3.22. -/
structure P1GProper : Prop where
  ends : ∀ i, i ≠ .sm → ∀ o : (p1gPsi D .sm).O, ∃ U : Set (p1gPsi D .sm).O, IsOpen U ∧ o ∈ U ∧
    T4gClosedAt (p1gPsi D .sm) (p1gPsi D i) U
  smAt : ∀ i, i ≠ .sm → ∀ o : (p1gPsi D i).O, o ∉ p1gV D i → ∃ U : Set (p1gPsi D i).O,
    IsOpen U ∧ o ∈ U ∧ T4gClosedAt (p1gPsi D i) (p1gPsi D .sm) U
  nodal : ∀ i i', P1gMeet i i' → ∀ o : (p1gPsi D i).O, o ∉ p1gV D i →
    ∃ U : Set (p1gPsi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1gPsi D i) (p1gPsi D i') (p1gV D i') U

lemma p1g_ne_sm_of_meet {i i' : P1GIdx nN nT nC} (h : P1gMeet i i') : i ≠ .sm ∧ i' ≠ .sm := by
  cases i <;> cases i' <;> simp_all [P1gMeet]

/-- **The closure condition for every pair of distinct charts**, from the transition inputs (the
chart maps into the smooth chart) and `P1GProper`. -/
theorem p1g_closed (In : P1GTransIn D) (P : P1GProper D) :
    ∀ i i', i ≠ i' → ∀ o : (p1gPsi D i).O, ∃ U : Set (p1gPsi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1gPsi D i) (p1gPsi D i') U := by
  intro i i' hii o
  have hc := p1g_chartTo D In
  by_cases hi : i = .sm
  · subst hi
    exact P.ends i' (Ne.symm hii) o
  by_cases hi' : i' = .sm
  · subst hi'
    obtain ⟨g, H⟩ := hc i hi
    by_cases ho : o ∈ p1gV D i
    · obtain ⟨N, hNo, hoN, -, hN⟩ := H.exists_nbhd ho isOpen_univ (mem_univ _)
      exact ⟨_, H.continuousOn.isOpen_inter_preimage H.isOpen hNo, ⟨ho, hoN⟩,
        H.closedAt_of_closure hN⟩
    · exact P.smAt i hi o ho
  by_cases hm : P1gMeet i i'
  · obtain ⟨g, H⟩ := hc i hi
    obtain ⟨g', H'⟩ := hc i' hi'
    by_cases ho : o ∈ p1gV D i
    · obtain ⟨U₀, hU₀, hoU₀, hE⟩ := P.ends i' hi' (p1nstTau (p1gPsi D i) (p1gPsi D .sm) o)
      obtain ⟨N, hNo, hoN, -, hN⟩ := H.exists_nbhd ho hU₀ hoU₀
      exact ⟨_, H.continuousOn.isOpen_inter_preimage H.isOpen (hNo.inter hU₀),
        ⟨ho, hoN, hoU₀⟩, t4g_closedAt_pair_of_mem H H' hN hE⟩
    · obtain ⟨U, hU, hoU, hS⟩ := P.smAt i hi o ho
      obtain ⟨U', hU', hoU', hN⟩ := P.nodal i i' hm o ho
      exact ⟨U ∩ U', hU.inter hU', ⟨hoU, hoU'⟩, t4g_closedAt_pair_of_off H' hS hN⟩
  · exact ⟨univ, isOpen_univ, mem_univ _,
      t4g_closedAt_of_isEmpty (p1g_isEmpty_of_not_meet D hii hi hi' hm)⟩

/-- **Memoir Theorem 3.22 for the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`**, from the transition inputs and
`P1GProper`. -/
theorem p1g_theorem_3_22 (In : P1GTransIn D) (P : P1GProper D) :
    Theorem_3_22 (p1gUC D) (p1gTD D In) :=
  t4g_theorem_3_22_of_closed (p1g_hG D) (p1g_hL In) (p1g_closed D In P) _

/-- **`P1GProper` from Theorem 3.22**: no condition beyond Theorem 3.22 is assumed. -/
theorem p1g_proper_of_theorem_3_22 (In : P1GTransIn D)
    (h : Theorem_3_22 (p1gUC D) (p1gTD D In)) : P1GProper D := by
  have hcl := t4g_closed_of_theorem_3_22 (p1g_hG D) (p1g_hL In) _ h
  refine ⟨fun i _ o => hcl .sm i o, fun i _ o _ => hcl i .sm o, fun i i' _ o _ => ?_⟩
  obtain ⟨U, hU, hoU, hc⟩ := hcl i i' o
  exact ⟨U, hU, hoU, hc.off⟩

/-- **Theorem 3.22 for the family is `P1GProper`**, given the transition inputs. -/
theorem p1g_theorem_3_22_iff_proper (In : P1GTransIn D) :
    Theorem_3_22 (p1gUC D) (p1gTD D In) ↔ P1GProper D :=
  ⟨p1g_proper_of_theorem_3_22 D In, p1g_theorem_3_22 D In⟩

/-- **`Z` is `T₃` and metrizable**, from the transition inputs and `P1GProper`. -/
theorem p1g_t3_metrizable (In : P1GTransIn D) (P : P1GProper D) :
    @T3Space _ ((basicOf _ (p1gTD D In)).natTop (p1g_hasClassUniformizers D)) ∧
      @MetrizableSpace _ ((basicOf _ (p1gTD D In)).natTop (p1g_hasClassUniformizers D)) :=
  ⟨((p1g_theorem_3_22_iff D In).2.1 (p1g_theorem_3_22 D In P)),
    ((p1g_theorem_3_22_iff D In).1.1 (p1g_theorem_3_22 D In P))⟩

end Proper

/-! ## 3. Theorem 1.12 with `P1GProper` -/

section Final

variable {nN nT nC : ℕ} (D : P1GData nN nT nC) (In : P1GTransIn D) (P : P1GProper D)
variable {k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
  {V : (p1gGCT D In (p1g_theorem_3_22 D In P)).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (p1gSZ D In (p1g_theorem_3_22 D In P))}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel omS2 3 k δ (p1gCat D)}
  {ιV : FibreRepresentation omS2 3 k δ L V.toBanachFunctor jStd k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold built from the family of charts `D` with the transition inputs `In`, with Theorem
3.22 from `P1GProper` (`p1g_theorem_3_22`): the conclusion of
`memoir_theorem_1_12_p1_of_transitions` under its other hypotheses. -/
theorem memoir_theorem_1_12_p1_of_proper (τD : P1DiscData)
    (h : CRProps Fb h339 ιV hd c)
    (hcs : GromovCompactness (p1gTF D) (p1gLF D) Fb h339 ιV hd c h)
    (o : OrientationRep (dbarSection (p1gTF D) (p1gLF D) Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1gTF D) (p1gLF D) Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (hev : Evaluation_ScSmooth E2 S2 (p1g_hasClassUniformizers D) (p1g_theorem_3_13 D In)
      t4g_csClosed t4g_pointFinite (p1g_theorem_3_22 D In P) (p1g_theorem_1_6_sc D _) L)
    (htr : IsTransversal (A := (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A)
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A))
    (hgp : IsInGeneralPosition (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A))
    (obj : (Fin 3 → E2) → (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A.Obj)
    (ha : P1SmFamily (p1gTF D) (p1gLF D) Fb h339 L ιV hd c hev obj)
    (hb : P1SolCover (p1gTF D) (p1gLF D) Fb h339 L ιV hd c obj)
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg
      h o obj) :
    (gwBundle (p1gTF D) (p1gLF D) Fb h339 c).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1gTF D) (p1gLF D) Fb h339 c).polyfold.boundary = ∅ ∧
    P1Value h o (gwEv hev c) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_of_transitions D In (p1g_theorem_3_22 D In P) τD h hcs o ho hidx hev htr
    hgp obj ha hb hcar

end Final

/-! ## 4. Witnesses -/

section Witness

/-- **`P1GProper` holds for every family with the smooth chart alone.** -/
theorem p1g_proper_nil (D : P1GData 0 0 0) : P1GProper D where
  ends i hi _ := by
    cases i with
    | sm => exact absurd rfl hi
    | N _ j => exact j.elim0
    | T j => exact j.elim0
    | C _ j => exact j.elim0
  smAt i hi _ _ := by
    cases i with
    | sm => exact absurd rfl hi
    | N _ j => exact j.elim0
    | T j => exact j.elim0
    | C _ j => exact j.elim0
  nodal i _ hm _ _ := by
    cases i with
    | sm => exact absurd rfl (p1g_ne_sm_of_meet hm).1
    | N _ j => exact j.elim0
    | T j => exact j.elim0
    | C _ j => exact j.elim0

/-- **Theorem 3.22 holds for every family with the smooth chart alone**, for its transition
inputs. -/
theorem p1g_theorem_3_22_nil (D : P1GData 0 0 0) (In : P1GTransIn D) :
    Theorem_3_22 (p1gUC D) (p1gTD D In) :=
  p1g_theorem_3_22 D In (p1g_proper_nil D)

/-- **The data of `memoir_theorem_1_12_p1_of_proper` up to the bundle exist**: a family of charts
with its transition inputs and `P1GProper`, hence with Theorem 3.22. -/
theorem p1g_exists_data_proper :
    ∃ (D : P1GData 0 0 0) (In : P1GTransIn D), P1GProper D ∧
      Theorem_3_22 (p1gUC D) (p1gTD D In) :=
  let ⟨D⟩ := p1gData_nil
  ⟨D, p1g_transIn_nil D, p1g_proper_nil D, p1g_theorem_3_22_nil D _⟩

end Witness

end GWMemoir
