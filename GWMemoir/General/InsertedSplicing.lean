import GWMemoir.Splicing249Hat
import GWMemoir.P1NN34
import GWMemoir.NTParDom
import GWMemoir.P1NCBOp
import GWMemoir.SaUnifFam
import Polyfold.Chapter6.DegIndexLevelZero

/-!
# The product of commuting splicings which act on different parts of an sc-Banach space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, p. 68: the projections
`π^{x,y}_{a}` of the nodal pairs are implanted into the space of the sections; they commute, and
their product is `π_a`, `a ∈ (B_{1/2})^{#D}`.  This file contains the abstract part, which is the
same for the sections (Theorem 2.49) and for the `(0,1)`-forms (Theorem 2.50).

Let `S = (π, P, B_{1/2})` be an sc-smooth splicing with parameters in `ℂ`.  An `Insertion S B N`
consists of finitely many sc-operators `pair i : B → P` and `ins i : P → B`, each belonging to a
node `node i ∈ N`, such that

* `pair j ∘ ins i = 0` for `i ≠ j`;
* `pair i (ins i x) - x` is fixed by every `π_a`, `|a| < 1/2` (in the applications it is supported
  near the ends of the necks, where the gluing does not see it).

With `D_i(a) = ins i ∘ (π_a - 1) ∘ pair i` the implanted projections are `1 + ∑_{node i = n} D_i(a)`
and their product is `π_a = 1 + ∑_i D_i(a_{node i})`.

## Main results

* `Insertion.projAt_comm`, `Insertion.proj_eq_prod`: the projections of different nodes commute and
  `Insertion.proj` is their product, in any order.
* `Insertion.proj_proj`, `Insertion.proj_zero`, `Insertion.proj_eq_self_iff`.
* `Insertion.isScSmooth_proj`: `(a, v) ↦ π_a v` is sc-smooth on `(B_{1/2})^N ⊕ B`.
* `Insertion.splicing`: the sc-smooth splicing `(π, B, (B_{1/2})^N)`.
* `Insertion.restrict`: the splicing on an invariant sc-subspace of `B`, for `|a| < r ≤ 1/2`.
* `degIndex_retractPolyfold`, `boundary_retractPolyfold`: an sc-smooth retract in an sc-Banach
  space (without a partial quadrant), as an M-polyfold, has empty boundary.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. Insertions -/

/-- **An insertion of the splicing `S` into `B`** at the nodes `N`. -/
structure Insertion {P : ScBanach} (S : ScSplicing (ScBanach.const ℂ) P univ) (B : ScBanach)
    (N : Type) where
  /-- The index set: in the applications `node × coordinate`. -/
  ι : Type
  [fin : Fintype ι]
  node : ι → N
  pair : ι → ScOperator B P
  ins : ι → ScOperator P B
  ball : S.V = {a : ℂ | ‖a‖ < 1 / 2}
  proj_zero : ∀ x, S.proj (0 : ℂ) x = x
  pair_ins_ne : ∀ {i j}, i ≠ j → ∀ x, pair j 0 (ins i 0 x) = 0
  near : ∀ i (a : ℂ), ‖a‖ < 1 / 2 → ∀ x,
    S.proj a (pair i 0 (ins i 0 x) - x) = pair i 0 (ins i 0 x) - x

attribute [instance] Insertion.fin

namespace Insertion

variable {P : ScBanach} {S : ScSplicing (ScBanach.const ℂ) P univ} {B : ScBanach} {N : Type}
  (I : Insertion S B N)

include I in
lemma S_proj_proj {a : ℂ} (ha : ‖a‖ < 1 / 2) (x : P 0) : S.proj a (S.proj a x) = S.proj a x :=
  S.proj_proj (by rw [I.ball]; exact ha) x

/-- `D_i(a) = ins i ∘ (π_a - 1) ∘ pair i`. -/
def corr (i : I.ι) (a : ℂ) : B 0 →L[ℝ] B 0 :=
  (I.ins i 0).comp ((S.proj a - ContinuousLinearMap.id ℝ _).comp (I.pair i 0))

lemma corr_apply (i : I.ι) (a : ℂ) (v : B 0) :
    I.corr i a v = I.ins i 0 (S.proj a (I.pair i 0 v) - I.pair i 0 v) := rfl

lemma pair_corr_ne {i j : I.ι} (h : i ≠ j) (a : ℂ) (v : B 0) :
    I.pair j 0 (I.corr i a v) = 0 := I.pair_ins_ne h _

/-- `D_i(a) D_j(b) = 0` for `i ≠ j`. -/
theorem corr_corr_ne {i j : I.ι} (h : i ≠ j) (a b : ℂ) (v : B 0) :
    I.corr i a (I.corr j b v) = 0 := by
  rw [corr_apply, I.pair_corr_ne h.symm, map_zero, sub_zero, map_zero]

/-- `(π_a - 1)(pair_i D_i(a) v) = -(π_a - 1)(pair_i v)`. -/
lemma proj_pair_corr (i : I.ι) {a : ℂ} (ha : ‖a‖ < 1 / 2) (v : B 0) :
    S.proj a (I.pair i 0 v + I.pair i 0 (I.corr i a v)) =
      I.pair i 0 v + I.pair i 0 (I.corr i a v) := by
  set x := S.proj a (I.pair i 0 v) - I.pair i 0 v with hx
  have h1 := I.near i a ha x
  have h2 : I.pair i 0 (I.corr i a v) = (I.pair i 0 (I.ins i 0 x) - x) + x := by
    rw [sub_add_cancel]; rfl
  have h3 : I.pair i 0 v + ((I.pair i 0 (I.ins i 0 x) - x) + x) =
      (I.pair i 0 (I.ins i 0 x) - x) + S.proj a (I.pair i 0 v) := by rw [hx]; abel
  rw [h2, h3, map_add, h1, I.S_proj_proj ha]

/-- `D_i(a) v = 0` when `π_a` fixes `pair_i v`. -/
lemma corr_eq_zero {i : I.ι} {a : ℂ} {v : B 0} (h : S.proj a (I.pair i 0 v) = I.pair i 0 v) :
    I.corr i a v = 0 := by rw [corr_apply, h, sub_self, map_zero]

lemma corr_zero (i : I.ι) (v : B 0) : I.corr i 0 v = 0 := I.corr_eq_zero (I.proj_zero _)

/-- `D_i(a) D_i(a) = -D_i(a)`. -/
theorem corr_corr_self (i : I.ι) {a : ℂ} (ha : ‖a‖ < 1 / 2) (v : B 0) :
    I.corr i a (I.corr i a v) = -I.corr i a v := by
  have h := I.corr_eq_zero (v := v + I.corr i a v) (i := i) (a := a)
    (by rw [map_add]; exact I.proj_pair_corr i ha v)
  rw [map_add] at h
  exact (neg_eq_of_add_eq_zero_right h).symm

/-! ## 2. The projections -/

open Classical in
/-- **The projection implanted at the node `n`**. -/
def projAt (n : N) (a : ℂ) : B 0 →L[ℝ] B 0 :=
  ContinuousLinearMap.id ℝ _ + ∑ i with I.node i = n, I.corr i a

/-- **The projection `π_a`**, `a : N → ℂ`. -/
def proj (a : N → ℂ) : B 0 →L[ℝ] B 0 :=
  ContinuousLinearMap.id ℝ _ + ∑ i, I.corr i (a (I.node i))

lemma proj_apply (a : N → ℂ) (v : B 0) :
    I.proj a v = v + ∑ i, I.corr i (a (I.node i)) v := by
  simp only [proj, add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply]

open Classical in
lemma projAt_apply (n : N) (a : ℂ) (v : B 0) :
    I.projAt n a v = v + ∑ i with I.node i = n, I.corr i a v := by
  simp only [projAt, add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply]

open Classical in
/-- The composition of the projections of the nodes of a finite set and one further node. -/
lemma projAt_partial (a : N → ℂ) (s : Finset N) {n : N} (hn : n ∉ s) (v : B 0) :
    I.projAt n (a n) (v + ∑ i with I.node i ∈ s, I.corr i (a (I.node i)) v) =
      v + ∑ i with I.node i ∈ insert n s, I.corr i (a (I.node i)) v := by
  have h1 : ∀ i, I.node i = n →
      I.corr i (a n) (v + ∑ j with I.node j ∈ s, I.corr j (a (I.node j)) v) =
        I.corr i (a n) v := fun i hi => by
    rw [map_add, map_sum, Finset.sum_eq_zero, add_zero]
    intro j hj
    refine I.corr_corr_ne ?_ _ _ v
    rintro rfl
    exact hn (hi ▸ (Finset.mem_filter.1 hj).2)
  rw [projAt_apply, Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_filter.1 hi).2, add_assoc]
  congr 1
  have h2 : (Finset.univ.filter fun i => I.node i ∈ insert n s) =
      (Finset.univ.filter fun i => I.node i ∈ s) ∪ Finset.univ.filter fun i => I.node i = n := by
    ext i; simp [or_comm]
  have h3 : Disjoint (Finset.univ.filter fun i => I.node i ∈ s)
      (Finset.univ.filter fun i => I.node i = n) := by
    rw [Finset.disjoint_filter]; rintro i - hi rfl; exact hn hi
  rw [h2, Finset.sum_union h3]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- **The projections of two nodes commute.** -/
theorem projAt_comm {n n' : N} (h : n ≠ n') (a b : ℂ) (v : B 0) :
    I.projAt n a (I.projAt n' b v) = I.projAt n' b (I.projAt n a v) := by
  classical
  have key : ∀ {n n' : N}, n ≠ n' → ∀ (a b : ℂ), I.projAt n a (I.projAt n' b v) =
      v + (∑ i with I.node i = n', I.corr i b v + ∑ i with I.node i = n, I.corr i a v) := by
    intro n n' h a b
    have := I.projAt_partial (fun k => if k = n then a else b) {n'} (n := n) (by simpa using h) v
    simp only [if_true] at this
    have e1 : ∑ i with I.node i ∈ ({n'} : Finset N),
        I.corr i (if I.node i = n then a else b) v = ∑ i with I.node i = n', I.corr i b v := by
      refine Finset.sum_congr (by ext i; simp) fun i hi => ?_
      rw [if_neg (by rw [(Finset.mem_filter.1 hi).2]; exact h.symm)]
    rw [e1, ← projAt_apply] at this
    rw [this]
    congr 1
    have h2 : (Finset.univ.filter fun i => I.node i ∈ insert n ({n'} : Finset N)) =
        (Finset.univ.filter fun i => I.node i = n') ∪
          Finset.univ.filter fun i => I.node i = n := by
      ext i; simp [or_comm]
    rw [h2, Finset.sum_union (by
      rw [Finset.disjoint_filter]; rintro i - hi hi'; exact h (hi'.symm.trans hi))]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
      (Finset.sum_congr rfl fun i hi => ?_)
    · rw [if_neg (by rw [(Finset.mem_filter.1 hi).2]; exact h.symm)]
    · rw [if_pos (Finset.mem_filter.1 hi).2]
  rw [key h, key h.symm, add_comm (∑ i with I.node i = n', _)]

/-- **`π_a` is the product of the projections of the nodes, in any order.** -/
theorem proj_eq_prod (a : N → ℂ) (l : List N) (hl : l.Nodup) (hall : ∀ n, n ∈ l) (v : B 0) :
    I.proj a v = l.foldr (fun n w => I.projAt n (a n) w) v := by
  classical
  have key : ∀ l : List N, l.Nodup → l.foldr (fun n w => I.projAt n (a n) w) v =
      v + ∑ i with I.node i ∈ l.toFinset, I.corr i (a (I.node i)) v := by
    intro l hl
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, ih hl.2, List.toFinset_cons]
      exact I.projAt_partial a _ (by simpa using hl.1) v
  rw [key l hl, proj_apply]
  congr 1
  exact (Finset.sum_congr (by ext i; simp [hall]) fun _ _ => rfl).symm

/-- The pair of `π_a v` at `i`. -/
lemma pair_proj (a : N → ℂ) (v : B 0) (i : I.ι) :
    I.pair i 0 (I.proj a v) = I.pair i 0 v + I.pair i 0 (I.corr i (a (I.node i)) v) := by
  rw [proj_apply, map_add, map_sum, Finset.sum_eq_single i (fun j _ h => I.pair_corr_ne h _ v)
    fun h => absurd (Finset.mem_univ _) h]

/-- `π_a v = v` when every pair of `v` is fixed. -/
theorem proj_of_fixed {a : N → ℂ} {v : B 0}
    (h : ∀ i, S.proj (a (I.node i)) (I.pair i 0 v) = I.pair i 0 v) : I.proj a v = v := by
  rw [proj_apply, Finset.sum_eq_zero fun i _ => I.corr_eq_zero (h i), add_zero]

/-- `π_0 = 1`. -/
theorem proj_zero' (v : B 0) : I.proj 0 v = v := I.proj_of_fixed fun _ => I.proj_zero _

/-- The pairs of `π_a v` are fixed. -/
theorem fixed_proj {a : N → ℂ} (ha : ∀ n, ‖a n‖ < 1 / 2) (v : B 0) (i : I.ι) :
    S.proj (a (I.node i)) (I.pair i 0 (I.proj a v)) = I.pair i 0 (I.proj a v) := by
  rw [pair_proj]; exact I.proj_pair_corr i (ha _) v

/-- **`π_a ∘ π_a = π_a`.** -/
theorem proj_proj {a : N → ℂ} (ha : ∀ n, ‖a n‖ < 1 / 2) (v : B 0) :
    I.proj a (I.proj a v) = I.proj a v := I.proj_of_fixed (I.fixed_proj ha v)

/-- **The fibre of the splicing core over `a`**: `π_a v = v` exactly when, at each node with
`a_n ≠ 0`, the pairs of `v` are fixed by `π_{a_n}`.  There is no condition at the nodes with
`a_n = 0`. -/
theorem proj_eq_self_iff {a : N → ℂ} (ha : ∀ n, ‖a n‖ < 1 / 2) (v : B 0) :
    I.proj a v = v ↔ ∀ i, a (I.node i) ≠ 0 →
      S.proj (a (I.node i)) (I.pair i 0 v) = I.pair i 0 v := by
  constructor
  · intro h i _
    have := I.fixed_proj ha v i
    rwa [h] at this
  · intro h
    refine I.proj_of_fixed fun i => ?_
    by_cases h0 : a (I.node i) = 0
    · rw [h0]; exact I.proj_zero _
    · exact h i h0

/-! ## 3. The sc-smooth splicing -/

variable [Fintype N]

/-- The coordinate `(a, v) ↦ a_n` as an sc-operator. -/
def coordOp (B : ScBanach) (n : N) : ScOperator (parDom (N → ℂ) B) (ScBanach.const ℂ) where
  lvl _ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N => ℂ) n).comp
    (ContinuousLinearMap.fst ℝ _ _)
  incl_comm _ _ := rfl

/-- The parameters `{|a_n| < r for all n}`. -/
def paramBall (N : Type) [Fintype N] (r : ℝ) : Set ((ScBanach.const (N → ℂ)) 0) := {a | ‖a‖ < r}

lemma paramBall_relOpen (r : ℝ) :
    IsRelOpenInQuadrant (ScBanach.const (N → ℂ)) univ (paramBall N r) :=
  ⟨isPartialQuadrant_univ _, paramBall N r, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩

lemma paramBall_prod (r : ℝ) (B : ScBanach) :
    (paramBall N r) ×ˢ (univ : Set (B 0)) = parU (N → ℂ) B r := by
  ext p; simp [paramBall, parU]

lemma coord_lt {a : N → ℂ} {r : ℝ} (h : ‖a‖ < r) (n : N) : ‖a n‖ < r :=
  lt_of_le_of_lt (norm_le_pi_norm a n) h

/-- **`(a, v) ↦ π_a v` is sc-smooth** on `(B_{1/2})^N ⊕ B`. -/
theorem isScSmooth_proj :
    IsScSmooth (parU (N → ℂ) B (1 / 2)) fun p : (parDom (N → ℂ) B) 0 => I.proj p.1 p.2 := by
  have hU : IsScDomain (parDom (N → ℂ) B) (parU (N → ℂ) B (1 / 2)) := isScDomain_parU
  have hV : IsScDomain ((ScBanach.const ℂ).prod P) (S.V ×ˢ univ) := S.relOpen_prod.isScDomain
  have hk : ∀ i, IsScSmooth (parU (N → ℂ) B (1 / 2)) fun p : (parDom (N → ℂ) B) 0 =>
      I.ins i 0 (S.proj ((p.1 : N → ℂ) (I.node i)) (I.pair i 0 p.2) - I.pair i 0 p.2) := by
    intro i
    have hP : IsScSmooth (parU (N → ℂ) B (1 / 2))
        fun p : (parDom (N → ℂ) B) 0 => I.pair i 0 p.2 :=
      ((I.pair i).comp ((ScBanach.const (N → ℂ)).prodSndOp B)).isScSmooth hU
    have hfst := (coordOp B (I.node i)).isScSmooth hU
    have hpi := S.isScSmooth.comp hU hV (hfst.scPair hU hP) fun p hp =>
      ⟨by rw [I.ball]; exact coord_lt (show ‖p.1‖ < 1 / 2 from hp) (I.node i), mem_univ _⟩
    exact ((I.ins i).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _)
      (hpi.sub hU hP) (mapsTo_univ _ _)
  have hid : IsScSmooth (parU (N → ℂ) B (1 / 2)) fun p : (parDom (N → ℂ) B) 0 => p.2 :=
    ((ScBanach.const (N → ℂ)).prodSndOp B).isScSmooth hU
  refine (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun i _ => hk i)).congr hU
    fun p _ => ?_
  rw [proj_apply]; rfl

/-- **The splicing `(π, B, (B_{1/2})^N)`.** -/
def splicing : ScSplicing (ScBanach.const (N → ℂ)) B univ where
  V := paramBall N (1 / 2)
  proj := I.proj
  relOpen := paramBall_relOpen _
  idem a ha := ContinuousLinearMap.ext fun v => I.proj_proj (coord_lt ha) v
  isScSmooth := by rw [paramBall_prod]; exact I.isScSmooth_proj

/-! ## 4. Restriction to an invariant sc-subspace -/

section Restrict

variable {A : Submodule ℝ (B 0)} (hA : B.IsScSubspace A) {r : ℝ} (hr : r ≤ 1 / 2)
  (hinv : ∀ a : N → ℂ, ‖a‖ < r → ∀ v ∈ A, I.proj a v ∈ A)

open Classical in
/-- `π_a` on the invariant subspace `A` for `|a| < r` (and the identity for the other `a`). -/
def projOn (hinv : ∀ a : N → ℂ, ‖a‖ < r → ∀ v ∈ A, I.proj a v ∈ A) (a : N → ℂ) :
    (B.ofSubspace hA) 0 →L[ℝ] (B.ofSubspace hA) 0 :=
  if h : ‖a‖ < r then
    ((I.proj a).comp (p1ncbIncl hA 0)).codRestrict (B.levelSub A 0) fun x =>
      B.mem_levelSub.2 (hinv a h x.1 (B.mem_levelSub.1 x.2))
  else ContinuousLinearMap.id ℝ _

lemma projOn_val {a : N → ℂ} (h : ‖a‖ < r) (v : (B.ofSubspace hA) 0) :
    (I.projOn hA hinv a v).1 = I.proj a v.1 := by
  have e : I.projOn hA hinv a = ((I.proj a).comp (p1ncbIncl hA 0)).codRestrict (B.levelSub A 0)
      fun x => B.mem_levelSub.2 (hinv a h x.1 (B.mem_levelSub.1 x.2)) := dif_pos h
  exact congrArg (fun T : (B.ofSubspace hA) 0 →L[ℝ] (B.ofSubspace hA) 0 => (T v).1) e

lemma projOn_projOn {a : N → ℂ} (h : ‖a‖ < r) (hr : r ≤ 1 / 2) (v : (B.ofSubspace hA) 0) :
    I.projOn hA hinv a (I.projOn hA hinv a v) = I.projOn hA hinv a v := by
  apply Subtype.ext
  have e1 := projOn_val I hA hinv h (I.projOn hA hinv a v)
  have e2 := projOn_val I hA hinv h v
  exact e1.trans ((congrArg (I.proj a) e2).trans
    ((I.proj_proj (coord_lt (lt_of_lt_of_le h hr)) v.1).trans e2.symm))

lemma projOn_eq_self_iff {a : N → ℂ} (h : ‖a‖ < r) (v : (B.ofSubspace hA) 0) :
    I.projOn hA hinv a v = v ↔ I.proj a v.1 = v.1 := by
  have e := projOn_val I hA hinv h v
  constructor
  · intro hv; exact e.symm.trans (congrArg Subtype.val hv)
  · intro hv; exact Subtype.ext (e.trans hv)

/-- The inclusion `(a, v) ↦ (a, v)` of the parameters and the subspace. -/
def paramIncl : ScOperator (parDom (N → ℂ) (B.ofSubspace hA)) (parDom (N → ℂ) B) :=
  (ScOperator.id _).prodMap (p1ncbIncl hA)

include hr in
theorem isScSmooth_projOn :
    IsScSmooth (parU (N → ℂ) (B.ofSubspace hA) r)
      fun p : (parDom (N → ℂ) (B.ofSubspace hA)) 0 => I.projOn hA hinv p.1 p.2 := by
  have hU : IsScDomain (parDom (N → ℂ) (B.ofSubspace hA)) (parU (N → ℂ) (B.ofSubspace hA) r) :=
    isScDomain_parU
  have hm : MapsTo ((paramIncl (N := N) hA) 0) (parU (N → ℂ) (B.ofSubspace hA) r)
      (parU (N → ℂ) B (1 / 2)) := fun p hp => lt_of_lt_of_le (show ‖p.1‖ < r from hp) hr
  have h1 := I.isScSmooth_proj.comp hU isScDomain_parU ((paramIncl hA).isScSmooth hU) hm
  refine (isScSmooth_scCod hA isOpen_parU h1 fun p hp => hinv p.1 hp p.2.1 p.2.2).congr hU
    fun p hp => Subtype.ext ?_
  have e1 := scCod_val hA (f := (fun p : (parDom (N → ℂ) B) 0 => I.proj p.1 p.2) ∘
    ⇑((paramIncl hA).lvl 0)) (x := p) (hinv p.1 hp p.2.1 p.2.2)
  exact e1.trans (projOn_val I hA hinv hp p.2).symm

/-- **The splicing on an invariant sc-subspace.** -/
def restrict : ScSplicing (ScBanach.const (N → ℂ)) (B.ofSubspace hA) univ where
  V := paramBall N r
  proj := I.projOn hA hinv
  relOpen := paramBall_relOpen _
  idem a ha := ContinuousLinearMap.ext fun v => I.projOn_projOn hA hinv ha hr v
  isScSmooth := by rw [paramBall_prod]; exact I.isScSmooth_projOn hA hr hinv

lemma mem_restrict_core {p : ((ScBanach.const (N → ℂ)).prod (B.ofSubspace hA)) 0} :
    p ∈ (I.restrict hA hr hinv).core ↔ ‖p.1‖ < r ∧ I.proj p.1 p.2.1 = p.2.1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (I.projOn_eq_self_iff hA hinv h1 p.2).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (I.projOn_eq_self_iff hA hinv h1 p.2).2 h2⟩

end Restrict

end Insertion

/-! ## 5. Ineffective parameters and open subsets of a splicing core -/

section Core

variable {W E V : ScBanach}

/-- **The splicing core with an ineffective parameter `v`** (memoir p. 68):
`K = {(a, v, η) | a ∈ B, π_a η = η}`; here `(a, v)` is the parameter. -/
def _root_.GWMemoir.ScSplicing.withParam (S : ScSplicing W E univ) (V : ScBanach) :
    ScSplicing (W.prod V) E univ where
  V := S.V ×ˢ univ
  proj p := S.proj p.1
  relOpen := by
    have := S.relOpen.prod_univ V
    rwa [univ_prod_univ] at this
  idem p hp := S.idem p.1 hp.1
  isScSmooth := by
    have hU : IsScDomain ((W.prod V).prod E) ((S.V ×ˢ univ) ×ˢ univ) := by
      have := (S.relOpen.prod_univ V).prod_univ E
      exact this.isScDomain
    have h1 := (((W.prodFstOp V).comp ((W.prod V).prodFstOp E)).isScSmooth hU).scPair hU
      (((W.prod V).prodSndOp E).isScSmooth hU)
    exact S.isScSmooth.comp hU S.relOpen_prod.isScDomain h1 fun p hp => ⟨hp.1.1, mem_univ _⟩

/-- **An open subset of the splicing core is an sc-smooth retract.** -/
theorem _root_.GWMemoir.ScSplicing.isScRetract_core_inter (S : ScSplicing W E univ)
    {U : Set ((W.prod E) 0)}
    (hU : IsOpen U) : IsScRetract (W.prod E) univ (S.core ∩ U) := by
  have h := proposition_2_3_1_one S.isScRetract_core hU
  rwa [univ_prod_univ] at h

/-- The M-polyfold of a retract `O` of an sc-Banach space, with one chart. -/
abbrev retractPolyfold {O : Set (E 0)} (hO : IsScRetract E univ O) (o₀ : O) :
    MPolyfold (ULift.{1} O) := saUPolyR hO o₀

/-- **The degeneracy index of the M-polyfold of a retract vanishes**, since no partial quadrant
enters. -/
theorem degIndex_retractPolyfold {O : Set (E 0)} (hO : IsScRetract E univ O) (o₀ : O)
    (x : ULift.{1} O) : (retractPolyfold hO o₀).degIndex x = 0 := by
  have hc : (retractPolyfold hO o₀).IsChart (saURetractChart hO o₀) :=
    (retractPolyfold hO o₀).isChart_of_mem (mem_singleton _)
  exact Nat.le_zero.1 (((retractPolyfold hO o₀).degIndex_le hc (mem_univ x)).trans
    (le_of_eq (Polyfold.degIndex_univ _ _)))

/-- **The boundary is empty.** -/
theorem boundary_retractPolyfold {O : Set (E 0)} (hO : IsScRetract E univ O) (o₀ : O) :
    (retractPolyfold hO o₀).boundary = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    have := degIndex_retractPolyfold hO o₀ x
    exact absurd this (Nat.pos_iff_ne_zero.1 hx)

end Core

end GWMemoir.General
