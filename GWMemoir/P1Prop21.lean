import GWMemoir.P1Prop20

/-!
# The uniqueness of limits of marked maps of `S²` with bubbles

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (properness of
the chart family at nodal points).  Let `U_n : S² → S²` be maps with marked points `w_n`.  A limit
along an ultrafilter `l` is described by finitely many components `v`, with coordinates
`c_{v,n}` (holomorphic automorphisms of `S²`), nodes `N_v` and maps `u_v`: `U_n(y_n) → u_v(z)`
if `c_{v,n}(y_n) → z ∉ N_v`, and `U_n(y_n)` tends to a value at a node if `c_{v,n}(y_n)` tends
to a node for every `v` (`P1pqTree`).  Three shapes occur for `Z̄_{0,3}(ℙ¹, [ℙ¹])`:

* one component with three distinct marked points (`P1pqT0`);
* two components with a node at `e₂` on both, the second with at least two marked points
  (`P1pqT1`);
* a chain of three components, one marked point on the second and two on the third (`P1pqT2`).

If `U_n = U'_n ∘ χ_n` with `χ_n` holomorphic automorphisms matching the marked points, then the
limits have the same shape and are isomorphic.

## Main results

* `P1pqTree`, `P1pqTree.match`: a component with nonconstant map converges in the coordinates of
  some component of the other limit, or its map is constant;
* **`p1pq_T1_T0`**, **`p1pq_T2_T0`**, **`p1pq_T1_T2`** (with `p1pq_rev`): different shapes do not
  occur;
* **`p1pq_T1_T1`**, **`p1pq_T2_T2`**: the isomorphisms of the limits for equal shapes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.flexible false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Limits with several components -/

/-- **A limit with components** `V` of a sequence of marked maps `(U_n, w_n)` along `l`: the
coordinates `c`, the nodes `N`, the maps `u`, the values `F` at the nodes, the limits `lim` of the
marked points, and a principal component `A`. -/
structure P1pqTree (l : Ultrafilter ℕ) (V : Type) (U : ℕ → S2 → S2) (w : ℕ → Fin 3 → S2) where
  c : V → ℕ → HolAutS2
  N : V → Finset S2
  F : Finset S2
  u : V → S2 → S2
  cont : ∀ v, Continuous (u v)
  conv : ∀ v (y : ℕ → S2) (z : S2), Tendsto (fun n => (c v n).φ (y n)) l (𝓝 z) → z ∉ N v →
    Tendsto (fun n => U n (y n)) l (𝓝 (u v z))
  neck : ∀ y : ℕ → S2, (∀ v, ∃ z ∈ N v, Tendsto (fun n => (c v n).φ (y n)) l (𝓝 z)) →
    ∃ f ∈ F, Tendsto (fun n => U n (y n)) l (𝓝 f)
  lim : V → Fin 3 → S2
  marks : ∀ v i, Tendsto (fun n => (c v n).φ (w n i)) l (𝓝 (lim v i))
  A : V
  nd : V → S2
  sep : ∀ v, v ≠ A → ∀ (y : ℕ → S2) (z : S2), Tendsto (fun n => (c A n).φ (y n)) l (𝓝 z) →
    z ∉ N A → Tendsto (fun n => (c v n).φ (y n)) l (𝓝 (nd v))

variable {l : Ultrafilter ℕ}

/-- **The transition of coordinates converges**: `c(y_n) → z` implies `c'(χ_n y_n) → φ(z)`. -/
def P1pqRel (l : Ultrafilter ℕ) (χ c c' : ℕ → HolAutS2) (φ : HolAutS2) : Prop :=
  ∀ (y : ℕ → S2) (z : S2), Tendsto (fun n => (c n).φ (y n)) l (𝓝 z) →
    Tendsto (fun n => (c' n).φ ((χ n).φ (y n))) l (𝓝 (φ.φ z))

/-- The transition `c' ∘ χ ∘ c⁻¹`. -/
def p1pqTr (χ c c' : ℕ → HolAutS2) (n : ℕ) : HolAutS2 :=
  p1MAutComp (p1MAutComp (c n).symm (χ n)) (c' n)

lemma p1pqTr_apply (χ c c' : ℕ → HolAutS2) (n : ℕ) (y : S2) :
    (p1pqTr χ c c' n).φ ((c n).φ y) = (c' n).φ ((χ n).φ y) := by
  change (c' n).φ ((χ n).φ ((c n).ψ ((c n).φ y))) = _
  rw [(c n).left]

lemma P1pqCv.rel {χ c c' : ℕ → HolAutS2} {φ : HolAutS2} (h : P1pqCv l (p1pqTr χ c c') φ) :
    P1pqRel l χ c c' φ := fun y z hy =>
  (h _ z hy).congr fun n => p1pqTr_apply χ c c' n (y n)

/-- The transition of the inverse sequence. -/
lemma P1pqRel.symm {χ c c' : ℕ → HolAutS2} {φ : HolAutS2} (h : P1pqRel l χ c c' φ) :
    P1pqRel l (fun n => (χ n).symm) c' c φ.symm := by
  intro y z hy
  obtain ⟨z', hz'⟩ := p1pq_lim l fun n => (c n).φ ((χ n).ψ (y n))
  have h1 := h _ _ hz'
  simp only [HolAutS2.right] at h1
  have e : φ.φ z' = z := tendsto_nhds_unique h1 hy
  change Tendsto (fun n => (c n).φ ((χ n).ψ (y n))) l (𝓝 (φ.ψ z))
  rw [← e, φ.left]; exact hz'

/-- **Three sequences with distinct limits in both coordinates give a convergent transition.** -/
lemma p1pq_rel_three {χ c c' : ℕ → HolAutS2} {x : ℕ → Fin 3 → S2} {a b : Fin 3 → S2}
    (ha : Injective a) (hb : Injective b)
    (hx : ∀ i, Tendsto (fun n => (c n).φ (x n i)) l (𝓝 (a i)))
    (hy : ∀ i, Tendsto (fun n => (c' n).φ ((χ n).φ (x n i))) l (𝓝 (b i))) :
    ∃ φ, P1pqRel l χ c c' φ ∧ ∀ i, φ.φ (a i) = b i := by
  obtain ⟨φ, h1, h2⟩ := p1pq_cv_three (Φ := p1pqTr χ c c') ha hb hx
    (fun i => (hy i).congr fun n => (p1pqTr_apply χ c c' n (x n i)).symm)
  exact ⟨φ, h1.rel, h2⟩

namespace P1pqTree

variable {V V' : Type} {U U' : ℕ → S2 → S2} {w w' : ℕ → Fin 3 → S2} {χ : ℕ → HolAutS2}

/-- A generic sequence on a component. -/
lemma exists_seq (P : P1pqTree l V U w) (v : V) (z : S2) :
    ∃ y : ℕ → S2, Tendsto (fun n => (P.c v n).φ (y n)) l (𝓝 z) :=
  ⟨fun n => (P.c v n).ψ z, by simp only [HolAutS2.right]; exact tendsto_const_nhds⟩

/-- A continuous map with values in a finite set off a finite set is constant. -/
lemma _root_.GWMemoir.p1pq_const_of_finite {f : S2 → S2} (hf : Continuous f) (s : Finset S2)
    {T : Set S2} (hT : T.Finite) (h : ∀ z ∉ s, f z ∈ T) (z z' : S2) : f z = f z' := by
  have : Nontrivial S2 := ⟨⟨pt 0, pt 2, pt0_ne_pt2⟩⟩
  have hd : Dense ((s : Set S2)ᶜ) := by
    have := (dense_univ (X := S2)).sdiff_finset s
    rwa [← compl_eq_univ_sdiff] at this
  have hsub : ((s : Set S2)ᶜ) ⊆ f ⁻¹' T := fun z hz => h z fun hz' => hz hz'
  have hall : ∀ z, f z ∈ T := fun z => closure_minimal hsub (hT.isClosed.preimage hf) (hd z)
  have hc : IsPreconnected (range f) := isPreconnected_range hf
  have hsf : (range f).Finite := hT.subset (by rintro _ ⟨z, rfl⟩; exact hall z)
  exact hsf.countable.isTotallyDisconnected _ Subset.rfl hc
    (mem_range_self z) (mem_range_self z')

/-- **A component converges in the coordinates of some component of the other limit, or its map
is constant.** -/
theorem exists_rel [Finite V'] (P : P1pqTree l V U w) (Q : P1pqTree l V' U' w')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (v : V) (hne : ∃ z z', P.u v z ≠ P.u v z') :
    ∃ v' φ, P1pqRel l χ (P.c v) (Q.c v') φ := by
  by_contra hcon
  push Not at hcon
  have hd : ∀ v', ∃ a b, P1pqDg l (p1pqTr χ (P.c v) (Q.c v')) a b := fun v' =>
    (p1pq_dich l _).resolve_left fun ⟨φ, h⟩ => hcon v' φ h.rel
  choose a b hab using hd
  obtain ⟨z, z', hzz⟩ := hne
  classical
  have := Fintype.ofFinite V'
  refine hzz (p1pq_const_of_finite (P.cont v) (P.N v ∪ Finset.univ.image a)
    (T := (Q.F : Set S2) ∪ range fun v' => Q.u v' (b v'))
    ((Finset.finite_toSet _).union (finite_range _)) (fun x hx => ?_) z z')
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at hx
  obtain ⟨y, hy⟩ := P.exists_seq v x
  have h1 := P.conv v y x hy hx.1
  have h2 : ∀ v', Tendsto (fun n => (Q.c v' n).φ ((χ n).φ (y n))) l (𝓝 (b v')) := fun v' =>
    (hab v' _ x hy fun e => hx.2 v' e.symm).congr fun n => p1pqTr_apply χ _ _ n (y n)
  simp only [hU] at h1
  by_cases hN : ∀ v', b v' ∈ Q.N v'
  · obtain ⟨f, hf, h3⟩ := Q.neck _ fun v' => ⟨b v', hN v', h2 v'⟩
    left
    rw [tendsto_nhds_unique h1 h3]; exact hf
  · push Not at hN
    obtain ⟨v', hv'⟩ := hN
    right
    exact ⟨v', (tendsto_nhds_unique h1 (Q.conv v' _ _ (h2 v') hv')).symm⟩

/-- **The maps correspond under a convergent transition.** -/
theorem u_eq (P : P1pqTree l V U w) (Q : P1pqTree l V' U' w')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) {v : V} {v' : V'} {φ : HolAutS2}
    (h : P1pqRel l χ (P.c v) (Q.c v') φ) (z : S2) : P.u v z = Q.u v' (φ.φ z) := by
  classical
  have hev : ∀ z ∉ P.N v ∪ (Q.N v').image φ.ψ, P.u v z = Q.u v' (φ.φ z) := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hz
    obtain ⟨y, hy⟩ := P.exists_seq v z
    have h1 := P.conv v y z hy hz.1
    simp only [hU] at h1
    exact tendsto_nhds_unique h1 (Q.conv v' _ _ (h y z hy)
      fun hm => hz.2 _ hm (φ.left z))
  have : Nontrivial S2 := ⟨⟨pt 0, pt 2, pt0_ne_pt2⟩⟩
  have hd := (dense_univ (X := S2)).sdiff_finset (P.N v ∪ (Q.N v').image φ.ψ)
  exact congrFun (Continuous.ext_on hd (P.cont v) ((Q.cont v').comp φ.smooth_φ.continuous)
    fun z hz => hev z fun h => hz.2 h) z

/-- The marked points correspond under a convergent transition. -/
theorem lim_eq (P : P1pqTree l V U w) (Q : P1pqTree l V' U' w')
    (hw : ∀ n i, (χ n).φ (w n i) = w' n i) {v : V} {v' : V'} {φ : HolAutS2}
    (h : P1pqRel l χ (P.c v) (Q.c v') φ) (i : Fin 3) : φ.φ (P.lim v i) = Q.lim v' i := by
  have h1 := h _ _ (P.marks v i)
  simp only [hw] at h1
  exact tendsto_nhds_unique h1 (Q.marks v' i)

/-- **The node towards the principal component is a node**: if the component `v ≠ A` of `P`
converges to `v'` of `Q`, then the image of its node `nd v` is a node of `v'`, or the map on `A`
is constant. -/
theorem nd_mem (P : P1pqTree l V U w) (Q : P1pqTree l V' U' w')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (hne : ∃ z z', P.u P.A z ≠ P.u P.A z')
    {v : V} (hv : v ≠ P.A) {v' : V'} {φ : HolAutS2}
    (h : P1pqRel l χ (P.c v) (Q.c v') φ) : φ.φ (P.nd v) ∈ Q.N v' := by
  by_contra hn
  obtain ⟨z, z', hzz⟩ := hne
  have key : ∀ x ∉ P.N P.A, P.u P.A x = Q.u v' (φ.φ (P.nd v)) := by
    intro x hx
    obtain ⟨y, hy⟩ := P.exists_seq P.A x
    have h1 := P.conv _ y x hy hx
    simp only [hU] at h1
    exact tendsto_nhds_unique h1 (Q.conv v' _ _ (h y _ (P.sep v hv y x hy hx)) hn)
  exact hzz ((p1pq_const_of (P.cont _) _ key z).trans (p1pq_const_of (P.cont _) _ key z').symm)

/-- A generic sequence on the principal component of `P` which is generic on that of `Q`, for a
convergent transition between the principal components. -/
theorem exists_generic (P : P1pqTree l V U w) (Q : P1pqTree l V' U' w') {φ : HolAutS2}
    (h : P1pqRel l χ (P.c P.A) (Q.c Q.A) φ) :
    ∃ y : ℕ → S2, (∀ v, v ≠ P.A → Tendsto (fun n => (P.c v n).φ (y n)) l (𝓝 (P.nd v))) ∧
      ∀ v', v' ≠ Q.A → Tendsto (fun n => (Q.c v' n).φ ((χ n).φ (y n))) l (𝓝 (Q.nd v')) := by
  classical
  obtain ⟨z, hz⟩ := p1pq_exists_notMem (P.N P.A ∪ (Q.N Q.A).image φ.ψ)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hz
  obtain ⟨y, hy⟩ := P.exists_seq P.A z
  exact ⟨y, fun v hv => P.sep v hv y z hy hz.1, fun v' hv' =>
    Q.sep v' hv' _ _ (h y z hy) fun hm => hz.2 _ hm (φ.left z)⟩

/-- **A component of `Q` converging both from the principal component and from another component
of `P` does not exist.** -/
theorem not_two (P : P1pqTree l V U w) {c : ℕ → HolAutS2} {v : V} (hv : v ≠ P.A)
    {φ ψ : HolAutS2} (h : P1pqRel l χ (P.c P.A) c φ) (h' : P1pqRel l χ (P.c v) c ψ) : False := by
  obtain ⟨z, hz⟩ := p1pq_exists_notMem (P.N P.A)
  classical
  obtain ⟨z', hz'⟩ := p1pq_exists_notMem (P.N P.A ∪ {z})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hz'
  obtain ⟨y, hy⟩ := P.exists_seq P.A z
  obtain ⟨y', hy'⟩ := P.exists_seq P.A z'
  have e := tendsto_nhds_unique (h y z hy) (h' y _ (P.sep v hv y z hy hz))
  have e' := tendsto_nhds_unique (h y' z' hy') (h' y' _ (P.sep v hv y' z' hy' hz'.1))
  exact hz'.2 (p1prop_aut_injective φ (e'.trans e.symm))

end P1pqTree

/-! ## 2. The three shapes -/

/-- **One component** with three distinct marked points. -/
structure P1pqT0 (l : Ultrafilter ℕ) (U : ℕ → S2 → S2) (w : ℕ → Fin 3 → S2) where
  P : P1pqTree l Unit U w
  inj : Injective (P.lim ())

/-- **Two components**, indexed by `Bool`, with a node at `e₂` on both; at least two marked points
are on the second. -/
structure P1pqT1 (l : Ultrafilter ℕ) (U : ℕ → S2 → S2) (w : ℕ → Fin 3 → S2) where
  P : P1pqTree l Bool U w
  hA : P.A = false
  hN : ∀ v, P.N v = {pt 2}
  hnd : P.nd true = pt 2
  inj : Injective (P.lim true)
  side : ∀ i, (P.lim false i = pt 2 ∧ P.lim true i ≠ pt 2) ∨
    (P.lim false i ≠ pt 2 ∧ P.lim true i = pt 2)
  ne : ∃ z z', P.u false z ≠ P.u false z'

/-- **A chain of three components** `0, 1, 2`: the nodes are `e₂` on `0` and `2`, and `nA, nC` on
`1`; the marked point `s` is on `1` and the two others are on `2`. -/
structure P1pqT2 (l : Ultrafilter ℕ) (U : ℕ → S2 → S2) (w : ℕ → Fin 3 → S2) where
  P : P1pqTree l (Fin 3) U w
  nC : S2
  s : Fin 3
  hA : P.A = 0
  hN0 : P.N 0 = {pt 2}
  hN1 : P.N 1 = {P.nd 1, nC}
  hN2 : P.N 2 = {pt 2}
  hnd2 : P.nd 2 = pt 2
  hAC : P.nd 1 ≠ nC
  lim0 : ∀ i, P.lim 0 i = pt 2
  lim1s : P.lim 1 s ≠ P.nd 1 ∧ P.lim 1 s ≠ nC
  lim1 : ∀ i, i ≠ s → P.lim 1 i = nC
  lim2s : P.lim 2 s = pt 2
  inj : Injective (P.lim 2)
  ne : ∃ z z', P.u 0 z ≠ P.u 0 z'

section Shapes

variable {U U' : ℕ → S2 → S2} {w w' : ℕ → Fin 3 → S2} {χ : ℕ → HolAutS2}

/-- A marked point of the second component. -/
lemma P1pqT1.exists_true (P : P1pqT1 l U w) (s : Fin 3) : ∃ i, i ≠ s ∧ P.P.lim true i ≠ pt 2 := by
  have h : ∀ i j, i ≠ j → P.P.lim true i = pt 2 → P.P.lim true j ≠ pt 2 :=
    fun i j hij hi hj => hij (P.inj (hi.trans hj.symm))
  obtain ⟨i, j, hi, hj, hij⟩ : ∃ i j : Fin 3, i ≠ s ∧ j ≠ s ∧ i ≠ j := by
    fin_cases s
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  by_cases h1 : P.P.lim true i = pt 2
  · exact ⟨j, hj, h i j hij h1⟩
  · exact ⟨i, hi, h1⟩

lemma P1pqT1.lim_false (P : P1pqT1 l U w) {i : Fin 3} (h : P.P.lim true i ≠ pt 2) :
    P.P.lim false i = pt 2 := by
  rcases P.side i with h1 | h1
  · exact h1.1
  · exact absurd h1.2 h

lemma P1pqT1.lim_false_ne (P : P1pqT1 l U w) {i : Fin 3} (h : P.P.lim true i = pt 2) :
    P.P.lim false i ≠ pt 2 := by
  rcases P.side i with h1 | h1
  · exact absurd h h1.2
  · exact h1.1

/-- **A limit with two components is not a limit with one.** -/
theorem p1pq_T1_T0 (P : P1pqT1 l U w) (Q : P1pqT0 l U' w')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (hw : ∀ n i, (χ n).φ (w n i) = w' n i) : False := by
  obtain ⟨⟨⟩, φ, h⟩ := P.P.exists_rel Q.P hU false P.ne
  obtain ⟨i, -, hi⟩ := P.exists_true 0
  obtain ⟨j, hj, hj'⟩ := P.exists_true i
  have e := P.P.lim_eq Q.P hw h i
  have e' := P.P.lim_eq Q.P hw h j
  rw [P.lim_false hi] at e
  rw [P.lim_false hj'] at e'
  exact hj (Q.inj (e'.symm.trans e))

/-- **A limit with three components is not a limit with one.** -/
theorem p1pq_T2_T0 (P : P1pqT2 l U w) (Q : P1pqT0 l U' w')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (hw : ∀ n i, (χ n).φ (w n i) = w' n i) : False := by
  obtain ⟨⟨⟩, φ, h⟩ := P.P.exists_rel Q.P hU 0 P.ne
  have e := P.P.lim_eq Q.P hw h 0
  have e' := P.P.lim_eq Q.P hw h 1
  rw [P.lim0] at e e'
  exact absurd (Q.inj (e.symm.trans e')) (by decide)

/-- **A limit with two components is not a limit with three.** -/
theorem p1pq_T1_T2 (P : P1pqT1 l U w) (Q : P1pqT2 l U' w')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (hw : ∀ n i, (χ n).φ (w n i) = w' n i) : False := by
  have hAne : (true : Bool) ≠ P.P.A := by rw [P.hA]; decide
  -- the ghost component
  obtain ⟨γ, hγ, hγm⟩ := p1pq_rel_three (χ := χ) P.inj Q.inj (P.P.marks true)
    (fun i => by simp only [hw]; exact Q.P.marks 2 i)
  have hγ2 : γ.φ (pt 2) = pt 2 := by
    have := P.P.nd_mem Q.P hU (by rw [P.hA]; exact P.ne) hAne hγ
    rwa [P.hnd, Q.hN2, Finset.mem_singleton] at this
  -- the point `s`
  have hs : P.P.lim true Q.s = pt 2 := by
    refine p1prop_aut_injective γ ?_
    rw [hγm, hγ2, Q.lim2s]
  have hsf := P.lim_false_ne hs
  obtain ⟨t, hts, ht⟩ := P.exists_true Q.s
  have htf := P.lim_false ht
  obtain ⟨v', φ, h⟩ := P.P.exists_rel Q.P hU false P.ne
  have es := P.P.lim_eq Q.P hw h Q.s
  have et := P.P.lim_eq Q.P hw h t
  rw [htf] at et
  fin_cases v'
  · simp only [Fin.zero_eta, Fin.isValue, Q.lim0] at es et
    exact hsf (p1prop_aut_injective φ (es.trans et.symm))
  · -- the principal component of `Q`
    simp only [Fin.mk_one, Fin.isValue] at es et h
    rw [Q.lim1 t hts] at et
    have hγ' := hγ.symm
    have h' := h.symm
    have hU' : ∀ n y, U' n y = U n (((χ n).symm).φ y) := fun n y => by
      rw [hU]; exact congrArg _ ((χ n).right y).symm
    have h1 : (1 : Fin 3) ≠ Q.P.A := by rw [Q.hA]; decide
    have := Q.P.nd_mem P.P hU' (by rw [Q.hA]; exact Q.ne) h1 h'
    rw [P.hN, Finset.mem_singleton] at this
    have e : Q.P.nd 1 = φ.φ (pt 2) := by rw [← this]; exact (φ.right _).symm
    exact Q.hAC (e.trans et)
  · simp only [Fin.reduceFinMk, Fin.isValue] at h
    exact P.P.not_two hAne (by rw [P.hA]; exact h) hγ

/-- **Two limits with two components are isomorphic.** -/
theorem p1pq_T1_T1 (P : P1pqT1 l U w) (Q : P1pqT1 l U' w')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (hw : ∀ n i, (χ n).φ (w n i) = w' n i) :
    ∃ φ : Bool → HolAutS2, (∀ v, (φ v).φ (pt 2) = pt 2) ∧
      (∀ v z, P.P.u v z = Q.P.u v ((φ v).φ z)) ∧
      ∀ v i, (φ v).φ (P.P.lim v i) = Q.P.lim v i := by
  have hAne : (true : Bool) ≠ P.P.A := by rw [P.hA]; decide
  obtain ⟨γ, hγ, hγm⟩ := p1pq_rel_three (χ := χ) P.inj Q.inj (P.P.marks true)
    (fun i => by simp only [hw]; exact Q.P.marks true i)
  have hγ2 : γ.φ (pt 2) = pt 2 := by
    have := P.P.nd_mem Q.P hU (by rw [P.hA]; exact P.ne) hAne hγ
    rwa [P.hnd, Q.hN, Finset.mem_singleton] at this
  obtain ⟨v', φ, h⟩ := P.P.exists_rel Q.P hU false P.ne
  cases v'
  · obtain ⟨t, -, ht⟩ := P.exists_true 0
    have ht' : Q.P.lim true t ≠ pt 2 := by
      rw [← hγm]; exact fun e => ht (p1prop_aut_injective γ (e.trans hγ2.symm))
    have hφ2 : φ.φ (pt 2) = pt 2 := by
      have := P.P.lim_eq Q.P hw h t
      rwa [P.lim_false ht, Q.lim_false ht'] at this
    refine ⟨fun v => if v then γ else φ, ?_, ?_, ?_⟩
    · rintro (_ | _)
      · exact hφ2
      · exact hγ2
    · rintro (_ | _) z
      · exact P.P.u_eq Q.P hU h z
      · exact P.P.u_eq Q.P hU hγ z
    · rintro (_ | _) i
      · exact P.P.lim_eq Q.P hw h i
      · exact hγm i
  · exact (P.P.not_two hAne (by rw [P.hA]; exact h) hγ).elim

/-- **Two limits with three components are isomorphic.** -/
theorem p1pq_T2_T2 (P : P1pqT2 l U w) (Q : P1pqT2 l U' w')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (hw : ∀ n i, (χ n).φ (w n i) = w' n i) :
    P.s = Q.s ∧ ∃ φ : Fin 3 → HolAutS2, (φ 0).φ (pt 2) = pt 2 ∧
      (φ 1).φ (P.P.nd 1) = Q.P.nd 1 ∧ (φ 1).φ P.nC = Q.nC ∧ (φ 2).φ (pt 2) = pt 2 ∧
      (∀ v z, P.P.u v z = Q.P.u v ((φ v).φ z)) ∧
      ∀ v i, (φ v).φ (P.P.lim v i) = Q.P.lim v i := by
  have hA1 : (1 : Fin 3) ≠ P.P.A := by rw [P.hA]; decide
  have hA2 : (2 : Fin 3) ≠ P.P.A := by rw [P.hA]; decide
  have hB1 : (1 : Fin 3) ≠ Q.P.A := by rw [Q.hA]; decide
  obtain ⟨γ, hγ, hγm⟩ := p1pq_rel_three (χ := χ) P.inj Q.inj (P.P.marks 2)
    (fun i => by simp only [hw]; exact Q.P.marks 2 i)
  have hγ2 : γ.φ (pt 2) = pt 2 := by
    have := P.P.nd_mem Q.P hU (by rw [P.hA]; exact P.ne) hA2 hγ
    rwa [P.hnd2, Q.hN2, Finset.mem_singleton] at this
  have hs : P.s = Q.s := by
    refine Q.inj ?_
    rw [← hγm, P.lim2s, hγ2, Q.lim2s]
  obtain ⟨t, t', hts, htt, hts'⟩ : ∃ t t' : Fin 3, t ≠ P.s ∧ t' ≠ t ∧ t' ≠ P.s := by
    generalize P.s = s
    fin_cases s
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  obtain ⟨v', φ, h⟩ := P.P.exists_rel Q.P hU 0 P.ne
  have es := P.P.lim_eq Q.P hw h P.s
  have et := P.P.lim_eq Q.P hw h t
  rw [P.lim0] at es et
  fin_cases v'
  · simp only [Fin.zero_eta, Fin.isValue, Q.lim0] at es et h
    -- the middle component
    obtain ⟨y, hy, hy'⟩ := P.P.exists_generic Q.P (φ := φ) (by rw [P.hA, Q.hA]; exact h)
    obtain ⟨ψ, hψ, hψm⟩ := p1pq_rel_three (l := l) (χ := χ) (c := P.P.c 1) (c' := Q.P.c 1)
      (x := fun n => ![w n P.s, w n t, y n]) (a := ![P.P.lim 1 P.s, P.nC, P.P.nd 1])
      (b := ![Q.P.lim 1 Q.s, Q.nC, Q.P.nd 1])
      (by
        have h1 := P.lim1s
        have h2 := P.hAC
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · exact h1.2 hij
        · exact h1.1 hij
        · exact h1.2 hij.symm
        · exact h2 hij.symm
        · exact h1.1 hij.symm
        · exact h2 hij)
      (by
        have h1 := Q.lim1s
        have h2 := Q.hAC
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · exact h1.2 hij
        · exact h1.1 hij
        · exact h1.2 hij.symm
        · exact h2 hij.symm
        · exact h1.1 hij.symm
        · exact h2 hij)
      (by
        intro i
        fin_cases i
        · exact P.P.marks 1 P.s
        · have := P.P.marks 1 t
          rw [P.lim1 t hts] at this
          exact this
        · exact hy 1 hA1)
      (by
        intro i
        fin_cases i
        · have := Q.P.marks 1 P.s
          simp only [← hw] at this
          rw [hs] at this ⊢
          exact this
        · have := Q.P.marks 1 t
          simp only [← hw] at this
          rw [Q.lim1 t (hs ▸ hts)] at this
          exact this
        · exact hy' 1 hB1)
    refine ⟨hs, ![φ, ψ, γ], es, hψm 2, hψm 1, hγ2, ?_, ?_⟩
    · intro v z
      fin_cases v
      · exact P.P.u_eq Q.P hU h z
      · exact P.P.u_eq Q.P hU hψ z
      · exact P.P.u_eq Q.P hU hγ z
    · intro v i
      fin_cases v
      · exact P.P.lim_eq Q.P hw h i
      · exact P.P.lim_eq Q.P hw hψ i
      · exact hγm i
  · exfalso
    simp only [Fin.mk_one, Fin.isValue] at es et
    rw [Q.lim1 t (hs ▸ hts)] at et
    rw [hs] at es
    exact Q.lim1s.2 (es.symm.trans et)
  · exact (P.P.not_two hA2 (by rw [P.hA]; exact h) hγ).elim

/-- The relations for the inverse sequence. -/
lemma p1pq_rev (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (hw : ∀ n i, (χ n).φ (w n i) = w' n i) :
    (∀ n y, U' n y = U n (((χ n).symm).φ y)) ∧ ∀ n i, ((χ n).symm).φ (w' n i) = w n i :=
  ⟨fun n y => by rw [hU]; exact congrArg _ ((χ n).right y).symm,
    fun n i => by rw [← hw]; exact (χ n).left _⟩

end Shapes

end GWMemoir
