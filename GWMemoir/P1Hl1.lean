import GWMemoir.P1Hm1
import GWMemoir.P1Prop28

/-!
# Limits of sequences of stable maps and the closure condition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (p. 84: the
properness of the transition sets), for stable maps of arithmetic genus `0` with three marked
points, whose limits have at most three components.

A sequence of stable maps `α_n` without nodes is a sequence of marked spheres `(S², w_n)` with maps
`U_n`.  `P1hlLim l α β` says that the stable map `β` is its limit along the ultrafilter `l`: `β` has
one component (`P1hlOne`) or is one of the nodal limits of `GWMemoir.P1Prop26` (`P1pqNod`).  The
limit
is a notion on stable maps, no chart enters, and it is unique up to isomorphism (`p1hlLim_unique`).

For a chart, given by its objects `o : O → {stable maps}`, the condition `P1hlChart o` says:

at every point `q` of `O` (`P1hlAt o q`):

* `lim`: if `p_n → q` and the `o(p_n)` have no nodes, then `o(q)` is the limit of `o(p_n)`;
* `nbhd`: every sequence of points of a small neighbourhood of `q` whose objects have no nodes has a
  limit, and this is the object of a point of the chart near `q`;
* `dense`: the points whose objects have no nodes are dense.

**`p1hl_closed`**: for a family of charts with the local transition property and `P1hlChart`, every
point of a chart has one neighbourhood for which the closure condition holds against all charts of
the family (`P1hmClosed`).  The index set is arbitrary.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {l : Ultrafilter ℕ} {d : ℝ}

/-! ## 1. Limits of stable maps without nodes -/

/-- **Isomorphisms of stable maps on marked spheres** from holomorphic automorphisms. -/
lemma p1hl_read_iso {α α' : StableMap omS2 3 3 d} {U U' : S2 → S2} {w w' : Fin 3 → S2}
    (h : P1pqRead α U w) (h' : P1pqRead α' U' w') (φ : HolAutS2) (hU : ∀ z, U z = U' (φ.φ z))
    (hw : ∀ i, φ.φ (w i) = w' i) : Nonempty (α.Iso α') := by
  obtain ⟨hi, hd, hu⟩ := h
  obtain ⟨hi', hd', hu'⟩ := h'
  obtain ⟨dom, v, _, _, _, _, _, _⟩ := α
  obtain ⟨dom', v', _, _, _, _, _, _⟩ := α'
  dsimp only at hd hu hd' hu'
  subst hd hd'
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hu'
  exact ⟨⟨{ φ := p1MAutDiffeo φ
            holo := fun x => ContinuousLinearMap.ext fun v => (φ.holo x v).symm
            marked := hw
            nodes := image_empty _ }, fun z => (hU z).symm⟩⟩

/-- A stable map on a marked sphere has no nodes. -/
lemma P1pqRead.nodes {α : StableMap omS2 3 3 d} {U : S2 → S2} {w : Fin 3 → S2}
    (h : P1pqRead α U w) : α.dom.nodes = ∅ := by
  obtain ⟨hi, hd, -⟩ := h
  rw [hd]; rfl

/-- **The stable map `β` is the limit of `(S², w_n, U_n)` with one component.** -/
def P1hlOne (l : Ultrafilter ℕ) (U : ℕ → S2 → S2) (w : ℕ → Fin 3 → S2)
    (β : StableMap omS2 3 3 d) : Prop :=
  ∃ P : P1pqT0 l U w, P1pqRead β (P.P.u ()) (P.P.lim ())

/-- **The stable map `β` is the limit of the stable maps `α_n`** without nodes along `l`: up to
isomorphisms the `α_n` are marked spheres `(S², w_n, U_n)` with limit `β`. -/
def P1hlLim (l : Ultrafilter ℕ) (α : ℕ → StableMap omS2 3 3 d) (β : StableMap omS2 3 3 d) : Prop :=
  ∃ (α' : ℕ → StableMap omS2 3 3 d) (β' : StableMap omS2 3 3 d) (U : ℕ → S2 → S2)
    (w : ℕ → Fin 3 → S2), (∀ n, Nonempty ((α n).Iso (α' n))) ∧ Nonempty (β.Iso β') ∧
      (∀ n, P1pqRead (α' n) (U n) (w n)) ∧ (P1hlOne l U w β' ∨ P1pqNod l U w β')

/-- A limit of marked spheres. -/
lemma P1hlLim.of {α : ℕ → StableMap omS2 3 3 d} {β : StableMap omS2 3 3 d} {U : ℕ → S2 → S2}
    {w : ℕ → Fin 3 → S2} (h : ∀ n, P1pqRead (α n) (U n) (w n))
    (h' : P1hlOne l U w β ∨ P1pqNod l U w β) : P1hlLim l α β :=
  ⟨α, β, U, w, fun _ => ⟨StableMap.Iso.refl _⟩, ⟨StableMap.Iso.refl _⟩, h, h'⟩

/-- The limit depends only on the isomorphism classes. -/
lemma P1hlLim.congr {α α' : ℕ → StableMap omS2 3 3 d} {β β' : StableMap omS2 3 3 d}
    (h : P1hlLim l α β) (hα : ∀ n, Nonempty ((α' n).Iso (α n))) (hβ : Nonempty (β'.Iso β)) :
    P1hlLim l α' β' := by
  obtain ⟨α₁, β₁, U, w, h1, h2, h3, h4⟩ := h
  exact ⟨α₁, β₁, U, w, fun n => ⟨(hα n).some.trans (h1 n).some⟩, ⟨hβ.some.trans h2.some⟩, h3, h4⟩

/-- Two limits with one component are isomorphic. -/
lemma p1hl_one_one {U U' : ℕ → S2 → S2} {w w' : ℕ → Fin 3 → S2} {χ : ℕ → HolAutS2}
    {β β' : StableMap omS2 3 3 d} (h : P1hlOne l U w β) (h' : P1hlOne l U' w' β')
    (hU : ∀ n y, U n y = U' n ((χ n).φ y)) (hw : ∀ n i, (χ n).φ (w n i) = w' n i) :
    Nonempty (β.Iso β') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  obtain ⟨φ, hφ, hm⟩ := p1pq_rel_three (χ := χ) P.inj Q.inj (P.P.marks ())
    (fun i => by simp only [hw]; exact Q.P.marks () i)
  exact p1hl_read_iso hP hQ φ (P.P.u_eq Q.P hU hφ) hm

/-- **The limit is unique up to isomorphism.** -/
theorem p1hlLim_unique {α α' : ℕ → StableMap omS2 3 3 d} {β β' : StableMap omS2 3 3 d}
    (h : P1hlLim l α β) (h' : P1hlLim l α' β') (hi : ∀ n, Nonempty ((α n).Iso (α' n))) :
    Nonempty (β.Iso β') := by
  obtain ⟨α₁, β₁, U, w, hα, ⟨f⟩, hR, hL⟩ := h
  obtain ⟨α₂, β₂, U', w', hα', ⟨f'⟩, hR', hL'⟩ := h'
  choose χ hU hw using fun n => p1pq_read_iso (hR n) (hR' n)
    ((hα n).some.symm.trans ((hi n).some.trans (hα' n).some))
  obtain ⟨hU2, hw2⟩ := p1pq_rev hU hw
  suffices h : Nonempty (β₁.Iso β₂) from ⟨f.trans (h.some.trans f'.symm)⟩
  rcases hL with hL | hL <;> rcases hL' with hL' | hL'
  · exact p1hl_one_one hL hL' hU hw
  · exact (p1pq_nod_T0 (χ := fun n => (χ n).symm) hL' hL.choose hU2 hw2).elim
  · exact (p1pq_nod_T0 hL hL'.choose hU hw).elim
  · exact p1pq_nod_nod hL hL' hU hw

/-- Isomorphic stable maps have nodes at the same time. -/
lemma p1hl_nodes_iso {α β : StableMap omS2 3 3 d} (f : α.Iso β) (h : α.dom.nodes = ∅) :
    β.dom.nodes = ∅ := by
  rw [← f.φ.nodes, h, image_empty]

/-! ## 2. The condition on a chart -/

section Chart

variable {O : Type*} [TopologicalSpace O]

/-- **The condition on a chart with the objects `o` at the point `q`**: along sequences without
nodes
which converge to `q` the object of `q` is the limit of the objects; the sequences without nodes in
a
small neighbourhood of `q` have limits which are objects of points of the chart near `q`; the point
`q` is in the closure of the points without nodes. -/
structure P1hlAt (o : O → StableMap omS2 3 3 d) (q : O) : Prop where
  lim : ∃ V : Set O, IsOpen V ∧ q ∈ V ∧ ∀ (l : Ultrafilter ℕ) (p : ℕ → O), (∀ n, p n ∈ V) →
    (∀ n, (o (p n)).dom.nodes = ∅) → Tendsto p l (𝓝 q) → P1hlLim l (fun n => o (p n)) (o q)
  nbhd : ∀ N ∈ 𝓝 q, ∃ V : Set O, IsOpen V ∧ q ∈ V ∧ ∀ (l : Ultrafilter ℕ) (p : ℕ → O),
    (∀ n, p n ∈ V) → (∀ n, (o (p n)).dom.nodes = ∅) → ∃ q' ∈ N, P1hlLim l (fun n => o (p n)) (o q')
  dense : q ∈ closure {q | (o q).dom.nodes = ∅}

/-- **The condition on a chart**: at every point. -/
def P1hlChart (o : O → StableMap omS2 3 3 d) : Prop := ∀ q, P1hlAt o q

/-- **The condition is invariant under local comparison**: let `τ` be continuous on the open set
`V'`,
open on it, and let `o(x) ≅ o'(τ(x))` there.  Then the condition for `o'` at `τ(q)` implies the
condition for `o` at `q ∈ V'`. -/
theorem P1hlAt.of_local {O' : Type*} [TopologicalSpace O'] {o : O → StableMap omS2 3 3 d}
    {o' : O' → StableMap omS2 3 3 d} {q : O} {τ : O → O'} (h : P1hlAt o' (τ q)) {V' : Set O}
    (hV' : IsOpen V') (hq : q ∈ V') (hτ : ContinuousOn τ V')
    (hop : ∀ W ⊆ V', IsOpen W → IsOpen (τ '' W))
    (hi : ∀ x ∈ V', Nonempty ((o x).Iso (o' (τ x)))) : P1hlAt o q := by
  have hc : ContinuousAt τ q := hτ.continuousAt (hV'.mem_nhds hq)
  have hn : ∀ x ∈ V', (o x).dom.nodes = ∅ ↔ (o' (τ x)).dom.nodes = ∅ := fun x hx =>
    ⟨p1hl_nodes_iso (hi x hx).some, p1hl_nodes_iso (hi x hx).some.symm⟩
  constructor
  · obtain ⟨V, hV, hqV, hl⟩ := h.lim
    refine ⟨V' ∩ τ ⁻¹' V, hτ.isOpen_inter_preimage hV' hV, ⟨hq, hqV⟩, fun l p hp hp0 hpq => ?_⟩
    exact (hl l (fun n => τ (p n)) (fun n => (hp n).2) (fun n => (hn _ (hp n).1).1 (hp0 n))
      (hc.tendsto.comp hpq)).congr (fun n => hi _ (hp n).1) (hi q hq)
  · intro N hN
    obtain ⟨N₁, hN₁, hN₁o, hqN₁⟩ := mem_nhds_iff.1 (inter_mem hN (hV'.mem_nhds hq))
    have hN₂ : τ '' N₁ ∈ 𝓝 (τ q) :=
      (hop N₁ (hN₁.trans inter_subset_right) hN₁o).mem_nhds (mem_image_of_mem τ hqN₁)
    obtain ⟨V, hV, hqV, hl⟩ := h.nbhd _ hN₂
    refine ⟨V' ∩ τ ⁻¹' V, hτ.isOpen_inter_preimage hV' hV, ⟨hq, hqV⟩, fun l p hp hp0 => ?_⟩
    obtain ⟨_, ⟨q', hq', rfl⟩, h1⟩ := hl l (fun n => τ (p n)) (fun n => (hp n).2)
      fun n => (hn _ (hp n).1).1 (hp0 n)
    exact ⟨q', (hN₁ hq').1, h1.congr (fun n => hi _ (hp n).1) (hi q' (hN₁ hq').2)⟩
  · rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨N₁, hN₁, hN₁o, hqN₁⟩ := mem_nhds_iff.1 (inter_mem hN (hV'.mem_nhds hq))
    obtain ⟨_, ⟨x, hx, rfl⟩, hx0⟩ := mem_closure_iff.1 h.dense _
      (hop N₁ (hN₁.trans inter_subset_right) hN₁o) (mem_image_of_mem τ hqN₁)
    exact ⟨x, (hN₁ hx).1, (hn x (hN₁ hx).2).2 hx0⟩

/-- The condition passes to open subsets. -/
theorem P1hlAt.comp_openEmbedding {O' : Type*} [TopologicalSpace O'] {o : O → StableMap omS2 3 3 d}
    {f : O' → O} (hf : Topology.IsOpenEmbedding f) {q : O'} (h : P1hlAt o (f q)) :
    P1hlAt (fun x => o (f x)) q :=
  h.of_local (o := fun x => o (f x)) isOpen_univ (mem_univ q) hf.continuous.continuousOn
    (fun W _ hW => hf.isOpenMap W hW) fun _ _ => ⟨StableMap.Iso.refl _⟩

/-- **A neighbourhood for the closure condition.** -/
lemma P1hlAt.exists_nbhd {o : O → StableMap omS2 3 3 d} {q : O} (h : P1hlAt o q) :
    ∃ V : Set O, IsOpen V ∧ q ∈ V ∧ ∀ (l : Ultrafilter ℕ) (p : ℕ → O), (∀ n, p n ∈ V) →
      (∀ n, (o (p n)).dom.nodes = ∅) → ∃ q', P1hlLim l (fun n => o (p n)) (o q') := by
  obtain ⟨V, hV, hq, hl⟩ := h.nbhd univ univ_mem
  exact ⟨V, hV, hq, fun l p hp hp0 => let ⟨q', _, h'⟩ := hl l p hp hp0; ⟨q', h'⟩⟩

end Chart

/-! ## 3. The closure condition for all charts at once -/

section Closed

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The condition passes along the local comparison of two charts**: if the object of `q` in `Φ`
is isomorphic to the object of `q'` in `Φ'` and `Φ'` satisfies the condition at `q'`, then `Φ`
satisfies it at `q`.  So it is enough to verify it at one point of every isomorphism class. -/
theorem P1hlAt.of_trans {Φ Φ' : (t4gCat Ob haut).Uniformizer} (hL : T4gLocalTrans Ob haut Φ Φ')
    {q : Φ.O} {q' : Φ'.O} (f : StableMap.Iso (Φ.obj q).1 (Φ'.obj q').1)
    (h : P1hlAt (fun x => (Φ'.obj x).1) q') : P1hlAt (fun x => (Φ.obj x).1) q := by
  obtain ⟨V', τ, g, hV', hq, hτ, hiso, hd⟩ := hL (t4gTr q q' f)
  change q ∈ V' at hq
  change τ q = q' at hτ
  refine P1hlAt.of_local (τ := τ) (o' := fun x => (Φ'.obj x).1) (hτ ▸ h) hV' hq
    hd.isScSmoothOn.continuousOn (fun W hWV hW => ?_) hiso
  have h1 := hd.restrict (hV'.inter hW) inter_subset_left
  rw [inter_eq_self_of_subset_right hWV] at h1
  rw [h1.image_eq]
  exact h1.isOpen_target

/-- **The closure condition for one pair of charts**, with a neighbourhood `V` given by the first
chart alone. -/
theorem p1hl_closedAt {Φ Φ' : (t4gCat Ob haut).Uniformizer} [FirstCountableTopology Φ'.O]
    (hL : T4gLocalTrans Ob haut Φ Φ') (hd : Dense {q | (Φ.obj q).1.dom.nodes = ∅})
    {V : Set Φ.O} (hV : IsOpen V)
    (hlim : ∀ (l : Ultrafilter ℕ) (p : ℕ → Φ.O), (∀ n, p n ∈ V) →
      (∀ n, (Φ.obj (p n)).1.dom.nodes = ∅) → ∃ q',
        P1hlLim l (fun n => (Φ.obj (p n)).1) (Φ.obj q').1)
    (hlim' : ∀ q : Φ'.O, ∃ V' : Set Φ'.O, IsOpen V' ∧ q ∈ V' ∧ ∀ (l : Ultrafilter ℕ) (p : ℕ → Φ'.O),
      (∀ n, p n ∈ V') → (∀ n, (Φ'.obj (p n)).1.dom.nodes = ∅) → Tendsto p l (𝓝 q) →
        P1hlLim l (fun n => (Φ'.obj (p n)).1) (Φ'.obj q).1) : T4gClosedAt Φ Φ' V := by
  intro q _ hE
  obtain ⟨Vq, hVq, hqVq, hlq⟩ := hlim' q
  -- the targets without nodes near `q`
  have key : ∀ᶠ q' in 𝓝 q, (Φ'.obj q').1.dom.nodes = ∅ →
      ∀ p ∈ V, IsEmpty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q').1) := by
    by_contra hne
    rw [Filter.not_eventually] at hne
    obtain ⟨qs, hqs, hP⟩ := Filter.exists_seq_forall_of_frequently
      (hne.and_eventually (hVq.mem_nhds hqVq))
    have hex : ∀ n, (Φ'.obj (qs n)).1.dom.nodes = ∅ ∧ ∃ p ∈ V, Nonempty
        (StableMap.Iso (Φ.obj p).1 (Φ'.obj (qs n)).1) := fun n => by
      have h' := (hP n).1
      push Not at h'
      obtain ⟨hg, p, hp, h''⟩ := h'
      exact ⟨hg, p, hp, h''⟩
    choose hqg ps hpV hiso using hex
    let l : Ultrafilter ℕ := hyperfilter ℕ
    have hql : Tendsto qs l (𝓝 q) := hqs.mono_left (by
      rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)
    obtain ⟨q', hq'⟩ := hlim l ps hpV fun n => p1hl_nodes_iso (hiso n).some.symm (hqg n)
    obtain ⟨f⟩ := p1hlLim_unique hq' (hlq l qs (fun n => (hP n).2) hqg hql) hiso
    exact (hE q').false f
  -- all targets near `q`
  obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.1 key
  filter_upwards [hWo.mem_nhds hqW] with q' hq' p hp
  refine ⟨fun f => ?_⟩
  obtain ⟨V', τ, g, hV', hpV', hτ, hiso, hd'⟩ := hL (t4gTr p q' f)
  change p ∈ V' at hpV'
  change τ p = q' at hτ
  have hc : ContinuousAt τ p := hd'.isScSmoothOn.continuousOn.continuousAt (hV'.mem_nhds hpV')
  have hev : ∀ᶠ x in 𝓝 p, x ∈ V' ∧ x ∈ V ∧ τ x ∈ W :=
    (hV'.eventually_mem hpV').and ((hV.eventually_mem hp).and
      (hc.eventually (by rw [hτ]; exact hWo.mem_nhds hq')))
  obtain ⟨x, hxg, hxV, hxU, hxW⟩ :=
    ((mem_closure_iff_frequently.1 (hd p)).and_eventually hev).exists
  obtain ⟨f'⟩ := hiso x hxV
  exact (hW _ hxW (p1hl_nodes_iso f' hxg) x hxU).false f'

/-- **The closure condition with one neighbourhood for all targets**, for a family of charts over
any index set with the local transition property, each of which satisfies `P1hlChart`. -/
theorem p1hl_closed {κ : Type*} {Φ : κ → (t4gCat Ob haut).Uniformizer}
    (hFC : ∀ i, FirstCountableTopology (Φ i).O) (hL : P1hmLoc Φ)
    (h : ∀ i, P1hlChart fun q : (Φ i).O => ((Φ i).obj q).1) : P1hmClosed Φ := fun i o => by
  obtain ⟨V, hV, hoV, hlim⟩ := (h i o).exists_nbhd
  exact ⟨V, hV, hoV, fun j => p1hl_closedAt (hL i j) (fun q => (h i q).dense) hV hlim
    fun q => (h j q).lim⟩

end Closed

end GWMemoir
