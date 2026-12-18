import GWMemoir.Torus4GlobT1
import GWMemoir.GwIsoPairPropSelf

/-!
# Theorem 3.22 for families of charts with trivial isotropy: a closure condition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, read against
the 2021 book, Definition 19.4.1 (v1) (p. 879), for the families `t4gUC` of
`GWMemoir.Torus4GlobUnion` (charts `Ψ_i` with trivial groups on the full subcategory of a union of
sets of stable maps, every object with only the identity as automorphism).

With trivial groups, two isomorphic objects of one chart are at the same point (`t4g_eq_of_iso`),
so `M(Ψ, Ψ')` is the graph of a bijection between the two overlaps, and by the local transition
property this bijection is a homeomorphism between open sets.  The properness condition (v1)
then says only that the overlap does not accumulate at points outside it:

* `T4gClosedOff Ψ Ψ' S U`: every `q ∈ O' \ S` whose object is isomorphic to no object of `Ψ` has a
  neighbourhood whose objects are isomorphic to no object of `Ψ` at a point of `U`;
  `T4gClosedAt Ψ Ψ' U` is the case `S = ∅` (the closure in `O'` of the points isomorphic to
  points of `U` lies in the overlap).
* **`t4g_seqV1_of_closedAt`**: with the local transition property of `(Ψ', Ψ)`, `T4gClosedAt`
  gives the sequence condition `gwIsoPr_SeqV1` of (v1) on `U`;
  **`t4g_closedAt_of_seqV1`**: conversely, with the local transition property of `(Ψ, Ψ')`.
* **`t4g_theorem_3_22_of_closed`**, **`t4g_closed_of_theorem_3_22`**,
  **`t4g_theorem_3_22_iff_closed`**: for a finite family with all local transitions, Theorem 3.22
  (for any transition data) is equivalent to: for every pair `i ≠ j` every point of `O_i` has an
  open neighbourhood `U` with `T4gClosedAt Ψ_i Ψ_j U`.

## Through a chart map into a third chart

For chart maps `τ_ν : V_ν → O₀` (`T4gChartTo`) into a chart `Ψ₀` (in the application the smooth
chart):

* `T4gChartTo.exists_nbhd`: a neighbourhood `N ∋ τ(o)` with closure inside `τ(V)`, inside a given
  open set;
* **`T4gChartTo.closedAt_of_closure`**: `T4gClosedAt Ψ Ψ₀ (V ∩ τ⁻¹ N)` when `cl N ⊆ τ(V)`;
* **`t4g_closedAt_pair_of_mem`**: `T4gClosedAt Ψ₁ Ψ₂ (V₁ ∩ τ₁⁻¹(N ∩ U₀))` from `cl N ⊆ τ₁(V₁)`
  and `T4gClosedAt Ψ₀ Ψ₂ U₀` (points of `O₁` over the overlap with `Ψ₀`);
* **`t4g_closedAt_pair_of_off`**: `T4gClosedAt Ψ₁ Ψ₂ (U ∩ U')` from `T4gClosedAt Ψ₁ Ψ₀ U` and
  `T4gClosedOff Ψ₁ Ψ₂ V₂ U'` (the condition at the targets off the overlap of `Ψ₂` with `Ψ₀`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

/-! ## 1. The closure condition and the sequence condition of (v1) -/

section Closed

variable {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The closure condition off `S`**: every `q ∈ O' \ S` whose object is isomorphic to no object
of `Ψ` has a neighbourhood whose objects are isomorphic to no object `Ψ(p)`, `p ∈ U`. -/
def T4gClosedOff (Φ Φ' : (t4gCat Ob haut).Uniformizer) (S : Set Φ'.O) (U : Set Φ.O) : Prop :=
  ∀ q : Φ'.O, q ∉ S → (∀ p : Φ.O, IsEmpty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q).1)) →
    ∀ᶠ q' in 𝓝 q, ∀ p ∈ U, IsEmpty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q').1)

/-- **The closure condition**: the points of `O'` whose objects are isomorphic to objects `Ψ(p)`,
`p ∈ U`, accumulate only at points of the overlap. -/
abbrev T4gClosedAt (Φ Φ' : (t4gCat Ob haut).Uniformizer) (U : Set Φ.O) : Prop :=
  T4gClosedOff Φ Φ' ∅ U

variable {Φ Φ' : (t4gCat Ob haut).Uniformizer}

/-- The closure condition passes to smaller sets `U`. -/
theorem T4gClosedOff.mono {S : Set Φ'.O} {U U' : Set Φ.O} (h : T4gClosedOff Φ Φ' S U)
    (hU : U' ⊆ U) : T4gClosedOff Φ Φ' S U' := fun q hq hE =>
  (h q hq hE).mono fun _ h' p hp => h' p (hU hp)

/-- The closure condition gives the closure condition off any `S`. -/
theorem T4gClosedAt.off {S : Set Φ'.O} {U : Set Φ.O} (h : T4gClosedAt Φ Φ' U) :
    T4gClosedOff Φ Φ' S U := fun q _ hE => h q (notMem_empty q) hE

/-- **Two charts without isomorphic objects** satisfy the closure condition with `U = O`. -/
theorem t4g_closedAt_of_isEmpty
    (h : ∀ p q, IsEmpty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q).1)) : T4gClosedAt Φ Φ' univ :=
  fun _ _ _ => Eventually.of_forall fun q' p _ => h p q'

/-- **A chart and itself** satisfy the closure condition with `U = O`: every object is isomorphic
to itself. -/
theorem t4g_closedAt_self : T4gClosedAt Φ Φ univ := fun q _ hE =>
  ((hE q).false (StableMap.Iso.refl _)).elim

/-- **The sequence condition of (v1) from the closure condition**: with the local transition
property of `(Ψ', Ψ)`, a sequence in `M(Ψ, Ψ')` with sources in `U` and targets converging to
`q` has its targets eventually in the domain of a local transition at `q` (whose object is
isomorphic to an object of `Ψ` by the closure condition), and the sources are the images of the
targets. -/
theorem t4g_seqV1_of_closedAt [Subsingleton Φ.G] (HL : T4gLocalTrans Ob haut Φ' Φ)
    {U : Set Φ.O} (H : T4gClosedAt Φ Φ' U) : gwIsoPr_SeqV1 Φ Φ' U := by
  intro e he p hp
  by_cases hz : ∃ z : Φ.O, Nonempty (StableMap.Iso (Φ.obj z).1 (Φ'.obj p).1)
  · obtain ⟨z, ⟨f⟩⟩ := hz
    obtain ⟨V, τ, g, hVo, hpV, hτp, hiso, hd⟩ := HL (t4gTr p z f.symm)
    change p ∈ V at hpV
    change τ p = z at hτp
    have hτc : ContinuousAt τ p := hd.isScSmoothOn.continuousOn.continuousAt (hVo.mem_nhds hpV)
    have heq : ∀ᶠ k in atTop, τ (e k).tgt = (e k).src := by
      filter_upwards [hp (hVo.mem_nhds hpV)] with k hk
      obtain ⟨f₁⟩ := hiso _ hk
      obtain ⟨f₂⟩ := t4g_iso_of_trans (e k)
      exact (t4g_eq_of_iso (f₂.trans f₁)).symm
    refine ⟨id, strictMono_id, t4gTr z p f, ?_⟩
    have h1 := hτc.tendsto.comp hp
    rw [hτp] at h1
    exact h1.congr' heq
  · push Not at hz
    obtain ⟨k, hk⟩ := (hp.eventually (H p (notMem_empty p) hz)).exists
    obtain ⟨f⟩ := t4g_iso_of_trans (e k)
    exact ((hk _ (he k)).false f).elim

/-- **The closure condition from the sequence condition of (v1)**: with the local transition
property of `(Ψ, Ψ')`, a sequence `q_k → q` with `Ψ'(q_k) ≅ Ψ(p_k)`, `p_k ∈ U`, has a subsequence
with `p_k → p` for the source `p` of some element; near `p` the targets are `τ(p_k) → τ(p)`, so
`q = τ(p)` and `Ψ'(q) ≅ Ψ(p)`. -/
theorem t4g_closedAt_of_seqV1 [Subsingleton Φ'.G] [FirstCountableTopology Φ'.O] [T2Space Φ'.O]
    (HL : T4gLocalTrans Ob haut Φ Φ') {U : Set Φ.O} (H : gwIsoPr_SeqV1 Φ Φ' U) :
    T4gClosedAt Φ Φ' U := by
  intro q _ hq
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨qs, hqs, hP⟩ := Filter.exists_seq_forall_of_frequently hne
  have hex : ∀ n, ∃ p ∈ U, Nonempty (StableMap.Iso (Φ.obj p).1 (Φ'.obj (qs n)).1) := fun n => by
    have h := hP n
    push Not at h
    obtain ⟨p, hp, h'⟩ := h
    exact ⟨p, hp, h'⟩
  choose ps hps hf using hex
  let e : ℕ → Φ.Trans Φ' := fun n => t4gTr (ps n) (qs n) (hf n).some
  obtain ⟨φ, hφ, m, hm⟩ := H e hps q hqs
  change Tendsto (fun k => ps (φ k)) atTop (𝓝 m.src) at hm
  obtain ⟨V, τ, g, hVo, hmV, hτm, hiso, hd⟩ := HL m
  have hτc : ContinuousAt τ m.src :=
    hd.isScSmoothOn.continuousOn.continuousAt (hVo.mem_nhds hmV)
  have heq : ∀ᶠ k in atTop, τ (ps (φ k)) = qs (φ k) := by
    filter_upwards [hm (hVo.mem_nhds hmV)] with k hk
    obtain ⟨f₁⟩ := hiso _ hk
    exact t4g_eq_of_iso (f₁.symm.trans (hf (φ k)).some)
  have h1 : Tendsto (fun k => qs (φ k)) atTop (𝓝 (τ m.src)) :=
    (hτc.tendsto.comp hm).congr' heq
  have h2 : Tendsto (fun k => qs (φ k)) atTop (𝓝 q) := hqs.comp hφ.tendsto_atTop
  have hq' : τ m.src = q := tendsto_nhds_unique h1 h2
  rw [hτm] at hq'
  obtain ⟨f⟩ := t4g_iso_of_trans m
  rw [hq'] at f
  exact (hq m.src).false f

end Closed

/-! ## 2. Through chart maps into a third chart -/

section ChartTo

variable {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ Φ₀ : (t4gCat Ob haut).Uniformizer} {V : Set Φ.O} {τ : Φ.O → Φ₀.O} {g : Φ₀.O → Φ.O}

/-- **A neighbourhood of `τ(o)` with closure inside `τ(V)`**, inside a given open set. -/
theorem T4gChartTo.exists_nbhd (H : T4gChartTo Φ Φ₀ V τ g) {o : Φ.O} (ho : o ∈ V)
    {W : Set Φ₀.O} (hW : IsOpen W) (hoW : τ o ∈ W) :
    ∃ N : Set Φ₀.O, IsOpen N ∧ τ o ∈ N ∧ N ⊆ W ∧ closure N ⊆ τ '' V := by
  have := Φ₀.P.metrizableSpace
  have hWV : W ∩ τ '' V ∈ 𝓝 (τ o) := (hW.inter H.isOpen_image).mem_nhds ⟨hoW, o, ho, rfl⟩
  obtain ⟨C, ⟨hC, hCc⟩, hCW⟩ := (closed_nhds_basis (τ o)).mem_iff.1 hWV
  refine ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.2 hC,
    interior_subset.trans fun x hx => (hCW hx).1, ?_⟩
  exact (closure_minimal interior_subset hCc).trans fun x hx => (hCW hx).2

/-- **The closure condition for `(Ψ, Ψ₀)` over the overlap**: on `V ∩ τ⁻¹ N` with
`cl N ⊆ τ(V)`, a point of `O₀` isomorphic to no object of `Ψ` lies outside `τ(V)`, hence outside
`cl N`. -/
theorem T4gChartTo.closedAt_of_closure [Subsingleton Φ₀.G] (H : T4gChartTo Φ Φ₀ V τ g)
    {N : Set Φ₀.O} (hN : closure N ⊆ τ '' V) : T4gClosedAt Φ Φ₀ (V ∩ τ ⁻¹' N) := by
  intro q _ hq
  have hqc : q ∉ closure N := fun hc => by
    obtain ⟨p, hp, rfl⟩ := hN hc
    obtain ⟨f⟩ := H.iso p hp
    exact (hq p).false f
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hqc] with q' hq' p hp
  refine ⟨fun f => hq' ?_⟩
  obtain ⟨f₁⟩ := H.iso p hp.1
  have e : τ p = q' := t4g_eq_of_iso (f₁.symm.trans f)
  exact subset_closure (e ▸ hp.2)

variable {Φ₁ Φ₂ : (t4gCat Ob haut).Uniformizer} {V₁ : Set Φ₁.O} {τ₁ : Φ₁.O → Φ₀.O}
  {g₁ : Φ₀.O → Φ₁.O} {V₂ : Set Φ₂.O} {τ₂ : Φ₂.O → Φ₀.O} {g₂ : Φ₀.O → Φ₂.O}

/-- **The closure condition for `(Ψ₁, Ψ₂)` at points over the overlap with `Ψ₀`**: on
`V₁ ∩ τ₁⁻¹(N ∩ U₀)` with `cl N ⊆ τ₁(V₁)` and the closure condition for `(Ψ₀, Ψ₂)` on `U₀`.  A
target `q ∈ V₂` is read in `Ψ₀` (`τ₂(q) ∉ cl N`); a target `q ∉ V₂` is handled by the closure
condition for `(Ψ₀, Ψ₂)`. -/
theorem t4g_closedAt_pair_of_mem [Subsingleton Φ₀.G] (H₁ : T4gChartTo Φ₁ Φ₀ V₁ τ₁ g₁)
    (H₂ : T4gChartTo Φ₂ Φ₀ V₂ τ₂ g₂) {N U₀ : Set Φ₀.O} (hN : closure N ⊆ τ₁ '' V₁)
    (hE : T4gClosedAt Φ₀ Φ₂ U₀) : T4gClosedAt Φ₁ Φ₂ (V₁ ∩ τ₁ ⁻¹' (N ∩ U₀)) := by
  intro q _ hq
  by_cases hqV : q ∈ V₂
  · have hw : τ₂ q ∉ closure N := fun hc => by
      obtain ⟨p, hp, hpe⟩ := hN hc
      obtain ⟨f₁⟩ := H₁.iso p hp
      obtain ⟨f₂⟩ := H₂.iso q hqV
      rw [hpe] at f₁
      exact (hq p).false (f₁.trans f₂.symm)
    have hc : ContinuousAt τ₂ q := H₂.continuousOn.continuousAt (H₂.isOpen.mem_nhds hqV)
    have h1 : τ₂ ⁻¹' (closure N)ᶜ ∈ 𝓝 q :=
      hc.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hw)
    filter_upwards [h1, H₂.isOpen.mem_nhds hqV] with q' hq' hq'V p hp
    refine ⟨fun f => hq' ?_⟩
    obtain ⟨f₁⟩ := H₁.iso p hp.1
    obtain ⟨f₂⟩ := H₂.iso q' hq'V
    have e : τ₁ p = τ₂ q' := t4g_eq_of_iso (f₁.symm.trans (f.trans f₂))
    exact subset_closure (e ▸ hp.2.1)
  · have hq0 : ∀ z : Φ₀.O, IsEmpty (StableMap.Iso (Φ₀.obj z).1 (Φ₂.obj q).1) := fun z =>
      ⟨fun f => hqV (H₂.dom q z ⟨f.symm⟩)⟩
    filter_upwards [hE q (notMem_empty q) hq0] with q' hq' p hp
    refine ⟨fun f => ?_⟩
    obtain ⟨f₁⟩ := H₁.iso p hp.1
    exact (hq' _ hp.2.2).false (f₁.symm.trans f)

/-- **The closure condition for `(Ψ₁, Ψ₂)` from the conditions for `(Ψ₁, Ψ₀)` and off `V₂`**: a
target `q ∈ V₂` isomorphic to no object of `Ψ₁` is read as `τ₂(q) ∈ O₀`, isomorphic to no object
of `Ψ₁`; near `q` the targets read near `τ₂(q)`. -/
theorem t4g_closedAt_pair_of_off [Subsingleton Φ₀.G] (H₂ : T4gChartTo Φ₂ Φ₀ V₂ τ₂ g₂)
    {U U' : Set Φ₁.O} (hS : T4gClosedAt Φ₁ Φ₀ U) (hN : T4gClosedOff Φ₁ Φ₂ V₂ U') :
    T4gClosedAt Φ₁ Φ₂ (U ∩ U') := by
  intro q _ hq
  by_cases hqV : q ∈ V₂
  · obtain ⟨f₂⟩ := H₂.iso q hqV
    have hw : ∀ p, IsEmpty (StableMap.Iso (Φ₁.obj p).1 (Φ₀.obj (τ₂ q)).1) := fun p =>
      ⟨fun f => (hq p).false (f.trans f₂.symm)⟩
    have hc : ContinuousAt τ₂ q := H₂.continuousOn.continuousAt (H₂.isOpen.mem_nhds hqV)
    filter_upwards [Filter.Tendsto.eventually hc (hS _ (notMem_empty _) hw),
      H₂.isOpen.mem_nhds hqV] with q' hq' hq'V p hp
    refine ⟨fun f => ?_⟩
    obtain ⟨f₂'⟩ := H₂.iso q' hq'V
    exact (hq' p hp.1).false (f.trans f₂')
  · exact (hN q hqV hq).mono fun q' h p hp => h p hp.2

end ChartTo

/-! ## 3. Theorem 3.22 for a finite family -/

section Struct

variable {ι : Type} [Finite ι] {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hfin : ∀ i, ∀ α ∈ Ob i, ∀ β ∈ Ob i, Finite (StableMap.Iso α β)}
  {Ψ : ∀ i, (gwSub (Ob i) (hfin i)).Uniformizer}

local notation "UU" => t4gUC Ob haut hfin Ψ
local notation "PP" => t4gPsi Ob haut hfin Ψ

/-- **Memoir Theorem 3.22 for `t4gUC` from the closure condition**, for every transition data:
for each chart and point the sets `U` of the pairs `(i, j)`, `j ≠ i`, are intersected (finitely
many); the pair `(i, i)` satisfies the sequence condition on `O_i`. -/
theorem t4g_theorem_3_22_of_closed (hG : ∀ i, Subsingleton (Ψ i).G)
    (hL : ∀ i j, i ≠ j → T4gLocalTrans Ob haut (PP i) (PP j))
    (hP : ∀ i j, i ≠ j → ∀ o : (PP i).O, ∃ U : Set (PP i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (PP i) (PP j) U)
    (T : (UU).TransitionData) : Theorem_3_22 (UU) T := by
  classical
  have key : ∀ i (o : (PP i).O), ∃ U : Set (PP i).O, IsOpen U ∧ o ∈ U ∧
      ∀ j, gwIsoPr_SeqV1 (PP i) (PP j) U := by
    intro i o
    have hU : ∀ j, ∃ U : Set (PP i).O, IsOpen U ∧ o ∈ U ∧
        (j ≠ i → T4gClosedAt (PP i) (PP j) U) := fun j => by
      by_cases hj : j = i
      · exact ⟨univ, isOpen_univ, mem_univ _, fun h => absurd hj h⟩
      · obtain ⟨U, hU, hoU, hc⟩ := hP i j (Ne.symm hj) o
        exact ⟨U, hU, hoU, fun _ => hc⟩
    choose U hUo hoU hc using hU
    refine ⟨⋂ j, U j, isOpen_iInter_of_finite hUo, mem_iInter.2 hoU, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      exact (gwIsoPr_seqV1_self _).mono (subset_univ _)
    · have : Subsingleton (PP i).G := hG i
      exact (t4g_seqV1_of_closedAt (hL j i hj) (hc j hj)).mono (iInter_subset _ j)
  refine gwIsoPr_propernessV1_of_seq (basicOf _ T) fun Φ o => ?_
  obtain ⟨Φ, α, i, rfl, -⟩ := Φ
  obtain ⟨U, hU, hoU, hs⟩ := key i o
  refine ⟨U, hU, hoU, fun Φ' => ?_⟩
  obtain ⟨Φ', α', i', rfl, -⟩ := Φ'
  exact hs i'

/-- **The closure condition from Theorem 3.22**: (v1) gives the sequence condition on a
neighbourhood of every point (`gwIsoPr_seq_of_propernessV1`), and with the local transition
property the closure condition (`t4g_closedAt_of_seqV1`). -/
theorem t4g_closed_of_theorem_3_22 (hG : ∀ i, Subsingleton (Ψ i).G)
    (hL : ∀ i j, i ≠ j → T4gLocalTrans Ob haut (PP i) (PP j)) (T : (UU).TransitionData)
    (h : Theorem_3_22 (UU) T) :
    ∀ i j, ∀ o : (PP i).O, ∃ U : Set (PP i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (PP i) (PP j) U := by
  intro i j o
  by_cases hij : i = j
  · subst hij
    exact ⟨univ, isOpen_univ, mem_univ _, t4g_closedAt_self⟩
  by_cases hne : Nonempty (PP j).O
  · obtain ⟨o'⟩ := hne
    let Φ : (UU).Unif := ⟨PP i, (PP i).obj o, i, rfl, o, rfl⟩
    let Φ' : (UU).Unif := ⟨PP j, (PP j).obj o', j, rfl, o', rfl⟩
    obtain ⟨U, hU, hoU, hs⟩ := gwIsoPr_seq_of_propernessV1 (basicOf _ T) h Φ o
    have : Subsingleton (PP j).G := hG j
    have := (PP j).P.metrizableSpace
    exact ⟨U, hU, hoU, t4g_closedAt_of_seqV1 (hL i j hij) (hs Φ')⟩
  · exact ⟨univ, isOpen_univ, mem_univ _, fun q => absurd ⟨q⟩ hne⟩

/-- **Theorem 3.22 for `t4gUC` is the closure condition**, for every transition data, given the
local transition property of all pairs. -/
theorem t4g_theorem_3_22_iff_closed (hG : ∀ i, Subsingleton (Ψ i).G)
    (hL : ∀ i j, i ≠ j → T4gLocalTrans Ob haut (PP i) (PP j)) (T : (UU).TransitionData) :
    Theorem_3_22 (UU) T ↔ ∀ i j, i ≠ j → ∀ o : (PP i).O, ∃ U : Set (PP i).O, IsOpen U ∧
      o ∈ U ∧ T4gClosedAt (PP i) (PP j) U :=
  ⟨fun h i j _ => t4g_closed_of_theorem_3_22 hG hL T h i j,
    fun hP => t4g_theorem_3_22_of_closed hG hL hP T⟩

end Struct

end GWMemoir
