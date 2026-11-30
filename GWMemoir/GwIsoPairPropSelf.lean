import GWMemoir.GwIsoPairRedStruct

/-!
# Properness (v1) for the self pairs of `{Ψ, Ψ'}`, and Theorem 3.22 from the mixed pair

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22,
read against the 2021 book, Definition 19.4.1 (v1) (p. 879) and Proposition 19.4.2, for the
family `F = {Ψ = gwIsoLF_unif, Ψ' = gwIsoO_unif}` on `gwIsoPb_cat` (`GWMemoir.GwIsoPairLCat`).

The convergence in `M(Ψ, Ψ')` asked for by (v1) comes from the sequence lemma
`TransitionData.exists_tendsto_subseq_of_tendsto_src`: it suffices that a subsequence of the
sources converges to the source of some element.  This reduces (v1) to a condition on the
transition sets of the category alone, independent of the transition data.

* `gwIsoPr_SeqV1 Ψ Ψ' U`: every sequence in `M(Ψ, Ψ')` with sources in `U` and convergent targets
  has a subsequence whose sources converge to the source of an element of `M(Ψ, Ψ')`.
  `gwIsoPr_SeqV1Inv Ψ Ψ' U'`: the same with the roles of source and target exchanged.
* **`gwIsoPr_seqV1_inv_iff`**: by the inversion `M(Ψ', Ψ) → M(Ψ, Ψ')`, the condition for
  `(Ψ', Ψ)` is the exchanged condition on `M(Ψ, Ψ')`.
* **`gwIsoPr_seqV1_self`**: for every uniformizer, the condition holds for `(Ψ, Ψ)` with
  `U = O`: `M(Ψ, Ψ)` is the graph of the action of the finite group `G`.
* `gwIsoPr_PairV1`: the clause of (v1) for one pair of members of `F`.
  **`gwIsoPr_pairV1_self`**: it holds for `(Ψ, Ψ)`, for every basic construction.
* `gwIsoPr_propernessV1_of_seq`, `gwIsoPr_seq_of_propernessV1`: (v1) through the sequence
  condition.
* **`gwIsoPr_pairV1_FF`**, **`gwIsoPr_pairV1_OO`**: (v1) for `(Ψ, Ψ)` and `(Ψ', Ψ')` on
  `gwIsoPb_cat`, for every transition data.
* `gwIsoPr_MixedV1`, `gwIsoPr_MixedV1Inv`: the two conditions on `M(Ψ, Ψ')`.
* **`gwIsoPr_theorem_3_22_iff_mixed`**: for every transition data, Theorem 3.22 holds iff
  `gwIsoPr_MixedV1` and `gwIsoPr_MixedV1Inv` hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The sequence condition, for every groupoidal category -/

section Generic

universe u

variable {C : GroupoidalCategory.{u}}

/-- **The sequence condition of (v1) on the transition set**: every sequence in `M(Ψ, Ψ')`
whose sources lie in `U` and whose targets converge in `O'` has a subsequence whose sources
converge to the source of some element of `M(Ψ, Ψ')`. -/
def gwIsoPr_SeqV1 (Ψ Ψ' : C.Uniformizer) (U : Set Ψ.O) : Prop :=
  ∀ e : ℕ → Ψ.Trans Ψ', (∀ k, (e k).src ∈ U) → ∀ p : Ψ'.O,
    Tendsto (fun k => (e k).tgt) atTop (𝓝 p) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : Ψ.Trans Ψ',
        Tendsto (fun k => (e (φ k)).src) atTop (𝓝 m.src)

/-- **The exchanged sequence condition on `M(Ψ, Ψ')`**: every sequence in `M(Ψ, Ψ')` whose
targets lie in `U'` and whose sources converge in `O` has a subsequence whose targets converge
to the target of some element of `M(Ψ, Ψ')`. -/
def gwIsoPr_SeqV1Inv (Ψ Ψ' : C.Uniformizer) (U' : Set Ψ'.O) : Prop :=
  ∀ e : ℕ → Ψ.Trans Ψ', (∀ k, (e k).tgt ∈ U') → ∀ p : Ψ.O,
    Tendsto (fun k => (e k).src) atTop (𝓝 p) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : Ψ.Trans Ψ',
        Tendsto (fun k => (e (φ k)).tgt) atTop (𝓝 m.tgt)

/-- **Inversion**: the sequence condition for `(Ψ', Ψ)` is the exchanged condition on
`M(Ψ, Ψ')`, through `(q, φ, q') ↦ (q', φ⁻¹, q)`. -/
theorem gwIsoPr_seqV1_inv_iff (Ψ Ψ' : C.Uniformizer) (U' : Set Ψ'.O) :
    gwIsoPr_SeqV1 Ψ' Ψ U' ↔ gwIsoPr_SeqV1Inv Ψ Ψ' U' := by
  constructor
  · intro h e he p hp
    obtain ⟨φ, hφ, m, hm⟩ := h (fun k => (e k).inv) he p hp
    exact ⟨φ, hφ, m.inv, hm⟩
  · intro h e he p hp
    obtain ⟨φ, hφ, m, hm⟩ := h (fun k => (e k).inv) he p hp
    exact ⟨φ, hφ, m.inv, hm⟩

/-- The sequence condition passes to smaller sets. -/
theorem gwIsoPr_SeqV1.mono {Ψ Ψ' : C.Uniformizer} {U V : Set Ψ.O} (hUV : U ⊆ V)
    (h : gwIsoPr_SeqV1 Ψ Ψ' V) : gwIsoPr_SeqV1 Ψ Ψ' U :=
  fun e he => h e fun k => hUV (he k)

/-- **The sequence condition for `(Ψ, Ψ)`, with `U = O`**, for every uniformizer: an element
of `M(Ψ, Ψ)` is `(q, Ψ(g, q), g ∗ q)`; along a subsequence `g` is constant, and then the
sources `g⁻¹ ∗ t(h_k)` converge with the targets. -/
theorem gwIsoPr_seqV1_self (Ψ : C.Uniformizer) : gwIsoPr_SeqV1 Ψ Ψ univ := by
  classical
  intro e _ p hp
  have hg : ∀ k, ∃ g : Ψ.G, g • (e k).src = (e k).tgt := fun k => by
    obtain ⟨g, hg, -⟩ := Ψ.exists_smul_eq_mor (e k).src_mor (e k).tgt_mor
    exact ⟨g, hg⟩
  choose g hg using hg
  obtain ⟨g₀, hg₀⟩ := Finite.exists_infinite_fiber g
  have hfr : ∃ᶠ k in atTop, g k = g₀ := by
    rw [Nat.frequently_atTop_iff_infinite]
    exact Set.infinite_coe_iff.1 hg₀
  obtain ⟨φ, hφ, hφg⟩ := Filter.extraction_of_frequently_atTop hfr
  have := Ψ.continuousConstSMul
  refine ⟨φ, hφ, Ψ.hat (g₀, g₀⁻¹ • p), ?_⟩
  have hsrc : (fun k => (e (φ k)).src) = fun k => g₀⁻¹ • (e (φ k)).tgt := by
    funext k
    rw [← hg (φ k), hφg k, inv_smul_smul]
  rw [hsrc, Uniformizer.src_hat]
  exact ((continuous_const_smul g₀⁻¹).tendsto p).comp (hp.comp hφ.tendsto_atTop)

variable (B : C.BasicConstruction)

/-- **The clause of (v1) (2021 Definition 19.4.1 (1)) for one pair `(Ψ, Ψ')` of members of
`F`**: for every `o ∈ O` there is an open `U(o) ∋ o` such that every sequence `h_k` in
`M(Ψ, Ψ')` with `s(h_k) ∈ U(o)` and `t(h_k)` convergent in `O'` has a convergent
subsequence. -/
def gwIsoPr_PairV1 (Ψ Ψ' : B.U.Unif) : Prop :=
  ∀ o : Ψ.1.O, ∃ U : Set Ψ.1.O, IsOpen U ∧ o ∈ U ∧
    ∀ h : ℕ → B.M Ψ Ψ', (∀ k, (h k : Ψ.1.Trans Ψ'.1).src ∈ U) →
      ∀ p : Ψ'.1.O, Tendsto (fun k => (h k : Ψ.1.Trans Ψ'.1).tgt) atTop (𝓝 p) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : B.M Ψ Ψ', Tendsto (h ∘ φ) atTop (𝓝 m)

/-- The sequence condition on `U` gives the convergence in `M(Ψ, Ψ')` asked for by (v1), by the
sequence lemma `exists_tendsto_subseq_of_tendsto_src`. -/
theorem gwIsoPr_conv_of_seq {Ψ Ψ' : B.U.Unif} {U : Set Ψ.1.O}
    (hs : gwIsoPr_SeqV1 Ψ.1 Ψ'.1 U) (h : ℕ → B.M Ψ Ψ')
    (hU : ∀ k, (h k : Ψ.1.Trans Ψ'.1).src ∈ U) (p : Ψ'.1.O)
    (hp : Tendsto (fun k => (h k : Ψ.1.Trans Ψ'.1).tgt) atTop (𝓝 p)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : B.M Ψ Ψ', Tendsto (h ∘ φ) atTop (𝓝 m) := by
  obtain ⟨φ, hφ, a, ha⟩ := hs (fun k => (h k : Ψ.1.Trans Ψ'.1)) hU p hp
  obtain ⟨ψ, hψ, m, -, hm⟩ := B.rep.exists_tendsto_subseq_of_tendsto_src (h ∘ φ) a ha
  exact ⟨φ ∘ ψ, hφ.comp hψ, m, hm⟩

/-- The clause of (v1) for one pair, from the sequence condition near every point. -/
theorem gwIsoPr_pairV1_of_seq {Ψ Ψ' : B.U.Unif}
    (h : ∀ o : Ψ.1.O, ∃ U : Set Ψ.1.O, IsOpen U ∧ o ∈ U ∧ gwIsoPr_SeqV1 Ψ.1 Ψ'.1 U) :
    gwIsoPr_PairV1 B Ψ Ψ' := by
  intro o
  obtain ⟨U, hU, hoU, hs⟩ := h o
  exact ⟨U, hU, hoU, gwIsoPr_conv_of_seq B hs⟩

/-- **(v1) for every pair `(Ψ, Ψ)`**, for every basic construction, with `U(o) = O`. -/
theorem gwIsoPr_pairV1_self (Ψ : B.U.Unif) : gwIsoPr_PairV1 B Ψ Ψ :=
  gwIsoPr_pairV1_of_seq B fun _ => ⟨univ, isOpen_univ, mem_univ _, gwIsoPr_seqV1_self Ψ.1⟩

/-- **(v1) from the sequence condition**: if for every `Ψ` and `o` there is one open
`U(o) ∋ o` on which the sequence condition holds for every `Ψ'`, then (v1) holds. -/
theorem gwIsoPr_propernessV1_of_seq
    (h : ∀ (Ψ : B.U.Unif) (o : Ψ.1.O), ∃ U : Set Ψ.1.O, IsOpen U ∧ o ∈ U ∧
      ∀ Ψ' : B.U.Unif, gwIsoPr_SeqV1 Ψ.1 Ψ'.1 U) : B.PropernessV1 := by
  intro Ψ o
  obtain ⟨U, hU, hoU, hs⟩ := h Ψ o
  exact ⟨U, hU, hoU, fun Ψ' => gwIsoPr_conv_of_seq B (hs Ψ')⟩

/-- **The sequence condition from (v1)**: the sources of a convergent sequence in `M(Ψ, Ψ')`
converge. -/
theorem gwIsoPr_seq_of_propernessV1 (hv : B.PropernessV1) (Ψ : B.U.Unif) (o : Ψ.1.O) :
    ∃ U : Set Ψ.1.O, IsOpen U ∧ o ∈ U ∧ ∀ Ψ' : B.U.Unif, gwIsoPr_SeqV1 Ψ.1 Ψ'.1 U := by
  obtain ⟨U, hU, hoU, hs⟩ := hv Ψ o
  refine ⟨U, hU, hoU, fun Ψ' e he p hp => ?_⟩
  obtain ⟨φ, hφ, m, hm⟩ := hs Ψ' (fun k => (e k : B.M Ψ Ψ')) he p hp
  exact ⟨φ, hφ, (m : Ψ.1.Trans Ψ'.1), ((B.rep.continuous_src Ψ Ψ').tendsto m).comp hm⟩

end Generic

/-! ## 2. The family `{Ψ, Ψ'}` on `gwIsoPb_cat` -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UF" => gwIsoPb_unifF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UO" => gwIsoPb_unifO om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- **(v1) for `(Ψ, Ψ)`** on `gwIsoPb_cat`, for every transition data, with `U(o) = O`. -/
theorem gwIsoPr_pairV1_FF (T : (UP).TransitionData) :
    gwIsoPr_PairV1 (basicOf (UP) T) (UF) (UF) :=
  gwIsoPr_pairV1_self _ _

/-- **(v1) for `(Ψ', Ψ')`** on `gwIsoPb_cat`, for every transition data, with `U(o') = O'`. -/
theorem gwIsoPr_pairV1_OO (T : (UP).TransitionData) :
    gwIsoPr_PairV1 (basicOf (UP) T) (UO) (UO) :=
  gwIsoPr_pairV1_self _ _

/-- **The sequence condition for `(Ψ, Ψ')`**: every `o ∈ O` has an open neighbourhood `U(o)`
such that every sequence in `M(Ψ, Ψ')` with sources in `U(o)` and convergent targets has a
subsequence whose sources converge to the source of an element of `M(Ψ, Ψ')`. -/
def gwIsoPr_MixedV1 : Prop :=
  ∀ o : (ΨF).O, ∃ U : Set (ΨF).O, IsOpen U ∧ o ∈ U ∧ gwIsoPr_SeqV1 (ΨF) (ΨO) U

/-- **The exchanged sequence condition on `M(Ψ, Ψ')`**, which is the sequence condition for
`(Ψ', Ψ)` (`gwIsoPr_seqV1_inv_iff`): every `o' ∈ O'` has an open neighbourhood `U'(o')` such
that every sequence in `M(Ψ, Ψ')` with targets in `U'(o')` and convergent sources has a
subsequence whose targets converge to the target of an element of `M(Ψ, Ψ')`. -/
def gwIsoPr_MixedV1Inv : Prop :=
  ∀ o' : (ΨO).O, ∃ U' : Set (ΨO).O, IsOpen U' ∧ o' ∈ U' ∧ gwIsoPr_SeqV1Inv (ΨF) (ΨO) U'

/-- **Theorem 3.22 for `{Ψ, Ψ'}` from the two conditions on `M(Ψ, Ψ')`**, for every transition
data: the self pairs hold with `U = O`, and the members of `F` are `Ψ` and `Ψ'`. -/
theorem gwIsoPr_theorem_3_22_of_mixed
    (h1 : gwIsoPr_MixedV1 om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (h2 : gwIsoPr_MixedV1Inv om S j hD hS hF hδ0 hδ hβ ha0 ha1) (T : (UP).TransitionData) :
    Theorem_3_22 (UP) T := by
  refine gwIsoPr_propernessV1_of_seq (basicOf (UP) T) fun Ψ o => ?_
  obtain ⟨Ψ, α, hΨ, hat⟩ := Ψ
  rcases hΨ with rfl | rfl
  · obtain ⟨U, hU, hoU, hs⟩ := h1 o
    refine ⟨U, hU, hoU, fun Ψ' => ?_⟩
    obtain ⟨Ψ', α', hΨ', -⟩ := Ψ'
    rcases hΨ' with rfl | rfl
    · exact (gwIsoPr_seqV1_self _).mono (subset_univ _)
    · exact hs
  · obtain ⟨U, hU, hoU, hs⟩ := h2 o
    refine ⟨U, hU, hoU, fun Ψ' => ?_⟩
    obtain ⟨Ψ', α', hΨ', -⟩ := Ψ'
    rcases hΨ' with rfl | rfl
    · exact (gwIsoPr_seqV1_inv_iff _ _ _).2 hs
    · exact (gwIsoPr_seqV1_self _).mono (subset_univ _)

/-- **Theorem 3.22 for `{Ψ, Ψ'}` is the pair of conditions on `M(Ψ, Ψ')`**, for every
transition data: (v1) for `(Ψ, Ψ')` gives `gwIsoPr_MixedV1`, and (v1) for `(Ψ', Ψ)` gives
`gwIsoPr_MixedV1Inv` by inversion. -/
theorem gwIsoPr_theorem_3_22_iff_mixed (T : (UP).TransitionData) :
    Theorem_3_22 (UP) T ↔ gwIsoPr_MixedV1 om S j hD hS hF hδ0 hδ hβ ha0 ha1 ∧
      gwIsoPr_MixedV1Inv om S j hD hS hF hδ0 hδ hβ ha0 ha1 := by
  refine ⟨fun h => ⟨fun o => ?_, fun o' => ?_⟩, fun h =>
    gwIsoPr_theorem_3_22_of_mixed om S j hD hS hF hδ0 hδ hβ ha0 ha1 h.1 h.2 T⟩
  · obtain ⟨U, hU, hoU, hs⟩ := gwIsoPr_seq_of_propernessV1 (basicOf (UP) T) h (UF) o
    exact ⟨U, hU, hoU, hs (UO)⟩
  · obtain ⟨U, hU, hoU, hs⟩ := gwIsoPr_seq_of_propernessV1 (basicOf (UP) T) h (UO) o'
    exact ⟨U, hU, hoU, (gwIsoPr_seqV1_inv_iff _ _ _).1 (hs (UF))⟩

end Pair

end GWMemoir
