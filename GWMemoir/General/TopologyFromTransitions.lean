import GWMemoir.Reductions
import Polyfold.Chapter19.PolyfoldStructureGCT
import Polyfold.Chapter2.LocConnected

/-!
# The topology of the orbit space from the local compatibility of the uniformizers

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.4 (Definition 3.26,
Lemmas 3.28–3.31, Theorem 3.27); J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field
Theory*, §§19.2–19.4.

Let `U` be a uniformizer construction for a groupoidal category `C` for which the local compatibility
Theorem 3.13 holds (`Thm313 U CS`, with the closure properties `CSClosed U CS` of the germs).  No
finiteness condition is made on the family of the uniformizers; the family of all good uniformizing
families of the memoir is of this kind.

* **`orbitTop`**: the topology `T` of Definition 3.26 on the orbit space (Lemma 3.28).
* `isOrbitChart_orbitTop`: `q ↦ [Ψ(q)]` is continuous and open, and its fibres are the orbits of `G`.
* `ObjectsConverge U`: the part of Theorem 3.22 on the objects: if `q_k ∈ U(o)`, `Ψ(q_k) ≅ Ψ'(q'_k)` and
  `q'_k → q'`, then a subsequence of the `q_k` converges to a point `q` with `Ψ(q) ≅ Ψ'(q')`.
* `ImageClosed U`: every `o ∈ O` has a neighbourhood `V` with `cl [Ψ(V)] ⊂ [Ψ(O)]`;
  **`ImageClosed.objectsConverge`**: with Theorem 3.13 this implies `ObjectsConverge U`.
* **`metrizableSpace_orbitTop`**: with `ImageClosed` and second countability the topology is
  metrizable (Lemmas 3.30, 3.31, Theorem 3.27).
* `secondCountableTopology_orbitTop`: it is second countable if countably many second countable
  uniformizers cover the orbit space (the last step of Lemma 3.34).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

universe u

open GroupoidStr (TransitionSet)

variable {C : GroupoidalCategory.{u}} {U : C.UniformizerConstruction} {CS : CSPred U}

/-! ## 1. The topology -/

/-- A morphism `Ψ(q) → Ψ'(q')` as an element of `M(Ψ, Ψ')`. -/
theorem exists_trans_of_π_eq {Ψ Ψ' : C.Uniformizer} {q : Ψ.O} {q' : Ψ'.O}
    (h : C.π (Ψ.obj q) = C.π (Ψ'.obj q')) : ∃ a : Ψ.Trans Ψ', a.src = q ∧ a.tgt = q' := by
  obtain ⟨φ, hs, ht⟩ := C.π_eq_π_iff.1 h
  exact ⟨⟨q, φ, q', hs, ht⟩, rfl, rfl⟩

/-- Near the source of a morphism `a : Ψ(q) → Ψ'(q')` every `Ψ(p)` is isomorphic to some `Ψ'(p')` with
`p'` near `q'` (Theorem 3.13). -/
theorem exists_nbhd_of_germs (H : Thm313 U CS) {Ψ Ψ' : U.Unif} (a : Ψ.1.Trans Ψ'.1) {V' : Set Ψ'.1.O}
    (hV' : IsOpen V') (ha : a.tgt ∈ V') : ∃ N : Set Ψ.1.O, IsOpen N ∧ a.src ∈ N ∧
      ∀ q ∈ N, ∃ p ∈ V', C.π (Ψ.1.obj q) = C.π (Ψ'.1.obj p) := by
  obtain ⟨V, Φ, hg⟩ := (H Ψ Ψ' a).1
  refine ⟨V ∩ (fun q => (Φ q).tgt) ⁻¹' V', hg.continuousOn.isOpen_inter_preimage hg.isOpen hV',
    ⟨hg.2.1, ?_⟩, fun q hq => ⟨_, hq.2, ?_⟩⟩
  · change (Φ a.src).tgt ∈ V'
    rw [hg.2.2.1]
    exact ha
  · have e := π_obj_src_eq_π_obj_tgt (Φ q)
    rwa [hg.2.2.2.1 q hq.1] at e

/-- **Lemma 3.28, finite intersections.** -/
theorem natOpen_inter_of_germs (H : Thm313 U CS) {W₁ W₂ : Set C.OrbitSpace} (h₁ : U.NatOpen W₁)
    (h₂ : U.NatOpen W₂) : U.NatOpen (W₁ ∩ W₂) := by
  rintro z ⟨hz₁, hz₂⟩
  obtain ⟨α₁, hα₁, Ψ₁, hΨ₁, o₁, ho₁, V₁, hV₁, hoV₁, hsub₁⟩ := h₁ z hz₁
  obtain ⟨α₂, hα₂, Ψ₂, hΨ₂, o₂, ho₂, V₂, hV₂, hoV₂, hsub₂⟩ := h₂ z hz₂
  obtain ⟨h, rfl, rfl⟩ := exists_trans_of_π_eq (Ψ := Ψ₁) (Ψ' := Ψ₂) (q := o₁) (q' := o₂)
    ((congrArg C.π ho₁).trans ((hα₁.trans hα₂.symm).trans (congrArg C.π ho₂).symm))
  obtain ⟨N, hN, hoN, hNf⟩ := exists_nbhd_of_germs H (Ψ := ⟨Ψ₁, α₁, hΨ₁⟩) (Ψ' := ⟨Ψ₂, α₂, hΨ₂⟩) h hV₂ hoV₂
  refine ⟨α₁, hα₁, Ψ₁, hΨ₁, _, ho₁, N ∩ V₁, hN.inter hV₁, ⟨hoN, hoV₁⟩, ?_⟩
  rintro _ ⟨q, ⟨hqN, hqV⟩, rfl⟩
  obtain ⟨p, hp, e⟩ := hNf q hqN
  refine ⟨hsub₁ ⟨q, hqV, rfl⟩, ?_⟩
  change C.π (Ψ₁.obj q) ∈ W₂
  rw [show C.π (Ψ₁.obj q) = C.π (Ψ₂.obj p) from e]
  exact hsub₂ ⟨p, hp, rfl⟩

/-- **The natural topology `T`** of the orbit space (Definition 3.26, Lemma 3.28). -/
@[reducible] def orbitTop (H : Thm313 U CS) (hB : U.HasClassUniformizers) :
    TopologicalSpace C.OrbitSpace where
  IsOpen := U.NatOpen
  isOpen_univ := U.natOpen_univ_iff.2 hB
  isOpen_inter _ _ := natOpen_inter_of_germs H
  isOpen_sUnion _ := U.natOpen_sUnion

/-- The topology is the one defined by any transition data. -/
theorem natTop_eq_orbitTop (H : Thm313 U CS) (hB : U.HasClassUniformizers)
    (F : U.TransitionConstruction) :
    BasicConstruction.natTop (⟨U, F⟩ : C.BasicConstruction) hB = orbitTop H hB := rfl

section Charts

variable (H : Thm313 U CS) (hB : U.HasClassUniformizers)

/-- **The maps `q ↦ [Ψ(q)]` are open.** -/
theorem isOpen_image_orbitTop (Ψ : U.Unif) {V : Set Ψ.1.O} (hV : IsOpen V) :
    IsOpen[orbitTop H hB] ((fun q => C.π (Ψ.1.obj q)) '' V) := by
  rintro _ ⟨o, hoV, rfl⟩
  obtain ⟨α', hα', Ψ', hΨ'⟩ := hB (C.π (Ψ.1.obj o))
  obtain ⟨o', ho'⟩ := U.isAt α' Ψ' hΨ'
  obtain ⟨h, rfl, rfl⟩ := exists_trans_of_π_eq (Ψ := Ψ') (Ψ' := Ψ.1) (q := o') (q' := o)
    ((congrArg C.π ho').trans hα')
  obtain ⟨N, hN, hoN, hNf⟩ := exists_nbhd_of_germs H (Ψ := ⟨Ψ', α', hΨ'⟩) (Ψ' := Ψ) h hV hoV
  refine ⟨α', hα', Ψ', hΨ', _, ho', N, hN, hoN, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hp, e⟩ := hNf q hq
  exact ⟨p, hp, e.symm⟩

/-- **The maps `q ↦ [Ψ(q)]` are continuous.** -/
theorem continuous_orbitTop (Ψ : U.Unif) :
    Continuous[_, orbitTop H hB] fun q : Ψ.1.O => C.π (Ψ.1.obj q) := by
  let _inst := orbitTop H hB
  refine continuous_def.2 fun W hW => isOpen_iff_forall_mem_open.2 fun q hq => ?_
  obtain ⟨α', hα', Ψ', hΨ', o', ho', V', hV', hoV', hsub'⟩ := hW _ hq
  obtain ⟨h, rfl, rfl⟩ := exists_trans_of_π_eq (Ψ := Ψ.1) (Ψ' := Ψ') (q := q) (q' := o')
    (hα'.symm.trans (congrArg C.π ho').symm)
  obtain ⟨N, hN, hqN, hNf⟩ := exists_nbhd_of_germs H (Ψ := Ψ) (Ψ' := ⟨Ψ', α', hΨ'⟩) h hV' hoV'
  refine ⟨N, fun p hp => ?_, hN, hqN⟩
  obtain ⟨p', hp', e⟩ := hNf p hp
  change C.π (Ψ.1.obj p) ∈ W
  rw [e]
  exact hsub' ⟨p', hp', rfl⟩

/-- **`q ↦ [Ψ(q)]` is an orbit chart**: continuous, open, and its fibres are the orbits of `G`. -/
theorem isOrbitChart_orbitTop (Ψ : U.Unif) :
    @Chapter19.IsOrbitChart Ψ.1.G _ Ψ.1.O _ _ C.OrbitSpace (orbitTop H hB)
      (fun q => C.π (Ψ.1.obj q)) := by
  let _inst := orbitTop H hB
  refine ⟨continuous_orbitTop H hB Ψ, fun V hV => isOpen_image_orbitTop H hB Ψ hV,
    fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · obtain ⟨φ, hs, ht⟩ := (C.π_eq_π_iff).1 hxy
    obtain ⟨g, hg, -⟩ := Ψ.1.exists_smul_eq_mor hs ht
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    exact (C.π_eq_π_iff).2 ⟨Ψ.1.mor (g, x), Ψ.1.src_mor _, Ψ.1.tgt_mor _⟩

include hB in
/-- The uniformizers cover the orbit space. -/
theorem exists_unif_eq (z : C.OrbitSpace) : ∃ (Ψ : U.Unif) (q : Ψ.1.O), C.π (Ψ.1.obj q) = z := by
  obtain ⟨α, rfl, Ψ, hΨ⟩ := hB z
  obtain ⟨o, ho⟩ := U.isAt α Ψ hΨ
  exact ⟨⟨Ψ, α, hΨ⟩, o, congrArg C.π ho⟩

end Charts

/-! ## 2. Properness -/

variable (U) in
/-- **The part of Theorem 3.22 on the objects**: every `o ∈ O` has an open neighbourhood `U(o)` such that
for `q_k ∈ U(o)`, `q'_k → q'` and `Ψ(q_k) ≅ Ψ'(q'_k)` a subsequence of `q_k` converges to a point `q` of `O` with
`Ψ(q) ≅ Ψ'(q')`. -/
def ObjectsConverge : Prop :=
  ∀ (Ψ : U.Unif) (o : Ψ.1.O), ∃ V : Set Ψ.1.O, IsOpen V ∧ o ∈ V ∧
    ∀ (Ψ' : U.Unif) (q : ℕ → Ψ.1.O) (q' : ℕ → Ψ'.1.O) (p' : Ψ'.1.O), (∀ k, q k ∈ V) →
      Tendsto q' atTop (𝓝 p') → (∀ k, C.π (Ψ.1.obj (q k)) = C.π (Ψ'.1.obj (q' k))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p : Ψ.1.O, Tendsto (q ∘ φ) atTop (𝓝 p) ∧
          C.π (Ψ.1.obj p) = C.π (Ψ'.1.obj p')

variable (U) in
/-- **Every `o ∈ O` has a neighbourhood `V` with `cl [Ψ(V)] ⊂ [Ψ(O)]`**, in terms of sequences: if `q_k ∈ V`,
`q'_k → q'` and `Ψ(q_k) ≅ Ψ'(q'_k)`, then `Ψ'(q')` is isomorphic to an object `Ψ(q)`. -/
def ImageClosed : Prop :=
  ∀ (Ψ : U.Unif) (o : Ψ.1.O), ∃ V : Set Ψ.1.O, IsOpen V ∧ o ∈ V ∧
    ∀ (Ψ' : U.Unif) (q : ℕ → Ψ.1.O) (q' : ℕ → Ψ'.1.O) (p' : Ψ'.1.O), (∀ k, q k ∈ V) →
      Tendsto q' atTop (𝓝 p') → (∀ k, C.π (Ψ.1.obj (q k)) = C.π (Ψ'.1.obj (q' k))) →
        ∃ p : Ψ.1.O, C.π (Ψ.1.obj p) = C.π (Ψ'.1.obj p')

theorem ObjectsConverge.imageClosed (h : ObjectsConverge U) : ImageClosed U := fun Ψ o => by
  obtain ⟨V, hV, hoV, hc⟩ := h Ψ o
  refine ⟨V, hV, hoV, fun Ψ' q q' p' h1 h2 h3 => ?_⟩
  obtain ⟨-, -, p, -, hp⟩ := hc Ψ' q q' p' h1 h2 h3
  exact ⟨p, hp⟩

/-- `cl [Ψ(V)] ⊂ [Ψ(O)]` for a neighbourhood `V` of `o`. -/
theorem orbitChartV2_of_imageClosed (H : Thm313 U CS) (hB : U.HasClassUniformizers)
    (hP : ImageClosed U) (Ψ : U.Unif) (o : Ψ.1.O) :
    @Chapter19.OrbitChartV2 Ψ.1.O _ C.OrbitSpace (orbitTop H hB) (fun q => C.π (Ψ.1.obj q)) o := by
  let _inst := orbitTop H hB
  obtain ⟨V, hV, hoV, hc⟩ := hP Ψ o
  refine ⟨V, hV, hoV, fun z hz => ?_⟩
  obtain ⟨Ψ', p', rfl⟩ := exists_unif_eq hB z
  have := Ψ'.1.P.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric Ψ'.1.O
  have h1 : ∀ k : ℕ, ∃ q ∈ V, ∃ q' ∈ Metric.ball p' (1 / ((k : ℝ) + 1)),
      C.π (Ψ.1.obj q) = C.π (Ψ'.1.obj q') := fun k => by
    have ho := isOpen_image_orbitTop H hB Ψ' (Metric.isOpen_ball (x := p') (ε := 1 / ((k : ℝ) + 1)))
    obtain ⟨_, ⟨q', hq', rfl⟩, q, hq, e⟩ := mem_closure_iff.1 hz _ ho
      ⟨p', Metric.mem_ball_self (by positivity), rfl⟩
    exact ⟨q, hq, q', hq', e⟩
  choose q hq q' hq' e using h1
  have ht : Tendsto q' atTop (𝓝 p') := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (hq' k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨p, hp⟩ := hc Ψ' q q' p' hq ht e
  exact ⟨p, hp⟩

/-- **The convergence of a subsequence from the existence of the limit object**: near the limit the classes
determine the parameters up to the finite group `G`. -/
theorem ImageClosed.objectsConverge (hP : ImageClosed U) (H : Thm313 U CS)
    (hB : U.HasClassUniformizers) : ObjectsConverge U := by
  let _inst := orbitTop H hB
  intro Ψ o
  obtain ⟨V, hV, hoV, hc⟩ := hP Ψ o
  refine ⟨V, hV, hoV, fun Ψ' q q' p' h1 h2 h3 => ?_⟩
  obtain ⟨p, hp⟩ := hc Ψ' q q' p' h1 h2 h3
  have := Ψ.1.continuousConstSMul
  have := Ψ.1.P.metrizableSpace
  have hch := isOrbitChart_orbitTop H hB Ψ
  have h4 : Tendsto (fun k => C.π (Ψ.1.obj (q k))) atTop (𝓝 (C.π (Ψ.1.obj p))) := by
    rw [hp]
    exact (((continuous_orbitTop H hB Ψ').tendsto p').comp h2).congr fun k => (h3 k).symm
  -- for a neighbourhood `N` of `p` a translate of `q_k` lies in `N` for large `k`
  have h5 : ∀ N ∈ 𝓝 p, ∀ᶠ k in atTop, ∃ g : Ψ.1.G, g • q k ∈ N := fun N hN => by
    filter_upwards [h4.eventually (hch.isOpenMap.image_mem_nhds hN)] with k hk
    obtain ⟨n, hn, e⟩ := hk
    obtain ⟨g, hg⟩ := (hch.eq_iff _ _).1 e.symm
    exact ⟨g, hg ▸ hn⟩
  let _ := TopologicalSpace.metrizableSpaceMetric Ψ.1.O
  have h6 : ∀ j : ℕ, ∀ᶠ k in atTop, ∃ g : Ψ.1.G, dist (g • q k) p < 1 / ((j : ℝ) + 1) := fun j =>
    h5 _ (Metric.ball_mem_nhds p (by positivity))
  obtain ⟨φ, hφ, hφ'⟩ := Filter.extraction_forall_of_eventually h6
  choose g hg using hφ'
  obtain ⟨g₀, hg₀⟩ := Finite.exists_infinite_fiber g
  obtain ⟨χ, hχ, hχg⟩ := Filter.extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hg₀))
  have h7 : Tendsto (fun j => g₀ • q (φ (χ j))) atTop (𝓝 p) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hχ.tendsto_atTop))
    have h8 := hg (χ j)
    rw [show g (χ j) = g₀ from hχg j] at h8
    exact h8.le
  refine ⟨φ ∘ χ, hφ.comp hχ, g₀⁻¹ • p, ?_, ?_⟩
  · refine (((continuous_const_smul g₀⁻¹).tendsto p).comp h7).congr fun j => ?_
    exact inv_smul_smul g₀ _
  · exact (hch.apply_smul g₀⁻¹ p).trans hp

/-- **Lemma 3.34, last step**: the topology is second countable if countably many second countable
uniformizers cover the orbit space. -/
theorem secondCountableTopology_orbitTop (H : Thm313 U CS) (hB : U.HasClassUniformizers)
    {ι : Type*} [Countable ι] (Ψ : ι → U.Unif) (hsc : ∀ i, SecondCountableTopology (Ψ i).1.O)
    (hcov : ∀ z : C.OrbitSpace, ∃ (i : ι) (q : (Ψ i).1.O), C.π ((Ψ i).1.obj q) = z) :
    @SecondCountableTopology _ (orbitTop H hB) := by
  let _inst := orbitTop H hB
  let f : (Σ i, (Ψ i).1.O) → C.OrbitSpace := fun x => C.π ((Ψ x.1).1.obj x.2)
  have hf : IsOpenQuotientMap f := by
    refine ⟨fun z => ?_, continuous_sigma fun i => continuous_orbitTop H hB (Ψ i),
      isOpenMap_sigma.2 fun i V hV => isOpen_image_orbitTop H hB (Ψ i) hV⟩
    obtain ⟨i, q, h⟩ := hcov z
    exact ⟨⟨i, q⟩, h⟩
  exact hf.isQuotientMap.secondCountableTopology hf.isOpenMap

/-- **The natural topology is metrizable** (Lemmas 3.30, 3.31 and Theorem 3.27). -/
theorem metrizableSpace_orbitTop (H : Thm313 U CS) (hB : U.HasClassUniformizers)
    (hP : ImageClosed U) (hsc : @SecondCountableTopology _ (orbitTop H hB)) :
    @TopologicalSpace.MetrizableSpace _ (orbitTop H hB) := by
  let _inst := orbitTop H hB
  have : ∀ Ψ : U.Unif, ContinuousConstSMul Ψ.1.G Ψ.1.O := fun Ψ => Ψ.1.continuousConstSMul
  have : ∀ Ψ : U.Unif, TopologicalSpace.MetrizableSpace Ψ.1.O := fun Ψ => Ψ.1.P.metrizableSpace
  exact Chapter19.metrizableSpace_of_orbitCharts_secondCountable (G := fun Ψ : U.Unif => Ψ.1.G)
    (O := fun Ψ : U.Unif => Ψ.1.O) (π := fun Ψ q => C.π (Ψ.1.obj q))
    (isOrbitChart_orbitTop H hB) (exists_unif_eq hB)
    (orbitChartV2_of_imageClosed H hB hP)

end GWMemoir.General
