import GWMemoir.General.TopologyTransitionData
import GWMemoir.G1YC3

/-!
# The polyfold structure of the orbit space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§3.3–3.5 (Theorems 3.22, 3.27,
3.35) and Theorem 1.6; J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*,
Theorems 19.2.2, 19.5.3, Definitions 7.2.1, 19.5.6.

* `propernessV1_of_objectsConverge`: **Theorem 3.22** in the form of the book (a subsequence of the
  morphisms converges in `M(Ψ, Ψ')`) from the convergence of the objects.
* **`PolyfoldData U CS`**: the conditions on a uniformizer construction: every class has a uniformizer
  (Proposition 3.10), Theorem 3.13, the closure condition of Theorem 3.22, a countable cover by
  second countable uniformizers (Lemma 3.34), and an element of the group which fixes a smooth point and acts
  trivially on the tangent space is the identity.  The family may be infinite at every point.
* `PolyfoldData.metrizable` (Theorem 3.27), `PolyfoldData.T` (transition data), `PolyfoldData.theorem_3_22`,
  `PolyfoldData.gct`, `PolyfoldData.construction`.
* **`PolyfoldData.polyfold`**: Theorem 1.6: the orbit space with its natural topology is metrizable and
  carries a polyfold structure, the isotropy groups are the automorphism groups of the objects.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

universe u

open GroupoidStr (TransitionSet)
open BasicConstruction (toPolyfoldConstruction)

/-! ## 1. Theorem 3.22 -/

/-- **Theorem 3.22 from the convergence of the objects.**  The morphisms with sources near `p` are values
of the finitely many germs through the morphisms at `p`. -/
theorem propernessV1_of_objectsConverge {C : GroupoidalCategory.{u}} (B : C.BasicConstruction)
    (hP : ObjectsConverge B.U) : B.PropernessV1 := by
  intro Ψ o
  obtain ⟨V, hV, hoV, hc⟩ := hP Ψ o
  refine ⟨V, hV, hoV, fun Ψ' h hs p' ht => ?_⟩
  obtain ⟨φ, hφ, p, hp, e⟩ := hc Ψ' (fun k => (h k : Ψ.1.Trans Ψ'.1).src)
    (fun k => (h k : Ψ.1.Trans Ψ'.1).tgt) p' hs ht fun k => π_obj_src_eq_π_obj_tgt _
  obtain ⟨a, ha, -⟩ := exists_trans_of_π_eq e
  obtain ⟨N, hN, haN, hNx⟩ := B.rep.exists_nbhd_eq_map a
  rw [ha] at haN
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hp.eventually (hN.mem_nhds haN))
  have h1 : ∀ k : ℕ, ∃ b : {b : Ψ.1.Trans Ψ'.1 // b.src = a.src},
      (h (φ (k + K)) : Ψ.1.Trans Ψ'.1) = B.rep.map Ψ Ψ' b.1 (h (φ (k + K)) : Ψ.1.Trans Ψ'.1).src := by
    intro k
    obtain ⟨b, hb, -, hx⟩ := hNx (h (φ (k + K))) (hK _ (Nat.le_add_left _ _))
    exact ⟨⟨b, hb⟩, hx⟩
  choose b hb using h1
  have : Finite {b : Ψ.1.Trans Ψ'.1 // b.src = a.src} :=
    Finite.of_equiv _ (Ψ.1.fiberEquiv a)
  obtain ⟨b₀, hb₀⟩ := Finite.exists_infinite_fiber b
  have hinf : (b ⁻¹' {b₀}).Infinite := infinite_coe_iff.1 hb₀
  obtain ⟨χ, hχ, hχb⟩ := Filter.extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 hinf)
  have hmono : StrictMono fun k => φ (χ k + K) := hφ.comp fun i j hij => by
    have := hχ hij
    omega
  refine ⟨_, hmono, B.rep.toTr b₀.1, ?_⟩
  have hsrc : b₀.1.src = p := b₀.2.trans ha
  have hcont := B.rep.continuousAt_map (Ψ := Ψ) (Ψ' := Ψ') b₀.1 (B.rep.mem_dom Ψ Ψ' b₀.1)
  have h2 : Tendsto (fun k => (h (φ (χ k + K)) : Ψ.1.Trans Ψ'.1).src) atTop (𝓝 b₀.1.src) := by
    rw [hsrc]
    exact hp.comp ((tendsto_add_atTop_nat K).comp hχ.tendsto_atTop)
  have h3 := hcont.tendsto.comp h2
  rw [B.rep.map_src] at h3
  refine h3.congr fun k => ?_
  have := hb (χ k)
  rw [show b (χ k) = b₀ from hχb k] at this
  exact this.symm

/-! ## 2. The conditions and the polyfold structure -/

variable {C : GroupoidalCategory.{1}}

/-- **The conditions on a uniformizer construction** which give a polyfold structure on the orbit space. -/
structure PolyfoldData (U : C.UniformizerConstruction) (CS : CSPred U) : Prop where
  /-- Every isomorphism class has a uniformizer (Proposition 3.10). -/
  cover : U.HasClassUniformizers
  /-- Theorem 3.13. -/
  compatible : Thm313 U CS
  /-- The germs of Theorem 3.13 may be composed, inverted and translated by the groups. -/
  germs : CSClosed U CS
  /-- Every point of `O` has a neighbourhood `V` with `cl [Ψ(V)] ⊂ [Ψ(O)]` (Theorem 3.22). -/
  imageClosed : ImageClosed U
  /-- Countably many second countable uniformizers cover the orbit space (Lemma 3.34). -/
  countable : ∃ 𝒞 : Set U.Unif, 𝒞.Countable ∧ (∀ Ψ ∈ 𝒞, SecondCountableTopology Ψ.1.O) ∧
    ∀ z : C.OrbitSpace, ∃ Ψ ∈ 𝒞, ∃ q : Ψ.1.O, C.π (Ψ.1.obj q) = z
  /-- An element of the group which fixes a smooth point and its tangent space is the identity. -/
  faithful : ∀ (Ψ : U.Unif) (y : Ψ.1.P.SmoothLevel), IsTangentFaithfulAt Ψ.1 y

namespace PolyfoldData

variable {U : C.UniformizerConstruction} {CS : CSPred U} (D : PolyfoldData U CS)
include D

/-- **The natural topology is second countable** (Lemma 3.34). -/
theorem secondCountable : @SecondCountableTopology _ (orbitTop D.compatible D.cover) := by
  obtain ⟨𝒞, h0, h1, h2⟩ := D.countable
  have := h0.to_subtype
  exact secondCountableTopology_orbitTop D.compatible D.cover (fun Ψ : 𝒞 => Ψ.1) (fun Ψ => h1 Ψ.1 Ψ.2)
    fun z => let ⟨Ψ, hΨ, q, h⟩ := h2 z; ⟨⟨Ψ, hΨ⟩, q, h⟩

/-- **The natural topology of the orbit space is metrizable** (Theorem 3.27). -/
theorem metrizable : @TopologicalSpace.MetrizableSpace _ (orbitTop D.compatible D.cover) :=
  metrizableSpace_orbitTop D.compatible D.cover D.imageClosed D.secondCountable

/-- **The transition data** of the family of all uniformizers. -/
def T : U.TransitionData :=
  transitionDataOfMetrizable D.compatible D.germs D.cover D.metrizable

/-- The maps of the transition data are the germs of Theorem 3.13. -/
theorem T_germ {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) :
    ∃ V, D.T.dom Ψ Ψ' h ⊆ V ∧ TransGerm U CS Ψ Ψ' h V (D.T.map Ψ Ψ' h) :=
  transitionDataOfMetrizable_germ D.compatible D.germs D.cover D.metrizable h

/-- **Theorem 3.22.** -/
theorem theorem_3_22 : Theorem_3_22 U D.T := propernessV1_of_objectsConverge (basicOf U D.T)
  (D.imageClosed.objectsConverge D.compatible D.cover)

/-- The natural topology defined by the transition data is metrizable. -/
theorem metrizable_natTop :
    @TopologicalSpace.MetrizableSpace C.OrbitSpace ((basicOf U D.T).natTop D.cover) := D.metrizable

/-- **The GCT**: the category with the natural topology of its orbit space. -/
abbrev gct : GCT.{1} := (basicOf U D.T).toGCTOfMetrizable D.cover D.metrizable_natTop

/-- **The polyfold construction** given by all uniformizers of the family. -/
abbrev construction : D.gct.PolyfoldConstruction :=
  toPolyfoldConstruction (B := basicOf U D.T) D.metrizable_natTop

/-- The uniformizers are locally faithful. -/
theorem locallyFaithful (Ψ : U.Unif) : IsLocallyFaithful Ψ.1 := g1yc_locallyFaithful (D.faithful Ψ)

/-- (ZHOU), effectiveness and the polyfold class. -/
theorem isZhou_isEffective : (basicOf U D.T).IsZhou ∧ D.construction.IsZhou ∧
    D.construction.IsEffective ∧ Nonempty (PolyfoldClass D.gct.toGroupoidStr.OrbitSpace) :=
  polyfold_isZhou_isEffective (basicOf U D.T) D.cover D.metrizable_natTop
    (fun α Ψ hΨ y => D.faithful ⟨Ψ, α, hΨ⟩ y) fun α Ψ hΨ => D.locallyFaithful ⟨Ψ, α, hΨ⟩

/-- **The polyfold structure of the orbit space** (Theorem 1.6, Theorem 3.35): the natural topology
is metrizable and second countable, there is a polyfold class, given by the uniformizers of the
construction, it is effective and has (ZHOU), the isotropy group of a model at `(i, q)` is the
automorphism group of `Ψ_i(q)`, and the automorphism group of an object is the stabilizer of a point
of a uniformizer. -/
theorem polyfold :
    @TopologicalSpace.MetrizableSpace C.OrbitSpace (orbitTop D.compatible D.cover) ∧
    @SecondCountableTopology C.OrbitSpace (orbitTop D.compatible D.cover) ∧
    D.construction.IsZhou ∧ D.construction.IsEffective ∧
    Nonempty (PolyfoldClass D.gct.toGroupoidStr.OrbitSpace) ∧
    (∀ (ι : Type 1) (Ψ : ι → D.construction.Unif) (x : D.construction.ModelObj Ψ),
      Nonempty ((D.construction.modelEpGroupoid Ψ).Isotropy x ≃*
        C.toGroupoidStr.Isotropy (show C.Obj from (Ψ x.1).1.obj x.2))) ∧
    ∀ α : C.Obj, ∃ (Ψ : U.Unif) (q : Ψ.1.O), C.π (Ψ.1.obj q) = C.π α ∧
      Nonempty (MulAction.stabilizer Ψ.1.G q ≃* C.toGroupoidStr.Isotropy α) := by
  obtain ⟨-, h1, h2, h3⟩ := D.isZhou_isEffective
  refine ⟨D.metrizable, D.secondCountable, h1, h2, h3, fun ι Ψ x => ?_, fun α => ?_⟩
  · exact g1yc_isotropy_equiv (D.construction.modelFunctor Ψ) (D.construction.modelFunctor_full Ψ)
      (D.construction.modelFunctor_faithful Ψ) x
  · obtain ⟨Ψ, q, h⟩ := exists_unif_eq D.cover (C.π α)
    obtain ⟨φ, hs, ht⟩ := C.π_eq_π_iff.1 h
    exact ⟨Ψ, q, h, ⟨(g1ycStabEquiv Ψ.1 q).trans (C.toGroupoidStr.isotropyConj φ hs ht)⟩⟩

end PolyfoldData

end GWMemoir.General
