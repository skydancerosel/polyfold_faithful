import GWMemoir.General.SectionClassRep

/-!
# Bounded operators into the section spaces from qualitative regularity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66 and §3.1: the operators
between the spaces `H^{3,δ₀}_c(S, u^*TQ)` which occur in the memoir (the change of the atlas, the
action of an isomorphism, the cut-off of a section) are given by formulas for the sections; that
they are bounded on each level follows, by the closed graph theorem, from the fact that they map
sections of class `(3 + n, δ_n)` to such sections.

* `HolAtlas.toSec`: the section with given representatives, as a linear map on
  `H^{3,δ₀}_c(S, u^*TQ)`; `HolAtlas.continuous_toSec`: its values depend continuously on the
  representatives.
* **`HolAtlas.exists_clm`**: a linear family `v ↦ s(v)` of sections of class `(3 + n, δ_n)`,
  parametrized by a Banach space, with `s(v)(y)` continuous in `v`, is given by a bounded operator
  into level `n` of the space of the representatives.
* **`HolAtlas.exists_scOperator`**: a linear map between sections along `u : S → Q` and
  `u' : S' → Q'`, continuous at every point, which preserves the matching condition and the
  classes `(3 + n, δ_n)`, is an sc-operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']
  {m' : ℕ} {X' : NodalSurface m'} {u' : X'.S → Q'}

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-! ## 1. The section with given representatives -/

section ToSec

variable (hu : Continuous u)

/-- The section represented by an element of `H^{3,δ₀}_c(S, u^*TQ)`. -/
def toSec : A.sectionSpace δ h0 hmono →ₗ[ℝ] Section E X where
  toFun v := ((mem_sectionSpace hu).1 v.2).choose
  map_add' v w := by
    obtain ⟨h1, -, h3⟩ := ((mem_sectionSpace hu).1 v.2).choose_spec
    obtain ⟨k1, -, k3⟩ := ((mem_sectionSpace hu).1 w.2).choose_spec
    obtain ⟨l1, -, l3⟩ := ((mem_sectionSpace hu).1 (v + w).2).choose_spec
    exact IsRep.section_unique hu l1 (h1.add k1) l3 (h3.add k3)
  map_smul' c v := by
    obtain ⟨h1, -, h3⟩ := ((mem_sectionSpace hu).1 v.2).choose_spec
    obtain ⟨l1, -, l3⟩ := ((mem_sectionSpace hu).1 (c • v).2).choose_spec
    exact IsRep.section_unique hu l1 (h1.smul c) l3 (h3.smul c)

variable (v : A.sectionSpace δ h0 hmono)

lemma isContSection_toSec : IsContSection u (toSec hu v) :=
  ((mem_sectionSpace hu).1 v.2).choose_spec.1

lemma isMatchingSection_toSec : IsMatchingSection X (toSec hu v) :=
  ((mem_sectionSpace hu).1 v.2).choose_spec.2.1

lemma isRep_toSec : IsRep (toSec hu v) v.1 := ((mem_sectionSpace hu).1 v.2).choose_spec.2.2

variable {v} in
lemma toSec_eq {η : Section E X} (hc : IsContSection u η) (h : IsRep η v.1) : toSec hu v = η :=
  IsRep.section_unique hu (isContSection_toSec hu v) hc (isRep_toSec hu v) h

/-- **The values of the section depend continuously on the representatives.** -/
theorem continuous_toSec (y : X.S) :
    Continuous fun v : A.sectionSpace δ h0 hmono => (toSec hu v y : E) := by
  obtain ⟨C, hC⟩ := exists_eval_bound (A := A) (δ := δ) (h0 := h0) (hmono := hmono) hu y
  exact AddMonoidHomClass.continuous_of_bound
    ((LinearMap.proj (R := ℝ) (φ := fun _ : X.S => E) y).comp (toSec hu)) C
    fun v => hC (isContSection_toSec hu v) (isRep_toSec hu v)

end ToSec

/-! ## 2. The closed graph -/

/-- **Bounded operators from qualitative regularity.** -/
theorem exists_clm (hA : A.IsSeparated) {n : ℕ} (hu : MapClass (E := E) (3 + n) (δ n) u)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (s : V →ₗ[ℝ] Section E X) (hs : ∀ y, Continuous fun v => (s v y : E))
    (hcl : ∀ v, SecClass (3 + n) (δ n) u (s v)) :
    ∃ T : V →L[ℝ] (A.blocks δ h0 hmono) n,
      ∀ v, IsRep (s v) ((A.blocks δ h0 hmono).toBase n (T v)) := by
  have hc : ∀ v, IsContSection u (s v) := fun v =>
    (hcl v).isContSection (Nat.le_add_right 3 n) hu.continuous
  choose t ht using fun v => exists_rep_of_secClass (h0 := h0) (hmono := hmono) hA hu (hcl v)
  let T : V →ₗ[ℝ] (A.blocks δ h0 hmono) n :=
    { toFun := t
      map_add' := fun v w => (A.blocks δ h0 hmono).toBase_injective n (by
        have h1 := (ht v).add (ht w)
        rw [← map_add, ← map_add] at h1
        exact (ht (v + w)).unique h1)
      map_smul' := fun c v => (A.blocks δ h0 hmono).toBase_injective n (by
        have h1 := (ht v).smul c
        rw [← map_smul, ← map_smul] at h1
        exact (ht (c • v)).unique h1) }
  have hT : Continuous T := by
    refine LinearMap.continuous_of_seq_closed_graph T fun v x w hv hw => ?_
    have h1 : Tendsto (fun j => (A.blocks δ h0 hmono).toBase n (T (v j))) atTop
        (𝓝 ((A.blocks δ h0 hmono).toBase n w)) :=
      (((A.blocks δ h0 hmono).toBase n).continuous.tendsto w).comp hw
    obtain ⟨η', h2, h3, h4⟩ := exists_limit_section hu.continuous h1 (fun j => hc (v j))
      fun j => ht (v j)
    have h5 : η' = s x := funext fun y =>
      tendsto_nhds_unique (h4 y) (((hs y).tendsto x).comp hv)
    rw [h5] at h3
    exact (A.blocks δ h0 hmono).toBase_injective n (h3.unique (ht x))
  exact ⟨⟨T, hT⟩, ht⟩

/-- **Sc-operators from qualitative regularity.** -/
theorem exists_scOperator {A' : HolAtlas (E := E) X' u'} (hA' : A'.IsSeparated)
    (hu : Continuous u) (hu' : ∀ n, MapClass (E := E) (3 + n) (δ n) u')
    (hd : A.SectionsDense δ h0 hmono) (hd' : A'.SectionsDense δ h0 hmono)
    (Φ : Section E X →ₗ[ℝ] Section E X')
    (hΦ : ∀ y, Continuous fun η : X.S → E => (Φ η y : E))
    (hm : ∀ η, IsMatchingSection X η → IsMatchingSection X' (Φ η))
    (hcl : ∀ n η, IsMatchingSection X η → SecClass (3 + n) (δ n) u η →
      SecClass (3 + n) (δ n) u' (Φ η)) :
    ∃ T : ScOperator (A.sectionSc δ h0 hmono hd) (A'.sectionSc δ h0 hmono hd'),
      ∀ (η : Section E X) (v : (A.sectionSc δ h0 hmono hd) 0), IsContSection u η →
        IsRep η v.1 → IsRep (Φ η) (T 0 v).1 := by
  -- the section of an element of level `n`
  let b : ∀ n, (A.sectionSc δ h0 hmono hd) n → A.sectionSpace δ h0 hmono := fun n v =>
    ⟨(A.blocks δ h0 hmono).toBase n v.1, v.2⟩
  have hb : ∀ n, Continuous (b n) := fun n =>
    (((A.blocks δ h0 hmono).toBase n).continuous.comp continuous_subtype_val).subtype_mk _
  let s : ∀ n, (A.sectionSc δ h0 hmono hd) n →ₗ[ℝ] Section E X' := fun n =>
    { toFun := fun v => Φ (toSec hu (b n v))
      map_add' := fun v w => by
        rw [← map_add, ← map_add]; congr 2
        exact Subtype.ext (map_add ((A.blocks δ h0 hmono).toBase n) v.1 w.1)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← map_smul, ← map_smul]; congr 2
        exact Subtype.ext (map_smul ((A.blocks δ h0 hmono).toBase n) c v.1) }
  have hsm : ∀ n v, IsMatchingSection X' (s n v) := fun n v =>
    hm _ (isMatchingSection_toSec hu (b n v))
  have key : ∀ n, ∃ T : (A.sectionSc δ h0 hmono hd) n →L[ℝ] (A'.blocks δ h0 hmono) n,
      ∀ v, IsRep (s n v) ((A'.blocks δ h0 hmono).toBase n (T v)) := fun n =>
    exists_clm hA' (hu' n) (s n)
      (fun y => (hΦ y).comp (continuous_pi fun z => (continuous_toSec hu z).comp (hb n)))
      fun v => hcl n _ (isMatchingSection_toSec hu (b n v))
        (secClass_of_rep hu (isContSection_toSec hu (b n v)) (isRep_toSec hu (b n v)))
  choose T hT using key
  have hsc : ∀ n v, IsContSection u' (s n v) := fun n v =>
    (hcl n _ (isMatchingSection_toSec hu (b n v)) (secClass_of_rep hu
      (isContSection_toSec hu (b n v)) (isRep_toSec hu (b n v)))).isContSection
      (Nat.le_add_right 3 n) (hu' n).continuous
  have hmem : ∀ n v, T n v ∈ (A'.blocks δ h0 hmono).levelSub (A'.sectionSpace δ h0 hmono) n :=
    fun n v => A'.sectionsSub_le δ h0 hmono ⟨s n v, hsc n v, hsm n v, hT n v⟩
  refine ⟨⟨fun n => (T n).codRestrict _ (hmem n), fun n v => ?_⟩, fun η v hc hr => ?_⟩
  · apply Subtype.ext
    refine (A'.blocks δ h0 hmono).toBase_injective n (IsRep.unique (hT (n + 1) v) ?_)
    exact hT n ((A.sectionSc δ h0 hmono hd).incl n v)
  · have h1 : s 0 v = Φ η := congrArg Φ (toSec_eq hu hc hr)
    have h2 := hT 0 v
    rw [h1] at h2
    exact h2

end HolAtlas

end GWMemoir.General
