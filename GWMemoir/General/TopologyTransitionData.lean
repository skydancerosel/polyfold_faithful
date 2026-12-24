import GWMemoir.General.TopologyFromTransitions

/-!
# Transition data for the family of all uniformizers

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§3.2–3.5; J. Fish, H. Hofer,
*Lectures on Polyfolds and Symplectic Field Theory*, Properties (19.3).

`GWMemoir.reduction_3_13` constructs transition data from the local compatibility Theorem 3.13 for a
point-finite family of uniformizers.  The family of all good uniformizing families is not point-finite.
Here transition data are constructed for an arbitrary family, when the topology of the orbit space is
metrizable (Theorem 3.27).

**The domains.**  Fix a metric on the orbit space.  For `h ∈ M(Ψ, Ψ')` with source `o` let `V(h)` be the
component of `o` in the preimage under `q ↦ [Ψ(q)]` of the ball of radius `r(h)/4` about `[Ψ(o)]`, where
the germ `F_h` of Theorem 3.13 is defined on the component of radius `r(h) = r(h⁻¹)`.  The open sets are
connected, since an M-polyfold is locally connected, so that two germs of morphisms which agree at one
point agree on the whole set; and the morphisms do not change the classes, so that the radii in different
uniformizers can be compared.

* `ballComp Ψ o r`: the component; `isOpen_ballComp`, `exists_ballComp_subset`: the components are arbitrarily small.
* `eqOn_of_isPreconnected`: germs which agree at a point of a connected set agree on it.
* **`transitionDataOfMetrizable`**: the transition data; `transitionDataOfMetrizable_germ`: its maps are germs
  as in Theorem 3.13.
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

/-! ## 1. Uniqueness on connected sets -/

/-- **Germs which agree at one point of a connected set agree on it.** -/
theorem eqOn_of_isPreconnected (H : Thm313 U CS) (hCS : CSClosed U CS) {Ψ Ψ' : U.Unif}
    {h₁ h₂ : Ψ.1.Trans Ψ'.1} {V₁ V₂ : Set Ψ.1.O} {Φ₁ Φ₂ : Ψ.1.O → Ψ.1.Trans Ψ'.1}
    (g₁ : TransGerm U CS Ψ Ψ' h₁ V₁ Φ₁) (g₂ : TransGerm U CS Ψ Ψ' h₂ V₂ Φ₂) {S : Set Ψ.1.O}
    (hS : IsPreconnected S) (hS₁ : S ⊆ V₁) (hS₂ : S ⊆ V₂) {s : Ψ.1.O} (hs : s ∈ S)
    (he : Φ₁ s = Φ₂ s) : EqOn Φ₁ Φ₂ S := by
  -- where the germs agree at `q` they agree near `q`
  have h1 : ∀ q ∈ V₁ ∩ V₂, Φ₁ q = Φ₂ q → ∀ᶠ p in 𝓝 q, Φ₁ p = Φ₂ p := fun q hq e => by
    have k := H.eventuallyEq (g₁.atPt hq.1) (e ▸ g₂.atPt hq.2)
    rwa [g₁.2.2.2.1 q hq.1] at k
  -- where they do not agree, they differ by an element of the group, near `q` as well
  have h2 : ∀ q ∈ V₁ ∩ V₂, Φ₁ q ≠ Φ₂ q → ∀ᶠ p in 𝓝 q, Φ₁ p ≠ Φ₂ p := fun q hq e => by
    obtain ⟨g, hg⟩ := exists_transl (a := Φ₁ q) (b := Φ₂ q)
      ((g₂.2.2.2.1 q hq.2).trans (g₁.2.2.2.1 q hq.1).symm)
    have k := H.eventuallyEq ((g₁.atPt hq.1).translate hCS g) (hg ▸ g₂.atPt hq.2)
    rw [transl_src, g₁.2.2.2.1 q hq.1] at k
    filter_upwards [k] with p hp e'
    refine e ?_
    have h3 : transl g (Φ₁ p) = transl 1 (Φ₁ p) := by rw [transl_one, hp, e']
    rw [← hg, transl_injective _ h3, transl_one]
  let A : Set Ψ.1.O := {q | ∀ᶠ p in 𝓝 q, Φ₁ p = Φ₂ p}
  let B : Set Ψ.1.O := {q | ∀ᶠ p in 𝓝 q, Φ₁ p ≠ Φ₂ p}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hB : IsOpen B := isOpen_setOfPred_eventually_nhds
  have hAB : S ⊆ A ∪ B := fun q hq => by
    by_cases e : Φ₁ q = Φ₂ q
    · exact Or.inl (h1 q ⟨hS₁ hq, hS₂ hq⟩ e)
    · exact Or.inr (h2 q ⟨hS₁ hq, hS₂ hq⟩ e)
  have hd : S ∩ (A ∩ B) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    exact hq.2.2.self_of_nhds hq.2.1.self_of_nhds
  intro q hq
  by_contra e
  obtain ⟨x, hx⟩ := hS A B hA hB hAB ⟨s, hs, h1 s ⟨hS₁ hs, hS₂ hs⟩ he⟩
    ⟨q, hq, h2 q ⟨hS₁ hq, hS₂ hq⟩ e⟩
  exact (hd ▸ hx : x ∈ (∅ : Set _))

/-! ## 2. The components of the preimages of the balls -/

section Comp

variable [MetricSpace C.OrbitSpace]

/-- The component of `o` in the preimage of the ball of radius `r` about `[Ψ(o)]`. -/
def ballComp (Ψ : C.Uniformizer) (o : Ψ.O) (r : ℝ) : Set Ψ.O :=
  connectedComponentIn ((fun q => C.π (Ψ.obj q)) ⁻¹' Metric.ball (C.π (Ψ.obj o)) r) o

lemma isPreconnected_ballComp (Ψ : C.Uniformizer) (o : Ψ.O) (r : ℝ) : IsPreconnected (ballComp Ψ o r) :=
  isPreconnected_connectedComponentIn

lemma mem_ballComp (Ψ : C.Uniformizer) (o : Ψ.O) {r : ℝ} (hr : 0 < r) : o ∈ ballComp Ψ o r :=
  mem_connectedComponentIn (Metric.mem_ball_self hr)

lemma dist_lt_of_mem_ballComp {Ψ : C.Uniformizer} {o q : Ψ.O} {r : ℝ} (h : q ∈ ballComp Ψ o r) :
    dist (C.π (Ψ.obj q)) (C.π (Ψ.obj o)) < r := (connectedComponentIn_subset _ _ h : _)

/-- A connected set through `o` whose classes are at distance `< r` lies in the component. -/
lemma subset_ballComp {Ψ : C.Uniformizer} {o : Ψ.O} {r : ℝ} {S : Set Ψ.O} (hS : IsPreconnected S)
    (ho : o ∈ S) (h : ∀ q ∈ S, dist (C.π (Ψ.obj q)) (C.π (Ψ.obj o)) < r) : S ⊆ ballComp Ψ o r :=
  hS.subset_connectedComponentIn ho h

lemma ballComp_mono (Ψ : C.Uniformizer) (o : Ψ.O) {r r' : ℝ} (h : r ≤ r') : ballComp Ψ o r ⊆ ballComp Ψ o r' :=
  connectedComponentIn_mono _ (preimage_mono (Metric.ball_subset_ball h))

/-- Components about different points. -/
lemma ballComp_subset_of_mem {Ψ : C.Uniformizer} {o q : Ψ.O} {r s t : ℝ} (hr : 0 < r)
    (hq : q ∈ ballComp Ψ o s) (h1 : s + r ≤ t) : ballComp Ψ q r ⊆ ballComp Ψ o t := by
  have h2 : ballComp Ψ o s ∪ ballComp Ψ q r ⊆ ballComp Ψ o t := by
    refine subset_ballComp ((isPreconnected_ballComp Ψ o s).union q hq (mem_ballComp Ψ q hr)
      (isPreconnected_ballComp Ψ q r)) (Or.inl ?_) ?_
    · exact mem_ballComp Ψ o (dist_nonneg.trans_lt (dist_lt_of_mem_ballComp hq))
    · rintro p (hp | hp)
      · linarith [dist_lt_of_mem_ballComp hp]
      · linarith [dist_lt_of_mem_ballComp hp, dist_lt_of_mem_ballComp hq,
          dist_triangle (C.π (Ψ.obj p)) (C.π (Ψ.obj q)) (C.π (Ψ.obj o))]
  exact subset_union_right.trans h2

end Comp

/-! ## 3. The radii -/

section Radius

variable (H : Thm313 U CS) (hB : U.HasClassUniformizers) [m : MetricSpace C.OrbitSpace]
  (hm : m.toUniformSpace.toTopologicalSpace = orbitTop H hB)

include hm

lemma isOrbitChart_metric (Ψ : U.Unif) :
    Chapter19.IsOrbitChart Ψ.1.G (fun q : Ψ.1.O => C.π (Ψ.1.obj q)) := by
  have h := isOrbitChart_orbitTop H hB Ψ
  rw [← hm] at h
  exact h

lemma isOpen_ballComp (Ψ : U.Unif) (o : Ψ.1.O) (r : ℝ) : IsOpen (ballComp Ψ.1 o r) := by
  have := Ψ.1.P.locallyConnectedSpace
  exact (Metric.isOpen_ball.preimage (isOrbitChart_metric H hB hm Ψ).continuous).connectedComponentIn

/-- **The components are arbitrarily small.** -/
theorem exists_ballComp_subset (Ψ : U.Unif) (o : Ψ.1.O) {V : Set Ψ.1.O} (hV : IsOpen V) (ho : o ∈ V) :
    ∃ r > 0, ballComp Ψ.1 o r ⊆ V := by
  have := Ψ.1.continuousConstSMul
  have hc := isOrbitChart_metric H hB hm Ψ
  -- the points of the orbit of `o` different from `o`
  have hfin : (range (fun g : Ψ.1.G => g • o) \ {o}).Finite := (finite_range _).subset sdiff_subset
  obtain ⟨A, B, hA, hB', hoA, hOB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := o)) hfin.isCompact
    (disjoint_singleton_left.2 fun h => h.2 rfl)
  -- the points whose orbits lie in `(V ∩ A) ∪ B`
  let W : Set Ψ.1.O := ⋂ g : Ψ.1.G, (fun q => g • q) ⁻¹' (V ∩ A ∪ B)
  have hW : IsOpen W := isOpen_iInter_of_finite fun g =>
    ((hV.inter hA).union hB').preimage (continuous_const_smul g)
  have hoW : o ∈ W := mem_iInter.2 fun g => by
    by_cases e : g • o = o
    · exact Or.inl (show g • o ∈ V ∩ A by rw [e]; exact ⟨ho, hoA rfl⟩)
    · exact Or.inr (hOB ⟨⟨g, rfl⟩, e⟩)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hc.isOpenMap W hW) _ ⟨o, hoW, rfl⟩
  refine ⟨r, hr, ?_⟩
  have h1 : ballComp Ψ.1 o r ⊆ V ∩ A ∪ B := fun q hq => by
    obtain ⟨w, hw, e⟩ := hsub (dist_lt_of_mem_ballComp hq)
    obtain ⟨g, rfl⟩ := (hc.eq_iff w q).1 e
    exact mem_iInter.1 hw g
  exact ((isPreconnected_ballComp Ψ.1 o r).subset_left_of_subset_union (hV.inter hA) hB'
    (hAB.mono_left inter_subset_right) h1 ⟨o, mem_ballComp Ψ.1 o hr, ho, hoA rfl⟩).trans inter_subset_left

/-- A germ through `h` defined on a component. -/
lemma exists_germ_radius {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) :
    ∃ (r : ℝ) (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), 0 < r ∧ TransGerm U CS Ψ Ψ' h V Φ ∧
      ballComp Ψ.1 h.src r ⊆ V := by
  obtain ⟨V, Φ, hg⟩ := (H Ψ Ψ' h).1
  obtain ⟨r, hr, hs⟩ := exists_ballComp_subset H hB hm Ψ h.src hg.1 hg.2.1
  exact ⟨r, V, Φ, hr, hg, hs⟩

/-- The chosen radius of a morphism. -/
def germRadius₀ {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) : ℝ := (exists_germ_radius H hB hm h).choose

/-- The chosen germ of a morphism. -/
def chosenGerm {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) : Ψ.1.O → Ψ.1.Trans Ψ'.1 :=
  (exists_germ_radius H hB hm h).choose_spec.choose_spec.choose

/-- The domain of the chosen germ. -/
def germDom {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) : Set Ψ.1.O :=
  (exists_germ_radius H hB hm h).choose_spec.choose

lemma germRadius₀_pos {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) : 0 < germRadius₀ H hB hm h :=
  (exists_germ_radius H hB hm h).choose_spec.choose_spec.choose_spec.1

lemma chosenGerm_spec {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) :
    TransGerm U CS Ψ Ψ' h (germDom H hB hm h) (chosenGerm H hB hm h) :=
  (exists_germ_radius H hB hm h).choose_spec.choose_spec.choose_spec.2.1

lemma ballComp_germRadius₀ {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) :
    ballComp Ψ.1 h.src (germRadius₀ H hB hm h) ⊆ germDom H hB hm h :=
  (exists_germ_radius H hB hm h).choose_spec.choose_spec.choose_spec.2.2

/-- **The radius `r(h) = r(h⁻¹)`.** -/
def germRadius {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) : ℝ := min (germRadius₀ H hB hm h) (germRadius₀ H hB hm h.inv)

lemma germRadius_pos {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) : 0 < germRadius H hB hm h :=
  lt_min (germRadius₀_pos H hB hm h) (germRadius₀_pos H hB hm h.inv)

lemma germRadius_inv {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) : germRadius H hB hm h.inv = germRadius H hB hm h := by
  rw [germRadius, germRadius, TransitionSet.inv_inv, min_comm]

lemma ballComp_subset_germDom {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) {r : ℝ} (hr : r ≤ germRadius H hB hm h) :
    ballComp Ψ.1 h.src r ⊆ germDom H hB hm h :=
  (ballComp_mono _ _ (hr.trans (min_le_left _ _))).trans (ballComp_germRadius₀ H hB hm h)

lemma chosenGerm_src {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) : chosenGerm H hB hm h h.src = h :=
  (chosenGerm_spec H hB hm h).2.2.1

lemma src_chosenGerm {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) {q : Ψ.1.O} (hq : q ∈ germDom H hB hm h) :
    (chosenGerm H hB hm h q).src = q := (chosenGerm_spec H hB hm h).2.2.2.1 q hq

lemma dist_tgt_chosenGerm {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) {q : Ψ.1.O} (hq : q ∈ germDom H hB hm h) :
    dist (C.π (Ψ'.1.obj (chosenGerm H hB hm h q).tgt)) (C.π (Ψ'.1.obj h.tgt)) =
      dist (C.π (Ψ.1.obj q)) (C.π (Ψ.1.obj h.src)) := by
  have e1 := π_obj_src_eq_π_obj_tgt (chosenGerm H hB hm h q)
  rw [src_chosenGerm H hB hm h hq] at e1
  rw [← e1, ← π_obj_src_eq_π_obj_tgt h]

lemma isPreconnected_tgt_chosenGerm {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) {S : Set Ψ.1.O}
    (hS : IsPreconnected S) (hS' : S ⊆ germDom H hB hm h) :
    IsPreconnected ((fun q => (chosenGerm H hB hm h q).tgt) '' S) :=
  hS.image _ ((chosenGerm_spec H hB hm h).continuousOn.mono hS')

/-- The targets of the germ stay in the component of the same radius. -/
lemma tgt_mem_ballComp {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) {r : ℝ} (hr : r ≤ germRadius H hB hm h)
    (hr0 : 0 < r) : (fun q => (chosenGerm H hB hm h q).tgt) '' ballComp Ψ.1 h.src r ⊆ ballComp Ψ'.1 h.tgt r := by
  have hs := ballComp_subset_germDom H hB hm h hr
  refine subset_ballComp (isPreconnected_tgt_chosenGerm H hB hm h (isPreconnected_ballComp _ _ _) hs)
    ⟨h.src, mem_ballComp _ _ hr0, congrArg TransitionSet.tgt (chosenGerm_src H hB hm h)⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact (dist_tgt_chosenGerm H hB hm h (hs hq)).trans_lt (dist_lt_of_mem_ballComp hq)

variable (hCS : CSClosed U CS)
include hCS

/-- **Inversion**: `F_{h⁻¹}(f_h(q)) = F_h(q)⁻¹`. -/
lemma chosenGerm_inv {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) {q : Ψ.1.O}
    (hq : q ∈ ballComp Ψ.1 h.src (germRadius H hB hm h)) :
    chosenGerm H hB hm h.inv (chosenGerm H hB hm h q).tgt = (chosenGerm H hB hm h q).inv := by
  have hs := ballComp_subset_germDom H hB hm h le_rfl
  have h0 := germRadius_pos H hB hm h
  obtain ⟨k, hI, hk⟩ := (chosenGerm_spec H hB hm h).inv hCS
  have ho := mem_ballComp Ψ.1 h.src h0
  have e := eqOn_of_isPreconnected H hCS (chosenGerm_spec H hB hm h.inv) hI
    (isPreconnected_tgt_chosenGerm H hB hm h (isPreconnected_ballComp _ _ _) hs)
    ((tgt_mem_ballComp H hB hm h le_rfl h0).trans
      (ballComp_subset_germDom H hB hm h.inv (germRadius_inv H hB hm h).ge)) (image_mono hs)
    (s := h.inv.src) ⟨h.src, ho, congrArg TransitionSet.tgt (chosenGerm_src H hB hm h)⟩
    ((chosenGerm_src H hB hm h.inv).trans hI.2.2.1.symm) ⟨q, hq, rfl⟩
  refine e.trans ?_
  change (chosenGerm H hB hm h (k (chosenGerm H hB hm h q).tgt)).inv = _
  rw [hk q (hs hq)]

/-- **Multiplication**: `F_{h'}(f_h(q)) ∘ F_h(q) = F_{h' ∘ h}(q)`. -/
lemma chosenGerm_mul {Ψ Ψ' Ψ'' : U.Unif} (h : Ψ.1.Trans Ψ'.1) (h' : Ψ'.1.Trans Ψ''.1)
    (hh : h'.src = h.tgt) {q : Ψ.1.O} (h1 : q ∈ ballComp Ψ.1 h.src (germRadius H hB hm h))
    (h2 : (chosenGerm H hB hm h q).tgt ∈ ballComp Ψ'.1 h'.src (germRadius H hB hm h'))
    (h3 : q ∈ ballComp Ψ.1 h.src (germRadius H hB hm
      (TransitionSet.comp h' h (TransitionSet.mor_composable_of_src_eq_tgt hh) : Ψ.1.Trans Ψ''.1)))
    (hc : C.toGroupoidStr.src (chosenGerm H hB hm h' (chosenGerm H hB hm h q).tgt).mor =
      C.toGroupoidStr.tgt (chosenGerm H hB hm h q).mor) :
    TransitionSet.comp (chosenGerm H hB hm h' (chosenGerm H hB hm h q).tgt) (chosenGerm H hB hm h q) hc =
      chosenGerm H hB hm (TransitionSet.comp h' h (TransitionSet.mor_composable_of_src_eq_tgt hh)) q := by
  set k : Ψ.1.Trans Ψ''.1 :=
    TransitionSet.comp h' h (TransitionSet.mor_composable_of_src_eq_tgt hh) with hk
  have r1 := germRadius_pos H hB hm h
  have r2 := germRadius_pos H hB hm h'
  have r3 := germRadius_pos H hB hm k
  -- a connected set of small radius which contains `o` and `q`
  suffices hS : ∃ S : Set Ψ.1.O, IsPreconnected S ∧ h.src ∈ S ∧ q ∈ S ∧
      S ⊆ ballComp Ψ.1 h.src (germRadius H hB hm h) ∧ S ⊆ ballComp Ψ.1 h.src (germRadius H hB hm h') ∧
      S ⊆ ballComp Ψ.1 h.src (germRadius H hB hm k) by
    obtain ⟨S, hS, hoS, hqS, hS1, hS2, hS3⟩ := hS
    have hS1' := hS1.trans (ballComp_subset_germDom H hB hm h le_rfl)
    have hcomp := (chosenGerm_spec H hB hm h).comp hCS hh (chosenGerm_spec H hB hm h') k
    have ht : ∀ p ∈ S, (chosenGerm H hB hm h p).tgt ∈ germDom H hB hm h' := by
      have h4 : (fun q => (chosenGerm H hB hm h q).tgt) '' S ⊆ ballComp Ψ'.1 h'.src (germRadius H hB hm h') := by
        refine subset_ballComp (isPreconnected_tgt_chosenGerm H hB hm h hS hS1')
          ⟨h.src, hoS, (congrArg TransitionSet.tgt (chosenGerm_src H hB hm h)).trans hh.symm⟩ ?_
        rintro _ ⟨p, hp, rfl⟩
        change dist (C.π (Ψ'.1.obj (chosenGerm H hB hm h p).tgt)) _ < _
        rw [hh, dist_tgt_chosenGerm H hB hm h (hS1' hp)]
        exact dist_lt_of_mem_ballComp (hS2 hp)
      exact fun p hp => ballComp_subset_germDom H hB hm h' le_rfl (h4 ⟨p, hp, rfl⟩)
    have e := eqOn_of_isPreconnected H hCS hcomp (chosenGerm_spec H hB hm k) hS
      (fun p hp => ⟨hS1' hp, ht p hp⟩) (hS3.trans (ballComp_subset_germDom H hB hm k le_rfl)) hoS
      (hcomp.2.2.1.trans (chosenGerm_src H hB hm k).symm) hqS
    rw [← e, compGerm_eq _ _ _ _ _ hc]
  by_cases c1 : germRadius H hB hm h ≤ germRadius H hB hm h' ∧ germRadius H hB hm h ≤ germRadius H hB hm k
  · exact ⟨_, isPreconnected_ballComp _ _ _, mem_ballComp _ _ r1, h1, subset_rfl, ballComp_mono _ _ c1.1,
      ballComp_mono _ _ c1.2⟩
  by_cases c3 : germRadius H hB hm k ≤ germRadius H hB hm h' ∧ germRadius H hB hm k ≤ germRadius H hB hm h
  · exact ⟨_, isPreconnected_ballComp _ _ _, mem_ballComp _ _ r3, h3, ballComp_mono _ _ c3.2, ballComp_mono _ _ c3.1,
      subset_rfl⟩
  have c2 : germRadius H hB hm h' ≤ germRadius H hB hm h ∧ germRadius H hB hm h' ≤ germRadius H hB hm k := by
    rcases le_total (germRadius H hB hm h) (germRadius H hB hm k) with c | c
    · have := lt_of_not_ge fun c' => c1 ⟨c', c⟩
      exact ⟨this.le, this.le.trans c⟩
    · have := lt_of_not_ge fun c' => c3 ⟨c', c⟩
      exact ⟨this.le.trans c, this.le⟩
  -- the image of the component of `f_h(q)` under the germ of `h⁻¹`
  have h4 : ballComp Ψ'.1 h'.src (germRadius H hB hm h') = ballComp Ψ'.1 h.inv.src (germRadius H hB hm h') := by
    rw [hh]; rfl
  rw [h4] at h2
  have c4 : germRadius H hB hm h' ≤ germRadius H hB hm h.inv := (germRadius_inv H hB hm h).symm ▸ c2.1
  have hsub := tgt_mem_ballComp H hB hm h.inv c4 r2
  refine ⟨_, isPreconnected_tgt_chosenGerm H hB hm h.inv (isPreconnected_ballComp _ _ _)
    (ballComp_subset_germDom H hB hm h.inv c4), ⟨h.inv.src, mem_ballComp _ _ r2,
      congrArg TransitionSet.tgt (chosenGerm_src H hB hm h.inv)⟩, ⟨_, h2, ?_⟩,
    hsub.trans (ballComp_mono _ _ c2.1), hsub, hsub.trans (ballComp_mono _ _ c2.2)⟩
  change (chosenGerm H hB hm h.inv (chosenGerm H hB hm h q).tgt).tgt = q
  rw [chosenGerm_inv H hB hm hCS h h1]
  exact src_chosenGerm H hB hm h (ballComp_subset_germDom H hB hm h le_rfl h1)

/-- **Transition data for the family of all uniformizers** (Properties (19.3)): the maps are the germs of
Theorem 3.13, on the components of radius `r(h)/4`. -/
def transitionDataOfMetric : U.TransitionData where
  dom _ _ h := ballComp _ h.src (germRadius H hB hm h / 4)
  map _ _ h := chosenGerm H hB hm h
  isOpen_dom Ψ _ h := isOpen_ballComp H hB hm Ψ _ _
  mem_dom _ _ h := mem_ballComp _ _ (by linarith [germRadius_pos H hB hm h])
  map_src _ _ h := chosenGerm_src H hB hm h
  src_map _ _ h q hq := src_chosenGerm H hB hm h
    (ballComp_subset_germDom H hB hm h (by linarith [germRadius_pos H hB hm h]) hq)
  diffeo Ψ Ψ' h := by
    have hs := ballComp_subset_germDom H hB hm h (r := germRadius H hB hm h / 4)
      (by linarith [germRadius_pos H hB hm h])
    obtain ⟨k, hk⟩ := (chosenGerm_spec H hB hm h).2.2.2.2.1
    have ho : IsOpen (ballComp Ψ.1 h.src (germRadius H hB hm h / 4)) := isOpen_ballComp H hB hm Ψ _ _
    have ho' : IsOpen ((fun q => (chosenGerm H hB hm h q).tgt) '' ballComp Ψ.1 h.src (germRadius H hB hm h / 4)) := by
      have := hk.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage hk.isScSmoothOn_inv.isOpen ho
      convert this using 1
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨⟨q, hs hq, rfl⟩, ?_⟩
        rw [mem_preimage, hk.left_inv q (hs hq)]
        exact hq
      · rintro ⟨hy, hky⟩
        exact ⟨k y, hky, hk.right_inv y hy⟩
    refine ⟨k, hk.isScSmoothOn.mono ho hs, hk.isScSmoothOn_inv.mono ho' (image_mono hs),
      mapsTo_image _ _, ?_, fun x hx => hk.left_inv x (hs hx),
      fun y hy => hk.right_inv y (image_mono hs hy)⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [hk.left_inv q (hs hq)]
    exact hq
  map_hat Ψ p q hq := by
    have h0 := germRadius_pos H hB hm (Ψ.1.hat p : Ψ.1.Trans Ψ.1)
    exact eqOn_of_isPreconnected H hCS (chosenGerm_spec H hB hm (Ψ.1.hat p)) (hatGerm hCS Ψ p.1 p.2)
      (isPreconnected_ballComp _ _ _) (ballComp_subset_germDom H hB hm _ (by linarith)) (subset_univ _)
      (mem_ballComp _ _ (by linarith)) (chosenGerm_src H hB hm (Ψ.1.hat p)) hq
  stability Ψ Ψ' h q hq p hp := by
    set h' := chosenGerm H hB hm h q with hh'
    have r1 := germRadius_pos H hB hm h
    have r2 := germRadius_pos H hB hm h'
    have e : h'.src = q := src_chosenGerm H hB hm h (ballComp_subset_germDom H hB hm h (by linarith) hq)
    have hq' : q ∈ germDom H hB hm h' := e ▸ (chosenGerm_spec H hB hm h').2.1
    have e0 : chosenGerm H hB hm h' q = chosenGerm H hB hm h q := by
      have := chosenGerm_src H hB hm h'
      rwa [e] at this
    obtain ⟨hp1, hp2⟩ := hp
    have hp1 : p ∈ ballComp Ψ.1 h'.src (germRadius H hB hm h' / 4) := hp1
    rw [e] at hp1
    have k' : ∀ r ≤ germRadius H hB hm h', ballComp Ψ.1 q r ⊆ germDom H hB hm h' := fun r hr => by
      have := ballComp_subset_germDom H hB hm h' hr
      rwa [e] at this
    rcases le_total (germRadius H hB hm h') (germRadius H hB hm h) with c | c
    · exact eqOn_of_isPreconnected H hCS (chosenGerm_spec H hB hm h') (chosenGerm_spec H hB hm h)
        (isPreconnected_ballComp Ψ.1 q (germRadius H hB hm h' / 4)) (k' _ (by linarith))
        ((ballComp_subset_of_mem (by linarith) hq (by linarith)).trans
          (ballComp_subset_germDom H hB hm h le_rfl)) (mem_ballComp _ _ (by linarith)) e0 hp1
    · refine eqOn_of_isPreconnected H hCS (chosenGerm_spec H hB hm h') (chosenGerm_spec H hB hm h)
        (isPreconnected_ballComp Ψ.1 h.src (germRadius H hB hm h / 4)) ?_
        (ballComp_subset_germDom H hB hm h (by linarith)) hq e0 hp2
      refine (subset_ballComp (isPreconnected_ballComp _ _ _) hq fun x hx => ?_).trans (k' _ le_rfl)
      have h1 := dist_lt_of_mem_ballComp hx
      have h2 := dist_lt_of_mem_ballComp hq
      have h3 := dist_triangle_right (C.π (Ψ.1.obj x)) (C.π (Ψ.1.obj q)) (C.π (Ψ.1.obj h.src))
      linarith
  identity Ψ o q hq := by
    have h0 := germRadius_pos H hB hm (TransitionSet.unit o : Ψ.1.Trans Ψ.1)
    have hg := hatGerm hCS Ψ 1 o
    refine (eqOn_of_isPreconnected H hCS (chosenGerm_spec H hB hm (TransitionSet.unit o)) hg
      (isPreconnected_ballComp _ _ _) (ballComp_subset_germDom H hB hm _ (by linarith)) (subset_univ _)
      (mem_ballComp _ _ (by linarith)) ?_ hq).trans (Ψ.1.hat_one q)
    exact (chosenGerm_src H hB hm (TransitionSet.unit o)).trans (Ψ.1.hat_one o).symm
  inversion Ψ Ψ' h q hq _ := chosenGerm_inv H hB hm hCS h
    (ballComp_mono _ _ (by linarith [germRadius_pos H hB hm h]) hq)
  multiplication Ψ Ψ' Ψ'' h h' hh q hq hq' hq'' := by
    have r3 := germRadius_pos H hB hm
      (TransitionSet.comp h' h (TransitionSet.mor_composable_of_src_eq_tgt hh) : Ψ.1.Trans Ψ''.1)
    exact chosenGerm_mul H hB hm hCS h h' hh (ballComp_mono _ _ (by linarith [germRadius_pos H hB hm h]) hq)
      (ballComp_mono _ _ (by linarith [germRadius_pos H hB hm h']) hq') (ballComp_mono _ _ (by linarith) hq'') _
  hausdorff Ψ Ψ' h₁ h₂ hne e := by
    have r1 := germRadius_pos H hB hm h₁
    have r2 := germRadius_pos H hB hm h₂
    set r := min (germRadius H hB hm h₁ / 4) (germRadius H hB hm h₂ / 4) with hr
    have hr0 : 0 < r := lt_min (by linarith) (by linarith)
    have s1 : ballComp Ψ.1 h₁.src r ⊆ ballComp Ψ.1 h₁.src (germRadius H hB hm h₁ / 4) :=
      ballComp_mono _ _ (min_le_left _ _)
    have s2 : ballComp Ψ.1 h₁.src r ⊆ ballComp Ψ.1 h₂.src (germRadius H hB hm h₂ / 4) := by
      rw [e]; exact ballComp_mono _ _ (min_le_right _ _)
    have t1 := s1.trans (ballComp_subset_germDom H hB hm h₁ (by linarith))
    have t2 := s2.trans (ballComp_subset_germDom H hB hm h₂ (by linarith))
    refine ⟨ballComp Ψ.1 h₁.src r, isOpen_ballComp H hB hm Ψ _ _, mem_ballComp _ _ hr0,
      fun q hq => ⟨s1 hq, s2 hq⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e'⟩
    have e2 : q' = q := by
      rw [← src_chosenGerm H hB hm h₂ (t2 hq'), ← src_chosenGerm H hB hm h₁ (t1 hq)]
      exact congrArg TransitionSet.src e'
    subst e2
    have := eqOn_of_isPreconnected H hCS (chosenGerm_spec H hB hm h₁) (chosenGerm_spec H hB hm h₂)
      (isPreconnected_ballComp _ _ _) t1 t2 hq e'.symm (mem_ballComp _ _ hr0)
    rw [chosenGerm_src] at this
    refine hne (this.trans ?_)
    rw [e, chosenGerm_src]

end Radius

/-! ## 4. The transition data -/

section Main

variable (H : Thm313 U CS) (hCS : CSClosed U CS) (hB : U.HasClassUniformizers)
  (hM : @TopologicalSpace.MetrizableSpace _ (orbitTop H hB))

/-- **Transition data for an arbitrary family of uniformizers with a metrizable orbit space.** -/
def transitionDataOfMetrizable : U.TransitionData :=
  let _ : TopologicalSpace C.OrbitSpace := orbitTop H hB
  transitionDataOfMetric H hB (m := TopologicalSpace.metrizableSpaceMetric C.OrbitSpace) rfl hCS

/-- **The maps of the transition data are germs as in Theorem 3.13.** -/
theorem transitionDataOfMetrizable_germ {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) :
    ∃ V, (transitionDataOfMetrizable H hCS hB hM).dom Ψ Ψ' h ⊆ V ∧
      TransGerm U CS Ψ Ψ' h V ((transitionDataOfMetrizable H hCS hB hM).map Ψ Ψ' h) := by
  let _ : TopologicalSpace C.OrbitSpace := orbitTop H hB
  let m := TopologicalSpace.metrizableSpaceMetric C.OrbitSpace
  refine ⟨germDom H hB (m := m) rfl h, ?_, chosenGerm_spec H hB (m := m) rfl h⟩
  exact ballComp_subset_germDom H hB (m := m) rfl h
    (by linarith [germRadius_pos H hB (m := m) rfl h])

end Main

end GWMemoir.General
