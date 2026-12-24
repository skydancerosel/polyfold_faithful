import GWMemoir.General.DomainCompactnessFunctions
import GWMemoir.General.FiniteAut
import GWMemoir.General.GenusTorus

/-!
# Closed surfaces of genus one have an abelian fundamental group

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.3: a component without special points is not
stable if its genus is zero or one.  In the terms of the fundamental group: a closed surface of genus at most one has an abelian
fundamental group.  (The converse is `genusOf_le_one_of_commute`.)

A surface which is not a sphere carries a holomorphic `1`-form `α ≠ 0`.  By the index formulas for the canonical bundle and for the
functions, the number of the zeros of `α` is at most `2 g - 2 = 0`.  A surface with a holomorphic form without zeros is flat, and
its fundamental group is abelian.

## Main results

* `LocalForm.locInj_of_index`: a holomorphic form has no zeros if the index of `∂̄` on the functions is not negative.
* **`commute_of_arithGenus_le_one`**.
* `one_le_stabilityNumber`, `stabilityNumber_nonpos`: a component is unstable if and only if `2 g - 2 + #Σ ≤ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {p : X.S} {P : X.S → X.S → ℂ}

/-- **The number of the zeros of a holomorphic form** on a connected closed surface is at most `- 2 ind ∂̄`; so there are none if
`ind ∂̄ ≥ 0`. -/
theorem LocalForm.locInj_of_index (hP : LocalForm X p P) (hne : ∀ y ∈ connectedComponent p, ¬ LocConst (P y) y)
    (hall : ∀ z, z ∈ connectedComponent p) (hi : 0 ≤ (funSys X).index) (y : X.S) : LocInj (P y) y := by
  classical
  set F : X.S → ℂ → ℂ := fun y w => P y ((ctr y).symm w) with hF
  have hFa : ∀ y, AnalyticAt ℂ (F y) 0 := fun y => by
    have h := (hP.hol y (hall y)).read (ctr_hol y) (mem_ctr y)
    rwa [ctr_self] at h
  have ha : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ (canSys X).T → deriv (F z) 0 = (canSys X).g y z (deriv (F y) (ctr y z)) := fun y => by
    have h1 : ∀ᶠ z in 𝓝 y, AnalyticAt ℂ (F y) (ctr y z) := by
      have h2 := ((ctr y).continuousAt (mem_ctr y))
      rw [ContinuousAt, ctr_self] at h2
      exact h2.eventually (hFa y).eventually_analyticAt
    filter_upwards [h1, hP.co y (hall y), eventually_mem_ctr y] with z h2 h3 h4 _
    obtain ⟨c, hc⟩ := h3
    rw [canSys_g]
    have h8 := analyticAt_trans (ctr_hol y) (ctr_hol z) h4 (mem_ctr z)
    rw [ctr_self] at h8
    have h9 : HasDerivAt (fun w => F y (ctr y ((ctr z).symm w))) (deriv (F y) (ctr y z) * coDeriv (ctr y) z) 0 :=
      HasDerivAt.comp (h₂ := F y) (h := fun w => ctr y ((ctr z).symm w)) 0
        (by rw [ctr_symm_zero]; exact h2.differentiableAt.hasDerivAt) h8.differentiableAt.hasDerivAt
    rw [mul_comm, ← (h9.sub_const c).deriv]
    refine Filter.EventuallyEq.deriv_eq ?_
    have h10 := tendsto_symm (mem_ctr z)
    rw [ctr_self] at h10
    filter_upwards [h10.eventually hc, h10.eventually ((ctr y).open_source.mem_nhds h4)] with w h11 h12
    simp only [hF]
    rw [(ctr y).left_inv h12, h11]; ring
  obtain ⟨Z, hZ, hcard⟩ := exists_zeros_bound (𝔤 := canSys X) (index_canonical (finite_funSys X)).1
    (a := fun z => deriv (F z) 0) (q := fun y => deriv (F y)) (fun y => (hFa y).deriv.meromorphicAt)
    (fun y _ => (hFa y).deriv) ha (fun x => ⟨x, mem_connectedComponent, by
      rcases (hFa x).deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
      · refine absurd ?_ (hne x (hall x))
        obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hFa x).eventually_analyticAt)
        have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), F x z = F x 0 := by
          filter_upwards [Metric.ball_mem_nhds _ hr] with z hz
          exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
            (fun w hw => (hb w hw).2.differentiableAt.differentiableWithinAt) (fun w hw => (hb w hw).1) hz
            (Metric.mem_ball_self hr)
        have h2 := (ctr x).continuousAt (mem_ctr x)
        rw [ContinuousAt, ctr_self] at h2
        filter_upwards [h2.eventually h1, eventually_mem_ctr x] with z h3 h4
        simp only [hF] at h3
        rwa [(ctr x).left_inv h4, ctr_symm_zero] at h3
      · exact h⟩) (k := fun _ => 0) (fun p hp => absurd hp (Finset.notMem_empty p))
  have h1 := (index_canonical (finite_funSys X)).2
  have h2 : (Z.card : ℤ) ≤ 0 := by
    refine hcard.trans ?_
    rw [Finset.sum_const_zero, h1]; omega
  have h3 : Z = ∅ := Finset.card_eq_zero.1 (by omega)
  refine locInj_of_deriv (φ := ctr y) (mem_ctr y) (by rw [ctr_self]; exact hFa y) fun h0 => ?_
  rw [ctr_self] at h0
  have h4 := hZ y (Finset.notMem_empty y) h0
  rw [h3] at h4
  exact Finset.notMem_empty y h4

/-- **A closed connected surface of genus at most one has an abelian fundamental group.** -/
theorem commute_of_arithGenus_le_one (hall : ∀ z, z ∈ connectedComponent p) (hn : X.nodes = ∅) (hg : X.arithGenus ≤ 1)
    (y : connectedComponent p) (a b : FundamentalGroup (connectedComponent p) y) : a * b = b * a := by
  rcases form_or_sphere X p with ⟨P, hP, hne⟩ | ⟨g, hg'⟩
  · refine comm_of_no_zeros hP (fun y _ => hP.locInj_of_index hne hall ?_ y) y a b
    rw [index_funSys, hn, ncard_empty]; push_cast; omega
  · haveI := simplyConnected_of_par hg'
    exact Subsingleton.elim _ _

/-! ## Stability numbers -/

/-- The number `2 g - 2 + #Σ` of the component through `x`. -/
def stabilityNumber (X : NodalSurface m) (x : X.S) : ℤ :=
  2 * (NodalSurface.genusOf (connectedComponent x) (compBase X x) : ℤ) - 2 + (X.special ∩ connectedComponent x).ncard

lemma sum_stabilityNumber [Fintype (ConnectedComponents X.S)] :
    ∑ C : ConnectedComponents X.S, stabilityNumber X C.out = 2 * X.arithGenus - 2 + m := sum_stability_numbers

/-- A component without special points is the whole surface, and there are no nodes and no marked points. -/
lemma stabilityNumber_of_no_special {x : X.S} (h : X.special ∩ connectedComponent x = ∅) :
    X.nodes = ∅ ∧ stabilityNumber X x = 2 * X.arithGenus - 2 := by
  classical
  have hall := mem_component_of_no_special h
  have hs : X.special = ∅ := eq_empty_of_forall_notMem fun z hz => by
    have : z ∈ X.special ∩ connectedComponent x := ⟨hz, hall z⟩
    rwa [h] at this
  have hm : m = 0 := by
    by_contra hm
    have : X.marked ⟨0, Nat.pos_of_ne_zero hm⟩ ∈ X.special := Or.inl ⟨_, rfl⟩
    rw [hs] at this; exact this
  subst hm
  refine ⟨eq_empty_of_forall_notMem fun e he => ?_, ?_⟩
  · induction e using Sym2.ind with
    | _ a b =>
      have : a ∈ X.special := Or.inr ⟨_, he, Sym2.mem_mk_left a b⟩
      rw [hs] at this; exact this
  · haveI : Fintype (ConnectedComponents X.S) := Fintype.ofFinite _
    haveI : Subsingleton (ConnectedComponents X.S) := ⟨fun C C' => by
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe C
      obtain ⟨z', rfl⟩ := ConnectedComponents.surjective_coe C'
      exact ConnectedComponents.coe_eq_coe.2 ((connectedComponent_eq (hall z)).symm.trans (connectedComponent_eq (hall z')))⟩
    have h1 := sum_stabilityNumber (X := X)
    rw [Fintype.sum_subsingleton _ (ConnectedComponents.mk x)] at h1
    have h2 : connectedComponent (Quotient.out (ConnectedComponents.mk x) : X.S) = connectedComponent x := p1so_out_comp x
    have key : ∀ y : X.S, connectedComponent y = connectedComponent x → stabilityNumber X y = stabilityNumber X x :=
      fun y hy => by
        have h3 : ∀ (s : Set X.S) (hs' : s = connectedComponent x) (b : s), NodalSurface.genusOf s b =
            NodalSurface.genusOf (connectedComponent x) (compBase X x) := by
          rintro s rfl b
          exact genusOf_homeomorph (Homeomorph.refl _) b _
        rw [stabilityNumber, stabilityNumber, h3 _ hy, hy]
    rw [key _ h2] at h1
    rw [h1]; push_cast; ring

/-- A stable component has a positive number. -/
lemma one_le_stabilityNumber {x : X.S} (h : ¬ X.IsUnstableComponent x) : 1 ≤ stabilityNumber X x := by
  unfold NodalSurface.IsUnstableComponent at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  by_cases h0 : NodalSurface.genusOf (connectedComponent x) (compBase X x) = 0
  · have := h1 (simplyConnected_of_genusOf_eq_zero h0); rw [stabilityNumber]; omega
  rcases (X.special ∩ connectedComponent x).eq_empty_or_nonempty with he | hne
  · obtain ⟨h3, h4⟩ := stabilityNumber_of_no_special he
    by_contra hcon
    exact (h2 (commute_of_arithGenus_le_one (mem_component_of_no_special he) h3 (by omega))).ne_empty he
  · have := (ncard_pos ((p1so_special_finite X).subset inter_subset_left)).2 hne
    rw [stabilityNumber]; omega

/-- An unstable component does not have a positive number. -/
lemma stabilityNumber_nonpos {x : X.S} (h : X.IsUnstableComponent x) : stabilityNumber X x ≤ 0 := by
  rw [stabilityNumber]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h0 : NodalSurface.genusOf (connectedComponent x) (compBase X x) = 0 := by
      have : Subsingleton (FundamentalGroup (connectedComponent x) (compBase X x)) := inferInstance
      have : Subsingleton (Additive (Abelianization (FundamentalGroup (connectedComponent x) (compBase X x)))) :=
        (QuotientGroup.mk_surjective (s := commutator
          (FundamentalGroup (connectedComponent x) (compBase X x)))).subsingleton
      rw [NodalSurface.genusOf, finrank_zero_of_subsingleton]
    rw [h0]; omega
  · have h3 := genusOf_le_one_of_commute x (h1 _)
    rw [h2, ncard_empty]; omega

end GWMemoir.General
