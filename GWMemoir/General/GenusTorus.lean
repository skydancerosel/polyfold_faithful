import GWMemoir.General.GenusInvariance
import GWMemoir.General.GenusAbelian
import GWMemoir.General.ArithmeticGenus

/-!
# The stability of closed surfaces without marked points under gluing

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.5 and Section 2.1.
A component `C` of a noded surface `S` is stable if `2 g(C) + #Σ_C ≥ 3`, `Σ` the set of the special
points, and `∑_C (2 g(C) - 2 + #Σ_C) = 2 g_a - 2 + m`.  Suppose that a closed surface without marked
points is glued at all its nodes to a surface with abelian fundamental group.  The genus of the
latter is at most one and it is the arithmetic genus of `S`.  So the sum is at most `0`, and one of
the components of `S` is not stable.  This is the statement `TorusConstituents`, which therefore holds
for every noded surface, whatever its arithmetic genus.

## Main results

* `simplyConnected_of_genusOf_eq_zero`: a component of genus zero is simply connected.
* `sum_stability_numbers`: `∑_C (2 g(C) - 2 + #Σ_C) = 2 g_a - 2 + m`.
* **`torusConstituents`**: `TorusConstituents X` for every noded surface `X`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Components of genus zero -/

/-- **A component of genus zero is simply connected.** -/
theorem simplyConnected_of_genusOf_eq_zero {p : X.S}
    (h : NodalSurface.genusOf (connectedComponent p) (compBase X p) = 0) :
    SimplyConnectedSpace (connectedComponent p) := by
  classical
  rcases form_or_sphere X p with ⟨P, hP, hne⟩ | ⟨g, hg⟩
  swap
  · exact simplyConnected_of_par hg
  exfalso
  have hsub : Subsingleton (PeriodSpace (connectedComponent p) (compBase X p)) := by
    refine (finrank_zero_iff (R := ℝ)).1 ?_
    rw [← two_mul_genusOf, h]
  have hCo := p1ut_isOpen_comp X p
  have hco (ρ : ℂ →+ ℝ) :
      P1utCo fun y w => if y ∈ connectedComponent p then ρ (P y w) else 0 := by
    intro y
    by_cases hy : y ∈ connectedComponent p
    · filter_upwards [hP.co y hy, hCo.mem_nhds hy] with z h1 h2
      obtain ⟨k, hk⟩ := h1
      filter_upwards [hk] with w hw
      simp only [if_pos hy, if_pos h2]
      rw [hw, hk.self_of_nhds, map_add, map_add]; ring
    · have h1 : (connectedComponent p)ᶜ ∈ 𝓝 y := isClosed_connectedComponent.isOpen_compl.mem_nhds hy
      filter_upwards [h1] with z hz
      exact Eventually.of_forall fun w => by simp only [if_neg hy, if_neg hz]
  obtain ⟨G₁, h₁⟩ := (componentPeriods_eq_zero_iff p ⟨_, hco Complex.reAddGroupHom⟩).1
    (Subsingleton.elim _ _)
  obtain ⟨G₂, h₂⟩ := (componentPeriods_eq_zero_iff p ⟨_, hco Complex.imAddGroupHom⟩).1
    (Subsingleton.elim _ _)
  set f : X.S → ℂ := fun q => ⟨G₁ q, G₂ q⟩ with hf
  have hloc : ∀ y ∈ connectedComponent p, ∀ᶠ w in 𝓝 y, f w = P y w + (f y - P y y) := by
    intro y hy
    filter_upwards [h₁ y hy, h₂ y hy] with w a b
    simp only [if_pos hy, Complex.coe_reAddGroupHom, Complex.coe_imAddGroupHom] at a b
    apply Complex.ext
    · simp only [hf, Complex.add_re, Complex.sub_re]; linear_combination a
    · simp only [hf, Complex.add_im, Complex.sub_im]; linear_combination b
  have hhol : ∀ y ∈ connectedComponent p, P1uaHolAt X f y := fun y hy =>
    ((hP.hol y hy).add (P1uaHolAt.const _ y)).congr
      ((hloc y hy).mono fun w hw => hw.symm)
  have hconst := hol_const_on_component hhol
  refine hne p mem_connectedComponent ?_
  filter_upwards [hloc p mem_connectedComponent, hCo.mem_nhds mem_connectedComponent] with w a b
  rw [hconst w b] at a
  linear_combination -a

/-! ## 2. The stability numbers -/

/-- The genus of the component `C`. -/
def componentGenus (X : NodalSurface m) (C : ConnectedComponents X.S) : ℕ :=
  NodalSurface.genusOf (connectedComponent (C.out : X.S)) (compBase X C.out)

/-- The special points are distributed over the components. -/
lemma sum_ncard_special [Fintype (ConnectedComponents X.S)] :
    ∑ C : ConnectedComponents X.S, (X.special ∩ connectedComponent (C.out : X.S)).ncard =
      m + 2 * X.nodes.ncard := by
  classical
  rw [← p1so_ncard_special X, ncard_eq_toFinset_card _ (p1so_special_finite X),
    Finset.card_eq_sum_card_fiberwise (f := p1soK X) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← ncard_coe_finset]
  congr 1
  ext p
  rw [Finset.mem_coe, Finset.mem_filter, Finite.mem_toFinset]
  refine and_congr_right fun _ => ?_
  rw [← p1soK_eq, p1soK_out]

/-- **`∑_C (2 g(C) - 2 + #Σ_C) = 2 g_a - 2 + m`.** -/
theorem sum_stability_numbers [Fintype (ConnectedComponents X.S)] :
    ∑ C : ConnectedComponents X.S, (2 * (componentGenus X C : ℤ) - 2 +
      (X.special ∩ connectedComponent (C.out : X.S)).ncard) = 2 * X.arithGenus - 2 + m := by
  have h1 := sum_ncard_special (X := X)
  have h2 : X.arithGenus = 1 + X.nodes.ncard +
      ∑ C : ConnectedComponents X.S, ((componentGenus X C : ℤ) - 1) := by
    rw [NodalSurface.arithGenus, finsum_eq_sum_of_fintype]; rfl
  have h3 : ∑ C : ConnectedComponents X.S, (2 * (componentGenus X C : ℤ) - 2 +
      (X.special ∩ connectedComponent (C.out : X.S)).ncard) =
      2 * ∑ C : ConnectedComponents X.S, ((componentGenus X C : ℤ) - 1) +
        ((∑ C : ConnectedComponents X.S, (X.special ∩ connectedComponent (C.out : X.S)).ncard : ℕ) : ℤ) := by
    rw [Finset.mul_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun C _ => by ring
  rw [h3, h1, h2]; push_cast; ring

/-- A component without special points is the whole surface. -/
lemma mem_component_of_no_special {x : X.S} (h : X.special ∩ connectedComponent x = ∅) (z : X.S) :
    z ∈ connectedComponent x := by
  by_contra hz
  obtain ⟨a, b, h4, h5, -⟩ := p1so_cross X {p1soK X x} (mem_singleton _) (C' := p1soK X z)
    (fun h => hz (p1soK_eq.1 h))
  have h6 : a ∈ X.special ∩ connectedComponent x :=
    ⟨Or.inr ⟨_, h4, Sym2.mem_mk_left _ _⟩, p1soK_eq.1 h5⟩
  rw [h] at h6; exact h6

lemma isUnstableComponent_congr {p q : X.S} (h : connectedComponent p = connectedComponent q) :
    X.IsUnstableComponent p ↔ X.IsUnstableComponent q := by
  unfold NodalSurface.IsUnstableComponent
  rw [h]

/-- Commutativity of the fundamental groups is invariant under homeomorphisms. -/
lemma commute_of_homeomorph {C C' : Type} [TopologicalSpace C] [TopologicalSpace C'] (e : C ≃ₜ C')
    (h : ∀ (y : C') (a b : FundamentalGroup C' y), a * b = b * a) (y : C)
    (a b : FundamentalGroup C y) : a * b = b * a := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  let g : FundamentalGroup C y ≃* FundamentalGroup C' (e y) :=
    E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk y)
  apply g.injective
  rw [map_mul, map_mul, h]

/-! ## 3. Surfaces glued to a torus or a sphere -/

namespace SmallDiskStructure

/-- **Constituents of a torus**: if a closed surface without marked points is glued, at all its nodes,
to a surface with abelian fundamental group, then one of its components is not stable. -/
theorem torusConstituents (X : NodalSurface m) : TorusConstituents X := by
  classical
  intro hm 𝒟 c ζ _ hc hab
  by_contra hcon
  push Not at hcon
  have : Fintype (ConnectedComponents X.S) := Fintype.ofFinite _
  -- all components of `S` are stable
  have hst : ∀ p, ¬ X.IsUnstableComponent p := by
    -- the glued surface is connected
    have hY : (𝒟.gluedSurf c).special = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      rcases hz with ⟨i, -⟩ | hz
      · subst hm; exact i.elim0
      · obtain ⟨y, h0, -⟩ := (mem_nodalPts_glueC 𝒟.agreesOn_j).1 hz
        exact hc y h0
    have hall : ∀ z : 𝒟.Glued c, z ∈ connectedComponent ζ :=
      mem_component_of_no_special (X := 𝒟.gluedSurf c) (by rw [hY, empty_inter])
    intro p hp
    obtain ⟨z, hzp, hz⟩ := (infinite_off_discs 𝒟 p).nonempty
    have hzd : z ∈ 𝒟.dom c := mem_dom_of_not_mem fun x hx =>
      hz (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
    have hzζ : z ∈ 𝒟.part c ζ := (mem_part_iff hzd).2 (hall _)
    exact hcon z hzζ ((isUnstableComponent_congr (connectedComponent_eq hzp)).1 hp)
  -- the arithmetic genus of `S` is at most one
  have hg : X.arithGenus ≤ 1 := by
    rw [← arithGenus_gluedC 𝒟 c X.j 𝒟.agreesOn_j]
    have hnodes : (𝒟.gluedSurf c).nodes = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨x, h0, -⟩ := he
      exact hc x h0
    have hall : ∀ z : 𝒟.Glued c, z ∈ connectedComponent ζ :=
      mem_component_of_no_special (X := 𝒟.gluedSurf c) (by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        rcases hz.1 with ⟨i, -⟩ | ⟨e, he, -⟩
        · subst hm; exact i.elim0
        · rw [hnodes] at he; exact he)
    have hsub : Subsingleton (ConnectedComponents (𝒟.gluedSurf c).S) := ⟨fun C C' => by
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe C
      obtain ⟨z', rfl⟩ := ConnectedComponents.surjective_coe C'
      rw [ConnectedComponents.coe_eq_coe, ← connectedComponent_eq (hall z),
        ← connectedComponent_eq (hall z')]⟩
    have : Fintype (ConnectedComponents (𝒟.gluedSurf c).S) := Fintype.ofFinite _
    have h1 := sum_stability_numbers (X := 𝒟.gluedSurf c)
    let C₀ : ConnectedComponents (𝒟.gluedSurf c).S := ConnectedComponents.mk ζ
    rw [Fintype.sum_subsingleton _ C₀] at h1
    have h2 : ((𝒟.gluedSurf c).special ∩ connectedComponent (C₀.out : (𝒟.gluedSurf c).S)).ncard = 0 := by
      rw [ncard_eq_zero ((p1so_special_finite _).subset inter_subset_left)]
      refine eq_empty_of_forall_notMem fun z hz => ?_
      rcases hz.1 with ⟨i, -⟩ | ⟨e, he, -⟩
      · subst hm; exact i.elim0
      · rw [hnodes] at he; exact he
    have h3 : componentGenus (𝒟.gluedSurf c) C₀ ≤ 1 := by
      refine genusOf_le_one_of_commute (X := 𝒟.gluedSurf c) C₀.out ?_
      have key : ∀ s : Set (𝒟.Glued c), s = connectedComponent ζ → ∀ (y : s) (a b : FundamentalGroup s y),
          a * b = b * a := by
        rintro s rfl; exact hab
      exact key _ (connectedComponent_eq (hall _)).symm _
    subst hm
    rw [h2] at h1
    change (𝒟.gluedSurf c).arithGenus ≤ 1
    push_cast at h1
    omega
  -- every component contributes at least `1`
  have hone : ∀ C : ConnectedComponents X.S, (1 : ℤ) ≤ 2 * (componentGenus X C : ℤ) - 2 +
      (X.special ∩ connectedComponent (C.out : X.S)).ncard := fun C => by
    have h1 := hst C.out
    unfold NodalSurface.IsUnstableComponent at h1
    push Not at h1
    obtain ⟨h1, h2⟩ := h1
    rcases Nat.lt_or_ge (componentGenus X C) 1 with h3 | h3
    · have h4 := h1 (simplyConnected_of_genusOf_eq_zero (X := X) (Nat.lt_one_iff.1 h3))
      omega
    · rcases Nat.lt_or_ge (componentGenus X C) 2 with h4 | h4
      · -- a torus without special points is the whole surface, and nothing is glued
        have h5 : (X.special ∩ connectedComponent (C.out : X.S)).ncard ≠ 0 := fun h5 => by
          rw [ncard_eq_zero ((p1so_special_finite X).subset inter_subset_left)] at h5
          have hall := mem_component_of_no_special h5
          have hno : ∀ x : nodalPts X, False := fun x => by
            have h6 : x.1 ∈ X.special ∩ connectedComponent (C.out : X.S) := ⟨Or.inr x.2, hall _⟩
            rw [h5] at h6; exact h6
          obtain rfl : c = 0 := PlumbingPar.ext' fun x => (hno x).elim
          let f := glueZeroIso (𝒟 := 𝒟) (k := X.j) 𝒟.agreesOn_j
          have hall' : ∀ z : 𝒟.Glued (0 : PlumbingPar X), z ∈ connectedComponent ζ :=
            mem_component_of_no_special (X := 𝒟.gluedSurf 0) (by
              refine eq_empty_of_forall_notMem fun z hz => ?_
              rcases hz.1 with ⟨i, -⟩ | hz
              · subst hm; exact i.elim0
              · obtain ⟨y, -, -⟩ := (mem_nodalPts_glueC 𝒟.agreesOn_j).1 hz
                exact hno y)
          exact h2 (commute_of_homeomorph (compHomeo f (hall' _)) hab) |>.ne_empty h5
        omega
      · omega
  have h1 := sum_stability_numbers (X := X)
  have h2 : (1 : ℤ) ≤ ∑ C : ConnectedComponents X.S, (2 * (componentGenus X C : ℤ) - 2 +
      (X.special ∩ connectedComponent (C.out : X.S)).ncard) := by
    obtain ⟨z⟩ : Nonempty X.S := ⟨(infinite_off_discs 𝒟 ((𝒟.plumb c).rep ζ)).nonempty.some⟩
    refine (hone (ConnectedComponents.mk z)).trans ?_
    exact Finset.single_le_sum (f := fun C : ConnectedComponents X.S =>
      2 * (componentGenus X C : ℤ) - 2 + (X.special ∩ connectedComponent (C.out : X.S)).ncard)
      (fun C _ => zero_le_one.trans (hone C)) (Finset.mem_univ _)
  subst hm
  rw [h1] at h2
  push_cast at h2
  omega

end SmallDiskStructure

end GWMemoir.General
