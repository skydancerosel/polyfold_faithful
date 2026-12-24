import GWMemoir.General.CompactnessContractionStatement
import GWMemoir.General.CompactnessContractionTerminal
import GWMemoir.General.GenusOneAbelian
import GWMemoir.General.GenusInvariance
import GWMemoir.General.StabilizationSphere

/-!
# The contraction of the unstable components on which the limit is constant

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.2 and Proposition 4.9, for the compactness of the
space of stable maps (Theorem 1.12).  Let the `J`-holomorphic maps `U_n : Y_n → Q`, not constant on the unstable components of
`Y_n`, converge to the map `V` on the noded surface `X`, and let `V` be constant on the unstable component `Z` of `X`.

* If the nodes between `Z` and the other components are not resolved in `Y_n` for large `n`, then `U_n` is constant on the components
  of `Y_n` which come from `Z`.  Either `Z` is a component of `Y_n`, and `U_n` is not constant on it; or `Z` is the whole surface, all
  components of `Y_n` are stable, and `2 g - 2 + m > 0`, while `Z` is unstable.  So this case does not occur.
* Otherwise a node between `Z` and another component is resolved for infinitely many `n`.  Then `Z` is a sphere with at most two
  special points, and for these `n` the surfaces `Y_n` are glued surfaces of the noded surface without `Z`.

The number of the components decreases, and after finitely many steps `V` is not constant on the unstable components.

## Main results

* `BubbleLimit.false_of_unresolved`: the first case.
* `BubbleLimit.exists_fewer_components`: the second case.
* **`contractsConstantComponents`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ}
variable {Y : ℕ → NodalSurface m} {D : GluedSeq Y} {U : ∀ n, (Y n).S → Q} {V : D.X.S → Q} {C : ℝ≥0∞}

/-- If a component is not the whole surface, one of its nodal points has its partner on another component. -/
lemma exists_outer_node {X : NodalSurface m} {x₀ z : X.S} (hz : z ∉ connectedComponent x₀) :
    ∃ x : nodalPts X, x.1 ∈ connectedComponent x₀ ∧ (partner x).1 ∉ connectedComponent x₀ := by
  have hiff : ∀ y : X.S, p1soK X y ∈ ({p1soK X x₀} : Set (ConnectedComponents X.S)) ↔ y ∈ connectedComponent x₀ := fun y => by
    rw [mem_singleton_iff, p1soK_eq]
  obtain ⟨a, b, hab, ha, hb⟩ := p1so_cross (X := X) {p1soK X x₀} (C := p1soK X x₀) (C' := p1soK X z) rfl
    (fun h => hz ((hiff z).1 h))
  have h1 := mem_nodalPts_of_mem_nodes hab
  have h2 : partner ⟨a, h1.1⟩ = ⟨b, h1.2⟩ := (mem_nodes_iff (x := ⟨a, h1.1⟩) (y := ⟨b, h1.2⟩)).1 hab |>.symm
  exact ⟨⟨a, h1.1⟩, (hiff a).1 ha, fun h => hb ((hiff b).2 (by rwa [h2] at h))⟩

/-- An unstable component with a special point is a sphere with at most two special points. -/
lemma sphere_of_unstable {X : NodalSurface m} {x₀ s : X.S} (hun : X.IsUnstableComponent x₀) (hs : s ∈ X.special)
    (hs' : s ∈ connectedComponent x₀) :
    SimplyConnectedSpace (connectedComponent x₀) ∧ (X.special ∩ connectedComponent x₀).ncard ≤ 2 := by
  rcases hun with h | ⟨-, h⟩
  · exact h
  · exact absurd ⟨hs, hs'⟩ (h ▸ notMem_empty s)

/-- Among three special points of a component with at most two special points two are equal. -/
lemma eq_or_eq_of_ncard_le {X : NodalSurface m} {x₀ a b c : X.S} (h : (X.special ∩ connectedComponent x₀).ncard ≤ 2)
    (ha : a ∈ X.special ∩ connectedComponent x₀) (hb : b ∈ X.special ∩ connectedComponent x₀)
    (hc : c ∈ X.special ∩ connectedComponent x₀) (hab : a ≠ b) : c = a ∨ c = b := by
  by_contra hcon
  push Not at hcon
  have h1 := (two_lt_ncard_iff ((p1so_special_finite X).subset inter_subset_left)).2
    ⟨a, b, c, ha, hb, hc, hab, hcon.1.symm, hcon.2.symm⟩
  omega

/-! ## 1. The nodes are not resolved -/

/-- **If the nodes between `Z` and the other components are not resolved**, then `V` is not constant on the unstable component
`Z`. -/
theorem BubbleLimit.false_of_unresolved [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hU : IsHolSeq om J U C)
    (hst : ∀ n x, (Y n).IsUnstableComponent x → ∃ y ∈ connectedComponent x, U n y ≠ U n x)
    (hB : BubbleLimit om J U D V) {x₀ : D.X.S} (hun : D.X.IsUnstableComponent x₀)
    (hV : ∀ y ∈ connectedComponent x₀, V y = V x₀)
    (hr : ∀ x : nodalPts D.X, x.1 ∈ connectedComponent x₀ → (partner x).1 ∉ connectedComponent x₀ →
      ∀ᶠ n in atTop, (D.c n).at' x = 0) : False := by
  classical
  haveI : Finite (nodalPts D.X) := (finite_nodalPts D.X).to_subtype
  have hZ : IsClopen (connectedComponent x₀) := isClopen_component x₀
  have hr' : ∀ᶠ n in atTop, D.presentation.Unresolved (connectedComponent x₀) n := by
    refine eventually_all.2 fun x => ?_
    by_cases hx : x.1 ∈ connectedComponent x₀
    · by_cases hp : (partner x).1 ∈ connectedComponent x₀
      · exact Eventually.of_forall fun n _ => Or.inl hp
      · exact (hr x hx hp).mono fun n h _ => Or.inr h
    · exact Eventually.of_forall fun n h => absurd h hx
  have hconst := hB.eventually_constant hJ hU hZ hV hr'
  by_cases hall : ∀ z, z ∈ connectedComponent x₀
  · -- the whole surface
    obtain ⟨n, hn⟩ := hconst.exists
    have h1 : ∀ ζ, ¬ (Y n).IsUnstableComponent ζ := fun ζ hζ => by
      obtain ⟨p, hp, rfl⟩ := D.presentation.exists_toY n ζ
      obtain ⟨y, hy, hne⟩ := hst n _ hζ
      exact hne (hn p (hall p) hp y hy)
    haveI : LocallyConnectedSpace (Y n).S := ChartedSpace.locallyConnectedSpace E2 (Y n).S
    haveI : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
    haveI : Fintype (ConnectedComponents (Y n).S) := Fintype.ofFinite _
    haveI : Fintype (ConnectedComponents D.X.S) := Fintype.ofFinite _
    have h2 := sum_stabilityNumber (X := Y n)
    have h3 := sum_stabilityNumber (X := D.X)
    have h4 : D.X.arithGenus = (Y n).arithGenus :=
      (SmallDiskStructure.arithGenus_gluedC D.𝒟 (D.c n) (D.k n) (D.agrees n)).symm.trans (arithGenus_iso (D.iso n))
    have h5 : (1 : ℤ) ≤ ∑ C : ConnectedComponents (Y n).S, stabilityNumber (Y n) C.out := by
      refine (one_le_stabilityNumber (h1 (ConnectedComponents.mk (D.presentation.toY n x₀)).out)).trans ?_
      exact Finset.single_le_sum (f := fun C : ConnectedComponents (Y n).S => stabilityNumber (Y n) C.out)
        (fun C _ => zero_le_one.trans (one_le_stabilityNumber (h1 _))) (Finset.mem_univ _)
    have h6 : ∑ C : ConnectedComponents D.X.S, stabilityNumber D.X C.out ≤ 0 :=
      Finset.sum_nonpos fun C _ => stabilityNumber_nonpos
        ((isUnstableComponent_congr (connectedComponent_eq (hall C.out))).1 hun)
    rw [h2, ← h4] at h5
    rw [h3] at h6
    omega
  · push Not at hall
    obtain ⟨z, hz⟩ := hall
    obtain ⟨x₁, hx₁, hp₁⟩ := exists_outer_node hz
    obtain ⟨-, hcard⟩ := sphere_of_unstable hun (Or.inr x₁.2) hx₁
    have h0 : ∀ᶠ n in atTop, ∀ x : nodalPts D.X, x.1 ∈ connectedComponent x₀ → (D.c n).at' x = 0 := by
      refine eventually_all.2 fun x => ?_
      by_cases hx : x.1 ∈ connectedComponent x₀
      · refine (hr x hx fun hp => ?_).mono fun n h _ => h
        have hne : x.1 ≠ (partner x).1 := fun h => partner_ne x (Subtype.ext h.symm)
        rcases eq_or_eq_of_ncard_le hcard ⟨Or.inr x.2, hx⟩ ⟨Or.inr (partner x).2, hp⟩ ⟨Or.inr x₁.2, hx₁⟩ hne with h | h
        · exact hp₁ (by rw [Subtype.ext h]; exact hp)
        · exact hp₁ (by rw [Subtype.ext h, partner_partner]; exact hx)
      · exact Eventually.of_forall fun n h => absurd h hx
    obtain ⟨n, hn, hn0⟩ := (hconst.and h0).exists
    have hd : x₀ ∈ D.𝒟.dom (D.c n) := fun x hx hpx =>
      hx (hn0 x ((GluedPresentation.cdisk_subset hZ x
        (SmallDiskStructure.cdisk_mono ((D.c n).norm_lt x).le hpx)).1 mem_connectedComponent))
    obtain ⟨y, hy, hne⟩ := hst n _ (GluedPresentation.isUnstable_of_unglued (P := D.presentation) hn0 hun)
    exact hne (hn x₀ mem_connectedComponent hd y hy)

/-! ## 2. A node is resolved -/

/-- An attached surface has more components. -/
lemma card_components_lt {X X' : NodalSurface m} {y' : X'.S} (Φ : (attach X' y').Iso X) {x : X.S}
    (h : ∀ a : X'.S, Φ.φ (Sum.inl a : X'.S ⊕ S2) ∉ connectedComponent x) :
    Nat.card (ConnectedComponents X'.S) < Nat.card (ConnectedComponents X.S) := by
  classical
  haveI : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  haveI : LocallyConnectedSpace X'.S := ChartedSpace.locallyConnectedSpace E2 X'.S
  haveI : Fintype (ConnectedComponents X.S) := Fintype.ofFinite _
  haveI : Fintype (ConnectedComponents X'.S) := Fintype.ofFinite _
  let e : (X'.S ⊕ S2) ≃ₜ X.S := Φ.φ.toHomeomorph
  have he : ∀ a : X'.S, e (Sum.inl a) = Φ.φ (Sum.inl a : X'.S ⊕ S2) := fun a => rfl
  have hc : Continuous fun a : X'.S => e (Sum.inl a) := e.continuous.comp continuous_inl
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem hc.connectedComponentsMap (fun A B hAB => ?_) (b := ConnectedComponents.mk x) ?_
  · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe A
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe B
    have h1 : connectedComponent (e (Sum.inl a)) = connectedComponent (e (Sum.inl b)) := ConnectedComponents.coe_eq_coe.1 hAB
    have h2 : (Sum.inl b : X'.S ⊕ S2) ∈ connectedComponent (Sum.inl a : X'.S ⊕ S2) := by
      have h3 := e.symm.continuous.mapsTo_connectedComponent (e (Sum.inl a)) (h1.symm ▸ mem_connectedComponent : e (Sum.inl b) ∈ _)
      rwa [e.symm_apply_apply, e.symm_apply_apply] at h3
    rw [sum_connectedComponent_inl] at h2
    obtain ⟨b', hb', h4⟩ := h2
    obtain rfl : b' = b := Sum.inl_injective h4
    exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hb')
  · rintro ⟨A, hA⟩
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe A
    have h1 : connectedComponent (e (Sum.inl a)) = connectedComponent x := ConnectedComponents.coe_eq_coe.1 hA
    exact h a (h1 ▸ mem_connectedComponent)

/-- **If a node between `Z` and another component is resolved**, then the maps converge on a surface with fewer components. -/
theorem BubbleLimit.exists_fewer_components [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hU : IsHolSeq om J U C)
    (hB : BubbleLimit om J U D V) {x₀ : D.X.S} (hun : D.X.IsUnstableComponent x₀)
    (hV : ∀ y ∈ connectedComponent x₀, V y = V x₀) {x : nodalPts D.X} (hx : x.1 ∈ connectedComponent x₀)
    (hp : (partner x).1 ∉ connectedComponent x₀) (h0 : ∀ n, (D.c n).at' x ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D' : GluedSeq fun n => Y (φ n)) (V' : D'.X.S → Q),
      BubbleLimit om J (fun n => U (φ n)) D' V' ∧
        Nat.card (ConnectedComponents D'.X.S) < Nat.card (ConnectedComponents D.X.S) := by
  classical
  obtain ⟨hsc, hcard⟩ := sphere_of_unstable hun (Or.inr x.2) hx
  have hZ : connectedComponent x₀ = connectedComponent x.1 := connectedComponent_eq hx
  -- the other special point
  obtain ⟨p, hpZ, hpx, hps⟩ : ∃ p ∈ connectedComponent x₀, p ≠ x.1 ∧
      ∀ q ∈ D.X.special, q ∈ connectedComponent x₀ → q = x.1 ∨ q = p := by
    by_cases h : ∃ s ∈ D.X.special ∩ connectedComponent x₀, s ≠ x.1
    · obtain ⟨s, hs, hsx⟩ := h
      exact ⟨s, hs.2, hsx, fun q hq hq' => eq_or_eq_of_ncard_le hcard ⟨Or.inr x.2, hx⟩ hs ⟨hq, hq'⟩ hsx.symm⟩
    · push Not at h
      obtain ⟨p, hp1, hp2⟩ := ((infinite_off_discs D.𝒟 x₀).mono inter_subset_left).exists_notMem_finite (finite_singleton x.1)
      exact ⟨p, hp1, hp2, fun q hq hq' => Or.inl (h q ⟨hq, hq'⟩)⟩
  rw [hZ] at hsc hp hpZ hps
  obtain ⟨X', y', Φ, h1, h2, h3, h4⟩ := exists_attachIso_of_sphere hsc hp hpZ hpx
    (fun q hq hqZ => hps q (Or.inr hq) hqZ)
    (fun i hi => (hps _ (Or.inl ⟨i, rfl⟩) hi).resolve_left fun h => marked_not_mem_nodalPts i (h ▸ x.2))
  have h5 : nodalMap Φ (nodeBase X' y') = partner x := Subtype.ext h3
  have h6 : ∀ s : S2, V (Φ.φ (Sum.inr s : X'.S ⊕ S2)) = V x₀ := fun s => by
    refine hV _ (by_contra fun h => ?_)
    rw [hZ] at h
    have h7 : Φ.φ (Sum.inr s : X'.S ⊕ S2) ∈ Φ.φ '' range (Sum.inl : X'.S → X'.S ⊕ S2) := by rw [h4]; exact h
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h7
    exact Sum.inl_ne_inr (Φ.φ.injective ha)
  obtain ⟨φ, hφ, R, hR⟩ := hB.exists_contraction hJ hU Φ (fun n => by rw [h5, PlumbingPar.at_partner]; exact h0 n)
    (fun s s' => (h6 s).trans (h6 s').symm)
  refine ⟨φ, hφ, R.toGluedSeq, _, hR, card_components_lt Φ (x := x.1) fun a ha => ?_⟩
  have h7 : Φ.φ (Sum.inl a : X'.S ⊕ S2) ∈ (connectedComponent x.1)ᶜ := by
    rw [← h4]; exact ⟨_, ⟨a, rfl⟩, rfl⟩
  exact h7 ha

/-! ## 3. The theorem -/

/-- **The contraction of the unstable components on which the limit is constant.** -/
theorem contractsConstantComponents [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) :
    ContractsConstantComponents om J m := by
  intro Y U C D V hU hst hB
  induction hN : Nat.card (ConnectedComponents D.X.S) using Nat.strong_induction_on generalizing Y with
  | _ N ih =>
    by_cases hcon : ∀ x, D.X.IsUnstableComponent x → ∃ y ∈ connectedComponent x, V y ≠ V x
    · exact ⟨id, strictMono_id, D, V, hB, hcon⟩
    push Not at hcon
    obtain ⟨x₀, hun, hV⟩ := hcon
    -- a node which is resolved for infinitely many `n`
    obtain ⟨x, hx, hp, hfr⟩ : ∃ x : nodalPts D.X, x.1 ∈ connectedComponent x₀ ∧ (partner x).1 ∉ connectedComponent x₀ ∧
        ∃ᶠ n in atTop, (D.c n).at' x ≠ 0 := by
      by_contra h
      push Not at h
      exact hB.false_of_unresolved hJ hU hst hun hV fun x hx hp => (h x hx hp).mono fun n hn => by simpa using hn
    obtain ⟨φ, hφ, h0⟩ := extraction_of_frequently_atTop hfr
    obtain ⟨φ', hφ', D', V', hB', hlt⟩ := (hB.comp hφ).exists_fewer_components hJ (hU.comp φ) (D := D.comp hφ) hun hV hx hp h0
    obtain ⟨φ'', hφ'', D'', V'', hB'', h''⟩ := ih _ (hN ▸ hlt) D' V' ((hU.comp φ).comp φ')
      (fun n => hst (φ (φ' n))) hB' rfl
    exact ⟨fun n => φ (φ' (φ'' n)), hφ.comp (hφ'.comp hφ''), D'', V'', hB'', h''⟩

end GWMemoir.General
