import GWMemoir.General.DeligneMumfordTopology
import GWMemoir.General.GluedStability

/-!
# The arithmetic genus of the glued surfaces, and their stability

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 12–15.

The arithmetic genus `g_a = 1 + #D + Σ_C (g(C) - 1)` does not change under gluing.  It is derived
here
from the statements on the Deligne–Mumford space: after adding marked points outside the discs all
the
surfaces `S_a`, `|a| < 1/2`, are stable, the class `[S_a]` depends continuously on `a`, and the sets
`N_{g,m}` are open (Theorem 2.2).

## Main results

* `genusOf_homeomorph`, **`arithGenus_iso`**: the genus and the arithmetic genus are invariants.
* **`hasStableComponents_glue`**: if the components of `(S, M, D)` are stable, so are those of
  `(S_c, M_c, D_c)`; without further hypotheses if `M` is not empty.
* `exists_stable_marking`: marked points outside the discs which make every component stable.
* **`arithGenus_glue`**: the arithmetic genus of `S_a` is that of `S`, for every noded surface, all
  gluing parameters and every complex structure, from Theorem 2.2, Proposition 2.7 and Theorems
  2.13, 2.19.
* `LocalFamily.arithGenus_surf`: for the families `α_{(a, v)}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure LocalFamily Neck

/-! ## 1. Invariance under isomorphisms -/

/-- The genus is invariant under homeomorphisms, and does not depend on the base point. -/
theorem genusOf_homeomorph {C C' : Type} [TopologicalSpace C] [TopologicalSpace C']
    [PathConnectedSpace C'] (e : C ≃ₜ C') (y : C) (y' : C') :
    NodalSurface.genusOf C y = NodalSurface.genusOf C' y' := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  let f : FundamentalGroup C y ≃* FundamentalGroup C' (e y) :=
    E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk y)
  let g := f.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e y) y')
  have h := (MulEquiv.toAdditive g.abelianizationCongr).toIntLinearEquiv.finrank_eq
  rw [NodalSurface.genusOf, NodalSurface.genusOf, h]

lemma pathConnectedSpace_component {m : ℕ} {X : NodalSurface m} (x : X.S) :
    PathConnectedSpace (connectedComponent x) := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have : LocallyPathConnectedSpace X.S := ChartedSpace.locallyPathConnectedSpace E2 X.S
  exact isPathConnected_iff_pathConnectedSpace.1
    ((isOpen_connectedComponent (x := x)).isConnected_iff_isPathConnected.1
      isConnected_connectedComponent)

/-- An isomorphism maps components to components. -/
lemma preimage_component_iso {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) (x : X.S) :
    f.φ ⁻¹' connectedComponent (f.φ x) = connectedComponent x := by
  refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · have h1 := f.φ.symm.continuous.image_connectedComponent_subset (f.φ x)
    rw [f.φ.symm_apply_apply] at h1
    exact h1 ⟨f.φ y, hy, f.φ.symm_apply_apply y⟩
  · exact f.φ.continuous.image_connectedComponent_subset x ⟨y, hy, rfl⟩

lemma compClass_iso_iff {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) (x y : X.S) :
    p1soK Y (f.φ x) = p1soK Y (f.φ y) ↔ p1soK X x = p1soK X y := by
  rw [p1soK_eq, p1soK_eq, ← preimage_component_iso f y, mem_preimage]

/-- An isomorphism restricts to the components. -/
def compHomeo {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) {x : X.S} {y : Y.S}
    (h : f.φ x ∈ connectedComponent y) : connectedComponent x ≃ₜ connectedComponent y :=
  f.φ.toHomeomorph.subtype fun p => by
    change p ∈ connectedComponent x ↔ f.φ p ∈ connectedComponent y
    rw [← preimage_component_iso f x, mem_preimage, connectedComponent_eq h]

/-- **The arithmetic genus is invariant under isomorphisms.** -/
theorem arithGenus_iso {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) :
    X.arithGenus = Y.arithGenus := by
  let e : ConnectedComponents X.S → ConnectedComponents Y.S := fun C => p1soK Y (f.φ C.out)
  have he : Bijective e := by
    refine ⟨fun C C' h => ?_, fun C => ⟨p1soK X (f.φ.symm C.out), ?_⟩⟩
    · have := (compClass_iso_iff f _ _).1 h
      rwa [p1soK_out, p1soK_out] at this
    · refine ((compClass_iso_iff f _ (f.φ.symm C.out)).2 (p1soK_out _)).trans ?_
      rw [f.φ.apply_symm_apply, p1soK_out]
  have h1 : ∀ C : ConnectedComponents X.S,
      ((NodalSurface.genusOf (connectedComponent C.out) ⟨C.out, mem_connectedComponent⟩ : ℤ) - 1) =
      ((NodalSurface.genusOf (connectedComponent (e C).out)
        ⟨(e C).out, mem_connectedComponent⟩ : ℤ) - 1) := fun C => by
    have h2 : f.φ C.out ∈ connectedComponent (e C).out := p1soK_eq.1 (p1soK_out (e C)).symm
    have := pathConnectedSpace_component (X := Y) (e C).out
    rw [genusOf_homeomorph (compHomeo f h2)]
  rw [NodalSurface.arithGenus, NodalSurface.arithGenus, p1so_iso_ncard f]
  congr 1
  rw [finsum_congr h1]
  exact finsum_comp_equiv (Equiv.ofBijective e he) (f := fun C : ConnectedComponents Y.S =>
    ((NodalSurface.genusOf (connectedComponent C.out) ⟨C.out, mem_connectedComponent⟩ : ℤ) - 1))

/-! ## 2. The components of the glued surface are stable -/

section Stable

variable {m : ℕ} {X : NodalSurface m}

/-- The small disk structure for another set of marked points. -/
def SmallDiskStructure.withMarks (𝒟 : SmallDiskStructure X) {n : ℕ} (z : Fin n → X.S)
    (hz : Injective z) (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) (hoff : ∀ i, z i ∉ 𝒟.union) :
    SmallDiskStructure (X.setMarked z hz hzn) where
  chart := 𝒟.chart
  hol x := ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩
  mem := 𝒟.mem
  zero := 𝒟.zero
  target := 𝒟.target
  disjoint := 𝒟.disjoint
  marked x i h := hoff i (mem_union.2 ⟨x, by
    have e := cdisk_eq_image (𝒟 := 𝒟) (x := x) (r := 1) le_rfl
    exact e.symm ▸ h⟩)

/-- **Stability of the glued surface, by components.**  If all components of `(S, M, D)` are
stable, `M` not empty and outside the discs, then all components of `(S_c, M_c, D_c)` are stable. -/
theorem hasStableComponents_glue {L : Type} {α : MarkedSurface L} (hα : α.Admissible)
    (hst : HasStableComponents α.X α.marks) (hne : α.marks.Nonempty) {𝒟 : SmallDiskStructure α.X}
    (hoff : Disjoint 𝒟.union α.marks) {c : PlumbingPar α.X} (hc : LongNecks c)
    (k : AlmostComplexStructure E2 α.X.S) (hk : 𝒟.AgreesOn k) :
    HasStableComponents (α.glue 𝒟 c k hk).X (α.glue 𝒟 c k hk).marks := by
  classical
  have := hα.finite.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α.marks
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp⟩ := hne
    exact (e ⟨p, hp⟩).elim0
  set z : Fin n → α.X.S := fun i => (e.symm i : α.X.S) with hz
  have hzi : Injective z := Subtype.val_injective.comp e.symm.injective
  have hzr : range z = α.marks := by
    rw [hz, range_comp' Subtype.val e.symm, e.symm.range_eq_univ, image_univ, Subtype.range_coe]
  have hzn : ∀ i, ∀ p ∈ α.X.nodes, z i ∉ p := fun i p hp hzp =>
    disjoint_left.1 hα.off_nodes (e.symm i).2 ⟨p, hp, hzp⟩
  have hzo : ∀ i, z i ∉ 𝒟.union := fun i h => disjoint_left.1 hoff h (e.symm i).2
  let 𝒟' := 𝒟.withMarks z hzi hzn hzo
  intro ζ hζ
  have h1 : (𝒟'.glueC c k hk).IsUnstableComponent ζ := by
    have e1 : (α.glue 𝒟 c k hk).marks = range (𝒟'.glueC c k hk).marked :=
      (MarkedSurface.marks_glue (hk := hk)).trans
        ((congrArg (fun A => 𝒟.proj c '' A) hzr.symm).trans (range_comp (𝒟.proj c) z).symm)
    have h2 : IsUnstableOn (α.glue 𝒟 c k hk).X (α.glue 𝒟 c k hk).marks
      (connectedComponent ζ) := hζ
    rw [e1] at h2
    exact h2
  obtain ⟨p, -, hp⟩ := exists_unstable_constituent (𝒟 := 𝒟') (c := c) (k := k) (hk := hk)
    (torusConstituents_of_ne_zero _ hn) isCutoff_stdCutoff hc ζ h1
  refine hst p ?_
  have h3 : IsUnstableOn α.X (range z) (connectedComponent p) := hp
  rwa [hzr] at h3

/-- Every component contains infinitely many points outside the discs. -/
lemma infinite_off_discs (𝒟 : SmallDiskStructure X) (x : X.S) :
    (connectedComponent x ∩ 𝒟.unionᶜ).Infinite := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hC : IsOpen (connectedComponent x) := isOpen_connectedComponent
  have hO : IsOpen (connectedComponent x ∩ 𝒟.unionᶜ) := hC.inter isClosed_union.isOpen_compl
  have hne : (connectedComponent x ∩ 𝒟.unionᶜ).Nonempty := by
    by_cases hx : x ∈ 𝒟.union
    · obtain ⟨y, hy⟩ := mem_union.1 hx
      have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
      have h2 : 𝒟.pt y 1 ∈ connectedComponent x :=
        (isPreconnected_cdisk y).subset_connectedComponent hy (pt_mem_cdisk h1 h1)
      exact mem_closure_iff.1 (pt_one_mem_closure 𝒟 y) _ hC h2
    · exact ⟨x, mem_connectedComponent, hx⟩
  obtain ⟨y, hy⟩ := hne
  exact infinite_of_mem_nhds y (hO.mem_nhds hy)

/-- **Marked points outside the discs which make every component stable.** -/
theorem exists_stable_marking (X : NodalSurface m) (𝒟 : SmallDiskStructure X) :
    ∃ A : Set X.S, A.Finite ∧ A.Nonempty ∧ Disjoint 𝒟.union A ∧ HasStableComponents X A := by
  have hS : Nonempty X.S := by
    obtain ⟨q⟩ := X.connected.toNonempty
    induction q using Quot.ind with
    | _ x => exact ⟨x⟩
  obtain ⟨x₀⟩ := hS
  obtain ⟨z₀, -, hz₀⟩ := (infinite_off_discs 𝒟 x₀).nonempty
  obtain ⟨A, ⟨h1, h2, h3⟩, h4⟩ := exists_hasStableComponents X (P := ∅) finite_empty
    (Good := fun A => A.Finite ∧ A.Nonempty ∧ Disjoint 𝒟.union A) (fun A h => h.1) (A₀ := {z₀})
    ⟨finite_singleton _, singleton_nonempty _, disjoint_singleton_right.2 hz₀⟩
    fun A hA x _ => by
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := (infinite_off_discs 𝒟 x).exists_notMem_finite hA.1
      refine ⟨insert z A, ⟨hA.1.insert z, insert_nonempty _ _,
        disjoint_insert_right.2 ⟨hz2, hA.2.2⟩⟩, subset_insert _ _, z, mem_insert _ _, hz1, ?_⟩
      rintro ((h | h) | h)
      · exact h
      · exact hz3 h
      · exact hz2 (mem_union.2 ⟨⟨z, h⟩, self_mem_cdisk ⟨z, h⟩ zero_le_one⟩)
  exact ⟨A, h1, h2, h3, by rwa [empty_union] at h4⟩

end Stable

/-! ## 3. The arithmetic genus of the glued surface -/

section Genus

instance {m : ℕ} {X : NodalSurface m} : PreconnectedSpace (GluingPar X) := by
  have h : {a : X.nodes → ℂ | ∀ p, ‖a p‖ < 1 / 2} = Metric.ball 0 (1 / 2) := by
    ext a
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]; rfl
  have h2 : IsPreconnected {a : X.nodes → ℂ | ∀ p, ‖a p‖ < 1 / 2} := by
    rw [h]; exact (convex_ball _ _).isPreconnected
  exact isPreconnected_iff_preconnectedSpace.1 h2

/-- Isomorphic surfaces of classes in `N_{g,m}`. -/
lemma arithGenus_of_mem_typeSet {L : Type} {α : MarkedSurface L} {h h'} {g : ℤ} {n : L → ℕ}
    (hq : Moduli.mk α h h' ∈ typeSet g n) : α.X.arithGenus = g := by
  obtain ⟨β, k, k', h1, h2, -⟩ := hq
  obtain ⟨φ⟩ := Moduli.mk_eq_iff.1 h1
  rw [arithGenus_iso φ.1, h2]

/-- **The arithmetic genus of the glued surface** `S_a` is that of `S`, for every noded surface `S`,
every small disk structure, all gluing parameters `|a| < 1/2` and every complex structure `k` with
`k = j` on the discs. -/
theorem arithGenus_glue (h22 : Theorem_2_2 Unit) (h27 : Prop_2_7 Unit)
    (h213 : Theorem_2_13 Unit .exponential) (h219 : Theorem_2_19 Unit .exponential) {m : ℕ}
    (X : NodalSurface m) (𝒟 : SmallDiskStructure X) (a : GluingPar X)
    (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k) :
    (𝒟.glueC a.toPlumbing k hk).arithGenus = X.arithGenus := by
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := exists_stable_marking X 𝒟
  let α : MarkedSurface Unit := MarkedSurface.ofUnordered X A
  have hα : α.Admissible := MarkedSurface.admissible_ofUnordered X hA1 (disjoint_left.2
    fun p hp hn => disjoint_left.1 hA3 (mem_union.2 ⟨⟨p, hn⟩, self_mem_cdisk ⟨p, hn⟩ zero_le_one⟩)
      hp)
  have hm : α.marks = A := iUnion_const A
  let 𝒟₀ : SmallDiskStructure α.X :=
    { chart := 𝒟.chart
      hol := fun x => ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩
      mem := 𝒟.mem
      zero := 𝒟.zero
      target := 𝒟.target
      disjoint := 𝒟.disjoint
      marked := fun _ i => i.elim0 }
  have hoff : Disjoint 𝒟₀.union α.marks := by rw [hm]; exact hA3
  have hstα : HasStableComponents α.X α.marks := by rw [hm]; exact hA4
  have hadm : ∀ b : GluingPar α.X, (α.glue 𝒟₀ b.toPlumbing k hk).Admissible := fun b =>
    hα.glue (MarkedSurface.marks_subset_dom hoff) (MarkedSurface.injOn_marks hoff)
  have hst : ∀ b : GluingPar α.X, (α.glue 𝒟₀ b.toPlumbing k hk).IsStable := fun b =>
    MarkedSurface.isStable_of_components (hadm b) (hasStableComponents_glue hα hstα
      (by rw [hm]; exact hA2) hoff (longNecks_toPlumbing b) k hk)
  let γ : GluingPar α.X → ℤ := fun b => (α.glue 𝒟₀ b.toPlumbing k hk).X.arithGenus
  have hloc : IsLocallyConstant γ := by
    refine (IsLocallyConstant.iff_eventually_eq γ).2 fun b₀ => ?_
    set β := α.glue 𝒟₀ b₀.toPlumbing k hk with hβ
    obtain ⟨𝔡, -⟩ := h27 β (hadm b₀) (hst b₀)
    obtain ⟨G, -, -⟩ := exists_gluingData (hadm b₀) (hst b₀) 𝔡 isOpen_univ (subset_univ _)
    obtain ⟨F, -, hF⟩ := h213 β (hadm b₀) (hst b₀) G
    have : Finite α.marks := hα.finite
    obtain ⟨μ, f, h1, -, h3⟩ := h219 β F hF α.X 𝒟₀ α.marks (markLabel α)
      (basePar α 𝒟₀ b₀ ⟨k, hk⟩) (goodPoints_basePar hα hoff b₀ ⟨k, hk⟩) 0
      ((baseParIso hα 𝒟₀ b₀ ⟨k, hk⟩).trans (F.isoZero _))
    have hc : ContinuousAt (fun b => basePar α 𝒟₀ b ⟨k, hk⟩) b₀ :=
      continuousAt_id.prodMk continuousAt_const
    have h4 : ContinuousAt (fun b => F.cls _ hF.adm hF.stable (μ (basePar α 𝒟₀ b ⟨k, hk⟩))) b₀ :=
      ContinuousAt.comp (g := F.cls _ hF.adm hF.stable) hF.continuous.continuousAt
        (ContinuousAt.comp (g := μ) h3.self_of_nhds.continuousAt hc)
    have h5 := h4.eventually ((h22.isOpen (γ b₀) fun l => (β.P l).ncard).mem_nhds (by
      change F.cls _ hF.adm hF.stable (μ (basePar α 𝒟₀ b₀ ⟨k, hk⟩)) ∈ _
      rw [h1, hF.cls_zero]
      exact ⟨β, hadm b₀, _, rfl, rfl, fun _ => rfl⟩))
    filter_upwards [hc.eventually h3, h5] with b h6 h7
    obtain ⟨φ, -⟩ := h6.iso
    have h8 := arithGenus_of_mem_typeSet h7
    exact (arithGenus_iso ((baseParIso hα 𝒟₀ b ⟨k, hk⟩).symm.trans φ).1).trans h8
  have h9 : γ a = γ 0 := hloc.apply_eq_of_preconnectedSpace a 0
  have h10 : γ 0 = α.X.arithGenus := by
    change (𝒟₀.glueC (GluingPar.toPlumbing 0) k hk).arithGenus = _
    rw [GluingPar.toPlumbing_zero]
    exact (arithGenus_iso (glueZeroIso (𝒟 := 𝒟₀) hk)).symm
  exact h9.trans h10

/-- The surfaces `α_{(a, v)}` have the arithmetic genus of `α`, for the exponential profile. -/
theorem LocalFamily.arithGenus_surf (h22 : Theorem_2_2 Unit) (h27 : Prop_2_7 Unit)
    (h213 : Theorem_2_13 Unit .exponential) (h219 : Theorem_2_19 Unit .exponential) {L : Type}
    {α : MarkedSurface L} (F : LocalFamily α) (o : F.O) :
    (F.surf .exponential o).X.arithGenus = α.X.arithGenus :=
  arithGenus_glue h22 h27 h213 h219 α.X F.𝒟 (F.a o) _ (F.agreesOn o)

end Genus

end GWMemoir.General
