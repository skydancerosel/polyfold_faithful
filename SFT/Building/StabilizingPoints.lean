import SFT.Building.TransversalPoints
import SFT.Building.ConstraintsExist

/-!
# The additional marked points of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.4: every building has a finite set `Ξ` of additional
points, invariant under its automorphisms, with constraints, so that its domain with the marked, nodal and additional points is stable.

* `BuildingData.IsVisible`: points of the first kind, on components which are not trivial cylinders. `BuildingData.IsCylPoint`: points of the second
  kind, on trivial cylinders. In both cases a transversal submanifold of `Q` is part of the condition.
* **`BuildingData.IsBuilding.exists_stabilizing`**: finitely many points of the two kinds, off a given finite set, make every component stable. On a
  component which is not stable and not a trivial cylinder the integral of `u*ω` is positive; this is the condition of stability in the definition of a
  building. There three points of `VisiblePoints.lean` are taken. On a trivial cylinder one point near the positive puncture is taken.
* `hasStableComponents_sigma`: the consequence for the nodal surfaces which form the domain.
* **`exists_invariant_types`**: submanifolds and numbers which are constant on the orbits of the automorphism group.
* **`exists_stabilizing_constraints`**: for every building on a finite family of nodal surfaces, every proper embedding of `Q` and every invariant
  anchor set there are discs, constraints `K` and a centre `v₀` with `κ(v₀) = v₀`, such that the domain with the points of `K` is stable.
* **`Building.exists_stabilizing_constraints`**: the same for every building over a closed manifold `Q`, with the embedding, the retraction and the
  anchor sets, and without further hypotheses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Stability by components -/

section Stability

variable {X : NodedSurface}

/-- More points keep a component stable. -/
theorem NodedSurface.IsUnstableFor.anti {P P' : Set X.S} {x : X.S} (h : X.IsUnstableFor P' x) (hP : P ⊆ P') (hf : P'.Finite) :
    X.IsUnstableFor P x := by
  have hsub : P ∩ connectedComponent x ⊆ P' ∩ connectedComponent x := inter_subset_inter_left _ hP
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, (ncard_le_ncard hsub (hf.subset inter_subset_left)).trans h2⟩
  · exact Or.inr ⟨h1, subset_empty_iff.1 (h2 ▸ hsub)⟩

theorem NodedSurface.isUnstableFor_congr {P : Set X.S} {x y : X.S} (h : connectedComponent x = connectedComponent y) :
    X.IsUnstableFor P x ↔ X.IsUnstableFor P y := by
  unfold NodedSurface.IsUnstableFor
  rw [h]

/-- The points of `P` on the piece `Y c`. -/
def piecePts {I : Type} [Finite I] {Y : I → NodalSurface 0} (P : Set (NodedSurface.sigma Y).S) (c : I) : Set (Y c).S :=
  {x | (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ P}

/-- **Stability of the pieces.** If all components of the disjoint union of the `Y c` with the points of `P`, among them the nodal points, are stable, then every
`Y c` with the points of `P` on it is stable by components. -/
theorem hasStableComponents_sigma {I : Type} [Finite I] {Y : I → NodalSurface 0} {P : Set (NodedSurface.sigma Y).S}
    (hP : (NodedSurface.sigma Y).nodalPts ⊆ P) (h : ∀ x, ¬ (NodedSurface.sigma Y).IsUnstableFor P x) (c : I) :
    HasStableComponents (Y c) (piecePts P c) := by
  intro y hy
  let m : (Y c).S → (NodedSurface.sigma Y).S := fun x => ⟨c, x⟩
  have hmi : Injective m := sigma_mk_injective (β := fun c => (Y c).S) (i := c)
  have hme : Topology.IsEmbedding m := (Topology.IsClosedEmbedding.sigmaMk (σ := fun c => (Y c).S) (i := c)).isEmbedding
  have hc : connectedComponent (m y) = m '' connectedComponent y := connectedComponent_sigma (M := fun c => (Y c).S) c y
  let e : connectedComponent y ≃ₜ connectedComponent (m y) := (hme.homeomorphImage _).trans (Homeomorph.setCongr hc.symm)
  have hn : piecePts P c ∪ (Y c).nodalPts = piecePts P c := union_eq_left.2 fun x hx => hP (mem_nodalPts_sigma.2 hx)
  have him : m '' (piecePts P c ∩ connectedComponent y) = P ∩ connectedComponent (m y) := by
    rw [hc]
    ext w
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, x, h2, rfl⟩
    · rintro ⟨h1, x, h2, rfl⟩; exact ⟨x, ⟨h1, h2⟩, rfl⟩
  refine h (m y) ?_
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hn] at h2
    refine Or.inl ⟨e.symm.toHomotopyEquiv.simplyConnectedSpace, ?_⟩
    rw [← him, ncard_image_of_injective _ hmi]
    exact h2
  · rw [hn] at h2
    exact Or.inr ⟨loops_comm e h1, by rw [← him, h2, image_empty]⟩

end Stability

/-! ## 2. The points -/

namespace BuildingData

variable {X : NodedSurface} (B : BuildingData H X)

/-- **Points of the first kind**: `z` is not special, its component is not a trivial cylinder, `u(z)` lies neither on the periodic orbits of the punctures nor among the
values of `u` at the special points, and there is a submanifold of codimension `2` through `u(z)` transversal to `u`. -/
structure IsVisible (z : X.S) : Prop where
  not_special : z ∉ B.special
  not_cyl : ¬ B.IsTrivialCyl z
  off_circles : B.u z ∉ B.circles
  off_values : B.u z ∉ B.u '' B.special
  transversal : ∃ T : Transversal E Q 2, T.q₀ = B.u z ∧ Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN 2) (fun x => T.h (B.u x)) z)

/-- **Points of the second kind**: `z` is not special, lies on a trivial cylinder, and there is a submanifold of codimension `1` through `u(z)` for which
`T_zS → ℝ × T_qQ/T_qH` is an isomorphism. -/
structure IsCylPoint (z : X.S) : Prop where
  not_special : z ∉ B.special
  cyl : B.IsTrivialCyl z
  transversal : ∃ T : Transversal E Q 1, T.q₀ = B.u z ∧ Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN 1) (fun x => (B.a x, T.h (B.u x))) z)

variable {B} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- Three points of the first kind on a component of positive area. -/
theorem IsBuilding.exists_three_visible [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) {F : Set X.S} (hF : F.Finite) {x : X.S}
    (hx : ¬ B.IsTrivialCyl x) (hA : 0 < B.area x) : ∃ P : Finset X.S, P.card = 3 ∧ ∀ z ∈ P, z ∈ connectedComponent x ∧ z ∉ F ∧ B.IsVisible z := by
  obtain ⟨U, hU, ⟨y, hy⟩, h1⟩ := h.exists_visible hk hA
  have := X.neBot_nhdsNE y
  have h2 : (U \ F).Infinite := (infinite_of_mem_nhds y (hU.mem_nhds hy)).sdiff hF
  obtain ⟨P, hP, hc⟩ := h2.exists_subset_card_eq 3
  refine ⟨P, hc, fun z hz => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 z (hP hz).1
  refine ⟨a1, (hP hz).2, a2, fun h3 => hx ((isTrivialCyl_congr (connectedComponent_eq a1)).2 h3), a4, a5, ?_⟩
  exact exists_transversal_two ((h.contMDiffAt_u hk (fun h => a2 (punct_subset_special h)) fun h => a2 (Or.inr h)).mdifferentiableAt one_ne_zero)
    a3.injective

/-- A point of the second kind on a trivial cylinder. -/
theorem IsBuilding.exists_cylPoint [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {F : Set X.S} (hF : F.Finite) {x : X.S}
    (hx : B.IsTrivialCyl x) : ∃ z ∈ connectedComponent x, z ∉ F ∧ B.IsCylPoint z := by
  obtain ⟨-, z, hz, z', -, -, hs, -, P, hP, -⟩ := id hx
  have hzC : z ∈ connectedComponent x := (hs.symm.subset (mem_insert z _)).2
  have hU : {y | y ∈ connectedComponent x ∧ y ∉ F ∧ y ∉ B.special} ∈ 𝓝[≠] z := by
    have h1 : ((F ∪ B.special) \ {z}).Finite := (hF.union h.finite_special).subset sdiff_subset
    filter_upwards [nhdsWithin_le_nhds (isOpen_connectedComponent.mem_nhds hzC),
      nhdsWithin_le_nhds (h1.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin] with y a1 a2 a3
    exact ⟨a1, fun h => a2 ⟨Or.inl h, a3⟩, fun h => a2 ⟨Or.inr h, a3⟩⟩
  obtain ⟨y, ⟨a1, a2, a3⟩, T, hT⟩ := (h.end_pos z hz P hP).exists_transversal_one (Or.inl rfl) hk (hδ _)
    ((h.eventually_punct z).mono fun y hy => h.contMDiffAt_a hk hy.1 hy.2.1) ((h.eventually_punct z).mono fun y hy => h.contMDiffAt_u hk hy.1 hy.2.1) hU
  exact ⟨y, a1, a2, a3, (isTrivialCyl_congr (connectedComponent_eq a1)).1 hx, T, hT⟩

/-- **Every building can be made stable by finitely many points of the two kinds**, off a given finite set. -/
theorem IsBuilding.exists_stabilizing [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {F : Set X.S} (hF : F.Finite) :
    ∃ P : Finset X.S, (∀ z ∈ P, z ∉ F ∧ (B.IsVisible z ∨ B.IsCylPoint z)) ∧ ∀ x, ¬ X.IsUnstableFor (B.special ∪ P) x := by
  classical
  have key : ∀ x : X.S, ∃ P : Finset X.S, (∀ z ∈ P, z ∉ F ∧ (B.IsVisible z ∨ B.IsCylPoint z)) ∧ ¬ X.IsUnstableFor (B.special ∪ P) x := fun x => by
    by_cases hx : B.IsTrivialCyl x
    · obtain ⟨z, a1, a2, a3⟩ := h.exists_cylPoint hk hδ hF hx
      refine ⟨{z}, fun y hy => by rw [Finset.mem_singleton.1 hy]; exact ⟨a2, Or.inr a3⟩, not_isUnstableFor ?_⟩
      obtain ⟨-, w, -, w', -, hne, hs, -⟩ := hx
      have h1 : (B.special ∪ ({z} : Finset X.S)) ∩ connectedComponent x = {z, w, w'} := by
        rw [union_inter_distrib_right, hs, Finset.coe_singleton, inter_eq_left.2 (singleton_subset_iff.2 a1), union_comm]; rfl
      have h2 : z ∉ ({w, w'} : Set X.S) := fun h2 => a3.not_special (hs.symm.subset h2).1
      rw [h1, ncard_insert_of_notMem h2, ncard_pair hne]
      norm_num
    · by_cases hu : B.IsUnstable x
      · obtain ⟨P, hc, hP⟩ := h.exists_three_visible hk hF hx (h.stable x hx hu)
        refine ⟨P, fun z hz => ⟨(hP z hz).2.1, Or.inl (hP z hz).2.2⟩, not_isUnstableFor ?_⟩
        have h1 : (P : Set X.S) ⊆ (B.special ∪ P) ∩ connectedComponent x := fun z hz => ⟨Or.inr hz, (hP z hz).1⟩
        have h2 := ncard_le_ncard h1 ((h.finite_special.union P.finite_toSet).subset inter_subset_left)
        rw [ncard_coe_finset, hc] at h2
        omega
      · refine ⟨∅, by simp, ?_⟩
        rw [Finset.coe_empty, union_empty]; exact hu
  choose P hP hP' using key
  have : Finite (ConnectedComponents X.S) := finite_of_compact_of_discrete
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  choose r hr using (ConnectedComponents.surjective_coe : Surjective ((↑) : X.S → ConnectedComponents X.S))
  refine ⟨Finset.univ.biUnion fun c => P (r c), fun z hz => ?_, fun x hx => hP' (r x) ?_⟩
  · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hz
    exact hP _ z hc
  · refine ((isUnstableFor_congr (ConnectedComponents.coe_eq_coe.1 (hr x))).2 hx).anti (union_subset_union_right _ ?_)
      (h.finite_special.union (Finset.finite_toSet _))
    exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun c => P (r c)) (Finset.mem_univ (x : ConnectedComponents X.S)))

end BuildingData

/-! ## 3. Constraints which are constant on the orbits -/

variable {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-- There is some constraint type if `Q` is not empty. -/
theorem nonempty_constraintType [T2Space Q] (H : StableHamiltonian E Q n) (q : Q) {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {ℛ : RN N → RN N} {O₁ : Set (RN N)}
    (hℛ : ContDiff ℝ ∞ ℛ) (hO₁ : IsOpen O₁) (hφO : range φ ⊆ O₁) (hfix : ∀ x, ℛ (φ x) = φ x) (hret : ∀ y ∈ O₁, ℛ y ∈ range φ) :
    Nonempty (ConstraintType (E := E) φ ℛ) := by
  have h0 : H.reeb q ≠ 0 := fun h0 => by
    have h1 := H.lam_reeb q
    rw [h0, (H.lam q).map_coord_zero 0 rfl] at h1
    exact zero_ne_one h1
  obtain ⟨f, hf, hf0⟩ := exists_smooth_ne_zero (E := E) q h0
  let e : ℝ ≃L[ℝ] RN 1 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let D : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f q
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN 1) (fun x => e (f x)) q = (e : ℝ →L[ℝ] RN 1).comp D :=
    ((e : ℝ →L[ℝ] RN 1).hasFDerivAt.hasMFDerivAt.comp q ((hf q).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h2 : Surjective ((e : ℝ →L[ℝ] RN 1).comp D) := e.surjective.comp fun r =>
    ⟨(r / D (H.reeb q)) • H.reeb q, (D.map_smul _ _).trans (div_mul_cancel₀ r hf0)⟩
  let T : Transversal E Q 1 := .ofSurj (fun x => e (f x)) (e.contDiff.contMDiff.comp hf) q (by rw [h1]; exact h2)
  obtain ⟨C⟩ := exists_sliceChart hφ hℛ hO₁ hφO hfix hret T
  exact ⟨.ofSecond T C 0⟩

/-- **Submanifolds `H_z` and numbers `ā_z` which are constant on the orbits of the automorphisms**, at all points at which the conditions can be satisfied. -/
theorem exists_invariant_types [T2Space Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (A : Anchors B) {φ : Q → RN N} {ℛ : RN N → RN N}
    [Nonempty (ConstraintType (E := E) φ ℛ)] : ∃ type : (NodedSurface.sigma Y).S → ConstraintType (E := E) φ ℛ,
      (∀ (f : Building.Iso (bld hB) (bld hB)) z, type (f.φ.φ z) = type z) ∧
        ∀ z ∉ B.punct, (∃ D : ConstraintType (E := E) φ ℛ, ConstraintAt A hB D z) → ConstraintAt A hB (type z) z := by
  classical
  let s : Setoid (NodedSurface.sigma Y).S :=
    { r := fun x y => ∃ f : Building.Iso (bld hB) (bld hB), f.φ.φ x = y
      iseqv := ⟨fun x => ⟨Building.Iso.refl _, rfl⟩, fun {x y} ⟨f, hf⟩ => ⟨f.symm, by rw [← hf]; exact f.φ.φ.symm_apply_apply x⟩,
        fun {x y z} ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, by rw [← hg, ← hf]; rfl⟩⟩ }
  let D : (NodedSurface.sigma Y).S → ConstraintType (E := E) φ ℛ := fun z =>
    if h : ∃ D : ConstraintType (E := E) φ ℛ, ConstraintAt A hB D z then h.choose else Classical.arbitrary _
  refine ⟨fun z => D (Quotient.mk s z).out, fun f z => ?_, fun z hz hD => ?_⟩
  · exact congrArg (fun q => D (Quotient.out q)) (Quotient.sound (s := s) (s.symm ⟨f, rfl⟩))
  · obtain ⟨f, hf⟩ : ∃ f : Building.Iso (bld hB) (bld hB), f.φ.φ (Quotient.mk s z).out = z := Quotient.mk_out (s := s) z
    set w := (Quotient.mk s z).out
    have hc := f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
    have hw : w ∉ B.punct := fun h => hz (hf ▸ (hc.mem_punct w).1 h)
    have h1 : ∃ D : ConstraintType (E := E) φ ℛ, ConstraintAt A hB D w := by
      obtain ⟨D', hD'⟩ := hD
      have h2 := hD'.iso hz f.symm
      rw [show f.symm.φ.φ z = w by rw [← hf]; exact f.φ.φ.symm_apply_apply w] at h2
      exact ⟨D', h2⟩
    have h2 : ConstraintAt A hB (D w) w := by
      change ConstraintAt A hB (if h : _ then _ else _) w
      rw [dif_pos h1]; exact h1.choose_spec
    have h3 := h2.iso hw f
    rwa [hf] at h3

/-! ## 4. Every building has stabilizing constraints -/

/-- **Constraints of the two kinds which make the domain of a building stable**, for every proper embedding of `Q` and every invariant anchor set. -/
theorem exists_stabilizing_constraints [T2Space Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (L : BaseLoops B N) (hφ : IsProperEmbedding E L.emb) {ℛ : RN N → RN N}
    {O₁ : Set (RN N)} (hℛ : ContDiff ℝ ∞ ℛ) (hO₁ : IsOpen O₁) (hφO : range L.emb ⊆ O₁) (hfix : ∀ x, ℛ (L.emb x) = L.emb x)
    (hret : ∀ y ∈ O₁, ℛ y ∈ range L.emb) (A : Anchors B)
    (hA : ∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) :
    ∃ (𝔅 : BuildingDisks B) (K : Constraints (E := E) 𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0), IsCenter 𝔅 L v₀ ∧
      (∀ x, ¬ (NodedSurface.sigma Y).IsUnstableFor (B.special ∪ K.pts) x) ∧
      (∀ z ∈ K.pts, z ∉ B.special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
        ((K.type z).lev = none → B.u z ∉ B.circles ∧ B.u z ∉ B.u '' B.special)) ∧
      (∀ i, ∀ y ∈ A.Υ i, ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∈ (𝔅.chart x).symm '' closedBall 0 1 → y = x) ∧
      (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ) ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ := by
  classical
  obtain ⟨P, hP, hst⟩ := hB.exists_stabilizing le_rfl (δ.δ 0).pos (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S))
    (finite_iUnion fun i => (A.Υ i).finite_toSet)
  have hPA : ∀ z ∈ P, ∀ i, z ∉ A.Υ i := fun z hz i h => (hP z hz).1 (mem_iUnion.2 ⟨i, h⟩)
  have hPs : ∀ z ∈ P, z ∉ B.special := fun z hz => (hP z hz).2.elim (fun h => h.not_special) fun h => h.not_special
  obtain ⟨x₀, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty (ConstraintType (E := E) L.emb ℛ) := nonempty_constraintType H (B.u x₀) hφ hℛ hO₁ hφO hfix hret
  obtain ⟨type, ht1, ht2⟩ := exists_invariant_types hB A (φ := L.emb) (ℛ := ℛ)
  have hD : ∀ z ∈ P, ∃ D : ConstraintType (E := E) L.emb ℛ, ConstraintAt A hB D z := fun z hz => by
    rcases (hP z hz).2 with h | h
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ hℛ hO₁ hφO hfix hret T
      exact ⟨.ofFirst T C, hT, fun _ => ⟨h.not_cyl, hb⟩, fun r hr => absurd hr (by simp [ConstraintType.ofFirst])⟩
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ hℛ hO₁ hφO hfix hret T
      exact ⟨.ofSecond T C (B.a z - anchorMean A (flo hB z) (flo hB z).2), hT, fun hl => absurd hl (by simp [ConstraintType.ofSecond]),
        fun r hr => ⟨h.cyl, Option.some.inj hr, hb⟩⟩
  obtain ⟨𝔅, K, v₀, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := exists_constraints_of_points hB L A hA P (fun z hz => ⟨hPs z hz, hPA z hz⟩) type ht1
    fun z hz => ht2 z (fun h => hPs z hz (BuildingData.punct_subset_special h)) (hD z hz)
  refine ⟨𝔅, K, v₀, k1, fun x hx => hst x (hx.anti (union_subset_union_right _ (Finset.coe_subset.2 k2))
    (hB.finite_special.union (Finset.finite_toSet _))), fun z hz => ?_, k9, k5, k6, k7⟩
  obtain ⟨f, w, hw, rfl⟩ := k8 z hz
  refine ⟨(k4 _ hz).1, fun i hi => ?_, (k4 _ hz).2, fun hl => ?_⟩
  · obtain ⟨w', hw', he⟩ := (hA f i).symm.subset hi
    exact hPA w hw i (f.φ.injective he ▸ hw')
  · have hnc : ¬ B.IsTrivialCyl w := fun h => ((k4 _ hz).2.first hl).1 ((f.isTrivialCyl le_rfl (δ.δ 0).pos (δ.δ 0).lt w).2 h)
    have hv := (hP w hw).2.resolve_right fun h => hnc h.cyl
    have hu : B.u (f.φ.φ w) = B.u w := f.comm_u w fun h => hPs w hw (BuildingData.punct_subset_special h)
    rw [hu]
    exact ⟨hv.off_circles, hv.off_values⟩

/-- **Every building over a closed manifold has stabilizing constraints.** Its domain is isomorphic to a finite family of nodal surfaces; for the building on this
family there are base parametrizations `L` with an embedding of `Q`, a retraction `ℛ`, invariant anchor sets `A` on the components which are not trivial
cylinders, discs `𝔅` off the anchors, constraints `K` and a centre `v₀` with `κ(v₀) = v₀`, such that every `Y c` with the special points and the points of `K` is stable by components. -/
theorem Building.exists_stabilizing_constraints [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ) (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (ℛ : RN N → RN N) (O₁ : Set (RN N)) (A : Anchors (α.data.pull e)) (𝔅 : BuildingDisks (α.data.pull e))
      (K : Constraints (E := E) 𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0),
      (ContDiff ℝ ∞ ℛ ∧ IsOpen O₁ ∧ range L.emb ⊆ O₁ ∧ (∀ q, ℛ (L.emb q) = L.emb q) ∧ ∀ y ∈ O₁, ℛ y ∈ range L.emb) ∧
      (∀ i, ∀ x ∈ A.Υ i, ¬ (α.data.pull e).IsTrivialCyl x ∧ x ∉ (α.data.pull e).special) ∧
      (∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) ∧
      IsCenter 𝔅 L v₀ ∧ (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ K.pts) c)) ∧
      (∀ z ∈ K.pts, z ∉ (α.data.pull e).special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
        ((K.type z).lev = none → (α.data.pull e).u z ∉ (α.data.pull e).circles ∧ (α.data.pull e).u z ∉ (α.data.pull e).u '' (α.data.pull e).special)) ∧
      (∀ i, ∀ y ∈ A.Υ i, ∀ x ∈ (α.data.pull e).punct ∪ (NodedSurface.sigma Y).nodalPts, y ∉ (𝔅.chart x).symm '' closedBall 0 1) ∧
      (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ) ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ := by
  obtain ⟨I, hI, Y, ⟨e⟩⟩ := α.dom.exists_iso_sigma
  have hB := α.isBuilding.pull e le_rfl (δ.δ 0).pos
  obtain ⟨N, ⟨L⟩⟩ := exists_baseLoops_compact hB
  have hφ : IsProperEmbedding E L.emb := IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion
  obtain ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩ := exists_contDiff_retraction hφ
  obtain ⟨A, hA, hA'⟩ := exists_anchors hB
  obtain ⟨𝔅, K, v₀, k1, k2, k3, k7, k4, k5, k6⟩ := SFT.exists_stabilizing_constraints hB L hφ r1 r2 r3 r4 r5 A hA
  exact ⟨I, hI, Y, e, hB, N, L, ℛ, O₁, A, 𝔅, K, v₀, ⟨r1, r2, r3, r4, r5⟩, hA', hA, k1,
    hasStableComponents_sigma (subset_union_right.trans subset_union_left) k2, k3,
    fun i y hy x hx h => (hA' i y hy).2 (k7 i y hy x hx h ▸ union_subset BuildingData.punct_subset_special subset_union_right hx), k4, k5, k6⟩

end SFT
