import SFT.Building.Constraints
import SFT.Building.MapSpaceExample

/-!
# Constraints for a given building exist

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.4 and Definition 8.6.

* `anchorMean`: the averages `ℓ_i` of a building. `ConstraintAt`: the conditions on the submanifold `H_z` and the number `ā_z` at a point `z` of a
  building. For the first kind the component of `z` is not a trivial cylinder and `T_qQ = Tu(T_zS) ⊕ T_qH_z`, for the second kind it is a trivial
  cylinder and `T_zS → ℝ × T_qQ/T_qH_z` is an isomorphism. In terms of the submersion `h` with `H_z = {h = 0}` these are the conditions that
  `d(h ∘ u)(z)`, respectively `d(a, h ∘ u)(z)`, is bijective.
* **`exists_constraints`**: for a finite set of points, invariant under the automorphisms, with invariant submanifolds and numbers, there are
  cut-off functions which are invariant under the automorphisms, with supports in given neighbourhoods. The building itself lies in the domain of `κ`
  and is a fixed point of `κ`, and `κ` commutes with the action of the automorphisms.
* `ConstraintAt.iso`, **`exists_constraints_of_points`**: the conditions are transported by the automorphisms, and constraints at finitely many given
  points extend to invariant constraints at the points of their orbits. The discs can be chosen off these points and off the anchors.
* `ConstraintType.ofFirst`, `ConstraintType.ofSecond`: the constraint types of a submanifold.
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
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The constraint type of the first kind for a submanifold of codimension `2`; an adapted chart exists by `exists_sliceChart`. -/
def ConstraintType.ofFirst {N : ℕ} {φ : Q → RN N} {ℛ : RN N → RN N} (T : Transversal E Q 2) (C : SliceChart φ ℛ T) :
    ConstraintType (E := E) φ ℛ := ⟨2, T, C, none, rfl⟩

/-- The constraint type of the second kind for a submanifold of codimension `1` and a number. -/
def ConstraintType.ofSecond {N : ℕ} {φ : Q → RN N} {ℛ : RN N → RN N} (T : Transversal E Q 1) (C : SliceChart φ ℛ T) (r : ℝ) :
    ConstraintType (E := E) φ ℛ := ⟨1, T, C, some r, rfl⟩

variable {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-- The averages of the `ℝ`-component of the building over the anchors. -/
def anchorMean (A : Anchors B) (i : ℕ) (hi : i < B.top + 1) : ℝ := ((A.Υ ⟨i, hi⟩).card : ℝ)⁻¹ * ∑ x ∈ A.Υ ⟨i, hi⟩, B.a x

theorem anchorLevel_center {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝔅 L v₀)
    (A : Anchors B) (i : Fin (B.top + 1)) : anchorLevel 𝔅 L hB A v₀ i = anchorMean A i i.2 := by
  rw [anchorLevel, anchorMean]
  exact congrArg _ (Finset.sum_congr rfl fun x hx => by rw [h₀.1 x (A.off i x hx)])

/-- **The conditions on `H_z` and `ā_z` at a point `z` of the building.** -/
structure ConstraintAt (A : Anchors B) (hB : B.IsBuilding 3 (δ.δ 0).δ) {φ : Q → RN N} {ℛ : RN N → RN N} (D : ConstraintType (E := E) φ ℛ)
    (z : (NodedSurface.sigma Y).S) : Prop where
  center : D.H.q₀ = B.u z
  first : D.lev = none → ¬ B.IsTrivialCyl z ∧ Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN D.d) (fun x => D.H.h (B.u x)) z)
  second : ∀ r, D.lev = some r → B.IsTrivialCyl z ∧ B.a z - anchorMean A (flo hB z) (flo hB z).2 = r ∧
    Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN D.d) (fun x => (B.a x, D.H.h (B.u x))) z)

/-- A smooth cut-off function on the surface. -/
theorem exists_cutoff_near {X : NodedSurface} (z : X.S) {U : Set X.S} (hU : U ∈ 𝓝 z) :
    ∃ χ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ χ z = 1 ∧ tsupport χ ⊆ U := by
  obtain ⟨V, h1, h2, h3⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨χ, a1, a2, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E2) (n := ⊤) (isOpen_interior (s := V)).isClosed_compl
    (isClosed_singleton (x := z)) (disjoint_left.2 fun x hx hx' => hx (by rw [hx']; exact mem_interior_iff_mem_nhds.2 h1))
  refine ⟨χ, χ.contMDiff, a2 rfl, (closure_minimal (fun y hy => ?_) h2).trans h3⟩
  by_contra h4
  exact hy (a1 fun h5 => h4 (interior_subset h5))

/-- **Existence of invariant constraints for a building.** -/
theorem exists_constraints [T2Space Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (A : Anchors B)
    (hA : ∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) {ℛ : RN N → RN N}
    (pts : Finset (NodedSurface.sigma Y).S) (hpts : ∀ (f : Building.Iso (bld hB) (bld hB)) z, z ∈ pts → f.φ.φ z ∈ pts)
    (hcore : ∀ z ∈ pts, ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, z ∉ (𝔅.chart x).symm '' closedBall 0 1)
    (hanchor : ∀ z ∈ pts, ∀ i, z ∉ A.Υ i) (type : (NodedSurface.sigma Y).S → ConstraintType (E := E) L.emb ℛ)
    (htype : ∀ (f : Building.Iso (bld hB) (bld hB)), ∀ z ∈ pts, type (f.φ.φ z) = type z) (hat : ∀ z ∈ pts, ConstraintAt A hB (type z) z)
    {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ z ∈ pts, U z ∈ 𝓝 z) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝔅 L v₀) :
    ∃ K : Constraints (E := E) 𝔅 A L.emb ℛ, K.pts = pts ∧ K.type = type ∧ (∀ z ∈ pts, tsupport (K.χ z) ⊆ U z) ∧
      (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ) ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ := by
  classical
  have := Building.finite_aut le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt (bld hB)
  let _ := Fintype.ofFinite (Building.Iso (bld hB) (bld hB))
  obtain ⟨V, hV, hVd⟩ := pts.finite_toSet.t2_separation
  have hfin : (B.punct ∪ (NodedSurface.sigma Y).nodalPts).Finite := hB.finite_punct.union (NodedSurface.sigma Y).finite_nodalPts
  have hnp : ∀ z ∈ pts, z ∉ B.punct := fun z hz h => hcore z hz z (Or.inl h) (𝔅.mem_disc (Or.inl h))
  have hN : ∀ z ∈ pts, ∀ᶠ y in 𝓝 z, y ∈ U z ∧ y ∈ V z ∧ (∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∉ (𝔅.chart x).symm '' closedBall 0 1) ∧
      (∀ i, y ∉ A.Υ i) ∧ y ∉ B.punct ∧ L.emb (B.u y) ∈ (type z).C.ψ.source := fun z hz => by
    have hcl : IsClosed B.punct := hB.finite_punct.isClosed
    have h1 : ContinuousAt (fun y => L.emb (B.u y)) z :=
      L.smooth.continuous.continuousAt.comp (hB.continuousOn_u.continuousAt (hcl.isOpen_compl.mem_nhds (hnp z hz)))
    have h2 : ∀ᶠ y in 𝓝 z, ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∉ (𝔅.chart x).symm '' closedBall 0 1 :=
      (eventually_all_finite hfin).2 fun x hx => (isClosed_disc (𝔅.isHolChart hx).2).isOpen_compl.mem_nhds (hcore z hz x hx)
    have h3 : ∀ᶠ y in 𝓝 z, ∀ i, y ∉ A.Υ i := eventually_all.2 fun i => (A.Υ i).finite_toSet.isClosed.isOpen_compl.mem_nhds (hanchor z hz i)
    have h4 : ∀ᶠ y in 𝓝 z, L.emb (B.u y) ∈ (type z).C.ψ.source :=
      h1.eventually ((type z).C.ψ.open_source.mem_nhds (by beta_reduce; rw [← (hat z hz).center]; exact (type z).C.center))
    filter_upwards [hU z hz, (hV z).2.mem_nhds (hV z).1, h2, h3, hcl.isOpen_compl.mem_nhds (hnp z hz), h4] with y b1 b2 b3 b4 b5 b6
    exact ⟨b1, b2, b3, b4, b5, b6⟩
  have hex : ∀ z, ∃ χ : (NodedSurface.sigma Y).S → ℝ, z ∈ pts → ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ χ z = 1 ∧ ∀ y ∈ tsupport χ, y ∈ U z ∧ y ∈ V z ∧
      (∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∉ (𝔅.chart x).symm '' closedBall 0 1) ∧
      (∀ i, y ∉ A.Υ i) ∧ y ∉ B.punct ∧ L.emb (B.u y) ∈ (type z).C.ψ.source := fun z => by
    by_cases hz : z ∈ pts
    · obtain ⟨χ, h1, h2, h3⟩ := exists_cutoff_near z (hN z hz)
      exact ⟨χ, fun _ => ⟨h1, h2, fun y hy => h3 hy⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose χ₀ hχ₀ using hex
  -- the product over the automorphisms
  let χ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℝ := fun z x => ∏ f : Building.Iso (bld hB) (bld hB), χ₀ (f.φ.φ z) (f.φ.φ x)
  have hsub : ∀ z, tsupport (χ z) ⊆ tsupport (χ₀ z) := fun z => closure_mono fun y hy => by
    have h1 := Finset.prod_ne_zero_iff.1 hy (Building.Iso.refl _) (Finset.mem_univ _)
    exact h1
  have hs := fun z (hz : z ∈ pts) y (hy : y ∈ tsupport (χ z)) => (hχ₀ z hz).2.2 y (hsub z hy)
  have hinv : ∀ (f : Building.Iso (bld hB) (bld hB)) z x, χ (f.φ.φ z) (f.φ.φ x) = χ z x := fun f z x => by
    refine Fintype.prod_bijective (fun g => f.trans g) ⟨fun g g' h => ?_, fun g => ⟨f.symm.trans g, ?_⟩⟩ _ _ fun g => rfl
    · refine Building.Iso.ext (NodedSurface.Iso.ext fun y => ?_)
      obtain ⟨y, rfl⟩ := f.φ.surjective y
      exact congrArg (fun k : Building.Iso (bld hB) (bld hB) => k.φ.φ y) h
    · refine Building.Iso.ext (NodedSurface.Iso.ext fun y => ?_)
      exact congrArg g.φ.φ (f.φ.φ.symm_apply_apply y)
  let K : Constraints (E := E) 𝔅 A L.emb ℛ :=
    { pts := pts, type := type, χ := χ
      smooth := fun z hz => contMDiff_finsetProd fun f _ => (hχ₀ _ (hpts f z hz)).1.comp f.φ.φ.contMDiff
      one := fun z hz => Finset.prod_eq_one fun f _ => (hχ₀ _ (hpts f z hz)).2.1
      core := fun z hz x hx => Set.disjoint_left.2 fun y hy h => (hs z hz y hy).2.2.1 x hx h
      anchor := fun z hz i x hx h => (hs z hz x h).2.2.2.1 i hx
      disj := fun z hz z' hz' hne => Set.disjoint_left.2 fun y hy hy' =>
        Set.disjoint_left.1 (hVd hz hz' hne) (hs z hz y hy).2.1 (hs z' hz' y hy').2.1 }
  have hc := fun f : Building.Iso (bld hB) (bld hB) => f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have hval : ∀ z ∈ pts, ∀ x ∈ tsupport (χ z), (mapOf δ 𝔅 L hB v₀ x).2 ∈ (type z).C.ψ.source := fun z hz x hx => by
    rw [h₀.1 x (hs z hz x hx).2.2.2.2.1]; exact (hs z hz x hx).2.2.2.2.2
  have hsat : K.Sat L hB v₀ := fun z hz => by
    refine ⟨hval z hz z (K.self_mem hz), ?_, ?_⟩
    · rw [h₀.1 z (hnp z hz)]
      change (type z).C.pr ((type z).C.ψ (L.emb (B.u z))) = 0
      rw [← (hat z hz).center, ((type z).C.pr_emb _ (type z).C.center).2, (type z).H.h_center]
    · rw [h₀.1 z (hnp z hz), anchorLevel_center h₀]
      change (type z).dev (B.a z) _ = 0
      unfold ConstraintType.dev
      cases hl : (type z).lev with
      | none => rfl
      | some r => exact sub_eq_zero.2 ((hat z hz).second r hl).2.1
  have hdom : v₀ ∈ K.dom L hB := Constraints.mem_dom_of_sat hsat hval
  refine ⟨K, rfl, rfl, fun z hz y hy => (hs z hz y hy).1, fun f => ⟨fun z => ⟨hpts f z, fun h => ?_⟩, htype f, fun z _ x => hinv f z x, hA f⟩, hdom,
    Constraints.kap_eq_of_sat hdom hsat⟩
  have h1 := hpts f.symm _ h
  rwa [show f.symm.φ.φ (f.φ.φ z) = z from f.φ.φ.symm_apply_apply z] at h1

/-! ## The orbits of given points -/

theorem bijective_mfderiv_comp_iso {X X' : NodedSurface} (e : X.Iso X') {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X'.S → V} {x : X.S}
    (h : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) g (e.φ x))) : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun y => g (e.φ y)) x) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) g (e.φ x) := mdifferentiableAt_of_mfderiv_injective h.1
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) e.φ x := e.φ.mdifferentiable (by simp) x
  have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun y => g (e.φ y)) x = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) g (e.φ x)).comp (e.D x) := mfderiv_comp x h1 h2
  have h4 : Bijective (e.D x) := ⟨e.D_injective x, LinearMap.surjective_of_injective (f := (e.D x : E2 →ₗ[ℝ] E2)) (e.D_injective x)⟩
  rw [h3]
  exact h.comp h4

/-- The conditions at `z` are transported by the automorphisms. -/
theorem ConstraintAt.iso [T2Space Q] {A : Anchors B} {hB : B.IsBuilding 3 (δ.δ 0).δ} {φ : Q → RN N} {ℛ : RN N → RN N}
    {D : ConstraintType (E := E) φ ℛ} {z : (NodedSurface.sigma Y).S} (h : ConstraintAt A hB D z) (hz : z ∉ B.punct)
    (f : Building.Iso (bld hB) (bld hB)) : ConstraintAt A hB D (f.φ.φ z) := by
  have hu : ∀ x ∉ B.punct, B.u (f.φ.φ x) = B.u x := f.comm_u
  have ha : ∀ x ∉ B.punct, B.a (f.φ.φ x) = B.a x := fun x hx =>
    f.comm_a_self le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt hx
  have hc := f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have hcy := f.isTrivialCyl le_rfl (δ.δ 0).pos (δ.δ 0).lt z
  have hfl : flo hB (f.φ.φ z) = flo hB z := Fin.ext (hc.floor z).symm
  have hsy : ∀ x, f.symm.φ.φ (f.φ.φ x) = x := fun x => f.φ.φ.symm_apply_apply x
  have hev : ∀ᶠ y in 𝓝 (f.φ.φ z), B.a y = B.a (f.symm.φ.φ y) ∧ B.u y = B.u (f.symm.φ.φ y) := by
    have h1 : f.φ.φ z ∉ B.punct := fun h1 => hz ((hc.mem_punct z).2 h1)
    filter_upwards [hB.finite_punct.isClosed.isOpen_compl.mem_nhds h1] with y hy
    obtain ⟨x, rfl⟩ := f.φ.surjective y
    have hx : x ∉ B.punct := fun h2 => hy ((hc.mem_punct x).1 h2)
    rw [hsy]
    exact ⟨ha x hx, hu x hx⟩
  have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : (NodedSurface.sigma Y).S → V),
      (∀ᶠ y in 𝓝 (f.φ.φ z), g y = g (f.symm.φ.φ y)) → Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) g z) →
        Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) g (f.φ.φ z)) := fun g hg hb => by
    rw [Filter.EventuallyEq.mfderiv_eq hg]
    exact bijective_mfderiv_comp_iso f.symm.φ (x := f.φ.φ z) (by rw [hsy]; exact hb)
  refine ⟨h.center.trans (hu z hz).symm, fun hl => ⟨fun h1 => (h.first hl).1 (hcy.1 h1), key _ ?_ (h.first hl).2⟩, fun r hr =>
    ⟨hcy.2 (h.second r hr).1, ?_, key _ ?_ (h.second r hr).2.2⟩⟩
  · filter_upwards [hev] with y hy; rw [hy.2]
  · rw [ha z hz]
    have h1 := (h.second r hr).2.1
    simpa only [hfl] using h1
  · filter_upwards [hev] with y hy; rw [← hy.1, ← hy.2]

/-- **Constraints at the orbits of given points.** -/
theorem exists_constraints_of_points [T2Space Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (L : BaseLoops B N) (A : Anchors B)
    (hA : ∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) {ℛ : RN N → RN N}
    (P : Finset (NodedSurface.sigma Y).S) (hP : ∀ z ∈ P, z ∉ B.special ∧ ∀ i, z ∉ A.Υ i)
    (type : (NodedSurface.sigma Y).S → ConstraintType (E := E) L.emb ℛ)
    (htype : ∀ (f : Building.Iso (bld hB) (bld hB)) z, type (f.φ.φ z) = type z) (hat : ∀ z ∈ P, ConstraintAt A hB (type z) z) :
    ∃ (𝔅 : BuildingDisks B) (K : Constraints (E := E) 𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0), IsCenter 𝔅 L v₀ ∧ P ⊆ K.pts ∧ K.type = type ∧
      (∀ z ∈ K.pts, z ∉ B.special ∧ ConstraintAt A hB (K.type z) z) ∧ (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ) ∧ v₀ ∈ K.dom L hB ∧
      K.kap L hB v₀ = v₀ ∧ (∀ y ∈ K.pts, ∃ f : Building.Iso (bld hB) (bld hB), ∃ z ∈ P, f.φ.φ z = y) ∧
      ∀ i, ∀ y ∈ A.Υ i, ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∈ (𝔅.chart x).symm '' closedBall 0 1 → y = x := by
  classical
  have := Building.finite_aut le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt (bld hB)
  let _ := Fintype.ofFinite (Building.Iso (bld hB) (bld hB))
  have hc := fun f : Building.Iso (bld hB) (bld hB) => f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  let pts : Finset (NodedSurface.sigma Y).S := Finset.univ.biUnion fun f : Building.Iso (bld hB) (bld hB) => P.image f.φ.φ
  have hpts : ∀ y, y ∈ pts ↔ ∃ f : Building.Iso (bld hB) (bld hB), ∃ z ∈ P, f.φ.φ z = y := fun y => by simp [pts]
  have hsp' : ∀ y ∈ pts, y ∉ B.special := fun y hy h => by
    obtain ⟨f, z, hz, rfl⟩ := (hpts y).1 hy
    have h2 := f.rel.special
    rw [BuildingData.special_pull] at h2
    exact (hP z hz).1 (h2.subset h)
  have hsub : B.punct ∪ (NodedSurface.sigma Y).nodalPts ⊆ B.special :=
    union_subset BuildingData.punct_subset_special subset_union_right
  have hsp : ∀ y ∈ pts, y ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun y hy h => hsp' y hy (hsub h)
  obtain ⟨𝔅, h𝔅⟩ := exists_buildingDisks hB (U := fun x => {y | y ∈ (pts : Set (NodedSurface.sigma Y).S) ∪ ⋃ i, A.Υ i → y = x}) fun x => by
    have h1 : (((pts : Set (NodedSurface.sigma Y).S) ∪ ⋃ i, A.Υ i) \ {x})ᶜ ∈ 𝓝 x :=
      ((pts.finite_toSet.union (finite_iUnion fun i => (A.Υ i).finite_toSet)).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h1] with y hy hy'
    by_contra hne
    exact hy ⟨hy', hne⟩
  obtain ⟨v₀, hv₀⟩ := exists_center 𝔅 L hB
  have hat' : ∀ z ∈ pts, ConstraintAt A hB (type z) z := fun y hy => by
    obtain ⟨f, z, hz, rfl⟩ := (hpts y).1 hy
    rw [htype]
    exact (hat z hz).iso (fun h => (hP z hz).1 (hsub (Or.inl h))) f
  obtain ⟨K, h1, h2, -, h4, h5, h6⟩ := exists_constraints hB 𝔅 L A hA pts (fun f y hy => by
      obtain ⟨g, z, hz, rfl⟩ := (hpts y).1 hy
      exact (hpts _).2 ⟨g.trans f, z, hz, rfl⟩)
    (fun z hz x hx h => hsp z hz ((h𝔅 x hx h (Or.inl hz)) ▸ hx))
    (fun y hy i hi => by
      obtain ⟨f, z, hz, rfl⟩ := (hpts y).1 hy
      obtain ⟨z', hz', he⟩ := (hA f i).symm.subset hi
      exact (hP z hz).2 i (f.φ.injective he ▸ hz'))
    type (fun f z _ => htype f z) hat' (U := fun _ => univ) (fun _ _ => univ_mem) hv₀
  refine ⟨𝔅, K, v₀, hv₀, fun z hz => ?_, h2, fun z hz => ?_, h4, h5, h6, fun y hy => (hpts y).1 (h1 ▸ hy),
    fun i y hy x hx h => h𝔅 x hx h (Or.inr (mem_iUnion.2 ⟨i, hy⟩))⟩
  · rw [h1]; exact (hpts z).2 ⟨Building.Iso.refl _, z, hz, rfl⟩
  · rw [h2]; exact ⟨hsp' z (h1 ▸ hz), hat' z (h1 ▸ hz)⟩

end SFT
