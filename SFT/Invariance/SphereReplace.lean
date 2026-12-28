import SFT.Invariance.SphereCentres
import SFT.Invariance.SphereClass
import SFT.Perturbation.FormsLocalPull
import SFT.Perturbation.CollarExistsSame

/-!
# The marked sphere replaced by a constant sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14 and §18.3.

Let `α` be a building with a marked sphere `c` and `q ∈ Q`. The map `(a, u)` of `α` on `c` is replaced by the constant `(h(α), q)`, where `h(α)` is the mean value of `a` over the two centres of `c`. The other components do not change.

* `BuildingData.constOn C a₀ q`: the data with the constant map `(a₀, q)` on a set `C`; `isBuilding_constOn`: this is a building if `C` is open and closed, and contains no punctures, no nodal points and only stable components.
* **`Building.setSphere`**: the building with the constant sphere, on the same surface; `setSphere_hasMarkValue`, `setSphere_setSphere`, `setSphere_eq_self_of_const`; `IsMarked.setSphere`.
* **`Building.Iso.setSphere`**: an isomorphism `α → β` is an isomorphism of the new buildings.
* **`Building.setSphereForm`**: a form `e` of `α` gives the form which is `e` off `c` and `0` on `c`; it maps the Cauchy–Riemann form to the Cauchy–Riemann form.
* `setSphereClass`, `viaSphere q Λ`: the operations on the space of stable buildings and on the functors `Λ` of the pairs (building, form): `(viaSphere q Λ)(α, e) = Λ(α', e')` if `e = 0` on `c`, and `0` otherwise. `viaSphere_formClass`.
* `ClassData.SphereFree`: the data of a class do not depend on the map on the marked sphere; `ClassData.HasSphereFreeDiscs`: the same for the discs near the solutions with one floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. A constant map on a part of the surface -/

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {C : Set X.S} {a₀ : ℝ} {q : Q}

open Classical in
/-- The data with the constant map `(a₀, q)` on `C`. -/
def constOn (B : BuildingData H X) (C : Set X.S) (a₀ : ℝ) (q : Q) : BuildingData H X :=
  { B with a := fun y => if y ∈ C then a₀ else B.a y, u := fun y => if y ∈ C then q else B.u y }

theorem constOn_a_mem {y : X.S} (h : y ∈ C) : (B.constOn C a₀ q).a y = a₀ := if_pos h
theorem constOn_u_mem {y : X.S} (h : y ∈ C) : (B.constOn C a₀ q).u y = q := if_pos h
theorem constOn_a_notMem {y : X.S} (h : y ∉ C) : (B.constOn C a₀ q).a y = B.a y := if_neg h
theorem constOn_u_notMem {y : X.S} (h : y ∉ C) : (B.constOn C a₀ q).u y = B.u y := if_neg h

theorem constOn_near_mem (hC : IsClopen C) {y : X.S} (h : y ∈ C) : (∀ᶠ z in 𝓝 y, (B.constOn C a₀ q).a z = a₀) ∧ ∀ᶠ z in 𝓝 y, (B.constOn C a₀ q).u z = q :=
  ⟨Filter.mem_of_superset (hC.isOpen.mem_nhds h) fun _ => constOn_a_mem, Filter.mem_of_superset (hC.isOpen.mem_nhds h) fun _ => constOn_u_mem⟩

theorem constOn_near_notMem (hC : IsClopen C) {y : X.S} (h : y ∉ C) : (∀ᶠ z in 𝓝 y, (B.constOn C a₀ q).a z = B.a z) ∧ ∀ᶠ z in 𝓝 y, (B.constOn C a₀ q).u z = B.u z :=
  ⟨Filter.mem_of_superset (hC.compl.isOpen.mem_nhds h) fun _ => constOn_a_notMem, Filter.mem_of_superset (hC.compl.isOpen.mem_nhds h) fun _ => constOn_u_notMem⟩

/-- The integrals over a set disjoint from `C`. -/
theorem constOn_integral_notMem (hC : IsClopen C) {V : Set X.S} (hV : Disjoint V C) : X.surfaceIntegral (V.indicator (pullOm H.om (B.constOn C a₀ q).u)) = X.surfaceIntegral (V.indicator (pullOm H.om B.u)) := by
  refine congrArg X.surfaceIntegral (funext fun y => ?_)
  by_cases hy : y ∈ V
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    exact pullOm_congr (constOn_near_notMem hC (disjoint_left.1 hV hy)).2
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]

/-- The integrals over a subset of `C`. -/
theorem constOn_integral_mem (hC : IsClopen C) {V : Set X.S} (hV : V ⊆ C) : X.surfaceIntegral (V.indicator (pullOm H.om (B.constOn C a₀ q).u)) = X.surfaceIntegral (fun _ => 0) := by
  refine congrArg X.surfaceIntegral (funext fun y => ?_)
  by_cases hy : y ∈ V
  · rw [indicator_of_mem hy, pullOm_congr (constOn_near_mem hC (hV hy)).2]
    exact pullOm_eq_zero mfderiv_const
  · rw [indicator_of_notMem hy]

theorem constOn_isTrivialCyl_of (hC : IsClopen C) (hP : ∀ y ∈ C, y ∉ B.punct) {B' : BuildingData H X} (h1 : B' = B.constOn C a₀ q ∨ B = B'.constOn C a₀ q) {x : X.S} (h : B.IsTrivialCyl x) : B'.IsTrivialCyl x := by
  have hu : ∀ y ∉ C, B'.u y = B.u y := by
    rcases h1 with rfl | h1
    · exact fun y hy => constOn_u_notMem hy
    · exact fun y hy => (by rw [h1]; exact (constOn_u_notMem hy).symm)
  have e1 : B'.posAll = B.posAll ∧ B'.negAll = B.negAll ∧ B'.special = B.special ∧ B'.orbit = B.orbit := by rcases h1 with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h0, z, hz, z', hz', h1, h2, h3, P, h4, γ, hγ, g, hh, θ, θ', c1, c2, c3, c4, c5, c6⟩ := h
  refine ⟨h0, z, e1.1 ▸ hz, z', e1.2.1 ▸ hz', h1, e1.2.2.1 ▸ h2, e1.2.2.2 ▸ h3, P, e1.2.2.2 ▸ h4, γ, hγ, g, hh, θ, θ', c1, c2, c3, fun p => ?_, c5, c6⟩
  refine (c4 p).trans (hu _ fun hp => ?_).symm
  have h5 : z ∈ connectedComponent x := (h2.symm.subset (Or.inl rfl)).2
  have h6 : (g p : X.S) ∈ connectedComponent x := (g p).2.1
  exact hP z (hC.connectedComponent_subset hp (connectedComponent_eq h6 ▸ h5)) (Or.inl hz)

theorem constOn_isTrivialCyl (hC : IsClopen C) (hP : ∀ y ∈ C, y ∉ B.punct) (x : X.S) : (B.constOn C a₀ q).IsTrivialCyl x ↔ B.IsTrivialCyl x :=
  ⟨constOn_isTrivialCyl_of (B := B.constOn C a₀ q) hC hP (Or.inr rfl), constOn_isTrivialCyl_of hC hP (Or.inl rfl)⟩

/-- **The data with a constant map on `C` are a building.** -/
theorem isBuilding_constOn [T2Space Q] {k : ℕ} {δ : OrbitsStar H → ℝ} (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) (hC : IsClopen C) (hP : ∀ y ∈ C, y ∉ B.punct) (hN : ∀ y ∈ C, y ∉ X.nodalPts) (hS : ∀ y ∈ C, ¬ B.IsUnstable y) :
    (B.constOn C a₀ q).IsBuilding k δ := by
  have hn : ∀ y ∈ B.punct, y ∉ C := fun y h1 h2 => hP y h2 h1
  have hcomp : ∀ {x : X.S}, (x ∈ C → connectedComponent x ⊆ C) ∧ (x ∉ C → Disjoint (connectedComponent x) C) := fun {x} =>
    ⟨hC.connectedComponent_subset, fun hx => disjoint_left.2 fun y hy hyC => hx (hC.connectedComponent_subset hyC (connectedComponent_eq hy ▸ mem_connectedComponent))⟩
  have hca : ∀ x, x ∉ B.punct → ∀ᶠ y in 𝓝 x, ContinuousAt B.a y ∧ ContinuousAt B.u y := fun x hx => (h.eventually_nhds hx).mono fun y hy => h.continuousAt hy.1
  have har : ∀ x ∈ C, (B.constOn C a₀ q).area x = 0 := fun x hx => by
    have : Nonempty X.S := ⟨x⟩
    exact (constOn_integral_mem hC (hcomp.1 hx)).trans (surfaceIntegral_zero (X := X.conn))
  have har' : ∀ x ∉ C, (B.constOn C a₀ q).area x = B.area x := fun x hx => constOn_integral_notMem hC (hcomp.2 hx)
  refine ⟨h.finite_neg, h.finite_mark, h.finite_pos, h.neg_mark, h.neg_pos, h.mark_pos, h.free_nodal, h.floor_const, h.floor_le, h.floor_node, h.floor_neg, h.floor_pos, h.orbit_none, h.orbit_iface, fun x hx => ?_, fun x hx => ?_, fun x hx hxn => ?_,
    fun x y hxy => ?_, fun z hz P hzP => ?_, fun z hz P hzP => ?_, h.angle_iface, h.angle_empty, fun z z' v hv => ?_, fun x => ?_, fun x hx hu => ?_, fun i hi => ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hxC : x ∈ C
    · exact continuousAt_const.congr (EventuallyEq.symm (constOn_near_mem hC hxC).1)
    · exact (h.continuousAt hx).1.congr (EventuallyEq.symm (constOn_near_notMem hC hxC).1)
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hxC : x ∈ C
    · exact continuousAt_const.congr (EventuallyEq.symm (constOn_near_mem hC hxC).2)
    · exact (h.continuousAt hx).2.congr (EventuallyEq.symm (constOn_near_notMem hC hxC).2)
  · by_cases hxC : x ∈ C
    · exact ⟨(isHlocNear_of_contMDiffAt hk (Eventually.of_forall fun _ => contMDiffAt_const)).congr_near (Eventually.of_forall fun _ => continuousAt_const) (constOn_near_mem hC hxC).1,
        (isHlocNear_of_contMDiffAt hk (Eventually.of_forall fun _ => contMDiffAt_const)).congr_near (Eventually.of_forall fun _ => continuousAt_const) (constOn_near_mem hC hxC).2⟩
    · obtain ⟨h1, h2⟩ := h.regular x hx hxn
      exact ⟨h1.congr_near ((hca x hx).mono fun _ h => h.1) (constOn_near_notMem hC hxC).1, h2.congr_near ((hca x hx).mono fun _ h => h.2) (constOn_near_notMem hC hxC).2⟩
  · have hx : x ∉ C := fun h1 => hN x h1 ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩
    have hy : y ∉ C := fun h1 => hN y h1 ⟨_, hxy.1, Sym2.mem_mk_right _ _⟩
    obtain ⟨h1, h2, h3, h4⟩ := h.nodal x y hxy
    exact ⟨h1.congr_near (hδ _) (constOn_near_notMem hC hx).1, h2.congr_near (hδ _) (constOn_near_notMem hC hx).2, by rw [constOn_a_notMem hx, constOn_a_notMem hy, h3], by rw [constOn_u_notMem hx, constOn_u_notMem hy, h4]⟩
  · have hx := constOn_near_notMem (B := B) (a₀ := a₀) (q := q) hC (hn z (Or.inl hz))
    exact (h.end_pos z hz P hzP).congr (hδ _) (nhdsWithin_le_nhds hx.1) (nhdsWithin_le_nhds hx.2)
  · have hx := constOn_near_notMem (B := B) (a₀ := a₀) (q := q) hC (hn z (Or.inr hz))
    exact (h.end_neg z hz P hzP).congr (hδ _) (nhdsWithin_le_nhds hx.1) (nhdsWithin_le_nhds hx.2)
  · have hz : B.IsIface z z' := by
      by_contra h1
      have h2 : v ∈ B.angle z z' := hv
      rw [h.angle_empty z z' h1] at h2; exact h2
    obtain ⟨p, h1, h2⟩ := h.angle_match z z' v hv
    exact ⟨p, h1.congr_near (nhdsWithin_le_nhds (constOn_near_notMem hC (hn z (Or.inl (Or.inr ⟨z', hz⟩)))).2), h2.congr_near (nhdsWithin_le_nhds (constOn_near_notMem hC (hn z' (Or.inr (Or.inr ⟨z, hz⟩)))).2)⟩
  · by_cases hxC : x ∈ C
    · exact (har x hxC).ge
    · rw [har' x hxC]; exact h.area_nonneg x
  · by_cases hxC : x ∈ C
    · exact absurd hu (hS x hxC)
    · rw [har' x hxC]; exact h.stable x (fun h1 => hx ((constOn_isTrivialCyl hC hP x).2 h1)) hu
  · obtain ⟨x, h1, h2⟩ := h.nontrivial i hi
    exact ⟨x, h1, fun h3 => h2 ((constOn_isTrivialCyl hC hP x).1 h3)⟩

end BuildingData

/-! ## 2. The building with a constant marked sphere -/

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ} {q q' : Q}

theorem IsMarked.not_unstable (h : α.IsMarked) {y : α.dom.S} (hy : y ∈ α.sphereSet) : ¬ α.data.IsUnstable y := fun h1 => by
  have h2 : α.data.special ∩ connectedComponent y = α.data.sphereMark := by rw [h.component_eq hy, h.special_inter]
  rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩
  · rw [h2, h.marks] at h1; omega
  · rw [h2] at h1; exact h.nonempty_mark.ne_empty h1

/-- **The level `h(α)` of the marked sphere**: the mean value of `a` over its two centres. -/
def sphereLevel (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) : ℝ := ((α.sphereCentres h).card : ℝ)⁻¹ * ∑ x ∈ α.sphereCentres h, α.data.a x

/-- **The building `α` with the constant map `(h(α), q)` on the marked sphere.** -/
def setSphere (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (q : Q) : Building H 3 (δ.δ 0).δ where
  dom := α.dom
  data := α.data.constOn α.sphereSet (α.sphereLevel h) q
  isBuilding := BuildingData.isBuilding_constOn α.isBuilding le_rfl (fun o => ((δ.δ 0).pos o).le) h.isClopen_sphereSet (fun _ => h.notMem_punct) (fun _ => h.notMem_nodalPts) fun _ => h.not_unstable

section Set

variable (h : α.IsMarked)

theorem setSphere_dom : (α.setSphere h q).dom = α.dom := rfl

theorem setSphere_a_mem {y : α.dom.S} (hy : y ∈ α.sphereSet) : (α.setSphere h q).data.a y = α.sphereLevel h := BuildingData.constOn_a_mem hy
theorem setSphere_u_mem {y : α.dom.S} (hy : y ∈ α.sphereSet) : (α.setSphere h q).data.u y = q := BuildingData.constOn_u_mem hy
theorem setSphere_a_notMem {y : α.dom.S} (hy : y ∉ α.sphereSet) : (α.setSphere h q).data.a y = α.data.a y := BuildingData.constOn_a_notMem hy
theorem setSphere_u_notMem {y : α.dom.S} (hy : y ∉ α.sphereSet) : (α.setSphere h q).data.u y = α.data.u y := BuildingData.constOn_u_notMem hy

theorem setSphere_isTrivialCyl (x : α.dom.S) : (α.setSphere h q).data.IsTrivialCyl x ↔ α.data.IsTrivialCyl x := BuildingData.constOn_isTrivialCyl h.isClopen_sphereSet (fun _ => h.notMem_punct) x

/-- The connected parts have the same invariants. -/
theorem connInv_setSphere (c : α.dom.PieceIdx) : (α.setSphere h q).connInv c = α.connInv c := by
  have key : (α.setSphere h q).data.partArea (α.connSet c) = α.data.partArea (α.connSet c) := by
    by_cases hc : ∃ y ∈ α.connSet c, y ∈ α.sphereSet
    · obtain ⟨y, rfl, x, hx, hy⟩ := hc
      have h1 : α.dom.pieceOf y = α.dom.pieceOf x := (h.connSet_eq hx).symm.subset hy
      have : Nonempty α.dom.S := ⟨x⟩
      have h2 : α.connInv (α.dom.pieceOf y) = sphereInv := h1 ▸ (h.component hx).2.2.2
      have h3 : α.data.partArea (α.connSet (α.dom.pieceOf y)) = 0 := congrArg (fun t => t.1.1) h2
      rw [h3]
      refine (BuildingData.constOn_integral_mem h.isClopen_sphereSet ?_).trans (surfaceIntegral_zero (X := α.dom.conn))
      rw [h1, h.connSet_eq hx, ← h.sphereSet_eq hx]
    · exact BuildingData.constOn_integral_notMem h.isClopen_sphereSet (disjoint_left.2 fun y h1 h2 => hc ⟨y, h1, h2⟩)
  exact Prod.ext (Prod.ext key rfl) rfl

/-- The marked points of the sphere are the same. -/
theorem sphereMark_setSphere : (α.setSphere h q).data.sphereMark = α.data.sphereMark := Set.ext fun x => by
  refine (mem_sphereMark_iff (α := α.setSphere h q) le_rfl (δ.δ 0).pos).trans (Iff.trans ?_ (mem_sphereMark_iff (α := α) le_rfl (δ.δ 0).pos).symm)
  exact and_congr Iff.rfl (by rw [show (α.setSphere h q).connInv ((α.setSphere h q).dom.pieceOf x) = α.connInv (α.dom.pieceOf x) from connInv_setSphere h _])

theorem IsMarked.setSphere (q : Q) : (α.setSphere h q).IsMarked := by
  refine ⟨(congrArg ncard (sphereMark_setSphere h)).trans h.marks, ?_, fun c P => ?_⟩
  · obtain ⟨c, hc⟩ := h.sphere
    exact ⟨c, (connInv_setSphere h c).trans hc⟩
  · rw [connInv_setSphere h c]; exact h.no_cyl c P

theorem sphereSet_setSphere : (α.setSphere h q).sphereSet = α.sphereSet := Set.ext fun _ => exists_congr fun x => and_congr_left fun _ => Set.ext_iff.1 (sphereMark_setSphere h) x

theorem sphereCentres_setSphere (h' : (α.setSphere h q).IsMarked) : (α.setSphere h q).sphereCentres h' = α.sphereCentres h := Finset.coe_injective ((coe_sphereCentres h').trans ((congrArg α.dom.centres (sphereMark_setSphere h)).trans (coe_sphereCentres h).symm))

/-- **The marked points have the value `q`.** -/
theorem setSphere_hasMarkValue : (α.setSphere h q).HasMarkValue q := fun _ hx => setSphere_u_mem h (mark_subset_sphereSet ((sphereMark_setSphere h).subset hx))

/-- The mean value of a constant. -/
theorem sphereLevel_eq {c : ℝ} (hc : ∀ x ∈ α.sphereCentres h, α.data.a x = c) : α.sphereLevel h = c := by
  have h1 : ((α.sphereCentres h).card : ℝ) ≠ 0 := by rw [card_sphereCentres h]; norm_num
  rw [sphereLevel, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h1, one_mul]

theorem sphereLevel_setSphere (h' : (α.setSphere h q).IsMarked) : (α.setSphere h q).sphereLevel h' = α.sphereLevel h :=
  sphereLevel_eq h' fun _ hx => setSphere_a_mem h (mem_sphereSet_of_centre h (sphereCentres_setSphere h h' ▸ hx))

theorem ext_data {α β : Building H 3 (δ.δ 0).δ} (h1 : α.dom = β.dom) (h2 : h1 ▸ α.data = β.data) : α = β := by
  obtain ⟨X, D, hD⟩ := α
  obtain ⟨Y, D', hD'⟩ := β
  obtain rfl : X = Y := h1
  obtain rfl : D = D' := h2
  rfl

/-- **The last value counts.** -/
theorem setSphere_setSphere (h' : (α.setSphere h q).IsMarked) : (α.setSphere h q).setSphere h' q' = α.setSphere h q' := by
  refine ext_data rfl ?_
  change ((α.data.constOn α.sphereSet (α.sphereLevel h) q).constOn (α.setSphere h q).sphereSet ((α.setSphere h q).sphereLevel h') q') = α.data.constOn α.sphereSet (α.sphereLevel h) q'
  rw [sphereLevel_setSphere h h', sphereSet_setSphere h]
  simp only [BuildingData.constOn]
  congr 1 <;> funext y <;> by_cases hy : y ∈ α.sphereSet <;> simp [hy]

/-- A building which is constant on the marked sphere, with the value `q`, does not change. -/
theorem setSphere_eq_self_of_const {c : ℝ} (ha : ∀ y ∈ α.sphereSet, α.data.a y = c) (hu : ∀ y ∈ α.sphereSet, α.data.u y = q) : α.setSphere h q = α := by
  refine ext_data rfl ?_
  change α.data.constOn α.sphereSet (α.sphereLevel h) q = α.data
  rw [sphereLevel_eq h fun x hx => ha x (mem_sphereSet_of_centre h hx)]
  have h1 : (α.data.constOn α.sphereSet c q).a = α.data.a := funext fun y => by
    by_cases hy : y ∈ α.sphereSet
    · rw [BuildingData.constOn_a_mem hy, ha y hy]
    · exact BuildingData.constOn_a_notMem hy
  have h2 : (α.data.constOn α.sphereSet c q).u = α.data.u := funext fun y => by
    by_cases hy : y ∈ α.sphereSet
    · rw [BuildingData.constOn_u_mem hy, hu y hy]
    · exact BuildingData.constOn_u_notMem hy
  change ({ α.data with a := (α.data.constOn α.sphereSet c q).a, u := (α.data.constOn α.sphereSet c q).u } : BuildingData H α.dom) = α.data
  rw [h1, h2]

end Set

/-- The level of the marked sphere under an isomorphism with the shifts `c`. -/
theorem sphereLevel_iso (h : α.IsMarked) (h' : β.IsMarked) (f : Iso α β) {c : ℕ → ℝ} (hc : ∀ x, x ∉ α.data.punct → β.data.a (f.φ.φ x) = α.data.a x + c (α.data.floor x)) {y : α.dom.S} (hy : y ∈ α.sphereSet) :
    β.sphereLevel h' = α.sphereLevel h + c (α.data.floor y) := by
  classical
  have h1 : β.sphereCentres h' = (α.sphereCentres h).image f.φ.φ := Finset.coe_injective (by rw [Finset.coe_image]; exact (sphereCentres_iso h h' f).symm)
  have h2 : ((α.sphereCentres h).card : ℝ) ≠ 0 := by rw [card_sphereCentres h]; norm_num
  have hi : Injective f.φ.φ := f.φ.φ.injective
  have h3 : ∑ x ∈ α.sphereCentres h, β.data.a (f.φ.φ x) = ∑ x ∈ α.sphereCentres h, (α.data.a x + c (α.data.floor y)) :=
    Finset.sum_congr rfl fun x hx => (hc x (h.notMem_punct (mem_sphereSet_of_centre h hx))).trans (by rw [h.floor_const (mem_sphereSet_of_centre h hx) hy])
  rw [sphereLevel, sphereLevel, h1, Finset.card_image_of_injective _ hi, Finset.sum_image fun x _ y _ h => hi h, h3, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- **An isomorphism `α → β` is an isomorphism of the buildings with constant spheres.** -/
def Iso.setSphere (f : Iso α β) (h : α.IsMarked) (h' : β.IsMarked) (q : Q) : Iso (α.setSphere h q) (β.setSphere h' q) where
  φ := f.φ
  neg := f.neg
  mark := f.mark
  pos := f.pos
  floor := f.floor
  angle := f.angle
  comm_u x hx := by
    by_cases hy : x ∈ α.sphereSet
    · exact (setSphere_u_mem h' ((mem_sphereSet_iso f).2 hy)).trans (setSphere_u_mem h hy).symm
    · exact (setSphere_u_notMem h' fun h1 => hy ((mem_sphereSet_iso f).1 h1)).trans ((f.comm_u x hx).trans (setSphere_u_notMem h hy).symm)
  comm_a := by
    obtain ⟨c, hc⟩ := f.comm_a
    refine ⟨c, fun x hx => ?_⟩
    by_cases hy : x ∈ α.sphereSet
    · exact (setSphere_a_mem h' ((mem_sphereSet_iso f).2 hy)).trans ((sphereLevel_iso h h' f hc hy).trans (congrArg (· + c (α.data.floor x)) (setSphere_a_mem h hy).symm))
    · exact (setSphere_a_notMem h' fun h1 => hy ((mem_sphereSet_iso f).1 h1)).trans ((hc x hx).trans (congrArg (· + c (α.data.floor x)) (setSphere_a_notMem h hy).symm))

theorem Iso.setSphere_φ (f : Iso α β) (h : α.IsMarked) (h' : β.IsMarked) : (f.setSphere h h' q).φ = f.φ := rfl

/-! ## 3. The forms -/

variable [CompactSpace Q] [HasProperEmbedding E Q]

theorem compl_ind_mem {S M : Type*} [Zero M] {C : Set S} {y : S} (h : y ∈ C) (f : S → M) : (Cᶜ).indicator f y = 0 := indicator_of_notMem (notMem_compl_iff.2 h) f

theorem compl_ind_notMem {S M : Type*} [Zero M] {C : Set S} {y : S} (h : y ∉ C) (f : S → M) : (Cᶜ).indicator f y = f y := indicator_of_mem (mem_compl h) f

/-- The form which is `e` off the marked sphere and `0` on it is a form of the new building. -/
theorem indicator_mem_mu (h : α.IsMarked) (e : α.mu δ 0) : (α.sphereSetᶜ).indicator e.1 ∈ (α.setSphere h q).mu δ 0 := by
  have hC := h.isClopen_sphereSet
  refine mem_along_of_local (W := α.ends δ) (u := α.data.u) e.2 (fun y hy => ?_) fun y => ?_
  · have hy' : y ∈ (α.ends δ).pts := hy
    by_cases h1 : y ∈ α.sphereSet
    · exact compl_ind_mem h1 _
    · exact (compl_ind_notMem h1 _).trans (e.2.1.zero y hy')
  · by_cases h1 : y ∈ α.sphereSet
    · refine Or.inl ?_
      filter_upwards [hC.isOpen.mem_nhds h1] with z hz using compl_ind_mem hz _
    · refine Or.inr ⟨id, ⟨Eventually.of_forall fun z => ⟨ContinuousLinearMap.id ℝ E2, hasMFDerivAt_id z, fun v => rfl⟩, univ, univ_mem, injective_id.injOn⟩, Iff.rfl, fun _ => rfl, ?_, ?_⟩
      · filter_upwards [(BuildingData.constOn_near_notMem (B := α.data) (a₀ := α.sphereLevel h) (q := q) hC h1).2] with z hz _ using hz
      · filter_upwards [hC.compl.isOpen.mem_nhds h1] with z hz
        refine (compl_ind_notMem hz _).trans ?_
        have h2 : tm (α.setSphere h q).dom α.dom id z = ContinuousLinearMap.id ℝ E2 := mfderiv_id
        exact (ContinuousLinearMap.comp_id _).symm.trans (congrArg (fun L : E2 →L[ℝ] E2 => (e.1 z).comp L) h2.symm)

/-- **The form `e` off the marked sphere, and `0` on it**, as a form of the building with the constant sphere. -/
def setSphereForm (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (q : Q) : α.Forms →L[ℝ] (α.setSphere h q).Forms :=
  let T : α.Forms →ₗ[ℝ] (α.setSphere h q).Forms :=
    { toFun := fun e => ULift.up ⟨_, indicator_mem_mu h e.down⟩
      map_add' := fun e e' => ULift.ext _ _ (Subtype.ext (indicator_add _ e.down.1 e'.down.1))
      map_smul' := fun r e => ULift.ext _ _ (Subtype.ext (indicator_const_smul _ r e.down.1)) }
  ⟨T, Forms.continuous_of_eval T fun y v => by
    by_cases hy : y ∈ α.sphereSet
    · refine (continuous_const (y := (0 : ℝ × E))).congr fun e => ?_
      exact (congrArg (fun L : E2 →L[ℝ] ℝ × E => L v) (compl_ind_mem hy e.down.1)).symm
    · refine (Forms.continuous_eval (α := α) y v).congr fun e => ?_
      exact (congrArg (fun L : E2 →L[ℝ] ℝ × E => L v) (compl_ind_notMem hy e.down.1)).symm⟩

section FormLemmas

variable (h : α.IsMarked)

theorem setSphereForm_down (e : α.Forms) : (α.setSphereForm h q e).down.1 = (α.sphereSetᶜ).indicator e.down.1 := rfl

theorem setSphereForm_mem (e : α.Forms) {y : α.dom.S} (hy : y ∈ α.sphereSet) : (α.setSphereForm h q e).down.1 y = 0 := compl_ind_mem hy _

theorem setSphereForm_notMem (e : α.Forms) {y : α.dom.S} (hy : y ∉ α.sphereSet) : (α.setSphereForm h q e).down.1 y = e.down.1 y := compl_ind_notMem hy _

/-- The new form is `0` on the marked sphere. -/
theorem sphereZero_setSphereForm (e : α.Forms) : SphereZero (α.setSphereForm h q e) := sphereZero_iff.2 fun x hx _ hy => setSphereForm_mem h e ⟨x, (sphereMark_setSphere h).subset hx, hy⟩

/-- **The Cauchy–Riemann form goes to the Cauchy–Riemann form.** -/
theorem setSphereForm_cr : α.setSphereForm h q α.cr = (α.setSphere h q).cr := by
  refine ULift.ext _ _ (Subtype.ext (funext fun y => ?_))
  change (α.sphereSetᶜ).indicator (α.crSection δ) y = (α.setSphere h q).crSection δ y
  have hC := h.isClopen_sphereSet
  by_cases hy : y ∈ α.sphereSet
  · refine (compl_ind_mem hy _).trans ?_
    obtain ⟨h1, h2⟩ := BuildingData.constOn_near_mem (B := α.data) (a₀ := α.sphereLevel h) (q := q) hC hy
    have h3 : (α.setSphere h q).dom.tmap (α.setSphere h q).data.a (α.setSphere h q).data.u y = (0 : E2 →L[ℝ] ℝ × E) := by
      have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (α.setSphere h q).data.a y = 0 := (EventuallyEq.mfderiv_eq h1).trans (mfderiv_const : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun _ : α.dom.S => α.sphereLevel h) y = 0)
      have e2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (α.setSphere h q).data.u y : E2 →L[ℝ] E) = 0 := (EventuallyEq.mfderiv_eq h2).trans mfderiv_const
      exact ContinuousLinearMap.ext fun w => Prod.ext (congrArg (fun L : E2 →L[ℝ] ℝ => L w) e1) (congrArg (fun L : E2 →L[ℝ] E => L w) e2)
    classical
    refine Eq.symm ((if_neg fun h4 => (mem_pts_ends.1 h4).elim (h.notMem_punct hy) (h.notMem_nodalPts hy)).trans ?_)
    rw [h3]; simp
  · refine (compl_ind_notMem hy _).trans ?_
    obtain ⟨h1, h2⟩ := BuildingData.constOn_near_notMem (B := α.data) (a₀ := α.sphereLevel h) (q := q) hC hy
    have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (α.setSphere h q).data.a y = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) α.data.a y := EventuallyEq.mfderiv_eq h1
    have e2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (α.setSphere h q).data.u y : E2 →L[ℝ] E) = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.data.u y : E2 →L[ℝ] E) := EventuallyEq.mfderiv_eq h2
    have h3 : (α.setSphere h q).dom.tmap (α.setSphere h q).data.a (α.setSphere h q).data.u y = α.dom.tmap α.data.a α.data.u y :=
      ContinuousLinearMap.ext fun w => Prod.ext (congrArg (fun L : E2 →L[ℝ] ℝ => L w) e1) (congrArg (fun L : E2 →L[ℝ] E => L w) e2)
    have h4 : (α.setSphere h q).data.u y = α.data.u y := setSphere_u_notMem h hy
    classical
    refine if_congr Iff.rfl rfl ?_
    rw [h3, h4]; rfl

/-- An isomorphism carries the new forms along. -/
theorem actCLE_setSphereForm (h' : β.IsMarked) (f : Iso α β) (e : α.Forms) : (f.setSphere h h' q).actCLE (α.setSphereForm h q e) = β.setSphereForm h' q (f.actCLE e) := by
  refine ULift.ext _ _ (Subtype.ext (funext fun y => ?_))
  obtain ⟨x, rfl⟩ := f.φ.surjective y
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← f.φ.D_apply_symm x v]
  refine ((f.setSphere h h' q).act_apply_φ (α.setSphereForm h q e).down x _).trans ?_
  by_cases hx : x ∈ α.sphereSet
  · rw [setSphereForm_mem h e hx]
    exact (congrArg (fun L : E2 →L[ℝ] ℝ × E => L (f.φ.D x (f.φ.symm.D (f.φ.φ x) v))) (setSphereForm_mem (q := q) h' (f.actCLE e) ((mem_sphereSet_iso f).2 hx))).symm
  · rw [setSphereForm_notMem h e hx]
    exact (f.act_apply_φ e.down x _).symm.trans (congrArg (fun L : E2 →L[ℝ] ℝ × E => L (f.φ.D x (f.φ.symm.D (f.φ.φ x) v))) (setSphereForm_notMem (q := q) h' (f.actCLE e) fun h1 => hx ((mem_sphereSet_iso f).1 h1))).symm

end FormLemmas

end Building

/-! ## 4. The operation on the classes -/

section Classes

variable [CompactSpace Q] [HasProperEmbedding E Q]

open Classical in
/-- **The operation `[α] ↦ [setSphere α q]`** on the space of stable buildings; buildings without a marked sphere do not change. -/
def setSphereClass (z : BldSpace δ) (q : Q) : BldSpace δ :=
  if h : (exists_buildingClass z).choose.IsMarked then buildingClass δ ((exists_buildingClass z).choose.setSphere h q) else z

theorem setSphereClass_buildingClass {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (q : Q) : setSphereClass (buildingClass δ α) q = buildingClass δ (α.setSphere h q) := by
  obtain ⟨f⟩ := buildingClass_eq.1 (exists_buildingClass (buildingClass δ α)).choose_spec
  have h' := h.iso f.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt
  exact (dif_pos h').trans (buildingClass_eq.2 ⟨f.setSphere h' h q⟩)

theorem setSphereClass_of_notMem {z : BldSpace δ} (h : z ∉ markedSet δ) (q : Q) : setSphereClass z q = z :=
  dif_neg fun h1 => h ⟨_, (exists_buildingClass z).choose_spec, h1⟩

open Classical in
/-- **The functor `Λ` composed with the replacement of the marked sphere**: `(α, e) ↦ Λ(α', e')` if `e = 0` on the marked sphere, and `0` otherwise. If `α` has no marked sphere, then the value is `Λ(α, e)`. -/
def viaSphere (q : Q) (Λ : FormSpace δ → ℚ≥0) (z : FormSpace δ) : ℚ≥0 :=
  let α := (exists_formClass z).choose
  let e : α.Forms := (exists_formClass z).choose_spec.choose
  if h : α.IsMarked then if Building.SphereZero e then Λ (formClass (α.setSphere h q) (α.setSphereForm h q e)) else 0 else Λ z

open Classical in
theorem viaSphere_formClass {q : Q} {Λ : FormSpace δ → ℚ≥0} {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (e : α.Forms) :
    viaSphere q Λ (formClass α e) = if Building.SphereZero e then Λ (formClass (α.setSphere h q) (α.setSphereForm h q e)) else 0 := by
  set β := (exists_formClass (formClass α e)).choose with hβ
  set e' : β.Forms := (exists_formClass (formClass α e)).choose_spec.choose with he'
  have h1 : formClass β e' = formClass α e := (exists_formClass (formClass α e)).choose_spec.choose_spec
  obtain ⟨f, hf⟩ := Building.exists_iso_of_π_pair (e := e.down) (e' := e'.down) h1.symm
  have h2 : f.actCLE e = e' := ULift.ext _ _ hf
  have h3 : β.IsMarked := h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have h4 : Building.SphereZero e' ↔ Building.SphereZero e := ⟨fun h5 => by
    have h6 := h5.iso f.symm
    rwa [← h2, actCLE_symm] at h6, fun h5 => h2 ▸ h5.iso f⟩
  change (if h : β.IsMarked then if Building.SphereZero e' then Λ (formClass (β.setSphere h q) (β.setSphereForm h q e')) else 0 else Λ (formClass α e)) = _
  rw [dif_pos h3]
  refine if_congr h4 ?_ rfl
  rw [← h2, ← Building.actCLE_setSphereForm h h3 f e, formClass_iso]

theorem viaSphere_of_not_isMarked {q : Q} {Λ : FormSpace δ → ℚ≥0} {α : Building H 3 (δ.δ 0).δ} (h : ¬ α.IsMarked) (e : α.Forms) : viaSphere q Λ (formClass α e) = Λ (formClass α e) := by
  have h1 := (exists_formClass (formClass α e)).choose_spec.choose_spec
  obtain ⟨f⟩ := buildingClass_eq.1 (buildingClass_eq_of_formClass h1)
  exact dif_neg fun h2 => h (h2.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt)

/-- **The data of a class do not depend on the map on the marked sphere**: the set `U⁺` is invariant, `Λ` is the composition of `Λ` with the replacement for every value `q`, and the solutions in `U⁺` belong to `U`.

The set `U` itself is not invariant: by (EB) the buildings of `U` lie in finitely many balls of charts, while the replacement forgets the map on the marked sphere. -/
structure ClassData.SphereFree (D : ClassData δ) : Prop where
  sub : D.Up ⊆ markedSet δ
  mem_iff : ∀ z ∈ markedSet δ, ∀ q, setSphereClass z q ∈ D.Up ↔ z ∈ D.Up
  value : ∀ z : FormSpace δ, formBase z ∈ D.Up → ∀ q, viaSphere q D.Λ z = D.Λ z
  sols : (⟨D.Up, D.Up, D.Λ, D.d⟩ : ClassData δ).sols ⊆ D.sols

/-- **The discs do not depend on the map on the marked sphere**, near the solutions with one floor: there is a set `V` of buildings which contains these solutions, on which the discs of `D` are a field of discs, which is invariant under the replacement of the marked sphere, and on which the discs at the free punctures do not change under the replacement. The surfaces of `α` and of `setSphere α q` are the same. -/
def ClassData.HasSphereFreeDiscs (D : ClassData δ) : Prop :=
  ∃ V : Set (Building H 3 (δ.δ 0).δ), IsDiscField V D.d ∧ (∀ α, buildingClass δ α ∈ Prod.fst '' D.sols → α.data.top = 0 → α ∈ V) ∧
    ∀ α ∈ V, ∀ (h : α.IsMarked) (q : Q), α.setSphere h q ∈ V ∧ ∀ ζ ∈ α.data.neg ∪ α.data.pos, D.d (α.setSphere h q) ζ = D.d α ζ

end Classes

end SFT
