import SFT.Building.PiecesNearWalkFix
import SFT.Orientation.FloorConstraints

/-!
# Holomorphic vector fields on the trivial cylinders

Sources: J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 3.1; J. Robbin, D. Salamon, *A construction of the Deligne–Mumford orbifold*, J. Eur. Math. Soc. 8 (2006).

A trivial cylinder is a sphere with two special points, the punctures. The holomorphic vector fields with zeros at two points of a sphere form a complex line, and they are determined by the value at a third point.

* **`NodedSurface.exists_holField`**: the value at the third point can be prescribed.
* **`BuildingData.IsTrivialCyl.exists_holField`**: on a trivial cylinder, for a point which is not a puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

namespace NodedSurface

/-- **On a sphere there is a holomorphic vector field with zeros at two points and a given value at a third point.** -/
theorem exists_holField_sphere {Y : NodedSurface} [ConnectedSpace Y.S] [SimplyConnectedSpace Y.S] {z a b : Y.S} (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b) (w : E2) : ∃ ξ ∈ holFields Y.j ({a, b} : Set Y.S), ξ z = w := by
  classical
  have hg : Y.genus = 0 := p1so_genus_sc _
  have hf : ({a, b} : Set Y.S).Finite := toFinite _
  have hf' : ({z, a, b} : Set Y.S).Finite := toFinite _
  have n2 : ({a, b} : Set Y.S).ncard = 2 := ncard_pair hab
  have n3 : ({z, a, b} : Set Y.S).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hza, hzb]) (toFinite _), n2]
  obtain ⟨h1, h1', h2⟩ := finrank_H1_sub_holFields (X := Y.conn) hf
  have h4 := Y.chi_conn
  rw [hg] at h4
  change (finrank ℝ (General.H1 Y.j ({a, b} : Set Y.S)) : ℤ) - finrank ℝ (holFields Y.j ({a, b} : Set Y.S)) = _ at h2
  rw [h4] at h2
  replace h2 : (finrank ℝ (General.H1 Y.j ({a, b} : Set Y.S)) : ℤ) - finrank ℝ (holFields Y.j ({a, b} : Set Y.S)) = 2 * ({a, b} : Set Y.S).ncard - 6 * (1 - (0 : ℕ)) := h2
  rw [n2] at h2
  haveI : FiniteDimensional ℝ (holFields Y.j ({a, b} : Set Y.S)) := h1'
  let ev : holFields Y.j ({a, b} : Set Y.S) →ₗ[ℝ] E2 := { toFun := fun ξ => ξ.1 z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hi : Injective ev := (injective_iff_map_eq_zero ev).2 fun ξ hξ => by
    have k1 : ξ.1 ∈ holFields Y.j ({z, a, b} : Set Y.S) := ⟨⟨ξ.2.1.1, fun x hx => by
      rcases hx with rfl | hx
      · exact hξ
      · exact ξ.2.1.2 x hx⟩, ξ.2.2⟩
    rw [Y.holFields_eq_bot hf' (by omega)] at k1
    exact Subtype.ext ((Submodule.mem_bot ℝ).1 k1)
  have e2 : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  have h5 := LinearMap.finrank_le_finrank_of_injective hi
  have h6 : finrank ℝ (holFields Y.j ({a, b} : Set Y.S)) = finrank ℝ E2 := by
    rw [e2] at h5 ⊢; push_cast at h2; omega
  obtain ⟨ξ, hξ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h6).1 hi w
  exact ⟨ξ.1, ξ.2, hξ⟩

/-- **On a component which is a sphere there is a holomorphic vector field with zeros at two points and a given value at a third point**; it is `0` on the other components. -/
theorem exists_holField {X : NodedSurface} {z a b : X.S} (hs : SimplyConnectedSpace (connectedComponent z)) (ha : a ∈ connectedComponent z) (hb : b ∈ connectedComponent z) (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b) (w : E2) :
    ∃ Y : X.S → E2, SmoothVectorField Y ∧ IsDbar X.j Y (0 : Omega01 X.j).val ∧ Y z = w ∧ Y a = 0 ∧ Y b = 0 ∧ ∀ y ∉ connectedComponent z, Y y = 0 := by
  haveI : Nonempty X.S := ⟨z⟩
  let C : ConnectedComponents X.conn.S := ConnectedComponents.mk (α := X.S) z
  let Y : NodedSurface := NodedSurface.ofNodal (compX X.conn C)
  let e := compι X.conn C
  have h0 : connectedComponent (Quotient.out C : X.S) = connectedComponent z := ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq C)
  haveI : SimplyConnectedSpace Y.S := by
    change SimplyConnectedSpace (connectedComponent (Quotient.out C : X.S)); rw [h0]; exact hs
  haveI : ConnectedSpace Y.S := (inferInstance : ConnectedSpace (compX X.conn C).S)
  have hr : ∀ y : X.S, y ∈ range e.f ↔ y ∈ connectedComponent z := fun y => mem_range_compι.trans ConnectedComponents.coe_eq_coe'
  obtain ⟨z', ez⟩ := (hr z).2 mem_connectedComponent
  obtain ⟨a', ea⟩ := (hr a).2 ha
  obtain ⟨b', eb⟩ := (hr b).2 hb
  have hc : IsClosed (range e.f) := isClosed_range_compι
  obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := exists_holField_sphere (Y := Y) (z := z') (a := a') (b := b') (fun h => hza (ez.symm.trans ((congrArg e.f h).trans ea))) (fun h => hzb (ez.symm.trans ((congrArg e.f h).trans eb))) (fun h => hab (ea.symm.trans ((congrArg e.f h).trans eb))) (tf e.g (e.f z') w)
  obtain ⟨η, hη, h4, h5⟩ := e.exists_extV hc (Z := ∅) (ξ := ξ) ⟨h1.1, fun _ h => h.elim⟩
  refine ⟨η, hη.1, ?_, ?_, ?_, ?_, fun y hy => h5 y fun h => hy ((hr y).1 h)⟩
  · have h6 := e.isDbar_ext (A := (0 : Omega01 (compX X.conn C).j)) hc hη.1 h4 h5 h2
    have h7 : e.extΩ hc (0 : Omega01 (compX X.conn C).j) = 0 := Omega01.ext fun x v => by
      by_cases hx : x ∈ range e.f
      · obtain ⟨y, rfl⟩ := hx
        have k := e.extΩ_apply hc (0 : Omega01 (compX X.conn C).j) y (tf e.g (e.f y) v)
        rw [e.tf_tg] at k
        rw [k]; exact map_zero _
      · rw [e.extΩ_off hc _ hx]; rfl
    rw [h7] at h6; exact h6
  · rw [← ez, h4, h3, e.tf_tg]
  · rw [← ea, h4, h1.2 a' (Or.inl rfl), map_zero]
  · rw [← eb, h4, h1.2 b' (Or.inr rfl), map_zero]

end NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- **On a trivial cylinder there is a holomorphic vector field with zeros at the special points and a given value at a point which is not special**; it is `0` on the other components. -/
theorem BuildingData.IsTrivialCyl.exists_holField {X : NodedSurface} {B : BuildingData H X} {z : X.S} (h : B.IsTrivialCyl z) (hz : z ∉ B.special) (w : E2) :
    ∃ Y : X.S → E2, SmoothVectorField Y ∧ (∀ x ∈ B.special, Y x = 0) ∧ IsDbar X.j Y (0 : Omega01 X.j).val ∧ Y z = w ∧ ∀ y ∉ connectedComponent z, Y y = 0 := by
  obtain ⟨hs, a, -, b, -, hab, hS, -⟩ := h
  have ha : a ∈ B.special ∩ connectedComponent z := by rw [hS]; exact Or.inl rfl
  have hb : b ∈ B.special ∩ connectedComponent z := by rw [hS]; exact Or.inr rfl
  obtain ⟨Y, h1, h2, h3, h4, h5, h6⟩ := NodedSurface.exists_holField hs ha.2 hb.2 (fun h => hz (h ▸ ha.1)) (fun h => hz (h ▸ hb.1)) hab w
  refine ⟨Y, h1, fun x hx => ?_, h2, h3, h6⟩
  by_cases hc : x ∈ connectedComponent z
  · have k : x ∈ B.special ∩ connectedComponent z := ⟨hx, hc⟩
    rw [hS] at k
    rcases k with rfl | rfl
    exacts [h4, h5]
  · exact h6 x hc

end SFT
