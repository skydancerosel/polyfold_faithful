import SFT.Invariance.MarkedPart
import SFT.Invariance.ConstSphereArea

/-!
# The holomorphic buildings with the invariant of the constant sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4: the constant spheres with three marked points.

* `NodedSurface.exists_sphereIso_marks`: a sphere without nodal points with three marked points is `S²` with any three given points.
* **`Building.IsHolomorphic.exists_iso_constSphere`**: a `J̃`-holomorphic building with the invariant `sphereInv` is isomorphic to a constant sphere, whose value is the value of the building at any point. So the holomorphic buildings with this invariant are, up to isomorphisms, the points of `Q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. A sphere with three marked points -/

theorem exists_enum_three {α : Type*} {P : Set α} (hP : P.ncard = 3) : ∃ p : Fin 3 → α, Injective p ∧ range p = P := by
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := ncard_eq_three.1 hP
  refine ⟨![a, b, c], fun i j h => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first | exact h1 h | exact h1 h.symm | exact h2 h | exact h2 h.symm | exact h3 h | exact h3 h.symm)
  · ext x; simp only [mem_range, Fin.exists_fin_succ, mem_insert_iff, mem_singleton_iff]; simp [eq_comm]

/-- **A sphere without nodal points with three marked points `M` is `S²` with any three given points `P`.** -/
theorem NodedSurface.exists_sphereIso_marks {X : NodedSurface} {z : X.S} (hs : SimplyConnectedSpace (connectedComponent z)) (hC : connectedComponent z = univ) (hN : X.nodes = ∅) {M : Set X.S} (hM : M.ncard = 3) {P : Set S2} (hP : P.ncard = 3) :
    ∃ e : X.Iso (spheres Unit), e.φ '' M = sp () '' P := by
  have : Nonempty X.S := ⟨z⟩
  obtain ⟨g₀, hg₀⟩ := exists_spherePar (X := X.conn) (p := z) hs
  obtain ⟨m, hm, rfl⟩ := exists_enum_three hM
  obtain ⟨p, hp, rfl⟩ := exists_enum_three hP
  obtain ⟨g₁, hg₁, h1⟩ := exists_spherePar_three hg₀ (b := m) hm fun i => (hC ▸ mem_univ (m i) : m i ∈ connectedComponent z)
  obtain ⟨Φ, hΦ⟩ := exists_holAut_three hp spherePts_injective
  obtain ⟨g, hg, hgp⟩ : ∃ g : S2 → X.conn.S, P1soPar X.conn z g ∧ ∀ i, g (p i) = m i := ⟨_, spherePar_comp_aut hg₁ Φ, fun i => (congrArg g₁ (hΦ i)).trans (h1 i)⟩
  let G : (spheres Unit).S → X.S := fun y => g y.2
  have hGs : ∀ p, G (sp () p) = g p := fun _ => rfl
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ G := fun y => by
    obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
    exact contMDiffAt_sp_iff.2 (hg.smooth p)
  have hD : ∀ p, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G (sp () p) : E2 →L[ℝ] E2) = p1soDg X.conn g p := fun p => mfderiv_sp hGs p
  have hb : Bijective G := by
    constructor
    · intro y y' h
      obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
      obtain ⟨⟨⟩, p', rfl⟩ := sp_surj y'
      exact congrArg (sp ()) (hg.inj h)
    · intro y
      have hy : y ∈ range g := by
        rw [hg.range_eq]; exact (hC ▸ mem_univ y : y ∈ connectedComponent z)
      obtain ⟨p, rfl⟩ := hy
      exact ⟨sp () p, rfl⟩
  obtain ⟨ψ, hψ⟩ := p1so_diffeo hsm hb fun y => by
    obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
    rw [hD]; exact hg.dinj p
  refine ⟨⟨ψ, fun q => ?_, ?_⟩, ?_⟩
  · obtain ⟨y, rfl⟩ := hb.2 q
    set S : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y with hS
    set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ (G y) with hT
    have hTS : ∀ v, T (S v) = v := fun v => by
      have h1 := mfderiv_comp y ((ψ.contMDiff (G y)).mdifferentiableAt (by simp)) ((hsm y).mdifferentiableAt (by simp))
      have h2 : ψ ∘ G = id := funext hψ
      rw [h2, mfderiv_id] at h1
      exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).symm
    have hSs : Surjective S := (LinearMap.injective_iff_surjective (f := (S : E2 →ₗ[ℝ] E2))).1 fun a b h => by rw [← hTS a, ← hTS b]; exact congrArg T h
    have hSJ : ∀ v, S ((spheres Unit).j.J y v) = X.j.J (G y) (S v) := fun v => by
      obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
      rw [hS, hD, hGs]
      exact hg.holo p v
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := hSs w
    change T (X.j.J (G y) (S v)) = (spheres Unit).j.J (ψ (G y)) (T (S v))
    rw [← hSJ, hTS, hTS, hψ]
  · rw [hN, image_empty, nodes_spheres]
  · change ψ '' range m = _
    rw [← range_comp, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    change ψ (m i) = sp () (p i)
    rw [← hgp]; exact hψ (sp () (p i))

/-! ## 2. The holomorphic buildings -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-- **The invariant of the constant sphere** with three marked points is `sphereInv`. -/
theorem Building.inv_constSphere {δ' : OrbitsStar H → ℝ} (q₀ : Q) {P : Set S2} (hP : P.ncard = 3) : (constSphere (H := H) q₀ hP δ').inv = Building.sphereInv := by
  have h1 : (constData H q₀ P).partArea univ = 0 := by
    have h2 := constData_area (H := H) q₀ (P := P) (sp () zeroS)
    rw [BuildingData.area, component_sp] at h2
    rwa [show range (sp ()) = (univ : Set (spheres Unit).S) from eq_univ_of_forall fun y => ⟨y.2, rfl⟩] at h2
  refine Prod.ext (Prod.ext h1 (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · change (spheres Unit).nodalEuler univ - (((∅ ∪ ∅ : Set (spheres Unit).S) ∩ univ).ncard : ℤ) = 2
    rw [nodalEuler_sphere, union_empty, empty_inter, ncard_empty]; norm_num
  · change ((sp () '' P) ∩ univ).ncard = 3
    rw [inter_univ, ncard_image_of_injective _ fun a b h => (sp_inj.1 h).2, hP]
  · exact Multiset.eq_zero_of_forall_notMem fun o ho => by
      obtain ⟨x, hx, -⟩ := (mem_labels finite_empty).1 ho; exact hx
  · exact Multiset.eq_zero_of_forall_notMem fun o ho => by
      obtain ⟨x, hx, -⟩ := (mem_labels finite_empty).1 ho; exact hx

/-- **The holomorphic buildings with the invariant `sphereInv` are the constant spheres.** The value `q₀` is the value of the building at any point `y`. -/
theorem Building.IsHolomorphic.exists_iso_constSphere {α : Building H 3 (δ.δ 0).δ} (h : α.IsHolomorphic) (hi : α.inv = Building.sphereInv) {P : Set S2} (hP : P.ncard = 3) (y : α.dom.S) :
    Nonempty (Building.Iso α (constSphere (α.data.u y) hP (δ.δ 0).δ)) := by
  have hB := α.isBuilding
  obtain ⟨x, -, hs, hu, hsp, hm, ht⟩ := Building.exists_sphere_of_inv hi le_rfl (δ.δ 0).pos
  have hneg : α.data.neg = ∅ := (Building.no_ends hi).1
  have hpos : α.data.pos = ∅ := (Building.no_ends hi).2
  have hf : ∀ y, α.data.floor y = 0 := fun y => Nat.le_zero.1 ((hB.floor_le y).trans ht.le)
  have hif : ∀ y z, ¬ α.data.IsIface y z := fun y z h1 => by have h2 := h1.2; rw [hf, hf] at h2; omega
  have hp : α.data.punct = ∅ := eq_empty_of_forall_notMem fun y h1 => by
    rcases h1 with (h1 | ⟨w, h1⟩) | (h1 | ⟨w, h1⟩)
    exacts [by rw [hpos] at h1; exact h1, hif _ _ h1, by rw [hneg] at h1; exact h1, hif _ _ h1]
  have hN : α.dom.nodalPts = ∅ := eq_empty_of_forall_notMem fun y h1 => by
    have h2 : y ∈ α.data.mark := hsp ▸ Or.inr h1
    exact disjoint_left.1 hB.free_nodal (Or.inl (Or.inr h2)) h1
  have hnodes : α.dom.nodes = ∅ := eq_empty_of_forall_notMem fun q hq => by
    induction q using Sym2.ind with
    | _ a b => exact notMem_empty a (hN ▸ (⟨_, hq, Sym2.mem_mk_left _ _⟩ : a ∈ α.dom.nodalPts))
  have hconn : ConnectedSpace α.dom.S := connectedSpace_iff_connectedComponent.2 ⟨x, hu⟩
  have hc := h.eq_const hp hN (congrArg (fun t => t.1.1) hi)
  obtain ⟨e, he⟩ := NodedSurface.exists_sphereIso_marks hs hu hnodes hm hP
  refine ⟨⟨e, ?_, he, ?_, fun z => (hf z).symm, fun z z' => ?_, fun z _ => (hc y z).2, ⟨fun _ => - α.data.a y, fun z _ => ?_⟩⟩⟩
  · rw [hneg, image_empty]; rfl
  · rw [hpos, image_empty]; rfl
  · rw [hB.angle_empty z z' (hif z z')]; exact (image_empty _).symm
  · rw [(hc z y).1]; exact (add_neg_cancel _).symm

end SFT
