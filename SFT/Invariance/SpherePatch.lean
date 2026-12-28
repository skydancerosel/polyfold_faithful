import SFT.Invariance.SphereNear

/-!
# Automorphisms and constraints for a building whose marked sphere is replaced

* `NodedSurface.Iso.patch`: an isomorphism which preserves an open and closed set `C` without nodal points can be replaced by the identity on `C`.
* **`Building.setSphere_autPatch`**: an automorphism of `α.setSphere h q` gives an automorphism of `α`, which agrees with it off the marked sphere and is the identity on the marked sphere.
* `Constraints.cut`: the constraints with cut-off functions which vanish on `C`; `Constraints.mem_dom_replV`, `Constraints.sat_replV`: the replacement of the values on `C` preserves the domain and the solutions of the constraints.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. Isomorphisms which are the identity on a part -/

namespace NodedSurface.Iso

variable {X : NodedSurface} {C : Set X.S}

open Classical in
/-- The map which is `e` off `C` and the identity on `C`. -/
def patchFun (e : X.Iso X) (C : Set X.S) (x : X.S) : X.S := if x ∈ C then x else e.φ x

theorem patchFun_mem {e : X.Iso X} {x : X.S} (hx : x ∈ C) : patchFun e C x = x := if_pos hx
theorem patchFun_notMem {e : X.Iso X} {x : X.S} (hx : x ∉ C) : patchFun e C x = e.φ x := if_neg hx

theorem patchFun_near_mem (hC : IsClopen C) {e : X.Iso X} {x : X.S} (hx : x ∈ C) : patchFun e C =ᶠ[𝓝 x] _root_.id := Filter.mem_of_superset (hC.isOpen.mem_nhds hx) fun _ => patchFun_mem
theorem patchFun_near_notMem (hC : IsClopen C) {e : X.Iso X} {x : X.S} (hx : x ∉ C) : patchFun e C =ᶠ[𝓝 x] e.φ := Filter.mem_of_superset (hC.compl.isOpen.mem_nhds hx) fun _ => patchFun_notMem

theorem contMDiff_patchFun (hC : IsClopen C) (e : X.Iso X) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (patchFun e C) := fun x => by
  by_cases hx : x ∈ C
  · exact contMDiffAt_id.congr_of_eventuallyEq (patchFun_near_mem hC hx)
  · exact (e.φ.contMDiff x).congr_of_eventuallyEq (patchFun_near_notMem hC hx)

theorem mem_symm_iff {e : X.Iso X} (he : ∀ x, e.φ x ∈ C ↔ x ∈ C) (x : X.S) : e.symm.φ x ∈ C ↔ x ∈ C := by
  rw [← he]; exact iff_of_eq (congrArg (· ∈ C) (e.φ.apply_symm_apply x))

theorem patchFun_symm {e : X.Iso X} (he : ∀ x, e.φ x ∈ C ↔ x ∈ C) (x : X.S) : patchFun e.symm C (patchFun e C x) = x := by
  by_cases hx : x ∈ C
  · rw [patchFun_mem hx, patchFun_mem hx]
  · rw [patchFun_notMem (e := e) hx, patchFun_notMem fun h => hx ((he x).1 h)]
    exact e.φ.symm_apply_apply x

/-- **The isomorphism which is `e` off `C` and the identity on `C`.** -/
def patch (e : X.Iso X) (hC : IsClopen C) (he : ∀ x, e.φ x ∈ C ↔ x ∈ C) (hN : ∀ x ∈ C, x ∉ X.nodalPts) : X.Iso X where
  φ :=
    { toFun := patchFun e C
      invFun := patchFun e.symm C
      left_inv := patchFun_symm he
      right_inv := fun x => patchFun_symm (e := e.symm) (mem_symm_iff he) x
      contMDiff_toFun := contMDiff_patchFun hC e
      contMDiff_invFun := contMDiff_patchFun hC e.symm }
  holo x := by
    change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (patchFun e C) x).comp (X.j.J x) = (X.j.J (patchFun e C x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (patchFun e C) x)
    by_cases hx : x ∈ C
    · rw [(patchFun_near_mem hC hx).mfderiv_eq, patchFun_mem hx]
      erw [mfderiv_id]
      rfl
    · rw [(patchFun_near_notMem hC hx).mfderiv_eq, patchFun_notMem hx]
      exact e.holo x
  nodes := by
    refine Eq.trans (image_congr fun p hp => ?_) e.nodes
    exact Sym2.map_congr fun x hx => patchFun_notMem fun h => hN x h ⟨p, hp, hx⟩

theorem patch_mem {e : X.Iso X} {hC : IsClopen C} {he : ∀ x, e.φ x ∈ C ↔ x ∈ C} {hN : ∀ x ∈ C, x ∉ X.nodalPts} {x : X.S} (hx : x ∈ C) : (e.patch hC he hN).φ x = x := patchFun_mem hx
theorem patch_notMem {e : X.Iso X} {hC : IsClopen C} {he : ∀ x, e.φ x ∈ C ↔ x ∈ C} {hN : ∀ x ∈ C, x ∉ X.nodalPts} {x : X.S} (hx : x ∉ C) : (e.patch hC he hN).φ x = e.φ x := patchFun_notMem hx

theorem patch_image_disjoint {e : X.Iso X} {hC : IsClopen C} {he : ∀ x, e.φ x ∈ C ↔ x ∈ C} {hN : ∀ x ∈ C, x ∉ X.nodalPts} {A : Set X.S} (hA : ∀ x ∈ A, x ∉ C) : (e.patch hC he hN).φ '' A = e.φ '' A :=
  image_congr fun x hx => patch_notMem (hA x hx)

theorem patch_image_subset {e : X.Iso X} {hC : IsClopen C} {he : ∀ x, e.φ x ∈ C ↔ x ∈ C} {hN : ∀ x ∈ C, x ∉ X.nodalPts} {A : Set X.S} (hA : ∀ x ∈ A, x ∈ C) : (e.patch hC he hN).φ '' A = A :=
  (image_congr fun x hx => patch_mem (hA x hx)).trans (image_id A)

end NodedSurface.Iso

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Aut

variable [T2Space Q] {α : Building H 3 (δ.δ 0).δ} {q : Q}

/-- **An automorphism of the building with the constant sphere gives an automorphism of the building**, which is the identity on the marked sphere. -/
theorem Building.setSphere_autPatch (h : α.IsMarked) (f : Building.Iso (α.setSphere h q) (α.setSphere h q)) :
    ∃ g : Building.Iso α α, (∀ x ∈ α.sphereSet, g.φ.φ x = x) ∧ ∀ x ∉ α.sphereSet, g.φ.φ x = f.φ.φ x := by
  have hC := h.isClopen_sphereSet
  have he : ∀ x, f.φ.φ x ∈ α.sphereSet ↔ x ∈ α.sphereSet := fun x => by
    have h1 := Building.mem_sphereSet_iso f (y := x)
    rwa [Building.sphereSet_setSphere h] at h1
  have hN : ∀ x ∈ α.sphereSet, x ∉ α.dom.nodalPts := fun _ => h.notMem_nodalPts
  have hP : ∀ x ∈ α.data.punct, x ∉ α.sphereSet := fun x h1 h2 => h.notMem_punct h2 h1
  obtain ⟨c, hc⟩ := f.comm_a
  have hc0 : ∀ x ∈ α.sphereSet, c (α.data.floor x) = 0 := fun x hx => by
    have h1 := hc x (h.notMem_punct hx)
    rw [Building.setSphere_a_mem h ((he x).2 hx), Building.setSphere_a_mem h hx] at h1
    exact (left_eq_add.1 h1)
  let g : α.dom.Iso α.dom := NodedSurface.Iso.patch (X := α.dom) f.φ hC he hN
  have g1 : ∀ x ∈ α.sphereSet, g.φ x = x := fun x hx => NodedSurface.Iso.patch_mem (X := α.dom) hx
  have g2 : ∀ x ∉ α.sphereSet, g.φ x = f.φ.φ x := fun x hx => NodedSurface.Iso.patch_notMem (X := α.dom) hx
  refine ⟨⟨g, ?_, ?_, ?_, fun x => ?_, fun z z' => ?_, fun x hx => ?_, c, fun x hx => ?_⟩, g1, g2⟩
  · exact (NodedSurface.Iso.patch_image_disjoint (X := α.dom) fun x hx => hP x (Or.inr (Or.inl hx))).trans f.neg
  · refine Set.eq_of_subset_of_ncard_le (image_subset_iff.2 fun x hx => ?_) (ncard_image_of_injective _ g.φ.injective).ge α.isBuilding.finite_mark
    change g.φ x ∈ α.data.mark
    by_cases h1 : x ∈ α.sphereSet
    · exact (g1 x h1).symm ▸ hx
    · exact (g2 x h1).symm ▸ (f.mark.subset (mem_image_of_mem _ hx))
  · exact (NodedSurface.Iso.patch_image_disjoint (X := α.dom) fun x hx => hP x (Or.inl (Or.inl hx))).trans f.pos
  · by_cases hx : x ∈ α.sphereSet
    · rw [g1 x hx]
    · rw [g2 x hx]; exact f.floor x
  · by_cases hz : α.data.IsIface z z'
    · have h1 : z ∉ α.sphereSet := hP z (Or.inl (Or.inr ⟨z', hz⟩))
      have h2 : z' ∉ α.sphereSet := hP z' (Or.inr (Or.inr ⟨z, hz⟩))
      have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ z = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ.φ z := (NodedSurface.Iso.patchFun_near_notMem (X := α.dom) hC h1).mfderiv_eq
      have e2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ z' = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ.φ z' := (NodedSurface.Iso.patchFun_near_notMem (X := α.dom) hC h2).mfderiv_eq
      rw [g2 z h1, g2 z' h2, e1, e2]; exact f.angle z z'
    · rw [α.isBuilding.angle_empty z z' hz]
      refine Eq.trans (α.isBuilding.angle_empty _ _ fun hz' => hz ?_) (image_empty _).symm
      have h1 : g.φ z ∉ α.sphereSet := hP _ (Or.inl (Or.inr ⟨_, hz'⟩))
      have h2 : g.φ z' ∉ α.sphereSet := hP _ (Or.inr (Or.inr ⟨_, hz'⟩))
      have h3 : z ∉ α.sphereSet := fun h4 => h1 (by rw [g1 z h4]; exact h4)
      have h4 : z' ∉ α.sphereSet := fun h4 => h2 (by rw [g1 z' h4]; exact h4)
      rw [g2 z h3, g2 z' h4] at hz'
      exact ((f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).isIface z z').2 hz'
  · by_cases hxC : x ∈ α.sphereSet
    · rw [g1 x hxC]
    · have h1 := f.comm_u x hx
      rw [Building.setSphere_u_notMem h (fun h2 => hxC ((he x).1 h2)), Building.setSphere_u_notMem h hxC] at h1
      rw [g2 x hxC]; exact h1
  · by_cases hxC : x ∈ α.sphereSet
    · rw [g1 x hxC, hc0 x hxC, add_zero]
    · have h1 := hc x hx
      rw [Building.setSphere_a_notMem h (fun h2 => hxC ((he x).1 h2)), Building.setSphere_a_notMem h hxC] at h1
      rw [g2 x hxC]; exact h1

end Aut

/-! ## 2. The constraints -/

section Constraints

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {C : Set (NodedSurface.sigma Y).S}
  {𝔅 : BuildingDisks B} {A : Anchors B} {φ : Q → RN N} {ℛ : RN N → RN N}

open Classical in
/-- **The constraints with cut-off functions which vanish on `C`.** -/
def Constraints.cut (K : Constraints (E := E) 𝔅 A φ ℛ) (hC : IsClopen C) (hK : ∀ z ∈ K.pts, z ∉ C) : Constraints (E := E) 𝔅 A φ ℛ :=
  have hs : ∀ z, tsupport (fun x => if x ∈ C then 0 else K.χ z x) ⊆ tsupport (K.χ z) := fun z => closure_mono fun x hx h => hx (by
    change (if x ∈ C then 0 else K.χ z x) = 0
    split_ifs
    · rfl
    · exact h)
  { pts := K.pts
    type := K.type
    χ := fun z x => if x ∈ C then 0 else K.χ z x
    smooth := fun z hz x => by
      by_cases hx : x ∈ C
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hC.isOpen.mem_nhds hx] with y hy using if_pos hy
      · refine (K.smooth z hz x).congr_of_eventuallyEq ?_
        filter_upwards [hC.compl.isOpen.mem_nhds hx] with y hy using if_neg hy
    one := fun z hz => (if_neg (hK z hz)).trans (K.one z hz)
    core := fun z hz x hx => (K.core z hz x hx).mono_left (hs z)
    anchor := fun z hz i x hx h => K.anchor z hz i x hx (hs z h)
    disj := fun z hz z' hz' h => (K.disj z hz z' hz' h).mono (hs z) (hs z') }

variable {K : Constraints (E := E) 𝔅 A φ ℛ} {hCo : IsClopen C} {hK : ∀ z ∈ K.pts, z ∉ C}

theorem Constraints.cut_χ {z x : (NodedSurface.sigma Y).S} (hx : x ∉ C) : (K.cut hCo hK).χ z x = K.χ z x := if_neg hx
theorem Constraints.cut_χ_mem {z x : (NodedSurface.sigma Y).S} (hx : x ∈ C) : (K.cut hCo hK).χ z x = 0 := if_pos hx

theorem Constraints.cut_support {z x : (NodedSurface.sigma Y).S} (hx : x ∈ tsupport ((K.cut hCo hK).χ z)) : x ∉ C ∧ x ∈ tsupport (K.χ z) := by
  have h1 : tsupport ((K.cut hCo hK).χ z) ⊆ Cᶜ ∩ tsupport (K.χ z) := by
    refine closure_minimal (fun y hy => ?_) (hCo.isOpen.isClosed_compl.inter (isClosed_tsupport _))
    by_cases hyC : y ∈ C
    · exact absurd (cut_χ_mem hyC) hy
    · exact ⟨hyC, subset_tsupport _ fun h => hy ((cut_χ hyC).trans h)⟩
  exact h1 hx

variable (hC : IsFreePart B C) {hB : B.IsBuilding 3 (δ.δ 0).δ} {L : BaseLoops B N}

/-- The value and the level at the constraint points do not change. -/
theorem Constraints.param_replV {w : ℝ × RN N} {v : (ZSp δ hB N) 0} (hl : anchorLevel 𝔅 L hB A (replV hC hB w v) = anchorLevel 𝔅 L hB A v) {z : (NodedSurface.sigma Y).S} (hz : z ∉ C) :
    Constraints.param L hB (𝔅 := 𝔅) (A := A) z (replV hC hB w v) = Constraints.param L hB (𝔅 := 𝔅) (A := A) z v := by
  rw [Constraints.param, Constraints.param, mapOf_replV_notMem hC hB 𝔅 L w v hz, hl]

/-- **The replacement of the values on `C` maps the domain of the constraints to the domain of the cut constraints**, if the levels do not change. -/
theorem Constraints.mem_dom_replV {w : ℝ × RN N} {v : (ZSp δ hB N) 0} (hl : anchorLevel 𝔅 L hB A (replV hC hB w v) = anchorLevel 𝔅 L hB A v) (hv : v ∈ K.dom L hB) : replV hC hB w v ∈ (K.cut hCo hK).dom L hB := fun z hz x hx => by
  obtain ⟨h1, h2⟩ := Constraints.cut_support hx
  rw [Constraints.param_replV hC hl (hK z hz), Constraints.cut_χ h1, mapOf_replV_notMem hC hB 𝔅 L w v h1]
  exact hv z hz x h2

/-- The same for elements of the domain of the cut constraints. -/
theorem Constraints.mem_dom_replV' {w : ℝ × RN N} {v : (ZSp δ hB N) 0} (hl : anchorLevel 𝔅 L hB A (replV hC hB w v) = anchorLevel 𝔅 L hB A v) (hv : v ∈ (K.cut hCo hK).dom L hB) :
    replV hC hB w v ∈ (K.cut hCo hK).dom L hB := fun z hz x hx => by
  rw [Constraints.param_replV hC hl (hK z hz), mapOf_replV_notMem hC hB 𝔅 L w v (Constraints.cut_support hx).1]
  exact hv z hz x hx

/-- **The solutions of the constraints.** -/
theorem Constraints.sat_replV {w : ℝ × RN N} {v : (ZSp δ hB N) 0} (hl : anchorLevel 𝔅 L hB A (replV hC hB w v) = anchorLevel 𝔅 L hB A v) (hK : ∀ z ∈ K.pts, z ∉ C) (hv : K.Sat L hB v) : K.Sat L hB (replV hC hB w v) := fun z hz => by
  rw [mapOf_replV_notMem hC hB 𝔅 L w v (hK z hz), hl]
  exact hv z hz

theorem Constraints.cut_sat {v : (ZSp δ hB N) 0} : (K.cut hCo hK).Sat L hB v ↔ K.Sat L hB v := Iff.rfl

end Constraints

end SFT
