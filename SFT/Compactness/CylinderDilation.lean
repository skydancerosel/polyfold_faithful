import SFT.Perturbation.PieceLimitsSurface

/-!
# Dilations of the trivial cylinders of a surface

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.1 and 10.2.4.  A sphere with two special points `z`, `z'` has a coordinate `φ` with `φ(z) = 0`, `φ(z') = ∞`, and the maps `φ ↦ l φ`, `l > 0`, are automorphisms which preserve the special points.
On a trivial cylinder this is a translation in the direction of `ℝ`.  The statements and the proofs are ours.

* `dil ψ c`: the map `ψ ↦ c ψ` on the domain of a coordinate `ψ`, and the identity off it; `dil_smooth`, `dil_holo`.
* `CylDil X`: a union of components of `X` which are spheres with at most two special points, with coordinates and factors.
* **`CylDil.iso`**: the automorphism of `X`, the dilation on each of these components and the identity on the others.
* **`CylDil.mfderiv_special`**: its differential at a special point is a positive factor; so the rays at the special points are preserved.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Compactness

/-! ## 1. One coordinate -/

section One

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {j : AlmostComplexStructure E2 S} {ψ : OpenPartialHomeomorph S ℂ} {c c' : ℂ} {y : S}

open Classical in
/-- **The map `ψ ↦ c ψ`** on the domain of `ψ`, and the identity off it. -/
def dil (ψ : OpenPartialHomeomorph S ℂ) (c : ℂ) (y : S) : S := if y ∈ ψ.source then ψ.symm (c * ψ y) else y

theorem dil_of_mem (h : y ∈ ψ.source) : dil ψ c y = ψ.symm (c * ψ y) := if_pos h

theorem dil_of_notMem (h : y ∉ ψ.source) : dil ψ c y = y := if_neg h

variable (hψ : HolChart j ψ) (ht : ψ.target = univ)
include ht

theorem dil_mem (h : y ∈ ψ.source) : dil ψ c y ∈ ψ.source := by rw [dil_of_mem h]; exact ψ.map_target (ht ▸ mem_univ _)

theorem chart_dil (h : y ∈ ψ.source) : ψ (dil ψ c y) = c * ψ y := by rw [dil_of_mem h, ψ.right_inv (ht ▸ mem_univ _)]

theorem dil_dil (h : c' * c = 1) (y : S) : dil ψ c' (dil ψ c y) = y := by
  by_cases hy : y ∈ ψ.source
  · rw [dil_of_mem (dil_mem ht hy), chart_dil ht hy, ← mul_assoc, h, one_mul, ψ.left_inv hy]
  · rw [dil_of_notMem hy, dil_of_notMem hy]

include hψ

theorem dil_smooth (h : y ∈ ψ.source) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (dil ψ c) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun y => c * ψ y) y := ((contDiff_const.mul contDiff_id).contMDiff (x := ψ y)).comp y (hψ.smooth y h)
  exact ((hψ.smooth_symm (c * ψ y) (ht ▸ mem_univ _)).comp y h1).congr_of_eventuallyEq ((ψ.open_source.eventually_mem h).mono fun z hz => dil_of_mem hz)

/-- The differential of the dilation, read in the coordinate. -/
theorem dC_dil (h : y ∈ ψ.source) (v : E2) : dC ψ (dil ψ c y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (dil ψ c) y : E2 →L[ℝ] E2) v) = c * dC ψ y v := by
  have h1 := ((dil_smooth hψ ht (c := c) h).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((hψ.smooth _ (dil_mem ht (c := c) h)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y h1
  have h3 := ((hψ.smooth y h).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => c * w) (ψ y) (ContinuousLinearMap.mul ℝ ℂ c) := (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.hasMFDerivAt
  have h5 := (h4.comp y h3).congr_of_eventuallyEq (f₁ := ψ ∘ dil ψ c) ((ψ.open_source.eventually_mem h).mono fun z hz => chart_dil ht hz)
  exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) (hasMFDerivAt_unique h2 h5)

theorem dil_holo (h : y ∈ ψ.source) (v : E2) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (dil ψ c) y : E2 →L[ℝ] E2) (j.J y v) = j.J (dil ψ c y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (dil ψ c) y : E2 →L[ℝ] E2) v) := by
  refine hψ.dC_injective (dil_mem ht (c := c) h) ?_
  have e1 := dC_dil hψ ht (c := c) h (j.J y v)
  have e2 := hψ.holo _ (dil_mem ht (c := c) h) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (dil ψ c) y : E2 →L[ℝ] E2) v)
  have e3 := dC_dil hψ ht (c := c) h v
  have e4 := hψ.holo y h v
  exact e1.trans ((congrArg (c * ·) e4).trans ((mul_left_comm _ _ _).trans ((congrArg (Complex.I * ·) e3.symm).trans e2.symm)))

/-- **At the zero of the coordinate the differential is the factor.** -/
theorem mfderiv_dil_zero {l : ℝ} (h : y ∈ ψ.source) (h0 : ψ y = 0) (v : E2) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (dil ψ (l : ℂ)) y : E2 →L[ℝ] E2) v = l • v := by
  have h1 : dil ψ (l : ℂ) y = y := by rw [dil_of_mem h, h0, mul_zero, ← h0, ψ.left_inv h]
  refine hψ.dC_injective h ?_
  have h2 := dC_dil hψ ht (c := (l : ℂ)) h v
  rw [h1] at h2
  rw [map_smul, Complex.real_smul]
  exact h2

end One

/-! ## 2. The dilations of several components -/

variable {M : ℕ}

/-- **Spheres with coordinates and factors**: `U` is a union of components `C` of `X`, each of which is a sphere with a coordinate `φ` with `φ(z) = 0`, `φ(z') = ∞`, the special points of `X` on `C` are among `z`, `z'`, and `l > 0` is a number. -/
structure CylDil (X : NodalSurface M) where
  U : Set X.S
  z : ConnectedComponents X.S → X.S
  z' : ConnectedComponents X.S → X.S
  φ : ConnectedComponents X.S → OpenPartialHomeomorph X.S ℂ
  φ' : ConnectedComponents X.S → OpenPartialHomeomorph X.S ℂ
  l : ConnectedComponents X.S → ℝ
  comp : ∀ x ∈ U, connectedComponent x ⊆ U
  l_pos : ∀ C, 0 < l C
  coord : ∀ x ∈ U, (NodedSurface.ofNodal X).IsCylCoord (z x) (z' x) (φ x) (φ' x)
  mem : ∀ x ∈ U, z x ∈ connectedComponent x
  special : ∀ x ∈ U, X.special ∩ connectedComponent x ⊆ {z x, z' x}

namespace CylDil

variable {X : NodalSurface M} (T : CylDil X)

/-- The inverse factors. -/
def inv : CylDil X := { T with l := fun C => (T.l C)⁻¹, l_pos := fun C => inv_pos.2 (T.l_pos C) }

open Classical in
/-- The map. -/
def map (y : X.S) : X.S := if y ∈ T.U then dil (T.φ y) (T.l y : ℂ) y else y

variable {T}

theorem map_of_mem {y : X.S} (h : y ∈ T.U) : T.map y = dil (T.φ y) (T.l y : ℂ) y := if_pos h

theorem map_of_notMem {y : X.S} (h : y ∉ T.U) : T.map y = y := if_neg h

theorem coe_eq {x y : X.S} (h : y ∈ connectedComponent x) : (y : ConnectedComponents X.S) = x := ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq h).symm

theorem source_eq {x : X.S} (h : x ∈ T.U) : (T.φ x).source = connectedComponent x \ {T.z' x} := by
  exact (T.coord x h).source.trans (congrArg (· \ {T.z' x}) (connectedComponent_eq (T.mem x h)).symm)

theorem isHol {x : X.S} (h : x ∈ T.U) : HolChart X.j (T.φ x) ∧ HolChart X.j (T.φ' x) := by
  have : Nonempty (NodedSurface.ofNodal X).S := ⟨x⟩
  have h1 := (T.coord x h).pos.holChart
  have h2 := (T.coord x h).neg.holChart
  exact ⟨⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ⟨h2.smooth, h2.smooth_symm, h2.holo⟩⟩

/-- **Seen from the other special point** the dilation is the one with the inverse factor. -/
theorem dil_eq {x : X.S} (h : x ∈ T.U) {c : ℂ} (hc : c ≠ 0) (y : X.S) (hy : y ∈ connectedComponent x) : dil (T.φ x) c y = dil (T.φ' x) c⁻¹ y := by
  have hx := T.coord x h
  have hzx : connectedComponent (T.z x) = connectedComponent x := (connectedComponent_eq (T.mem x h)).symm
  have hs' : (T.φ' x).source = connectedComponent x \ {T.z x} := by
    have h1 := hx.symm.source
    rw [← connectedComponent_eq hx.mem] at h1
    exact h1.trans (congrArg (· \ {T.z x}) hzx)
  have ht : ∀ w, w ∈ (T.φ x).target := fun w => hx.target ▸ mem_univ w
  have ht' : ∀ w, w ∈ (T.φ' x).target := fun w => hx.target' ▸ mem_univ w
  by_cases h1 : y = T.z' x
  · have h2 : y ∉ (T.φ x).source := by rw [source_eq h]; exact fun h => h.2 h1
    have h3 : y ∈ (T.φ' x).source := h1 ▸ hx.neg.1
    have h4 : T.φ' x y = 0 := h1 ▸ hx.neg.2.1
    rw [dil_of_notMem h2, dil_of_mem h3, h4, mul_zero, ← h4, (T.φ' x).left_inv h3]
  have h2 : y ∈ (T.φ x).source := by rw [source_eq h]; exact ⟨hy, h1⟩
  by_cases h3 : y = T.z x
  · have h4 : y ∉ (T.φ' x).source := by rw [hs']; exact fun h => h.2 h3
    have h5 : T.φ x y = 0 := h3 ▸ hx.pos.2.1
    rw [dil_of_notMem h4, dil_of_mem h2, h5, mul_zero, ← h5, (T.φ x).left_inv h2]
  have h4 : y ∈ (T.φ' x).source := by rw [hs']; exact ⟨hy, h3⟩
  rw [dil_of_mem h2, dil_of_mem h4]
  refine (hx.symm_eq_iff _ _).2 ?_
  have h5 : T.φ x y * T.φ' x y = 1 := (hx.symm_eq_iff _ _).1 (((T.φ x).left_inv h2).trans ((T.φ' x).left_inv h4).symm)
  calc c * T.φ x y * (c⁻¹ * T.φ' x y) = (c * c⁻¹) * (T.φ x y * T.φ' x y) := by ring
    _ = 1 := by rw [h5, mul_inv_cancel₀ hc, one_mul]

theorem l_ne (C : ConnectedComponents X.S) : (T.l C : ℂ) ≠ 0 := by exact_mod_cast (T.l_pos C).ne'

theorem dil_mem_component {x : X.S} (h : x ∈ T.U) (c : ℂ) {y : X.S} (hy : y ∈ connectedComponent x) : dil (T.φ x) c y ∈ connectedComponent x := by
  by_cases h1 : y ∈ (T.φ x).source
  · have h2 := dil_mem (T.coord x h).target (c := c) h1
    rw [source_eq h] at h2; exact h2.1
  · rw [dil_of_notMem h1]; exact hy

theorem map_mem_component (y : X.S) : T.map y ∈ connectedComponent y := by
  by_cases h : y ∈ T.U
  · rw [map_of_mem h]; exact dil_mem_component h _ mem_connectedComponent
  · rw [map_of_notMem h]; exact mem_connectedComponent

theorem map_mem_U {y : X.S} (h : y ∈ T.U) : T.map y ∈ T.U := T.comp y h (map_mem_component y)

theorem inv_map_map (y : X.S) : T.inv.map (T.map y) = y := by
  by_cases h : y ∈ T.U
  · rw [map_of_mem (T := T.inv) (y := T.map y) (map_mem_U h)]
    change dil (T.φ (T.map y)) (((T.l (T.map y))⁻¹ : ℝ) : ℂ) (T.map y) = y
    rw [coe_eq (map_mem_component y), map_of_mem h, Complex.ofReal_inv]
    exact dil_dil (T.coord y h).target (inv_mul_cancel₀ (l_ne _)) y
  · rw [map_of_notMem h]; exact map_of_notMem (T := T.inv) h

theorem map_inv_map (y : X.S) : T.map (T.inv.map y) = y := by
  have h := inv_map_map (T := T.inv) y
  have e : T.inv.inv = T := by
    cases T; simp only [inv, inv_inv]
  rwa [e] at h

theorem isOpen_component (x : X.S) : IsOpen (connectedComponent x) := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  exact isOpen_connectedComponent

/-- Near `x ∈ U` the map is one dilation. -/
theorem map_eventuallyEq {x : X.S} (h : x ∈ T.U) : T.map =ᶠ[𝓝 x] dil (T.φ x) (T.l x : ℂ) := by
  filter_upwards [(isOpen_component x).mem_nhds mem_connectedComponent] with y hy
  rw [map_of_mem (T.comp x h hy), coe_eq hy]

theorem map_eventuallyEq' {x : X.S} (h : x ∈ T.U) : T.map =ᶠ[𝓝 x] dil (T.φ' x) (((T.l x)⁻¹ : ℝ) : ℂ) := by
  filter_upwards [map_eventuallyEq h, (isOpen_component x).mem_nhds mem_connectedComponent] with y h1 hy
  rw [h1, dil_eq h (l_ne _) y hy, Complex.ofReal_inv]

theorem map_eventuallyEq_id {x : X.S} (h : x ∉ T.U) : T.map =ᶠ[𝓝 x] id := by
  filter_upwards [(isOpen_component x).mem_nhds mem_connectedComponent] with y hy
  exact map_of_notMem fun h1 => h (T.comp y h1 (by rw [← connectedComponent_eq hy]; exact mem_connectedComponent))

theorem smooth_holo (x : X.S) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ T.map x ∧ ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) T.map x : E2 →L[ℝ] E2) (X.j.J x v) = X.j.J (T.map x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) T.map x : E2 →L[ℝ] E2) v) := by
  have key : ∀ g : X.S → X.S, T.map =ᶠ[𝓝 x] g → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g x → (∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x : E2 →L[ℝ] E2) (X.j.J x v) = X.j.J (g x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x : E2 →L[ℝ] E2) v)) →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ T.map x ∧ ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) T.map x : E2 →L[ℝ] E2) (X.j.J x v) = X.j.J (T.map x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) T.map x : E2 →L[ℝ] E2) v) := fun g h1 h2 h3 =>
    ⟨h2.congr_of_eventuallyEq h1, fun v => by
      have e : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) T.map x : E2 →L[ℝ] E2) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x := h1.mfderiv_eq
      rw [e, h1.self_of_nhds]; exact h3 v⟩
  by_cases h : x ∈ T.U
  · obtain ⟨h1, h2⟩ := isHol h
    by_cases hx : x ∈ (T.φ x).source
    · exact key _ (map_eventuallyEq h) (dil_smooth h1 (T.coord x h).target hx) (dil_holo h1 (T.coord x h).target hx)
    · have hx' : x ∈ (T.φ' x).source := by
        have h3 : x = T.z' x := by
          by_contra h4
          exact hx (by rw [source_eq h]; exact ⟨mem_connectedComponent, h4⟩)
        exact (congrArg (· ∈ (T.φ' x).source) h3).mpr (T.coord x h).neg.1
      exact key _ (map_eventuallyEq' h) (dil_smooth h2 (T.coord x h).target' hx') (dil_holo h2 (T.coord x h).target' hx')
  · refine key _ (map_eventuallyEq_id h) contMDiffAt_id fun v => ?_
    have e : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : X.S → X.S) x : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 := mfderiv_id
    rw [e]; rfl

/-- The special points are preserved. -/
theorem map_special {x : X.S} (hx : x ∈ X.special) : T.map x = x := by
  by_cases h : x ∈ T.U
  · rcases T.special x h ⟨hx, mem_connectedComponent⟩ with h1 | h1
    · have h2 : x ∈ (T.φ x).source := (congrArg (· ∈ (T.φ x).source) h1).mpr (T.coord x h).pos.1
      have h3 : T.φ x x = 0 := (congrArg (T.φ x) h1).trans (T.coord x h).pos.2.1
      rw [map_of_mem h, dil_of_mem h2, h3, mul_zero, ← h3, (T.φ x).left_inv h2]
    · refine (map_of_mem h).trans (dil_of_notMem ?_)
      rw [source_eq h]; exact fun h2 => h2.2 h1
  · exact map_of_notMem h

variable (T) in
/-- **The automorphism of `X`.** -/
def iso : X.Iso X where
  φ := { toFun := T.map
         invFun := T.inv.map
         left_inv := inv_map_map
         right_inv := map_inv_map
         contMDiff_toFun := fun x => (smooth_holo x).1
         contMDiff_invFun := fun x => (smooth_holo (T := T.inv) x).1 }
  holo x := ContinuousLinearMap.ext fun v => (smooth_holo x).2 v
  marked i := map_special (Or.inl ⟨i, rfl⟩)
  nodes := by
    have h : ∀ p ∈ X.nodes, Sym2.map T.map p = p := fun p hp => by
      induction p using Sym2.ind with
      | _ x y => rw [Sym2.map_mk, map_special (Or.inr ⟨_, hp, Sym2.mem_mk_left x y⟩), map_special (Or.inr ⟨_, hp, Sym2.mem_mk_right x y⟩)]
    exact (image_congr h).trans (image_id' _)

theorem iso_apply (x : X.S) : T.iso.φ x = T.map x := rfl

/-- **The differential at a special point is a positive factor.** -/
theorem mfderiv_special {x : X.S} (hx : x ∈ X.special) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) T.iso.φ x : E2 →L[ℝ] E2) v = ρ • v := by
  have key : ∀ (g : X.S → X.S) (ρ : ℝ), 0 < ρ → T.map =ᶠ[𝓝 x] g → (∀ v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x : E2 →L[ℝ] E2) v = ρ • v) → ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) T.iso.φ x : E2 →L[ℝ] E2) v = ρ • v := fun g ρ h1 h2 h3 =>
    ⟨ρ, h1, fun v => (congrArg (fun T : E2 →L[ℝ] E2 => T v) (h2.mfderiv_eq : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) T.map x : E2 →L[ℝ] E2) = _)).trans (h3 v)⟩
  by_cases h : x ∈ T.U
  · obtain ⟨h1, h2⟩ := isHol h
    rcases T.special x h ⟨hx, mem_connectedComponent⟩ with h3 | h3
    · exact key _ _ (T.l_pos x) (map_eventuallyEq h) (mfderiv_dil_zero h1 (T.coord x h).target ((congrArg (· ∈ (T.φ x).source) h3).mpr (T.coord x h).pos.1) ((congrArg (T.φ x) h3).trans (T.coord x h).pos.2.1))
    · exact key _ _ (inv_pos.2 (T.l_pos x)) (map_eventuallyEq' h) (mfderiv_dil_zero h2 (T.coord x h).target' ((congrArg (· ∈ (T.φ' x).source) h3).mpr (T.coord x h).neg.1) ((congrArg (T.φ' x) h3).trans (T.coord x h).neg.2.1))
  · refine key _ 1 one_pos (map_eventuallyEq_id h) fun v => ?_
    have e : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : X.S → X.S) x : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 := mfderiv_id
    rw [e, one_smul]; rfl

/-- **In polar coordinates the map is a translation** by `s` if `l = e^{-2π s}`. -/
theorem map_polar {x : X.S} (h : x ∈ T.U) {s : ℝ} (hs : T.l x = Real.exp (-2 * Real.pi * s)) (p : ℝ × ℝ) : T.map ((NodedSurface.ofNodal X).polar (T.φ x) p) = (NodedSurface.ofNodal X).polar (T.φ x) (p + (s, 0)) := by
  have ht : ∀ w, w ∈ (T.φ x).target := fun w => (T.coord x h).target ▸ mem_univ w
  have h1 : (NodedSurface.ofNodal X).polar (T.φ x) p ∈ (T.φ x).source := (T.φ x).map_target (ht _)
  have h2 : (NodedSurface.ofNodal X).polar (T.φ x) p ∈ connectedComponent x := by rw [source_eq h] at h1; exact h1.1
  rw [map_of_mem (T.comp x h h2), coe_eq h2]
  refine (dil_of_mem (S := X.S) h1).trans ?_
  refine congrArg (T.φ x).symm ?_
  have e : T.φ x ((NodedSurface.ofNodal X).polar (T.φ x) p) = expPolar p := (T.φ x).right_inv (ht _)
  rw [e, hs, expPolar, expPolar, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  push_cast; ring

end CylDil

end SFT.Compactness
