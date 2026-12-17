import GWMemoir.P1TripDom
import GWMemoir.NodeDef212

/-!
# Isomorphisms of the domains of the charts at the triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (third
condition) and Proposition 3.12 (p. 69), for the domains `p1TripDom0 λ κ` and `p1TripDomSa a λ κ`
of `GWMemoir.P1TripDom`.

## What is formalized

* `p1tdSphIso ψ`: a `j`-preserving diffeomorphism `ψ` of `S²` with `ψ ∘ u = v` is an isomorphism
  of marked spheres `(S², u) → (S², v)`.
* **The ghost**: `p1TripGhost λ κ`, the sphere with `χ⁻¹(λ), -e₂, e₂, χ⁻¹(λκ)` (the three
  marked points of the ghost and its nodal point); **`p1TripGhostIso`**: the scaling `z ↦ λz`
  is an isomorphism `S(κ) = nodeDef212_sph κ → p1TripGhost λ κ` (`sdlJ_scale`), so the ghost has
  the `M̄₀,₄` coordinate `κ`.
* `p1tdRestrL f`, `p1tdRestrR f`: an isomorphism of nodal domains `twoSpheres` with markings
  `z, z'` which fixes a point of each sphere is, on each sphere, a `j`-preserving diffeomorphism.
* **`p1TripDom0_iso_eq`**: an isomorphism `p1TripDom0 λ κ → p1TripDom0 λ κ'` forces `κ = κ'`,
  and it is the identity.
* `p1td_iso_norm`: an isomorphism of sphere models `nodeSaSurfM a z → nodeSaSurfM a' z'`,
  normalized by the Möbius maps `M_d ∘ M_c⁻¹`, `M_{d'} ∘ M_{c'}⁻¹` which send three marked points to
  `e₀, -e₂, e₂`, is the identity, and the normalized markings agree.
* **`p1TripDomSa_iso_eq`**: an isomorphism `p1TripDomSa a λ κ → p1TripDomSa a' λ κ'` forces
  `a = a'` and `κ = κ'` (the normalized fourth and fifth points are the coordinates
  `p1tco_coord λ (c(a)) κ`, `p1tco_coord_a_inj`), and it is the identity.
* Witnesses at `λ = 1, κ = -1` and at `λ = 1/κ₀, κ = κ₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck (glLength)

/-! ## 1. Isomorphisms of marked spheres from holomorphic diffeomorphisms -/

section SphIso

variable {n : ℕ} {u v : Fin n → S2} {hu : Injective u} {hv : Injective v}

/-- **A `j`-preserving diffeomorphism `ψ` of `S²` with `ψ ∘ u = v` is an isomorphism
`(S², u) → (S², v)`.** -/
def p1tdSphIso (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hψ : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x))
    (h : ∀ i, ψ (u i) = v i) : (p1nmSph u hu).Iso (p1nmSph v hv) where
  φ := ψ
  holo := hψ
  marked := h
  nodes := Set.image_empty _

@[simp] lemma p1tdSphIso_φ (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hψ : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x))
    (h : ∀ i, ψ (u i) = v i) (x : S2) :
    (p1tdSphIso (hu := hu) (hv := hv) ψ hψ h).φ x = ψ x := rfl

end SphIso

/-! ## 2. The ghost sphere and its `M̄₀,₄` coordinate -/

section Ghost

/-- The scaling `z ↦ λz` fixes `-e₂`. -/
lemma p1td_scale_neg (l : ℂ) (hl : l ≠ 0) : sdlJ_scale l hl (-pt 2) = -pt 2 := by
  change nodeSaMfd_mob 0 l 1 0 (nodeSaMfd_mob 0 1 1 0 (-pt 2)) = -pt 2
  rw [nodeSaMfd_mob_neg, zero_div, nodeSa_chi_symm_zero]
  exact nodeSaMfd_mob_pole nodeSa_pt2_ne_neg (by rw [holChart_neg_pt2]; simp)

/-- **The special points of the ghost**: `χ⁻¹(λ), -e₂, e₂, χ⁻¹(λκ)`, i.e. the marked points
`2, 3` of `p1TripMarked λ κ`, the nodal point, and the marked point `4`. -/
def p1tdGhostPts (l κ : ℂ) : Fin 4 → S2 :=
  ![nodeU_chart.symm l, -pt 2, pt 2, nodeU_chart.symm (l * κ)]

/-- **The scaling `z ↦ λz` sends the normal form `e₀, -e₂, e₂, χ⁻¹(κ)` to the ghost points.** -/
theorem p1td_scale_pts {l : ℂ} (hl : l ≠ 0) (κ : ℂ) (i : Fin 4) :
    sdlJ_scale l hl (nodeDef212_pts κ i) = p1tdGhostPts l κ i := by
  fin_cases i
  · change sdlJ_scale l hl (pt 0) = nodeU_chart.symm l
    rw [← nodeSa_chi_symm_one, sdlJ_scale_chi, mul_one]
  · exact p1td_scale_neg l hl
  · change sdlJ_scale l hl (pt 2) = pt 2
    rw [← nodeSa_chi_symm_zero, sdlJ_scale_chi, mul_zero]
  · exact sdlJ_scale_chi hl κ

theorem p1tdGhostPts_injective {l κ : ℂ} (hl : l ≠ 0) (h0 : κ ≠ 0) (h1 : κ ≠ 1) :
    Injective (p1tdGhostPts l κ) := by
  have e : p1tdGhostPts l κ = sdlJ_scale l hl ∘ nodeDef212_pts κ :=
    funext fun i => (p1td_scale_pts hl κ i).symm
  rw [e]
  exact (sdlJ_scale l hl).injective.comp (nodeDef212_pts_injective h0 h1)

/-- **The ghost sphere** of `p1TripDom0 λ κ`, with its three marked points and its nodal point,
as a four-pointed sphere. -/
def p1TripGhost (l κ : ℂ) (h : P1TripLam l κ) : NodalSurface 4 :=
  p1nmSph (p1tdGhostPts l κ) (p1tdGhostPts_injective (p1tco_lam_ne_zero h) h.1 h.2.1)

/-- **The ghost has the `M̄₀,₄` coordinate `κ`**: the scaling `z ↦ λz` is an isomorphism
`S(κ) → p1TripGhost λ κ` (`p1tco_scale_ghost` for the inverse scaling). -/
def p1TripGhostIso {l κ : ℂ} (h : P1TripLam l κ) :
    (nodeDef212_sph κ h.1 h.2.1).Iso (p1TripGhost l κ h) :=
  p1tdSphIso (hu := nodeDef212_pts_injective h.1 h.2.1) (sdlJ_scale l (p1tco_lam_ne_zero h))
    (sdlJ_scale_holo _) (p1td_scale_pts _ κ)

lemma p1TripGhostIso_φ {l κ : ℂ} (h : P1TripLam l κ) (x : S2) :
    (p1TripGhostIso h).φ x = sdlJ_scale l (p1tco_lam_ne_zero h) x := rfl

/-- **Isomorphic ghosts have the same coordinate**, and the isomorphism is the identity. -/
theorem p1TripGhost_iso_eq {l κ κ' : ℂ} {h : P1TripLam l κ} {h' : P1TripLam l κ'}
    (g : (p1TripGhost l κ h).Iso (p1TripGhost l κ' h')) : κ = κ' ∧ ∀ x : S2, g.φ x = x := by
  let G := (p1TripGhostIso h).trans (g.trans (p1TripGhostIso h').symm)
  have hk : κ = κ' := nodeDef212_sph_iso_eq G
  have hid : ∀ x : S2, G.φ x = x :=
    nodeSa_eq_id_of_fix (ψ := G.φ) (G.marked 0) (G.marked 1) (G.marked 2) G.holo
  refine ⟨hk, fun y => ?_⟩
  have hl := p1tco_lam_ne_zero h
  have e := hid ((sdlJ_scale l hl).symm y)
  change (sdlJ_scale l hl).symm (g.φ (sdlJ_scale l hl ((sdlJ_scale l hl).symm y))) =
    (sdlJ_scale l hl).symm y at e
  rw [Diffeomorph.apply_symm_apply] at e
  exact (sdlJ_scale l hl).symm.injective e

end Ghost

/-! ## 3. Isomorphisms of the nodal domains, sphere by sphere -/

section Restr

/-- A continuous map of `S² ⊔ S²` sending one point of the second sphere into the second sphere
maps the whole second sphere into it. -/
lemma p1td_mapsTo_inr {g : S22 → S22} (hg : Continuous g) {p p' : S2}
    (h : g (Sum.inr p) = Sum.inr p') (x : S2) : ∃ y, g (Sum.inr x) = Sum.inr y := by
  have hc : IsPreconnected (g '' range (Sum.inr : S2 → S22)) :=
    (isConnected_range continuous_inr).isPreconnected.image _ hg.continuousOn
  have hsub := hc.subset_connectedComponent (x := Sum.inr p') ⟨_, ⟨p, rfl⟩, h⟩
  rw [connectedComponent_inr] at hsub
  obtain ⟨y, hy⟩ := hsub ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨y, hy.symm⟩

/-- The same for the first sphere. -/
lemma p1td_mapsTo_inl {g : S22 → S22} (hg : Continuous g) {p p' : S2}
    (h : g (Sum.inl p) = Sum.inl p') (x : S2) : ∃ y, g (Sum.inl x) = Sum.inl y := by
  have hc : IsPreconnected (g '' range (Sum.inl : S2 → S22)) :=
    (isConnected_range continuous_inl).isPreconnected.image _ hg.continuousOn
  have hsub := hc.subset_connectedComponent (x := Sum.inl p') ⟨_, ⟨p, rfl⟩, h⟩
  rw [connectedComponent_inl] at hsub
  obtain ⟨y, hy⟩ := hsub ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨y, hy.symm⟩

variable {n : ℕ} {z z' : Fin n → S22} {hz : P1NMarkAdm z} {hz' : P1NMarkAdm z'}
  (f : (p1NDomM z hz).Iso (p1NDomM z' hz'))

section R

variable {p p' : S2} (hp : f.φ (Sum.inr p) = Sum.inr p')
include hp

lemma p1td_iso_inr (x : S2) :
    f.φ (Sum.inr x) = Sum.inr (nodeU_prR (f.φ (Sum.inr x))) := by
  obtain ⟨y, hy⟩ := p1td_mapsTo_inr (g := f.φ) f.φ.continuous hp x
  rw [hy]; rfl

lemma p1td_iso_symm_inr (x : S2) :
    f.symm.φ (Sum.inr x) = Sum.inr (nodeU_prR (f.symm.φ (Sum.inr x))) := by
  have hp' : f.symm.φ (Sum.inr p') = Sum.inr p := by
    rw [← hp]; exact NodalSurface.Iso.symm_apply_apply f _
  obtain ⟨y, hy⟩ := p1td_mapsTo_inr (g := f.symm.φ) f.symm.φ.continuous hp' x
  rw [hy]; rfl

/-- **The isomorphism read on the second sphere.** -/
def p1tdRestrR : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun x := nodeU_prR (f.φ (Sum.inr x))
  invFun x := nodeU_prR (f.symm.φ (Sum.inr x))
  left_inv x := by
    simp only
    rw [← p1td_iso_inr f hp x]
    exact congrArg nodeU_prR (NodalSurface.Iso.symm_apply_apply f (Sum.inr x : twoSpheres.S))
  right_inv x := by
    simp only
    rw [← p1td_iso_symm_inr f hp x]
    exact congrArg nodeU_prR (NodalSurface.Iso.apply_symm_apply f (Sum.inr x : twoSpheres.S))
  contMDiff_toFun := nodeU_contMDiff_prR.comp (f.φ.contMDiff.comp ContMDiff.inr)
  contMDiff_invFun := nodeU_contMDiff_prR.comp (f.symm.φ.contMDiff.comp ContMDiff.inr)

lemma p1tdRestrR_apply (x : S2) : p1tdRestrR f hp x = nodeU_prR (f.φ (Sum.inr x)) := rfl

lemma p1tdRestrR_spec (x : S2) : f.φ (Sum.inr x) = Sum.inr (p1tdRestrR f hp x) :=
  p1td_iso_inr f hp x

lemma p1td_mfderiv_restrR (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1tdRestrR f hp) x : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ (Sum.inr x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prR (f.φ (Sum.inr x)) :=
    (nodeU_contMDiff_prR _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => f.φ (Sum.inr y)) x :=
    ((f.φ.contMDiff.comp ContMDiff.inr) x).mdifferentiableAt (by simp)
  have e : (p1tdRestrR f hp : S2 → S2) = nodeU_prR ∘ fun y : S2 => f.φ (Sum.inr y) := rfl
  rw [e]
  erw [mfderiv_comp x hd1 hd2]
  have e2 := mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2) (f.φ : S22 → S22) x
  have e3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prR (f.φ (Sum.inr x)) =
      ContinuousLinearMap.id ℝ E2 := by
    rw [p1td_iso_inr f hp x]; exact nodeU_mfderiv_prR _
  erw [e3, ContinuousLinearMap.id_comp]
  exact e2.symm

/-- **The restriction to the second sphere is holomorphic.** -/
theorem p1tdRestrR_holo (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1tdRestrR f hp) x).comp (jStdMap x) =
      (jStdMap (p1tdRestrR f hp x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1tdRestrR f hp) x) := by
  have h := f.holo (Sum.inr x)
  rw [p1td_iso_inr f hp x] at h
  rw [p1td_mfderiv_restrR]
  exact h

/-- **The isomorphism fixes the nodal point of the second sphere.** -/
theorem p1tdRestrR_pt2 : p1tdRestrR f hp (pt 2) = pt 2 := by
  have hmem : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) ∈ twoSpheres.nodes := by
    have h := f.nodes
    change Sym2.map f.φ '' twoSpheres.nodes = twoSpheres.nodes at h
    rw [← h]
    exact ⟨_, rfl, rfl⟩
  have hmem' : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) =
      s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hmem
  have hr := p1tdRestrR_spec f hp (pt 2)
  rcases Sym2.eq_iff.1 hmem' with e | e
  · rw [e.2] at hr; exact (Sum.inr_injective hr).symm
  · rw [e.2] at hr; exact absurd hr Sum.inl_ne_inr

end R

section L

variable {p p' : S2} (hp : f.φ (Sum.inl p) = Sum.inl p')
include hp

lemma p1td_iso_inl (x : S2) :
    f.φ (Sum.inl x) = Sum.inl (nodeU_prL (f.φ (Sum.inl x))) := by
  obtain ⟨y, hy⟩ := p1td_mapsTo_inl (g := f.φ) f.φ.continuous hp x
  rw [hy]; rfl

lemma p1td_iso_symm_inl (x : S2) :
    f.symm.φ (Sum.inl x) = Sum.inl (nodeU_prL (f.symm.φ (Sum.inl x))) := by
  have hp' : f.symm.φ (Sum.inl p') = Sum.inl p := by
    rw [← hp]; exact NodalSurface.Iso.symm_apply_apply f _
  obtain ⟨y, hy⟩ := p1td_mapsTo_inl (g := f.symm.φ) f.symm.φ.continuous hp' x
  rw [hy]; rfl

/-- **The isomorphism read on the first sphere.** -/
def p1tdRestrL : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun x := nodeU_prL (f.φ (Sum.inl x))
  invFun x := nodeU_prL (f.symm.φ (Sum.inl x))
  left_inv x := by
    simp only
    rw [← p1td_iso_inl f hp x]
    exact congrArg nodeU_prL (NodalSurface.Iso.symm_apply_apply f (Sum.inl x : twoSpheres.S))
  right_inv x := by
    simp only
    rw [← p1td_iso_symm_inl f hp x]
    exact congrArg nodeU_prL (NodalSurface.Iso.apply_symm_apply f (Sum.inl x : twoSpheres.S))
  contMDiff_toFun := nodeU_contMDiff_prL.comp (f.φ.contMDiff.comp ContMDiff.inl)
  contMDiff_invFun := nodeU_contMDiff_prL.comp (f.symm.φ.contMDiff.comp ContMDiff.inl)

lemma p1tdRestrL_spec (x : S2) : f.φ (Sum.inl x) = Sum.inl (p1tdRestrL f hp x) :=
  p1td_iso_inl f hp x

lemma p1td_mfderiv_restrL (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1tdRestrL f hp) x : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ (Sum.inl x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prL (f.φ (Sum.inl x)) :=
    (nodeU_contMDiff_prL _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => f.φ (Sum.inl y)) x :=
    ((f.φ.contMDiff.comp ContMDiff.inl) x).mdifferentiableAt (by simp)
  have e : (p1tdRestrL f hp : S2 → S2) = nodeU_prL ∘ fun y : S2 => f.φ (Sum.inl y) := rfl
  rw [e]
  erw [mfderiv_comp x hd1 hd2]
  have e2 := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M' := S2) (f.φ : S22 → S22) x
  have e3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prL (f.φ (Sum.inl x)) =
      ContinuousLinearMap.id ℝ E2 := by
    rw [p1td_iso_inl f hp x]; exact nodeU_mfderiv_prL _
  erw [e3, ContinuousLinearMap.id_comp]
  exact e2.symm

/-- **The restriction to the first sphere is holomorphic.** -/
theorem p1tdRestrL_holo (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1tdRestrL f hp) x).comp (jStdMap x) =
      (jStdMap (p1tdRestrL f hp x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1tdRestrL f hp) x) := by
  have h := f.holo (Sum.inl x)
  rw [p1td_iso_inl f hp x] at h
  rw [p1td_mfderiv_restrL]
  exact h

/-- **The isomorphism fixes the nodal point of the first sphere.** -/
theorem p1tdRestrL_pt2 : p1tdRestrL f hp (pt 2) = pt 2 := by
  have hmem : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) ∈ twoSpheres.nodes := by
    have h := f.nodes
    change Sym2.map f.φ '' twoSpheres.nodes = twoSpheres.nodes at h
    rw [← h]
    exact ⟨_, rfl, rfl⟩
  have hmem' : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) =
      s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hmem
  have hl := p1tdRestrL_spec f hp (pt 2)
  rcases Sym2.eq_iff.1 hmem' with e | e
  · rw [e.1] at hl; exact (Sum.inl_injective hl).symm
  · rw [e.1] at hl; exact absurd hl Sum.inr_ne_inl

end L

end Restr

/-! ## 4. Isomorphisms of the nodal domains at `D₁₂₃` -/

section Dom0

variable {l κ κ' : ℂ} {h : P1TripLam l κ} {h' : P1TripLam l κ'}
  (f : (p1TripDom0 l κ h).Iso (p1TripDom0 l κ' h'))

lemma p1td_f_marked (i : Fin 5) : f.φ (p1TripMarked l κ i) = p1TripMarked l κ' i := f.marked i

lemma p1td_f_neg : f.φ (Sum.inr (-pt 2)) = Sum.inr (-pt 2) := p1td_f_marked f 3

lemma p1td_f_e0 : f.φ (Sum.inl (pt 0)) = Sum.inl (pt 0) := p1td_f_marked f 0

/-- **The ghost part of an isomorphism of nodal domains** is an isomorphism of the ghosts. -/
def p1tdGhostOfIso : (p1TripGhost l κ h).Iso (p1TripGhost l κ' h') :=
  p1tdSphIso (p1tdRestrR f (p1td_f_neg f)) (p1tdRestrR_holo f (p1td_f_neg f)) fun i => by
    have key : ∀ {x y : S2}, f.φ (Sum.inr x) = Sum.inr y → p1tdRestrR f (p1td_f_neg f) x = y :=
      fun {x y} e => Sum.inr_injective ((p1tdRestrR_spec f (p1td_f_neg f) x).symm.trans e)
    fin_cases i
    · exact key (p1td_f_marked f 2)
    · exact key (p1td_f_marked f 3)
    · exact p1tdRestrR_pt2 f (p1td_f_neg f)
    · exact key (p1td_f_marked f 4)

/-- **Isomorphic nodal domains at `D₁₂₃` have the same coordinate `κ`, and the isomorphism is
the identity**: on the main sphere it fixes `e₀, e₁, e₂` (`eq_id_of_fix`), on the ghost it is
an isomorphism of the ghosts (`p1TripGhost_iso_eq`). -/
theorem p1TripDom0_iso_eq : κ = κ' ∧ ∀ x : S22, f.φ x = x := by
  obtain ⟨hk, hg⟩ := p1TripGhost_iso_eq (p1tdGhostOfIso f)
  refine ⟨hk, ?_⟩
  have hL : ∀ y : S2, p1tdRestrL f (p1td_f_e0 f) y = y := by
    have key : ∀ {x y : S2}, f.φ (Sum.inl x) = Sum.inl y → p1tdRestrL f (p1td_f_e0 f) x = y :=
      fun {x y} e => Sum.inl_injective ((p1tdRestrL_spec f (p1td_f_e0 f) x).symm.trans e)
    refine eq_id_of_fix (fun i => ?_) (p1tdRestrL_holo f (p1td_f_e0 f))
    fin_cases i
    · exact key (p1td_f_marked f 0)
    · exact key (p1td_f_marked f 1)
    · exact p1tdRestrL_pt2 f (p1td_f_e0 f)
  rintro (y | y)
  · exact (p1tdRestrL_spec f (p1td_f_e0 f) y).trans (congrArg Sum.inl (hL y))
  · exact (p1tdRestrR_spec f (p1td_f_neg f) y).trans (congrArg Sum.inr (hg y))

/-- Every automorphism of the nodal domain is the identity. -/
theorem p1TripDom0_iso_eq_refl (g : (p1TripDom0 l κ h).Iso (p1TripDom0 l κ h)) :
    g = NodalSurface.Iso.refl _ :=
  NodalSurface.Iso.ext fun x => (p1TripDom0_iso_eq g).2 x

/-- The nodal domain at `D₁₂₃` is stable (Definition 1.3). -/
theorem p1TripDom0_isStable : (p1TripDom0 l κ h).IsStable :=
  have : Subsingleton ((p1TripDom0 l κ h).Iso (p1TripDom0 l κ h)) :=
    ⟨fun f g => (p1TripDom0_iso_eq_refl f).trans (p1TripDom0_iso_eq_refl g).symm⟩
  Finite.of_subsingleton

end Dom0

/-! ## 5. Isomorphisms of the sphere models, normalized -/

section Norm

variable {n : ℕ}

/-- `Φ_a(z i)`: the marked points of `S_a` in the glued coordinate, before the normalization
`M_{c(a)}`. -/
def p1tdQ (a : ℂ) (z : Fin n → S22) (hc : ∀ i, P1nmInCore (z i)) : Fin n → S2 :=
  fun i => nodeSa_Phi a (Sum.inl ⟨z i, hc i⟩)

variable {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}
  {z z' : Fin n → S22} {hz : Injective z} {hz' : Injective z'}
  {hc : ∀ i, P1nmInCore (z i)} {hc' : ∀ i, P1nmInCore (z' i)}

lemma p1tdQ_mark (i : Fin n) :
    nodeSaMarkM a z hc i = nodeSa_mob (nodeSa_c a) (p1tdQ a z hc i) := rfl

lemma p1tdQ_injective (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hz : Injective z) :
    Injective (p1tdQ a z hc) := fun _ _ e =>
  nodeSaMarkM_injective (hc := hc) ha0 ha hz (congrArg (nodeSa_mob (nodeSa_c a)) e)

lemma p1td_mob_comp_injective {d : ℂ} (hd1 : d ≠ 1) (hdI : d ≠ Complex.I) {q : Fin n → S2}
    (hq : Injective q) : Injective (nodeSa_mob d ∘ q) :=
  (nodeSa_mob_bijective hd1 hdI).1.comp hq

/-- **The normalization of the sphere model by `M_d ∘ M_{c(a)}⁻¹`.** -/
def p1tdNormIso (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hz : Injective z) (hc : ∀ i, P1nmInCore (z i))
    {d : ℂ} (hd1 : d ≠ 1) (hdI : d ≠ Complex.I) :
    (nodeSaSurfM a ha0 ha z hz hc).Iso
      (p1nmSph (nodeSa_mob d ∘ p1tdQ a z hc)
        (p1td_mob_comp_injective hd1 hdI (p1tdQ_injective ha0 ha hz))) :=
  (p1tdSphIso (hu := p1tdQ_injective ha0 ha hz)
      (hv := nodeSaMarkM_injective ha0 ha hz)
      (nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha))
      (nodeSaMfd_mobC_holo _ _)
      (fun _ => nodeSaMfd_mobC_apply _ _ _)).symm.trans
    (p1tdSphIso (nodeSaMfd_mobC hd1 hdI) (nodeSaMfd_mobC_holo _ _)
      (fun _ => nodeSaMfd_mobC_apply _ _ _))

lemma p1tdNormIso_φ {d : ℂ} (hd1 : d ≠ 1) (hdI : d ≠ Complex.I) (x : S2) :
    @Eq S2 ((p1tdNormIso ha0 ha hz hc hd1 hdI).φ x)
      (nodeSa_mob d ((nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)).symm x)) :=
  nodeSaMfd_mobC_apply hd1 hdI _

/-- If the conjugate `F' ∘ f ∘ F⁻¹` is the identity, then `F' ∘ f = F`. -/
lemma p1td_conj_id {X Y : NodalSurface n} {v v' : Fin n → S2} {hv : Injective v}
    {hv' : Injective v'} (F : X.Iso (p1nmSph v hv)) (F' : Y.Iso (p1nmSph v' hv'))
    (f : X.Iso Y) (hG : ∀ y : S2, (F.symm.trans (f.trans F')).φ y = y) (x : X.S) :
    @Eq S2 (F'.φ (f.φ x)) (F.φ x) := by
  have e := hG (F.φ x)
  change F'.φ (f.φ (F.symm.φ (F.φ x))) = F.φ x at e
  rwa [NodalSurface.Iso.symm_apply_apply] at e

/-- **An isomorphism of sphere models, normalized on both sides so that three marked points go
to `e₀, -e₂, e₂`, is the identity**: the normalized markings agree, and `f` is conjugate to the
identity. -/
theorem p1td_iso_norm (f : (nodeSaSurfM a ha0 ha z hz hc).Iso (nodeSaSurfM a' ha0' ha' z' hz' hc'))
    {d d' : ℂ} (hd1 : d ≠ 1) (hdI : d ≠ Complex.I) (hd1' : d' ≠ 1) (hdI' : d' ≠ Complex.I)
    {i₀ i₁ i₂ : Fin n} (hk : P1nmCore (nodeSa_mob d ∘ p1tdQ a z hc) i₀ i₁ i₂)
    (hk' : P1nmCore (nodeSa_mob d' ∘ p1tdQ a' z' hc') i₀ i₁ i₂) :
    nodeSa_mob d ∘ p1tdQ a z hc = nodeSa_mob d' ∘ p1tdQ a' z' hc' ∧
      ∀ x : S2, nodeSa_mob d'
        ((nodeSaMfd_mobC (nodeSa_c_ne_one ha0' ha') (nodeSa_c_ne_I ha0' ha')).symm (f.φ x)) =
        nodeSa_mob d ((nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)).symm x) := by
  obtain ⟨hG, hv⟩ := p1nmSph_iso_eq_id
    ((p1tdNormIso ha0 ha hz hc hd1 hdI).symm.trans
      (f.trans (p1tdNormIso ha0' ha' hz' hc' hd1' hdI'))) hk hk'
  refine ⟨hv, fun x => ?_⟩
  exact (p1tdNormIso_φ (ha0 := ha0') (ha := ha') (hz := hz') (hc := hc') hd1' hdI'
    (f.φ x)).symm.trans ((p1td_conj_id _ _ f hG x).trans (p1tdNormIso_φ hd1 hdI x))

end Norm

/-! ## 6. Isomorphisms of the glued domains at `D₁₂₃` -/

section Sa

variable {a l κ : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ)
include ha0 ha h

lemma p1td_d_lt : ‖nodeSa_c a / l‖ < 1 := p1tco_norm_div_lt_one (p1tco_norm_c_lt ha0 ha) h.2.2.1

/-- **The normalized marking of `p1TripDomSa a λ κ`**: `M_{c/λ}` sends the glued-coordinate
points `1, i, c/λ, 0, c/(λκ)` to `e₀, -e₂, e₂, χ⁻¹(M_{c/λ}(0)), χ⁻¹(M_{c/λ}(c/(λκ)))`. -/
theorem p1td_norm_marked :
    nodeSa_mob (nodeSa_c a / l) ∘ p1tdQ a (p1TripMarked l κ) (p1TripMarked_core h) =
      ![pt 0, -pt 2, pt 2, nodeU_chart.symm (p1tco_coord l (nodeSa_c a) κ).1,
        nodeU_chart.symm (p1tco_coord l (nodeSa_c a) κ).2] := by
  have hd := p1td_d_lt ha0 ha h
  have hd1 := p1tco_ne_one hd
  have hdI := p1tco_ne_I hd
  have hl := p1tco_lam_ne_zero h
  funext i
  fin_cases i
  · change nodeSa_mob (nodeSa_c a / l) (pt 0) = pt 0
    rw [← nodeSa_chi_symm_one, p1td_mob_chi (by
      intro e; have := congrArg Complex.im e; simp at this), nodeSa_M_one hd1]
  · exact nodeSa_mob_pt1
  · change nodeSa_mob (nodeSa_c a / l)
      (nodeU_chart.symm (nodeSa_c a * sig (nodeU_chart.symm l))) = pt 2
    rw [sdlJ_sig_chi_symm hl, ← div_eq_mul_inv, p1td_mob_chi hdI, nodeSa_M_self hd1,
      nodeSa_chi_symm_zero]
  · change nodeSa_mob (nodeSa_c a / l) (nodeU_chart.symm (nodeSa_c a * sig (-pt 2))) = _
    rw [nodeSa_sig_neg_pt2, mul_zero, nodeSa_chi_symm_zero, p1td_mob_pt2]
    rfl
  · change nodeSa_mob (nodeSa_c a / l)
      (nodeU_chart.symm (nodeSa_c a * sig (nodeU_chart.symm (l * κ)))) = _
    rw [sdlJ_sig_chi_symm (mul_ne_zero hl h.1), ← div_eq_mul_inv,
      p1td_mob_chi (p1td_div_ne_I (p1tco_norm_c_lt ha0 ha) h.2.2.2)]
    rfl

theorem p1td_norm_core :
    P1nmCore (nodeSa_mob (nodeSa_c a / l) ∘ p1tdQ a (p1TripMarked l κ) (p1TripMarked_core h))
      0 1 2 := by
  rw [p1td_norm_marked ha0 ha h]
  exact ⟨rfl, rfl, rfl⟩

omit ha0 ha h

/-- **Isomorphic glued domains at `D₁₂₃` have the same gluing parameter and the same
coordinate**, and the isomorphism is the identity of `S²` (Definition 2.12, third condition, and
Proposition 3.12 for these domains): after the normalization `M_{c/λ} ∘ M_c⁻¹` the isomorphism
fixes `e₀, -e₂, e₂`, so it is the identity, and the remaining two points give
`p1tco_coord λ (c(a)) κ = p1tco_coord λ (c(a')) κ'` (`p1tco_coord_a_inj`). -/
theorem p1TripDomSa_iso_eq {a a' l κ κ' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0}
    {ha' : ‖a'‖ < 1 / 2} {h : P1TripLam l κ} {h' : P1TripLam l κ'}
    (f : (p1TripDomSa a l κ ha0 ha h).Iso (p1TripDomSa a' l κ' ha0' ha' h')) :
    a = a' ∧ κ = κ' ∧ ∀ x : S2, f.φ x = x := by
  have hd := p1td_d_lt ha0 ha h
  have hd' := p1td_d_lt ha0' ha' h'
  obtain ⟨hv, hx⟩ := p1td_iso_norm f (p1tco_ne_one hd) (p1tco_ne_I hd) (p1tco_ne_one hd')
    (p1tco_ne_I hd') (p1td_norm_core ha0 ha h) (p1td_norm_core ha0' ha' h')
  rw [p1td_norm_marked ha0 ha h, p1td_norm_marked ha0' ha' h'] at hv
  have e3 := nodeU_chart_symm_injective (congrFun hv 3)
  have e4 := nodeU_chart_symm_injective (congrFun hv 4)
  obtain ⟨haa, hkk⟩ := p1tco_coord_a_inj ha0 ha ha0' ha' h h' (Prod.ext e3 e4)
  subst haa hkk
  refine ⟨rfl, rfl, fun x => ?_⟩
  have e := hx x
  exact (nodeSaMfd_mobC _ _).symm.injective
    ((nodeSa_mob_bijective (p1tco_ne_one hd) (p1tco_ne_I hd)).1 e)

/-- Every automorphism of the glued domain is the identity. -/
theorem p1TripDomSa_iso_eq_refl {a l κ : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {h : P1TripLam l κ} (g : (p1TripDomSa a l κ ha0 ha h).Iso (p1TripDomSa a l κ ha0 ha h)) :
    g = NodalSurface.Iso.refl _ :=
  NodalSurface.Iso.ext fun x => (p1TripDomSa_iso_eq g).2.2 x

/-- The glued domain at `D₁₂₃` is stable (Definition 1.3). -/
theorem p1TripDomSa_isStable {a l κ : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {h : P1TripLam l κ} : (p1TripDomSa a l κ ha0 ha h).IsStable :=
  have : Subsingleton ((p1TripDomSa a l κ ha0 ha h).Iso (p1TripDomSa a l κ ha0 ha h)) :=
    ⟨fun f g => (p1TripDomSa_iso_eq_refl f).trans (p1TripDomSa_iso_eq_refl g).symm⟩
  Finite.of_subsingleton

/-- The nodal domain and a glued domain are not isomorphic: only the first has a nodal pair. -/
theorem p1TripDom0_not_iso_Sa {a l κ κ' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {h : P1TripLam l κ} {h' : P1TripLam l κ'}
    (f : (p1TripDom0 l κ h).Iso (p1TripDomSa a l κ' ha0 ha h')) : False := by
  have e := f.nodes
  have h2 : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ (p1TripDom0 l κ h).nodes := rfl
  rw [p1TripDomSa_nodes] at e
  exact Set.notMem_empty _ (e ▸ Set.mem_image_of_mem _ h2)

end Sa

/-! ## 7. Witnesses -/

/-- At `λ = 1`, `κ = -1`: the ghost is `S(-1)`, and the glued domains at `a = 1/4` have only the
identity as automorphism. -/
theorem p1td_witness_negOne :
    Nonempty ((nodeDef212_sph (-1) p1tco_lam_one_neg_one.1 p1tco_lam_one_neg_one.2.1).Iso
      (p1TripGhost 1 (-1) p1tco_lam_one_neg_one)) ∧
    (∀ g : p1TripDomSa_negOne.Iso p1TripDomSa_negOne, g = NodalSurface.Iso.refl _) ∧
    (∀ g : p1TripDom0_negOne.Iso p1TripDom0_negOne, g = NodalSurface.Iso.refl _) :=
  ⟨⟨p1TripGhostIso _⟩, p1TripDomSa_iso_eq_refl, p1TripDom0_iso_eq_refl⟩

/-- At `λ = 1/κ₀`, `κ = κ₀`, `0 < |κ₀| < 1`: the same. -/
theorem p1td_witness_inv {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : ‖κ₀‖ < 1) :
    Nonempty ((nodeDef212_sph κ₀ h0 (p1tco_lam_inv h0 h1).2.1).Iso
      (p1TripGhost κ₀⁻¹ κ₀ (p1tco_lam_inv h0 h1))) ∧
    (∀ g : (p1TripDomSa_inv h0 h1).Iso (p1TripDomSa_inv h0 h1), g = NodalSurface.Iso.refl _) ∧
    (∀ g : (p1TripDom0_inv h0 h1).Iso (p1TripDom0_inv h0 h1), g = NodalSurface.Iso.refl _) :=
  ⟨⟨p1TripGhostIso _⟩, p1TripDomSa_iso_eq_refl, p1TripDom0_iso_eq_refl⟩

end GWMemoir
