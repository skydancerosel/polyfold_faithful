import GWMemoir.P1BunT34

/-!
# The fibre map of a node chart for a general normalization of the glued sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Lemma 3.17 (pp. 72–74) and §4 (the bundle `W` over the charts, pp. 101–121).

The fibre map of `GWMemoir.P1BunT20` reads the glued sphere of a chart with one node on the smooth
chart through the Möbius map `Θ_a = p1nsTh s a`, which depends on the marked points of the stratum.
At the stratum `D₁₂₃` the Möbius map depends on the modulus of the ghost as well.  Here `Θ` is any
holomorphic diffeomorphism of `S²` with `N ∘ G ∘ Θ = ex(ξ)`.

* `P1BvtBase a Θ η N ξ`: the base data; `p1bvtNL`, `p1bvtNLi`: `L = Γ⁻¹ dN` and its inverse;
* **`p1bvtNA`**, **`p1bvtNB`**: `F ↦ L · Θ^*(H F)` and `ϖ ↦ H'((Θ⁻¹)^*(L⁻¹ ϖ))`, with
  **`p1bvt_NAB`**: `NA (NB ϖ) = ϖ` and **`p1bvt_NBA`**: `NB (NA F) = F - U Θ_a (Q F)`;
* **`p1bvtNA_sec`**: `NA` carries the section of the node chart to `Γ⁻¹ ∂̄(ex ξ)`;
* `p1bvtHat`, `p1bvtSpl`: the hat gluing and the splitting read through `Θ`; both preserve
  anti-linearity (`p1bvtHat_anti`, `p1bvtSpl_anti`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The base data -/

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- **The base data**: `0 < |a| < 1/2`, the transports are invertible, `Θ` is holomorphic, and
`N ∘ G ∘ Θ = ex(ξ)` for the glued map `G` of `exp_{u₀}(η)`. -/
structure P1BvtBase (a : ℂ) (Θ : S2D) (η : Section E2 twoSpheres) (N : HolAutS2)
    (ξ : Section E2 sphere3) : Prop where
  ha : a ∈ t4kΛ
  hU : ∀ z : S2, IsUnit (p1bu1M η z)
  hS : ∀ y : S2, IsUnit (ncM_localAddition.transport jStd (ncMU y) (ξ y))
  hol : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y).comp (jStdMap y) =
    (jStdMap (Θ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y)
  hex : ∀ y : S2, N.φ (p1bu1G a η (Θ y)) = ncM_localAddition.ex ⟨ncMU y, ξ y⟩

/-- The base data of `GWMemoir.P1BunT20` are the case `Θ = Θ_a`. -/
theorem P1Bu1Base.toT {a : ℂ} {s : Fin 3} {η : Section E2 twoSpheres} {N : HolAutS2}
    {ξ : Section E2 sphere3} (H : P1Bu1Base a s η N ξ) : P1BvtBase a (p1nsTh s a) η N ξ :=
  ⟨H.ha, H.hU, H.hS, p1bu1_holo_Th s a, H.hex⟩

section Maps

variable {a : ℂ} {Θ : S2D} {η : Section E2 twoSpheres} {N : HolAutS2} {ξ : Section E2 sphere3}

/-- `L(y) = Γ(ex(y, ξ y), y)⁻¹ dN(G(Θ_a y))`. -/
def p1bvtNL (a : ℂ) (Θ : S2D) (η : Section E2 twoSpheres) (N : HolAutS2)
    (ξ : Section E2 sphere3) (y : S2) : E2 →L[ℝ] E2 :=
  (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))).comp
    (N.d (p1bu1G a η (Θ y)))

/-- `L(y)⁻¹ = dN⁻¹ Γ(ex(y, ξ y), y)`. -/
def p1bvtNLi (a : ℂ) (Θ : S2D) (η : Section E2 twoSpheres) (N : HolAutS2)
    (ξ : Section E2 sphere3) (y : S2) : E2 →L[ℝ] E2 :=
  (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ (p1bu1G a η (Θ y)))).comp
    (ncM_localAddition.transport jStd (ncMU y) (ξ y))

lemma p1bvtNL_Li (H : P1BvtBase a Θ η N ξ) (y : S2) :
    (p1bvtNL a Θ η N ξ y).comp (p1bvtNLi a Θ η N ξ y) = ContinuousLinearMap.id ℝ E2 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := Ring.inverse_mul_cancel _ (H.hS y)
  change Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
    (N.d (p1bu1G a η (Θ y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ
      (N.φ (p1bu1G a η (Θ y))) (ncM_localAddition.transport jStd (ncMU y) (ξ y) v))) = v
  refine (congrArg _ (p1bu1_d_dψ N _ _)).trans ?_
  exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h1

lemma p1bvtNLi_L (H : P1BvtBase a Θ η N ξ) (y : S2) :
    (p1bvtNLi a Θ η N ξ y).comp (p1bvtNL a Θ η N ξ y) = ContinuousLinearMap.id ℝ E2 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := Ring.mul_inverse_cancel _ (H.hS y)
  have h2 : ncM_localAddition.transport jStd (ncMU y) (ξ y)
      (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
        (N.d (p1bu1G a η (Θ y)) v)) = N.d (p1bu1G a η (Θ y)) v :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (N.d (p1bu1G a η (Θ y)) v)) h1
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ (p1bu1G a η (Θ y)))
    (ncM_localAddition.transport jStd (ncMU y) (ξ y)
      (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
        (N.d (p1bu1G a η (Θ y)) v))) = v
  rw [h2]
  exact N.dψ_d _ v

/-- `L` intertwines `jStd` along `G ∘ Θ_a` and along the identity. -/
lemma p1bvtNL_J (H : P1BvtBase a Θ η N ξ) (y : S2) :
    (p1bvtNL a Θ η N ξ y).comp (jStd.J (p1bu1G a η (Θ y))) =
      (jStd.J (ncMU y)).comp (p1bvtNL a Θ η N ξ y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
      (N.d (p1bu1G a η (Θ y)) (jStdMap (p1bu1G a η (Θ y)) v)) =
    jStd.J (ncMU y) (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
      (N.d (p1bu1G a η (Θ y)) v))
  rw [p1bta_inv_comm jStd ξ y (H.hS y), ← H.hex y]
  congr 1
  exact (N.holo _ v).symm

/-! ## 2. The fibre maps -/

/-- **The fibre map** `F ↦ L · Θ^*(H F)`, on forms. -/
def p1bvtNA (H : P1BvtBase a Θ η N ξ) (F : Form E2 twoSpheres) : Form E2 sphere3 :=
  p1bu1Mz (p1bvtNL a Θ η N ξ) (zwPull Θ ((p1bu1TrN H.ha η H.hU).H F))

/-- **The inverse fibre map** `ϖ ↦ H'((Θ⁻¹)^*(L⁻¹ ϖ))`, on forms. -/
def p1bvtNB (H : P1BvtBase a Θ η N ξ) (ϖ : Form E2 sphere3) : Form E2 twoSpheres :=
  (p1bu1TrN H.ha η H.hU).B (zwPull Θ.symm (p1bu1Mz (p1bvtNLi a Θ η N ξ) ϖ))

/-- **`NA (NB ϖ) = ϖ`.** -/
theorem p1bvt_NAB (H : P1BvtBase a Θ η N ξ) (ϖ : Form E2 sphere3) :
    p1bvtNA H (p1bvtNB H ϖ) = ϖ := by
  have e : zwPull Θ (zwPull Θ.symm (p1bu1Mz (p1bvtNLi a Θ η N ξ) ϖ)) =
      p1bu1Mz (p1bvtNLi a Θ η N ξ) ϖ := p1bu1_pull_pull_symm Θ _
  rw [p1bvtNA, p1bvtNB, P1Bu1Tr.HB _ H.ha, e]
  refine funext fun y : S2 => ?_
  change (p1bvtNL a Θ η N ξ y).comp ((p1bvtNLi a Θ η N ξ y).comp (ϖ y)) = _
  rw [← ContinuousLinearMap.comp_assoc, p1bvtNL_Li H, ContinuousLinearMap.id_comp]

/-- **`NB (NA F) = F - U Θ_a (Q F)`.** -/
theorem p1bvt_NBA (H : P1BvtBase a Θ η N ξ) (F : Form E2 twoSpheres) :
    p1bvtNB H (p1bvtNA H F) =
      F - (p1bu1TrN H.ha η H.hU).U (zyTheta a ((p1bu1TrN H.ha η H.hU).Q F)) := by
  have e : p1bu1Mz (p1bvtNLi a Θ η N ξ) (p1bvtNA H F) =
      zwPull Θ ((p1bu1TrN H.ha η H.hU).H F) := by
    refine funext fun y : S2 => ?_
    change (p1bvtNLi a Θ η N ξ y).comp ((p1bvtNL a Θ η N ξ y).comp
      (zwPull Θ ((p1bu1TrN H.ha η H.hU).H F) y)) = _
    rw [← ContinuousLinearMap.comp_assoc, p1bvtNLi_L H, ContinuousLinearMap.id_comp]
  have e' : zwPull Θ.symm (zwPull Θ ((p1bu1TrN H.ha η H.hU).H F)) =
      (p1bu1TrN H.ha η H.hU).H F := p1bu1_pull_symm_pull Θ _
  rw [p1bvtNB, e, e', P1Bu1Tr.BH _ H.ha]

/-- **The section is transported to the section**: `NA F = Γ⁻¹ ∂̄(ex ξ)`. -/
theorem p1bvtNA_sec (H : P1BvtBase a Θ η N ξ)
    (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    {F : Form E2 twoSpheres} (hF : P1Bu1Sec H.ha H.hU F) :
    p1bvtNA H F = s2Fu jStd ncMU ξ := by
  refine funext fun y : S2 => ?_
  have e : (fun x : S2 => ncM_localAddition.ex ⟨ncMU x, ξ x⟩) =
      N.φ ∘ (p1bu1G a η ∘ Θ) := funext fun x => (H.hex x).symm
  have h1 : sphere3.dbar jStd (p1bu1G a η ∘ Θ) y =
      (sphere3.dbar jStd (p1bu1G a η) (Θ y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Θ) y) :=
    nb_dbar_comp_holo (Θ) H.hol rfl (hG _)
  have h2 : sphere3.dbar jStd (fun x : S2 => ncM_localAddition.ex ⟨ncMU x, ξ x⟩) y =
      (N.d (p1bu1G a η (Θ y))).comp
        ((sphere3.dbar jStd (p1bu1G a η) (Θ y)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Θ) y)) := by
    rw [e, ← h1]
    exact p1nc_dbar_aut (X := sphere3) N _ y
  change (p1bvtNL a Θ η N ξ y).comp (((p1bu1TrN H.ha η H.hU).H F (Θ y)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Θ) y)) =
    (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))).comp
      (sphere3.dbar jStd (fun x : S2 => ncM_localAddition.ex ⟨ncMU x, ξ x⟩) y)
  rw [h2, p1bu1_H_dbar H.ha H.hU hG hF]
  rfl

end Maps

/-! ## 3. The hat gluing and the splitting through `Θ` -/

section Hat

variable {a : ℂ} {Θ : S2D}

/-- **The hat gluing `⊕̂_a ν` read through `Θ`.** -/
def p1bvtHat (a : ℂ) (Θ : S2D) (ν : Form E2 twoSpheres) : Form E2 sphere3 :=
  zwPull Θ (p1bu1Glu a ν)

/-- **The splitting of a form read through `Θ`.** -/
def p1bvtSpl (a : ℂ) (Θ : S2D) (φ : Form E2 sphere3) : Form E2 twoSpheres :=
  p1bu1Cut a (zwPull Θ.symm φ)

/-- The pull-back along a holomorphic map of a form anti-linear along a constant. -/
lemma p1bvt_pull_anti {N : S2D} (hN : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y).comp (jStdMap y) =
    (jStdMap (N y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y)) {φ : Form E2 sphere3}
    (h : IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) φ) :
    IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) (zwPull N φ) := fun _ _ =>
  zy_anti_pull p1bvJ0 (0 : E2) N hN (h _ fun p hp => absurd hp (Set.notMem_empty p))

theorem p1bvtHat_anti (ha : a ∈ t4kΛ) (hΘ : ∀ y : S2,
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y).comp (jStdMap y) =
      (jStdMap (Θ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y)) {ν : Form E2 twoSpheres}
    (hν : IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν) :
    IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) (p1bvtHat a Θ ν) := by
  have h := p1bu1Hat_isAntiOff (s := 0) (c0' := (0 : E2)) _ ha hν
  have h2 := p1bvt_pull_anti (N := (p1nsTh 0 a).symm)
    (zr_holo_symm (X := sphere3) (N := p1nsTh 0 a) (p1bu1_holo_Th 0 a)) h
  rw [p1bu1Hat_eq_glu] at h2
  have e : zwPull (p1nsTh 0 a).symm (zwPull (p1nsTh 0 a) (p1bu1Glu a ν)) = p1bu1Glu a ν :=
    p1bu1_pull_symm_pull (p1nsTh 0 a) _
  rw [e] at h2
  exact p1bvt_pull_anti hΘ h2

theorem p1bvtSpl_anti (hΘ : ∀ y : S2,
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y).comp (jStdMap y) =
      (jStdMap (Θ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y)) {φ : Form E2 sphere3}
    (hφ : IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) φ) :
    IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) (p1bvtSpl a Θ φ) := by
  have h1 := p1bvt_pull_anti (N := Θ.symm) (zr_holo_symm (X := sphere3) (N := Θ) hΘ) hφ
  have h2 := p1bvt_pull_anti (N := p1nsTh 0 a) (p1bu1_holo_Th 0 a) h1
  have h3 := p1bu1Spl_isAntiOff (s := 0) (a := a) (c0 := (0 : E2)) _ h2
  rw [p1bu1Spl_eq_cut] at h3
  have e : zwPull (p1nseThi 0 a) (zwPull (p1nsTh 0 a) (zwPull Θ.symm φ)) = zwPull Θ.symm φ :=
    p1bu1_pull_symm_pull (p1nsTh 0 a) _
  rw [e] at h3
  exact h3

end Hat

end GWMemoir
