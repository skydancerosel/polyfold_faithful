import GWMemoir.P1BunT42
import GWMemoir.P1BunZ13

/-!
# The fibre maps of the charts `T_j` are the pull-back of forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15) and
§4 (pp. 101–121): the fibre maps `NA`, `NB` of `GWMemoir.P1BunT37` for a general normalization `Θ`,
read on the forms along the stable maps (`GWMemoir.P1BunZ12`, `GWMemoir.P1BunZ13`), are the
pull-back along `M_a ∘ Θ`; for `Θ = Θ_T` this is `M_{W_T(a, κ)}`, the inverse of the isomorphism
from the object of `T_j` to the one of the smooth chart.

* `p1bvtMh a Θ = M_a ∘ Θ`; **`p1bvt_geo_core`**: `NB (𝓛⁻¹ M^* ζ) = B (M_a^* ((dM_c)⁻¹ ζ))`,
  `p1bvt_geo_anti`, `p1bvt_geo_pull`, **`p1bvt_geo_out`**;
* `p1bv_iso_T`, `p1bv_pull_T`: the isomorphism is `M⁻¹`;
* **`p1bv_geo_T_out`**, **`p1bv_geo_T_into`**: the ambient fibre maps of `T_j` are the pull-back
  of forms, in both directions, for the realisations `p1bz13T`, `p1bz10Sm`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The pull-back along `M_a ∘ Θ` -/

/-- `M = M_a ∘ Θ`. -/
def p1bvtMh (a : ℂ) (Θ : S2D) : S2D := Θ.trans (t4kM a)

/-- `M_a ∘ Θ` is holomorphic when `Θ` is. -/
lemma p1bvtMh_holo {a : ℂ} {Θ : S2D} (h : ∀ y : S2,
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y).comp (jStdMap y) =
      (jStdMap (Θ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y)) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y).comp (jStdMap y) =
      (jStdMap (p1bvtMh a Θ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y) :=
  p1bv_holo_trans h (p1bu1_holo_M a) y

section Core

variable {a : ℂ} {Θ : S2D} {η : Section E2 twoSpheres} {c p : p1Conf3}
  {ξ : Section E2 sphere3} (H : P1BvtBase a Θ η (p1bu1Aut c p) ξ)

include H

/-- `M_p(ex_id ξ (y)) = u(M y)`. -/
lemma p1bvt_geo_u (y : S2) : p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩) =
    p1bz12U a η (p1MobAut c) (p1bvtMh a Θ y) := by
  rw [← H.hex y]
  change p1Mob p (p1MobInv p (p1Mob c (p1bu1G a η (Θ y)))) =
    p1Mob c (p1bu1G a η ((t4kM a).symm (t4kM a (Θ y))))
  rw [p1Mob_p1MobInv, (t4kM a).symm_apply_apply]

/-- `L⁻¹(y) 𝓛(y)⁻¹ = (dM_c)⁻¹` at `u(M y)`. -/
lemma p1bvt_geo_L {y : S2} {Ki : E2 →L[ℝ] E2}
    (hK : (p1bvLS p ξ y).comp Ki = ContinuousLinearMap.id ℝ E2) :
    (p1bvtNLi a Θ η (p1bu1Aut c p) ξ y).comp Ki =
      p1bz12Di η (p1MobAut c) a (p1bvtMh a Θ y) := by
  set q : S2 := ncM_localAddition.ex ⟨ncMU y, ξ y⟩ with hq
  have hψ : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1Aut c p).ψ q =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ (p1Mob p q)).comp ((p1MobAut p).d q) :=
    mfderiv_comp (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) q
      (((p1MobAut c).smooth_ψ _).mdifferentiableAt (by simp))
      (((p1MobAut p).smooth_φ _).mdifferentiableAt (by simp))
  have e1 : p1bvtNLi a Θ η (p1bu1Aut c p) ξ y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ (p1Mob p q)).comp (p1bvLS p ξ y) := by
    have h : (p1bu1Aut c p).φ (p1bu1G a η (Θ y)) = q := H.hex y
    rw [p1bvtNLi, h, hψ]
    exact ContinuousLinearMap.comp_assoc _ _ _
  have e2 : (p1bvtNLi a Θ η (p1bu1Aut c p) ξ y).comp Ki =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ (p1Mob p q) : E2 →L[ℝ] E2) :=
    ContinuousLinearMap.ext fun v => (congrArg (fun T : E2 →L[ℝ] E2 => T (Ki v)) e1).trans
      (congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ (p1Mob p q) : E2 →L[ℝ] E2)
        (congrArg (fun T : E2 →L[ℝ] E2 => T v) hK))
  rw [e2]
  let dψ : S2 → (E2 →L[ℝ] E2) := fun r => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ r
  exact congrArg dψ (p1bvt_geo_u H y)

/-- **`NB (𝓛⁻¹ M^* ζ) = B (M_a^* ((dM_c)⁻¹ ζ))`.** -/
theorem p1bvt_geo_core {Ki : S2 → E2 →L[ℝ] E2}
    (hK : ∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2) (ζ : Form E2 sphere3) :
    p1bvtNB H (p1bu1Mz Ki (zwPull (p1bvtMh a Θ) ζ)) =
      (p1bu1TrN H.ha η H.hU).B (p1bz12Pl η (p1MobAut c) a ζ) := by
  have e1 : p1bu1Mz (p1bvtNLi a Θ η (p1bu1Aut c p) ξ)
      (p1bu1Mz Ki (zwPull (p1bvtMh a Θ) ζ)) =
      zwPull (p1bvtMh a Θ) (p1bu1Mz (p1bz12Di η (p1MobAut c) a) ζ) := by
    refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
    exact congrArg (fun T : E2 →L[ℝ] E2 => T (ζ (p1bvtMh a Θ y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y v))) (p1bvt_geo_L H (hK y))
  change (p1bu1TrN H.ha η H.hU).B (zwPull Θ.symm (p1bu1Mz (p1bvtNLi a Θ η (p1bu1Aut c p) ξ) _)) = _
  rw [e1, p1bz12Pl, p1bvtMh, zwPull_trans]
  exact congrArg (p1bu1TrN H.ha η H.hU).B (p1bu1_pull_symm_pull Θ _)

/-- `M^* ζ` is anti-linear along `M_p ∘ ex_id(ξ)` for `ζ` anti-linear along `u`. -/
theorem p1bvt_geo_pull {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η (p1MobAut c) y) y) (y : S2) :
    zwPull (p1bvtMh a Θ) ζ y ∈ sphere3.antiLinearForms jStd
      (p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)) y := by
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have hM : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y : E2 →L[ℝ] E2) (jStdMap y v) =
      jStdMap (p1bvtMh a Θ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y v) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bvtMh_holo H.hol y)
  have h3 : jStd.J (p1bz12U a η (p1MobAut c) (p1bvtMh a Θ y)) (ζ (p1bvtMh a Θ y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y v)) = -(ζ (p1bvtMh a Θ y)
        (jStdMap (p1bvtMh a Θ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y v))) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y v))
      (hz (p1bvtMh a Θ y))
  rw [p1bvt_geo_u H y]
  change jStd.J _ (ζ (p1bvtMh a Θ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y v)) =
    -(ζ (p1bvtMh a Θ y)
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y : E2 →L[ℝ] E2) (jStdMap y v)))
  rw [hM, h3]

/-- `𝓛⁻¹ M^* ζ` is anti-linear along the identity for `ζ` anti-linear along `u`. -/
theorem p1bvt_geo_anti {Ki : S2 → E2 →L[ℝ] E2}
    (hK : ∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2)
    (hK' : ∀ y, (Ki y).comp (p1bvLS p ξ y) = ContinuousLinearMap.id ℝ E2)
    {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η (p1MobAut c) y) y) :
    IsAntiOff jStd sphere3 ncMU (p1bu1Mz Ki (zwPull (p1bvtMh a Θ) ζ)) := by
  intro y _
  change S2 at y
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have hLJ : ∀ w, p1bvLS p ξ y (jStd.J y w) =
      jStd.J (p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)) (p1bvLS p ξ y w) := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w)
      (p1bz10_tr_J (p1MobAut p) ncM_localAddition (ncMU y) (ξ y))
  have h1 : ∀ w, p1bvLS p ξ y (Ki y w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (hK y)
  have h2 : ∀ w, Ki y (p1bvLS p ξ y w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (hK' y)
  have hKJ : ∀ w, jStd.J y (Ki y w) =
      Ki y (jStd.J (p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)) w) := fun w => by
    rw [← h2 (jStd.J y (Ki y w)), hLJ, h1]
  set w : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y v
  have hM : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y : E2 →L[ℝ] E2) (jStdMap y v) =
      jStdMap (p1bvtMh a Θ y) w := congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1bvtMh_holo H.hol y)
  have h3 : jStd.J (p1bz12U a η (p1MobAut c) (p1bvtMh a Θ y)) (ζ (p1bvtMh a Θ y) w) =
      -(ζ (p1bvtMh a Θ y) (jStdMap (p1bvtMh a Θ y) w)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (hz (p1bvtMh a Θ y))
  change jStd.J y (Ki y (ζ (p1bvtMh a Θ y) w)) = -(Ki y (ζ (p1bvtMh a Θ y)
    ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvtMh a Θ) y : E2 →L[ℝ] E2) (jStdMap y v))))
  rw [hKJ, hM, p1bvt_geo_u H y, h3, map_neg]

/-- **The pull-back in the direction of `NA`.** -/
theorem p1bvt_geo_out {Ki : S2 → E2 →L[ℝ] E2}
    (hK : ∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2)
    (hK' : ∀ y, (Ki y).comp (p1bvLS p ξ y) = ContinuousLinearMap.id ℝ E2)
    {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η (p1MobAut c) y) y) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold
      ((p1bu1TrN H.ha η H.hU).B (p1bz12Pl η (p1MobAut c) a ζ) : Form E2 sphTree2.X) ∧
    p1bvtNA H ((p1bu1TrN H.ha η H.hU).B (p1bz12Pl η (p1MobAut c) a ζ)) =
      p1bu1Mz Ki (zwPull (p1bvtMh a Θ) ζ) := by
  rw [← p1bvt_geo_core H hK ζ]
  exact ⟨p1bvtNB_anti (π := (⟨fun _ => a, fun _ => Θ, fun _ => p1bu1Aut c p⟩ : P1BvtPar 0))
    (l := 0) H
    (p1bvt_geo_anti H hK hK' hz), p1bvt_NAB H _⟩

end Core

/-! ## 2. Realisations on the objects with five marked points -/

section Cast

variable {L : Type 1} {g₀ : L} {J : L → L}

section ObjSa

variable {a l κ : ℂ} (h : P1TripLam l κ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ) {U : S2 → S2}
  (hr : P1NRegSa a ha0 ha U) (har : P1NAreaSa a ha0 ha U)

/-- A realisation on `S²` as one on the object `p1toObjSa`. -/
def p1bvObjP (P : P1Bz10At L g₀ J sphere3 U) : P1Bz10At L g₀ J (p1toObjSa h ha0 ha d U hr har).dom
    (p1toObjSa h ha0 ha d U hr har).u :=
  p1bz13Set (X := sphere3) P _ (nodeSaMarkM_injective ha0 ha (p1TripMarked_adm_lam h).inj)
    (fun _ _ hp => absurd hp (notMem_empty _))

/-- **Forms on an object equal to `p1toObjSa`**, read on `S²`, for the isomorphisms with this
object as source. -/
lemma p1bvObj_out {α : StableMap omS2 5 3 d} (hα : α = p1toObjSa h ha0 ha d U hr har)
    {U' : S2 → S2} (hU : U = U') (P : P1Bz10At L g₀ J sphere3 U')
    (hs : ∀ x, (α.dom.forgetMarked p1TripLab).IsUnstableComponent x →
      0 < α.dom.area omS2 α.u x)
    (hs₀ : ∀ x, ((p1toObjSa h ha0 ha d U hr har).dom.forgetMarked p1TripLab).IsUnstableComponent x →
      0 < (p1toObjSa h ha0 ha d U hr har).dom.area omS2 (p1toObjSa h ha0 ha d U hr har).u x)
    {β : StableMap omS2 3 3 d} {v : L} {ζ : Form E2 α.dom}
    (hv : (p1bz13Eq hα (p1bvObjP h ha0 ha d hr har (p1bz13Map (X := sphere3) hU P))).Rep v ζ)
    (f : (α.forgetMarked p1TripLab hs).Iso β) :
    ∃ (f₀ : ((p1toObjSa h ha0 ha d U hr har).forgetMarked p1TripLab hs₀).Iso β)
      (ζ₀ : Form E2 sphere3), P.Rep v ζ₀ ∧
      f.symm.φ.pullbackForm (show Form E2 (α.forgetMarked p1TripLab hs).dom from ζ) =
        f₀.symm.φ.pullbackForm (show Form E2
          ((p1toObjSa h ha0 ha d U hr har).forgetMarked p1TripLab hs₀).dom from ζ₀) := by
  subst hα; subst hU; exact ⟨f, ζ, hv, rfl⟩

/-- The same for the isomorphisms with this object as target. -/
lemma p1bvObj_into {α : StableMap omS2 5 3 d} (hα : α = p1toObjSa h ha0 ha d U hr har)
    {U' : S2 → S2} (hU : U = U') (P : P1Bz10At L g₀ J sphere3 U')
    (hs : ∀ x, (α.dom.forgetMarked p1TripLab).IsUnstableComponent x →
      0 < α.dom.area omS2 α.u x)
    (hs₀ : ∀ x, ((p1toObjSa h ha0 ha d U hr har).dom.forgetMarked p1TripLab).IsUnstableComponent x →
      0 < (p1toObjSa h ha0 ha d U hr har).dom.area omS2 (p1toObjSa h ha0 ha d U hr har).u x)
    {β : StableMap omS2 3 3 d} {v : L} {ζ : Form E2 β.dom}
    (hv : ∀ f₀ : β.Iso ((p1toObjSa h ha0 ha d U hr har).forgetMarked p1TripLab hs₀),
      P.Rep v (f₀.symm.φ.pullbackForm ζ))
    (f : β.Iso (α.forgetMarked p1TripLab hs)) :
    (p1bz13Eq hα (p1bvObjP h ha0 ha d hr har (p1bz13Map (X := sphere3) hU P))).Rep v
      (f.symm.φ.pullbackForm ζ) := by
  subst hα; subst hU; exact hv f

end ObjSa

section Glu

variable (C : NTChart sphTree2 ntCentre2) {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)
  (N : HolAutS2)

/-- The forms of the realisation over `a ≠ 0`. -/
lemma p1bv_glu_rep (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C)
    (rd : L → (ntFib C) 0) (hinj : Injective rd)
    (hfix : ∀ v, p1b3Rho C (fun _ => a) 0 (rd v) = rd v)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (hmd : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    (hsec : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1bvF ha η (p1bu1_hU η) : Form E2 sphTree2.X) (rd g₀).1) (v : L) (ζ : Form E2 sphere3) :
    (p1bz12Glu C ha η N h1 hs rd hinj hfix hrJ hmd hsec).Rep v ζ ↔
      (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η N y) y) ∧
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        ((p1bu1TrN ha η (p1bu1_hU η)).B (p1bz12Pl η N a ζ) : Form E2 sphTree2.X) (rd v).1 :=
  Iff.rfl

end Glu

end Cast

/-! ## 3. The charts `T_j` -/

section T

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

local notation "ΦT" => p1bcTFam D.CT
local notation "FS" => s2FibSc jStd D.hAs D.δs D.h0s D.hmonos

variable (j : Fin nT) (x : (p1gbΨ D In h322 (.T j)).O)

/-- The gluing parameter of a point of `T_j`. -/
abbrev p1bvTa : ℂ := x.down.1.1.2 p1nbJ

/-- The normalization at a point of `T_j`. -/
abbrev p1bvTΘ : S2D := p1bvThT (D.lT j) (x.down.1.1.2 p1nbJ) (D.κT j + x.down.1.1.1)

/-- The point `(a, η)` of `twoSpheres` of a point of `T_j`. -/
abbrev p1bvTX := p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In x.down))
  (p1tuPt_lt (p1t1In x.down))

/-- The object of `T_j` at `(λ, a, η)`, `a ≠ 0`, with the stabilization points kept. -/
abbrev p1bvObT (ha0 : p1bvTa In h322 j x ≠ 0) : StableMap omS2 5 3 (D.CT.δ 0) :=
  p1toObjSa (p1tuLam (D.hΛT j) (p1t1In x.down)) (a := (p1bvTX In h322 j x).1.1) ha0
    (p1to_half (p1bvTX In h322 j x)) (D.CT.δ 0)
    (p1NMapSa p1NLoc (D.cT j) stdCutoff (p1bvTX In h322 j x).1.1
      (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
        (p1bvTX In h322 j x).1.2))
    (((D.hRT j).glu (p1bvTX In h322 j x).1.2 (p1to_lt (p1bvTX In h322 j x))).regSa
      isCutoff_stdCutoff p1NLoc_affine (D.cT j) ha0 (p1to_half (p1bvTX In h322 j x))
      (p1ng_small_of p1nf_small ha0 (p1to_half (p1bvTX In h322 j x))))
    (((D.hRT j).glu (p1bvTX In h322 j x).1.2 (p1to_lt (p1bvTX In h322 j x))).areaSa
      isCutoff_stdCutoff p1NLoc_affine (D.cT j) ha0 (p1to_half (p1bvTX In h322 j x))
      (p1ng_small_of p1nf_small ha0 (p1to_half (p1bvTX In h322 j x))))

/-- The map of the object of `T_j` at a point with `a ≠ 0`, read on `S²`. -/
abbrev p1bvTU : S2 → S2 :=
  p1bz12U (x.down.1.1.2 p1nbJ) (ntKEta D.CT x.down.1.2) (p1MobAut (D.cT j))

variable {j x}

lemma p1bvObT_eq (ha0 : p1bvTa In h322 j x ≠ 0) :
    p1bz13ObT In h322 j x = p1bvObT In h322 j x ha0 := p1TripObj_of_ne _ _ _ ha0

lemma p1bvObT_stable (ha0 : p1bvTa In h322 j x ≠ 0) :
    ∀ y, ((p1bvObT In h322 j x ha0).dom.forgetMarked p1TripLab).IsUnstableComponent y →
      0 < (p1bvObT In h322 j x ha0).dom.area omS2 (p1bvObT In h322 j x ha0).u y := by
  rw [← p1bvObT_eq In h322 ha0]
  exact p1TripObj_forget_stable _ _ _

/-- An isomorphism from the object of `(λ, a, η)` to one of the smooth chart is
`(M_a ∘ Θ_T)⁻¹`. -/
lemma p1bv_iso_T (ha0 : p1bvTa In h322 j x ≠ 0) {z : (p1gbΨ D In h322 .sm).O}
    (f : ((p1bvObT In h322 j x ha0).forgetMarked p1TripLab (p1bvObT_stable In h322 ha0)).Iso
      (p1bz7Ob D .sm z)) (y : S2) :
    f.symm.φ.φ y = p1bvtMh (p1bvTa In h322 j x) (p1bvTΘ In h322 j x) y := by
  have ha := p1to_half (p1bvTX In h322 j x)
  have hl := p1tuLam (D.hΛT j) (p1t1In x.down)
  set M := p1bvtMh (p1bvTa In h322 j x) (p1bvTΘ In h322 j x) with hM
  have h1 : f.φ.φ (M y) = y := by
    have h := p1nst_domIso_apply
      (w := fun i => (p1TripDomSaF (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1)
        ha0 ha hl).marked i)
      (hw := (p1TripDomSaF (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1)
        ha0 ha hl).marked.injective)
      (p1tstW (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1) ha0 ha hl)
      (p1Pt_p1tstW ha0 ha hl) f.φ (M y)
    refine h.trans ?_
    have e : M y = p1Mob (p1tstW (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1)
        ha0 ha hl) y := (p1tst_W_eq ha0 ha hl y).symm
    rw [e]
    exact p1MobInv_p1Mob _ _
  change f.φ.φ.symm y = _
  rw [← h1]
  exact (f.φ.φ.symm_apply_apply _).trans (congrArg _ h1).symm

/-- The pull-back along the isomorphism is `(M_a ∘ Θ_T)^*`. -/
lemma p1bv_pull_T (ha0 : p1bvTa In h322 j x ≠ 0) {z : (p1gbΨ D In h322 .sm).O}
    (f : ((p1bvObT In h322 j x ha0).forgetMarked p1TripLab (p1bvObT_stable In h322 ha0)).Iso
      (p1bz7Ob D .sm z)) (ζ : Form E2 sphere3) :
    (f.symm.φ.pullbackForm ζ : Form E2 sphere3) =
      zwPull (p1bvtMh (p1bvTa In h322 j x) (p1bvTΘ In h322 j x)) ζ := by
  have e : (f.symm.φ.φ : S2 → S2) = p1bvtMh (p1bvTa In h322 j x) (p1bvTΘ In h322 j x) :=
    funext (p1bv_iso_T In h322 ha0 f)
  refine funext fun y : S2 => ?_
  let G : (S2 → S2) → (E2 →L[ℝ] E2) := fun g =>
    (ζ (g y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y : E2 →L[ℝ] E2)
  exact congrArg G e

variable (hrT : D.rT j ≤ p1bwTRad TF)


lemma p1bvT_rep_ne (ha0 : p1bvTa In h322 j x ≠ 0) (v : (p1bcTB TF In h322 j).rep.L x)
    (ζ : Form E2 (p1bz7Ob D (.T j) x).dom) :
    (p1bz13T TF In h322 j hrT x).Rep v ζ ↔ (p1bz13Te' TF In h322 j hrT x ha0).Rep v ζ := by
  rw [p1bz13T, dif_neg ha0]; rfl

/-- The realisation over `a ≠ 0` on the object `p1bvObT`. -/
def p1bvTP (ha0 : p1bvTa In h322 j x ≠ 0) :
    P1Bz10At ((p1bcTB TF In h322 j).rep.L x) (p1bcTg TF In h322 j x) (p1bz13JT TF In h322 j x)
      (p1bvObT In h322 j x ha0).dom (p1bvObT In h322 j x ha0).u :=
  p1bvObjP _ ha0 _ _ _ _ (p1bz13Map (X := sphere3)
      (p1bz13T_u In h322 j x ⟨ha0, p1bwT_half In h322 j x⟩) (p1bz13Te TF In h322 j hrT x ha0))

lemma p1bvTP_eq (ha0 : p1bvTa In h322 j x ≠ 0) : p1bz13Te' TF In h322 j hrT x ha0 =
    p1bz13Eq (p1bvObT_eq In h322 ha0) (p1bvTP TF In h322 hrT ha0) := rfl

lemma p1bvTe_rep (ha : p1bvTa In h322 j x ∈ t4kΛ) (v : (p1bcTB TF In h322 j).rep.L x)
    (ζ : Form E2 sphere3) : (p1bz13Te TF In h322 j hrT x ha.1).Rep v ζ ↔
      (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bvTU In h322 j x y) y) ∧
      IsFormRep (A := D.CT.ntAtlas) (δ := D.CT.δ) (h0 := D.CT.h0) (hmono := D.CT.hmono)
        ((p1bu1TrN ha (ntKEta D.CT x.down.1.2) (p1bu1_hU _)).B
          (p1bz12Pl (ntKEta D.CT x.down.1.2) (p1MobAut (D.cT j)) (p1bvTa In h322 j x) ζ) :
            Form E2 sphTree2.X) (v.1.down : (ntFib D.CT) 0).1 := by
  unfold p1bz13Te
  exact p1bv_glu_rep _ _ _ _ _ _ _ _ _ _ _ _ _ ζ

/-- **The realisation of `T_j` read on the smooth chart.** -/
theorem p1bv_real_T_out (ha : p1bvTa In h322 j x ∈ t4kΛ)
    {z : (p1gbΨ D In h322 .sm).O} (f : (p1bz7Ob D (.T j) x).Iso (p1bz7Ob D .sm z))
    {v : (p1bcTB TF In h322 j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.T j) x).dom}
    (hv : (p1bz13T TF In h322 j hrT x).Rep v ζ) :
    ∃ ζ₀ : Form E2 sphere3,
      (∀ y : S2, ζ₀ y ∈ sphere3.antiLinearForms jStd (p1bvTU In h322 j x y) y) ∧
      IsFormRep (A := D.CT.ntAtlas) (δ := D.CT.δ) (h0 := D.CT.h0) (hmono := D.CT.hmono)
        ((p1bu1TrN ha (ntKEta D.CT x.down.1.2) (p1bu1_hU _)).B
          (p1bz12Pl (ntKEta D.CT x.down.1.2) (p1MobAut (D.cT j)) (p1bvTa In h322 j x) ζ₀) :
            Form E2 sphTree2.X) (v.1.down : (ntFib D.CT) 0).1 ∧
      (f.symm.φ.pullbackForm ζ : Form E2 sphere3) =
        zwPull (p1bvtMh (p1bvTa In h322 j x) (p1bvTΘ In h322 j x)) ζ₀ := by
  have ha0 := ha.1
  have h1 := (p1bvT_rep_ne TF In h322 hrT ha0 v ζ).1 hv
  rw [p1bvTP_eq] at h1
  obtain ⟨f₀, ζ₀, h, e⟩ := p1bvObj_out _ ha0 _ _ _ _ (p1bvObT_eq In h322 ha0)
    (p1bz13T_u In h322 j x ha) _ (p1TripObj_forget_stable _ _ _) (p1bvObT_stable In h322 ha0) h1 f
  have h' := (p1bvTe_rep TF In h322 hrT ha v ζ₀).1 h
  exact ⟨ζ₀, h'.1, h'.2, e.trans (p1bv_pull_T In h322 ha0 f₀ ζ₀)⟩

/-- **The converse.** -/
theorem p1bv_real_T_into (ha : p1bvTa In h322 j x ∈ t4kΛ)
    {z : (p1gbΨ D In h322 .sm).O} (f : (p1bz7Ob D .sm z).Iso (p1bz7Ob D (.T j) x))
    {v : (p1bcTB TF In h322 j).rep.L x} {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd ((p1bz7Ob D .sm z).u y) y)
    (hv : ∀ ζ₀ : Form E2 sphere3,
      (∀ y : S2, ζ₀ y ∈ sphere3.antiLinearForms jStd (p1bvTU In h322 j x y) y) →
      zwPull (p1bvtMh (p1bvTa In h322 j x) (p1bvTΘ In h322 j x)) ζ₀ = ζ →
      IsFormRep (A := D.CT.ntAtlas) (δ := D.CT.δ) (h0 := D.CT.h0) (hmono := D.CT.hmono)
        ((p1bu1TrN ha (ntKEta D.CT x.down.1.2) (p1bu1_hU _)).B
          (p1bz12Pl (ntKEta D.CT x.down.1.2) (p1MobAut (D.cT j)) (p1bvTa In h322 j x) ζ₀) :
            Form E2 sphTree2.X) (v.1.down : (ntFib D.CT) 0).1) :
    (p1bz13T TF In h322 j hrT x).Rep v (f.symm.φ.pullbackForm ζ) := by
  have ha0 := ha.1
  refine (p1bvT_rep_ne TF In h322 hrT ha0 v _).2 ?_
  rw [p1bvTP_eq]
  refine p1bvObj_into _ ha0 _ _ _ _ (p1bvObT_eq In h322 ha0) (p1bz13T_u In h322 j x ha) _
    (p1TripObj_forget_stable _ _ _) (p1bvObT_stable In h322 ha0) (fun f₀ => ?_) f
  have hz₀ : ∀ y : S2, (f₀.symm.φ.pullbackForm ζ : Form E2 sphere3) y ∈
      sphere3.antiLinearForms jStd (p1bvTU In h322 j x y) y := fun y => by
    have h := f₀.symm.φ.pullbackForm_mem jStd (hz (f₀.symm.φ.φ y))
    rw [f₀.symm.comm y] at h
    exact (congrArg (fun U : S2 → S2 => (f₀.symm.φ.pullbackForm ζ : Form E2 sphere3) y ∈
      sphere3.antiLinearForms jStd (U y) y) (p1bz13T_u In h322 j x ha)).mp h
  refine (p1bvTe_rep TF In h322 hrT ha v _).2 ⟨hz₀, hv _ hz₀ ?_⟩
  refine (p1bv_pull_T In h322 ha0 f₀.symm _).symm.trans ?_
  exact pullbackForm_symm_trans f₀.symm ζ

/-- **`A` of `T_j` is the pull-back of forms**: if `v` represents `ζ` then `A(x) v` represents
`f_* ζ`, for every isomorphism `f` from the stable map of `x` to one of the smooth chart. -/
theorem p1bv_geo_T_out {z : (p1gbΨ D In h322 .sm).O}
    {L : (ΦT).X 0 →L[ℝ] (FS) 0} (hL : P1BvKT j x.down.1 L)
    (f : (p1bz7Ob D (.T j) x).Iso (p1bz7Ob D .sm z))
    (v : (p1bcTB TF In h322 j).rep.L x) (ζ : Form E2 (p1bz7Ob D (.T j) x).dom)
    (hv : (p1bz13T TF In h322 j hrT x).Rep v ζ) (w : (p1gbBsm D In h322).rep.L z)
    (hw : w.1.down = L v.1.down) :
    (p1bz10Sm D In h322 z).Rep w (f.symm.φ.pullbackForm ζ) := by
  have hx : x ∈ p1g2V D (.T j) := ⟨z, ⟨f⟩⟩
  have hzx := p1nstTau_eq_of_iso (Φ := p1g2Psi D (.T j)) (Φ₀ := p1g2Psi D .sm) (q := x)
    (z := z) f
  subst hzx
  have H := p1bv_base_T j hx
  obtain ⟨ζ₀, hz, hr, e⟩ := p1bv_real_T_out TF In h322 hrT H.ha f hv
  obtain ⟨Ki, hK, hK', hrep⟩ := p1bv_sm_rep D In h322
    (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D .sm) x)
  obtain ⟨hF, hNA⟩ := p1bvt_geo_out H hK hK' hz
  refine (hrep w _).2 ⟨fun y => ?_, ?_⟩
  · rw [e]; exact p1bvt_geo_pull H hz y
  · rw [e, hw, ← hNA]
    exact hL x hx rfl _ _ hF hr

/-- **`B` of `T_j` is the pull-back of forms.** -/
theorem p1bv_geo_T_into {z : (p1gbΨ D In h322 .sm).O}
    {M : (FS) 0 →L[ℝ] (ΦT).X 0} (hM : P1BvKTi j x.down.1 M)
    (f : (p1bz7Ob D .sm z).Iso (p1bz7Ob D (.T j) x))
    (w : (p1gbBsm D In h322).rep.L z) (ζ : Form E2 (p1bz7Ob D .sm z).dom)
    (hw : (p1bz10Sm D In h322 z).Rep w ζ) (v : (p1bcTB TF In h322 j).rep.L x)
    (hv : v.1.down = M w.1.down) :
    (p1bz13T TF In h322 j hrT x).Rep v (f.symm.φ.pullbackForm ζ) := by
  have hx : x ∈ p1g2V D (.T j) := ⟨z, ⟨f.symm⟩⟩
  have hzx := p1nstTau_eq_of_iso (Φ := p1g2Psi D (.T j)) (Φ₀ := p1g2Psi D .sm) (q := x)
    (z := z) f.symm
  subst hzx
  have H := p1bv_base_T j hx
  obtain ⟨Ki, hK, hK', hrep⟩ := p1bv_sm_rep D In h322
    (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D .sm) x)
  obtain ⟨hz, hr⟩ := (hrep w ζ).1 hw
  refine p1bv_real_T_into TF In h322 hrT H.ha f hz fun ζ₀ h₀ e => ?_
  subst e
  have h := hM x hx rfl _ _ (p1bvt_geo_anti H hK hK' h₀) hr
  rw [hv, ← p1bvt_geo_core H hK ζ₀]
  exact h

end T

end GWMemoir
