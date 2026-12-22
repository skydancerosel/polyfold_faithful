import GWMemoir.P1BunX22

/-!
# The push-forward of `(0,1)`-forms from the fibre maps, on a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Theorem 1.10
(pp. 14–16), Lemma 3.17 (pp. 72–74) and Theorem 5.1 (pp. 135–147).

Let `C` be a tree chart on two spheres with the local addition `p1NLoc`, and let `w ↦ w'` be a map
of the fibres with `GWMemoir.P1bxGoal` for the domain maps `(D, C)` and `g = M_{c'}⁻¹ ∘ M_c`.

* `p1bx23LZ`, `P1bx23RepZ`: a vector represents the form `𝓛⁻¹ ζ` along `M_c ∘ exp(η)`;
* **`p1bx23_zero`**: over `a = a′ = 0`, if `w` represents `𝓛⁻¹ ζ` then `w'` represents `𝓛'⁻¹` of the
  pull-back of `ζ` by `D ⊔ C`;
* **`p1bx23_ne`**: over `a, a′ ≠ 0`, if `w` represents `ζ` then the projection of `w'` represents
  the push-forward of `ζ` by a map `μ` with `μ ∘ M_a ∘ D = M_{a'}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

section Zero

variable (C : NTChart sphTree2 ntCentre2)

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- `𝓛(z) = dM_c Γ(exp(u₀(z), η z), u₀(z))` on two spheres. -/
def p1bx23LZ (c : p1Conf3) (η : Section E2 twoSpheres) (z : sphTree2.X.S) : E2 →L[ℝ] E2 :=
  ((p1MobAut c).d (C.L.ex ⟨ntCentre2.fold z, η z⟩)).comp
    (C.L.transport jStd (ntCentre2.fold z) (η z))

/-- **`w` represents `𝓛⁻¹ ζ`.** -/
def P1bx23RepZ (c : p1Conf3) (η : Section E2 twoSpheres) (w : (ntFib C) 0)
    (ζ : Form E2 sphTree2.X) : Prop :=
  ∀ Ki : sphTree2.X.S → E2 →L[ℝ] E2,
    (∀ z, (p1bx23LZ C c η z).comp (Ki z) = ContinuousLinearMap.id ℝ E2) →
    (∀ z, (Ki z).comp (p1bx23LZ C c η z) = ContinuousLinearMap.id ℝ E2) →
    repC (fun z => (Ki z).comp (ζ z)) w.1

variable {C} (hL : C.L = p1NLoc)

include hL

/-- `𝓛` on the first sphere. -/
lemma p1bx23_LZ_inl (c : p1Conf3) (η : Section E2 twoSpheres) (z : S2) (u : E2) :
    p1bx23LZ C c η (Sum.inl z) u =
      (p1MobAut c).d (p1bxPre η (Sum.inl z)) (p1bu1M η z u) := by
  have key : ∀ (L : LocalAddition E2 S2) (_ : L = p1NLoc) (y : S2) (_ : y = z),
      (p1MobAut c).d (L.ex ⟨y, η (Sum.inl z)⟩) (L.transport jStd y (η (Sum.inl z)) u) =
      (p1MobAut c).d (p1bxPre η (Sum.inl z)) (p1bu1M η z u) := by
    rintro _ rfl _ rfl; rfl
  exact key _ hL _ (ntg4_fold_inl z)

/-- `𝓛` on the second sphere. -/
lemma p1bx23_LZ_inr (c : p1Conf3) (η : Section E2 twoSpheres) (w : S2) (u : E2) :
    p1bx23LZ C c η (Sum.inr w) u =
      (p1MobAut c).d (p1bxPre η (Sum.inr w)) (p1bxKM η w u) := by
  have key : ∀ (L : LocalAddition E2 S2) (_ : L = p1NLoc) (y : S2) (_ : y = pt 2),
      (p1MobAut c).d (L.ex ⟨y, η (Sum.inr w)⟩) (L.transport jStd y (η (Sum.inr w)) u) =
      (p1MobAut c).d (p1bxPre η (Sum.inr w)) (p1bxKM η w u) := by
    rintro _ rfl _ rfl
    rw [p1bx19_KM]; rfl
  exact key _ hL _ (ntg4_fold_inr w)

omit hL in
/-- `𝓛⁻¹ ζ` is anti-linear along `(id, e₂)` for `ζ` anti-linear along `M_c ∘ exp(η)`. -/
lemma p1bx23_Ki_anti (c : p1Conf3) {η : Section E2 twoSpheres} {ζ : Form E2 sphTree2.X}
    (hz : ∀ z, ζ z ∈ sphTree2.X.antiLinearForms jStd
      ((p1MobAut c).φ (C.L.ex ⟨ntCentre2.fold z, η z⟩)) z)
    {Ki : sphTree2.X.S → E2 →L[ℝ] E2}
    (h1 : ∀ z, (p1bx23LZ C c η z).comp (Ki z) = ContinuousLinearMap.id ℝ E2)
    (h2 : ∀ z, (Ki z).comp (p1bx23LZ C c η z) = ContinuousLinearMap.id ℝ E2) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (fun z => (Ki z).comp (ζ z) : Form E2 sphTree2.X) := by
  intro z _
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have k1 := (NodalSurface.mem_antiLinearForms _ _).1 (hz z) v
  have k2 := congrArg (fun T : E2 →L[ℝ] E2 => T (Ki z (ζ z v)))
    (p1bz10_tr_J (p1MobAut c) C.L (ntCentre2.fold z) (η z))
  have k3 : ∀ w, p1bx23LZ C c η z (Ki z w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (h1 z)
  have k4 : ∀ w, Ki z (p1bx23LZ C c η z w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (h2 z)
  have k5 : p1bx23LZ C c η z (jStd.J (ntCentre2.fold z) (Ki z (ζ z v))) =
      jStd.J ((p1MobAut c).φ (C.L.ex ⟨ntCentre2.fold z, η z⟩))
        (p1bx23LZ C c η z (Ki z (ζ z v))) := k2
  rw [k3] at k5
  have k6 := congrArg (Ki z) (k5.trans k1)
  rw [k4, map_neg] at k6
  exact k6

/-- **The forms over `a = a′ = 0`.** -/
theorem p1bx23_zero {c c' : p1Conf3} {a a' : ℂ} (ha : a = 0) (ha' : a' = 0)
    {η η' : Section E2 twoSpheres} {D Cd : S2D} {w w' : (ntFib C) 0}
    (hrel : ∀ z, p1bxPre η' (Sum.inl z) = (p1bxTg c c').φ (p1bxPre η (Sum.inl (D z))))
    (hrel' : ∀ z, p1bxPre η' (Sum.inr z) = (p1bxTg c c').φ (p1bxPre η (Sum.inr (Cd z))))
    (hun : ∀ z : sphTree2.X.S, IsUnit (C.L.transport jStd (ntCentre2.fold z) (η z)))
    (H : P1bxGoal C (p1bxTg c c') D Cd a a' η η' w w') {ζ : Form E2 sphTree2.X}
    (hz : ∀ z, ζ z ∈ sphTree2.X.antiLinearForms jStd
      ((p1MobAut c).φ (C.L.ex ⟨ntCentre2.fold z, η z⟩)) z)
    (hw : P1bx23RepZ C c η w ζ) :
    P1bx23RepZ C c' η' w' (fun x : S2 ⊕ S2 => (ζ (Diffeomorph.sumCongr D Cd x)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr D Cd) x : E2 →L[ℝ] E2)) := by
  intro Ki' h1 h2
  choose Ki hK hK' using fun z : sphTree2.X.S =>
    p1bz10_tr (p1MobAut c) C.L (ntCentre2.fold z) (η z) (hun z)
  have hKζ : ∀ z u, p1bx23LZ C c η z (Ki z u) = u := fun z u =>
    congrArg (fun T : E2 →L[ℝ] E2 => T u) (hK z)
  set F : Form E2 twoSpheres := fun z => (Ki z).comp (ζ z) with hF
  obtain ⟨F', hF', h, -⟩ := H F (p1bx23_Ki_anti c hz hK hK') (hw Ki hK hK')
  obtain ⟨g1, g2⟩ := h ha'
  refine p1bz10_congr (fun z _ => ?_) hF'
  have e : ∀ T : E2 →L[ℝ] E2, (p1bx23LZ C c' η' z).comp (F' z) = T → F' z = (Ki' z).comp T :=
    fun T hT => by
      rw [← hT, ← ContinuousLinearMap.comp_assoc, h2 z, ContinuousLinearMap.id_comp]
  refine e _ (ContinuousLinearMap.ext fun u => ?_)
  rcases z with z | z
  · have k1 := (congrArg (fun T : E2 →L[ℝ] E2 => T u) (g1 z)).trans
      (p1bx19_OmP ha (p1bxTg c c') D η F z u)
    have e3 := (p1bx23_LZ_inl hL c' η' z (F' (Sum.inl z) u)).trans
      (congrArg ((p1MobAut c').d (p1bxPre η' (Sum.inl z))) k1)
    rw [hrel z] at e3
    refine e3.trans ((congrArg (fun T : E2 →L[ℝ] E2 => T _) (p1bx19_dg c c' _)).trans ?_)
    refine (p1bx23_LZ_inl hL c η (D z) _).symm.trans ((hKζ (Sum.inl (D z)) _).trans ?_)
    exact congrArg (fun T : E2 →L[ℝ] E2 => ζ (Sum.inl (D z)) (T u))
      (nodeProp24_mfderiv_sum_inl D Cd z).symm
  · have k1 := (congrArg (fun T : E2 →L[ℝ] E2 => T u) (g2 z)).trans
      (p1bx19_OmM ha (p1bxTg c c') Cd η F z u)
    have e3 := (p1bx23_LZ_inr hL c' η' z (F' (Sum.inr z) u)).trans
      (congrArg ((p1MobAut c').d (p1bxPre η' (Sum.inr z))) k1)
    rw [hrel' z] at e3
    refine e3.trans ((congrArg (fun T : E2 →L[ℝ] E2 => T _) (p1bx19_dg c c' _)).trans ?_)
    refine (p1bx23_LZ_inr hL c η (Cd z) _).symm.trans ((hKζ (Sum.inr (Cd z)) _).trans ?_)
    exact congrArg (fun T : E2 →L[ℝ] E2 => ζ (Sum.inr (Cd z)) (T u))
      (nodeProp24_mfderiv_sum_inr D Cd z).symm

end Zero

section Ne

variable {C : NTChart sphTree2 ntCentre2}

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The forms over `a, a′ ≠ 0`.** -/
theorem p1bx23_ne (h1 : ∀ o, C.A.s0 o = 1) {c c' f : p1Conf3} {a a' : ℂ} (ha : a ∈ t4kΛ)
    (ha' : a' ∈ t4kΛ) (hs : ‖a'‖ < ntSpA1 C) {η η' : Section E2 twoSpheres} {Cd : S2D}
    {w w' : (ntFib C) 0} (μ : S2D) (hD : ∀ z, μ (t4kM a (p1Mob f z)) = t4kM a' z)
    (hu : ∀ y, p1bz12U a' η' (p1MobAut c') (μ y) = p1bz12U a η (p1MobAut c) y)
    (H : P1bxGoal C (p1bxTg c c') (p1bxMd f) Cd a a' η η' w w') {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η (p1MobAut c) y) y)
    (hw : repC ((p1bu1TrN ha η (p1bu1_hU _)).B (p1bz12Pl η (p1MobAut c) a ζ) :
      Form E2 sphTree2.X) w.1) :
    repC ((p1bu1TrN ha' η' (p1bu1_hU _)).B (p1bz12Pl η' (p1MobAut c') a' (zwPull μ.symm ζ)) :
      Form E2 sphTree2.X) (p1b3Rho C (fun _ => a') 0 w').1 := by
  obtain ⟨F', hF', -, e⟩ := H _ (p1bx_B_anti ha _ _ (p1bx_Pl_anti η (p1MobAut c) hz)) hw
  have e0 := e ha'
  have e1 : p1bxOmP (p1bxTg c c') (p1bxMd f) a η ((p1bu1TrN ha η (p1bu1_hU _)).B
      (p1bz12Pl η (p1MobAut c) a ζ)) = p1byFwd c c' f a η (p1bz12Pl η (p1MobAut c) a ζ) := by
    funext z
    change ((p1bxTg c c').d (p1bxMP a η (p1bxMd f z))).comp
      (zwPull (p1bxMd f) (p1bxWP a η _) z) = _
    rw [p1bxMP, if_neg ha.1, p1bxWP, dif_pos ha, P1Bu1Tr.HB _ ha]
    rfl
  rw [e1, ← p1by_fwd_Pl μ hD hu ζ] at e0
  rw [← e0]
  exact p1bz11_BH_rep ha' η' (p1bu1_hU _) C h1 hs hF'

end Ne

end GWMemoir
