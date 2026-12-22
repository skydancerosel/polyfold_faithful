import GWMemoir.P1BunWa5
import GWMemoir.P1BunX25
import GWMemoir.P1TCa15

/-!
# The pull-back of forms between two objects in the one-node normal form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70). An object with one node which is glued with the parameter `a` is
read on `S² ⊔ S²` for `a = 0` and on `S²` for `a ≠ 0` (`GWMemoir.P1tcNF`). A form on it is
represented by a vector of the fibre of the chart at `D₁₂₃` along the section `η`.

* `P1bwtAtZ`, `P1bwtAtN`: `ζ` is represented over `a = 0`, resp. over `a ≠ 0`;
* `P1bwtOut`, `P1bwtInt`: the same for a form on an object, along one, resp. every isomorphism with
  the normal form;
* **`p1bwt_geo`**: two objects with the relations of a lift, and vectors related by `P1bxGoal`: the
  pull-back of a represented form along the isomorphism of the objects is represented.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

variable (C : NTChart sphTree2 ntCentre2)

/-- **`ζ` on the nodal sphere is represented by `u`** along `M_c ∘ exp(η)`. -/
def P1bwtAtZ (c : p1Conf3) (η : Section E2 twoSpheres) (u : (ntFib C) 0)
    (ζ : Form E2 sphTree2.X) : Prop :=
  (∀ z, ζ z ∈ sphTree2.X.antiLinearForms jStd
    ((p1MobAut c).φ (C.L.ex ⟨ntCentre2.fold z, η z⟩)) z) ∧ P1bx23RepZ C c η u ζ

/-- **`ζ` on `S²` is represented by `u`** along the glued map with the parameter `a`. -/
def P1bwtAtN (c : p1Conf3) (a : ℂ) (η : Section E2 twoSpheres) (u : (ntFib C) 0)
    (ζ : Form E2 sphere3) : Prop :=
  (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η (p1MobAut c) y) y) ∧
    ∀ ha : a ∈ t4kΛ, IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      ((p1bu1TrN ha η (p1bu1_hU _)).B (p1bz12Pl η (p1MobAut c) a ζ) : Form E2 sphTree2.X) u.1

/-- **A form on an object in normal form is represented by `u`.** -/
structure P1bwtOut (c : p1Conf3) (a : ℂ) (η : Section E2 twoSpheres) (w : Fin 3 → ℂ) {d : ℝ}
    (α : StableMap omS2 3 3 d) (u : (ntFib C) 0) (ζ : Form E2 α.dom) : Prop where
  zero : a = 0 → ∃ (hz : P1NMarkAdm fun i => (Sum.inr (p1ttU (w i)) : S2 ⊕ S2))
    (f : (p1NDomM _ hz).Iso α.dom), (∀ y : S2 ⊕ S2, α.u (f.φ y) = p1Mob c (p1bxPre η y)) ∧
      P1bwtAtZ C c η u (f.pullbackForm ζ)
  ne : a ≠ 0 → ∃ (hQ : Injective fun i => p1ng1Inv (nodeSa_c a) (p1ttU (w i)))
    (f : (p1nmSph _ hQ).Iso α.dom),
      (∀ y : S2, α.u (f.φ y) = p1Mob c (p1NGl stdCutoff a (p1bxPre η) y)) ∧
      P1bwtAtN C c a η u (zwPull (t4kM a).symm (f.pullbackForm ζ))

/-- The same along every isomorphism with the normal form. -/
structure P1bwtInt (c : p1Conf3) (a : ℂ) (η : Section E2 twoSpheres) (w : Fin 3 → ℂ) {d : ℝ}
    (α : StableMap omS2 3 3 d) (u : (ntFib C) 0) (ζ : Form E2 α.dom) : Prop where
  zero : a = 0 → ∀ (hz : P1NMarkAdm fun i => (Sum.inr (p1ttU (w i)) : S2 ⊕ S2))
    (f : (p1NDomM _ hz).Iso α.dom), (∀ y : S2 ⊕ S2, α.u (f.φ y) = p1Mob c (p1bxPre η y)) →
      P1bwtAtZ C c η u (f.pullbackForm ζ)
  ne : a ≠ 0 → ∀ (hQ : Injective fun i => p1ng1Inv (nodeSa_c a) (p1ttU (w i)))
    (f : (p1nmSph _ hQ).Iso α.dom),
      (∀ y : S2, α.u (f.φ y) = p1Mob c (p1NGl stdCutoff a (p1bxPre η) y)) →
      P1bwtAtN C c a η u (zwPull (t4kM a).symm (f.pullbackForm ζ))

variable {C} (hL : C.L = p1NLoc)

include hL in
lemma p1bwt_ex (c : p1Conf3) (η : Section E2 twoSpheres) (z : S2 ⊕ S2) :
    (p1MobAut c).φ (C.L.ex ⟨ntCentre2.fold z, η z⟩) = p1Mob c (p1bxPre η z) := by
  have h : ntExp ntCentre2 C.L η = p1NPre p1NLoc η := (ntbg_exp_two C η).trans (by rw [hL])
  exact congrArg (p1Mob c) (congrFun h z)

/-- The pull-back along an isomorphism of nodal spheres with underlying map `k`. -/
lemma p1bwt_pull_two {n : ℕ} {z z' : Fin n → S2 ⊕ S2} {hz : P1NMarkAdm z} {hz' : P1NMarkAdm z'}
    (g : (p1NDomM z hz).Iso (p1NDomM z' hz'))
    {k : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (S2 ⊕ S2) (S2 ⊕ S2) ∞} (hg : g.φ = k)
    (ζ : S2 ⊕ S2 → E2 →L[ℝ] E2) :
    g.pullbackForm ζ = fun z : S2 ⊕ S2 => (ζ (k z)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) k z : E2 →L[ℝ] E2) := by
  subst hg; rfl

/-- The pull-back along an isomorphism of spheres with underlying map `k`. -/
lemma p1bwt_pull_one {n : ℕ} {z z' : Fin n → S2} {hz : Injective z} {hz' : Injective z'}
    (g : (p1nmSph z hz).Iso (p1nmSph z' hz')) {k : S2D} (hg : g.φ = k)
    (ζ : Form E2 sphere3) : (g.pullbackForm ζ : Form E2 sphere3) = zwPull k ζ := by
  subst hg; rfl

include hL in
/-- **The pull-back of a represented form is represented.** -/
theorem p1bwt_geo (h1 : ∀ o, C.A.s0 o = 1) {c c' : p1Conf3} {a a' : ℂ}
    {η η' : Section E2 twoSpheres} {w w' : Fin 3 → ℂ} {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (huniq : ∀ g g' : α.Iso α', g = g') (h0 : a = 0 ↔ a' = 0) (ha : ‖a‖ < 1 / 2)
    (ha' : ‖a'‖ < 1 / 2) (hs : ‖a'‖ < ntSpA1 C) {e f : p1Conf3}
    (hm : ∀ i, p1Mob f (p1ttU (w' i)) = p1ttU (w i))
    (hz : a = 0 → p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 2) = pt 2 ∧
      (∀ y, p1bxPre η' (Sum.inl y) = p1ng1Tg c c' (p1bxPre η (Sum.inl (p1Mob e y)))) ∧
      ∀ y, p1bxPre η' (Sum.inr y) = p1ng1Tg c c' (p1bxPre η (Sum.inr (p1Mob f y))))
    (hn : a ≠ 0 → (∀ y, p1NGl stdCutoff a' (p1bxPre η') y =
        p1ng1Tg c c' (p1NGl stdCutoff a (p1bxPre η) (p1Mob e y))) ∧
      ∀ y, p1Mob e (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (p1Mob f y))
    (hun : a = 0 → ∀ z : sphTree2.X.S, IsUnit (C.L.transport jStd (ntCentre2.fold z) (η z)))
    {u u' : (ntFib C) 0}
    (H : P1bxGoal C (p1bxTg c c') (p1bxMd e) (p1bxMd f) a a' η η' u u')
    {ζ : Form E2 α.dom} (hζ : P1bwtOut C c a η w α u ζ) (g : α.Iso α') :
    P1bwtInt C c' a' η' w' α' (p1b3Rho C (fun _ => a') 0 u') (g.symm.φ.pullbackForm ζ) := by
  have hT : ∀ p, p1Mob c' (p1ng1Tg c c' p) = p1Mob c p := fun p => p1Mob_p1MobInv c' _
  constructor
  · intro ha0' hz' F' hF'
    have ha0 := h0.2 ha0'
    obtain ⟨hzz, F, hF, hAt⟩ := hζ.zero ha0
    obtain ⟨he, hf, r1, r2⟩ := hz ha0
    let M := p1ccIsoTwo hzz hz' he hf (Function.Embedding.refl (Fin 3)) fun i =>
      congrArg Sum.inr (hm i)
    let G : (p1NDomM _ hz').Iso (p1NDomM _ hzz) := ⟨M.φ, M.holo, M.marked, M.nodes⟩
    have hG : G.φ = Diffeomorph.sumCongr (p1bxMd e) (p1bxMd f) := rfl
    have hcomm : ∀ y : S2 ⊕ S2, p1Mob c (p1bxPre η (Diffeomorph.sumCongr (p1bxMd e) (p1bxMd f) y))
        = p1Mob c' (p1bxPre η' y) := by
      rintro (y | y)
      · exact ((congrArg (p1Mob c') (r1 y)).trans (hT _)).symm
      · exact ((congrArg (p1Mob c') (r2 y)).trans (hT _)).symm
    let k : α'.Iso α := ⟨F'.symm.trans (G.trans F), fun x => by
      obtain ⟨y, rfl⟩ : ∃ y : S2 ⊕ S2, F'.φ y = x := ⟨F'.φ.symm x, F'.φ.apply_symm_apply x⟩
      refine (congrArg (fun z => α.u (F.φ (M.φ z))) (F'.φ.symm_apply_apply y)).trans ?_
      exact (hF _).trans ((hcomm y).trans (hF' y).symm)⟩
    have hk : g.symm = k := by
      have := huniq g k.symm
      rw [this]; rfl
    have e1 : F'.pullbackForm (g.symm.φ.pullbackForm ζ) = G.pullbackForm (F.pullbackForm ζ) := by
      rw [hk, ← NodalSurface.Iso.pullbackForm_trans, ← NodalSurface.Iso.pullbackForm_trans]
      congr 1
      refine NodalSurface.Iso.ext fun y => ?_
      exact congrArg (fun z => F.φ (M.φ z)) (F'.φ.symm_apply_apply y)
    have hpt : ∀ z : S2 ⊕ S2, (p1MobAut c).φ (C.L.ex
        ⟨ntCentre2.fold (Diffeomorph.sumCongr (p1bxMd e) (p1bxMd f) z),
          η (Diffeomorph.sumCongr (p1bxMd e) (p1bxMd f) z)⟩) =
        (p1MobAut c').φ (C.L.ex ⟨ntCentre2.fold z, η' z⟩) := fun z =>
      (p1bwt_ex hL c η _).trans ((hcomm z).trans (p1bwt_ex hL c' η' z).symm)
    have hr : p1b3Rho C (fun _ => a') 0 u' = u' := by
      rw [ha0']; exact p1b3Rho_zero C u'
    rw [e1, hr]
    refine ⟨fun z => ?_, ?_⟩
    · have hA := (congrArg (fun q : S2 => F.pullbackForm ζ
          (Diffeomorph.sumCongr (p1bxMd e) (p1bxMd f) z) ∈ sphTree2.X.antiLinearForms jStd q
            (Diffeomorph.sumCongr (p1bxMd e) (p1bxMd f) z)) (hpt z)).mp (hAt.1 _)
      exact NodalSurface.Iso.pullbackForm_mem jStd G hA
    · have h3 := p1bx23_zero hL ha0 ha0' (D := p1bxMd e) (Cd := p1bxMd f) r1 r2 (hun ha0) H
        hAt.1 hAt.2
      exact (congrArg (P1bx23RepZ C c' η' u') (p1bwt_pull_two G hG (F.pullbackForm ζ))).mpr h3
  · intro ha0' hQ' F' hF'
    have ha0 : a ≠ 0 := fun h => ha0' (h0.1 h)
    obtain ⟨hQ, F, hF, hAt⟩ := hζ.ne ha0
    obtain ⟨r1, r2⟩ := hn ha0
    have hΛ : a ∈ t4kΛ := ⟨ha0, ha⟩
    have hΛ' : a' ∈ t4kΛ := ⟨ha0', ha'⟩
    let G := p1tdSphIso (hu := hQ') (hv := hQ) (p1bxMd e) (p1bxMd_holo e)
      fun i => (r2 _).trans (congrArg _ (hm i))
    have hcomm : ∀ y : S2, p1Mob c (p1NGl stdCutoff a (p1bxPre η) (p1Mob e y)) =
        p1Mob c' (p1NGl stdCutoff a' (p1bxPre η') y) := fun y =>
      ((congrArg (p1Mob c') (r1 y)).trans (hT _)).symm
    let k : α'.Iso α := ⟨F'.symm.trans (G.trans F), fun x => by
      obtain ⟨y, rfl⟩ : ∃ y : S2, F'.φ y = x := ⟨F'.φ.symm x, F'.φ.apply_symm_apply x⟩
      refine (congrArg (fun z => α.u (F.φ (G.φ z))) (F'.φ.symm_apply_apply y)).trans ?_
      exact (hF _).trans ((hcomm y).trans (hF' y).symm)⟩
    have hk : g.symm = k := by
      have := huniq g k.symm
      rw [this]; rfl
    have e1 : (F'.pullbackForm (g.symm.φ.pullbackForm ζ) : Form E2 sphere3) =
        zwPull (p1bxMd e) (F.pullbackForm ζ) := by
      refine Eq.trans ?_ (p1bwt_pull_one G rfl (F.pullbackForm ζ))
      rw [hk]
      refine (NodalSurface.Iso.pullbackForm_trans _ _ _).symm.trans
        (Eq.trans ?_ (NodalSurface.Iso.pullbackForm_trans _ _ _))
      congr 1
      refine NodalSurface.Iso.ext fun y => ?_
      exact congrArg (fun z => F.φ (G.φ z)) (F'.φ.symm_apply_apply y)
    set μ : S2D := (t4kM a).symm.trans ((p1bxMd e).symm.trans (t4kM a')) with hμ
    have e2 : ∀ ζ₀ : Form E2 sphere3, zwPull (t4kM a').symm (zwPull (p1bxMd e) ζ₀) =
        zwPull μ.symm (zwPull (t4kM a).symm ζ₀) := fun ζ₀ => by
      rw [← zwPull_trans, ← zwPull_trans]
      congr 1
      refine Diffeomorph.ext fun y => ?_
      change p1bxMd e ((t4kM a').symm y) = (t4kM a).symm (t4kM a (p1bxMd e ((t4kM a').symm y)))
      rw [(t4kM a).symm_apply_apply]
    have hD : ∀ z, μ (t4kM a (p1Mob e z)) = t4kM a' z := fun z => by
      change t4kM a' ((p1bxMd e).symm ((t4kM a).symm (t4kM a (p1bxMd e z)))) = _
      rw [(t4kM a).symm_apply_apply, (p1bxMd e).symm_apply_apply]
    have hu : ∀ y, p1bz12U a' η' (p1MobAut c') (μ y) = p1bz12U a η (p1MobAut c) y := fun y => by
      obtain ⟨z, rfl⟩ : ∃ z, t4kM a (p1Mob e z) = y :=
        ⟨(p1bxMd e).symm ((t4kM a).symm y), by
          change t4kM a (p1bxMd e ((p1bxMd e).symm ((t4kM a).symm y))) = y
          rw [(p1bxMd e).apply_symm_apply, (t4kM a).apply_symm_apply]⟩
      rw [hD, p1bz12U, p1bz12U, (t4kM a').symm_apply_apply, (t4kM a).symm_apply_apply]
      exact (hcomm z).symm
    have hol : P1BvgHol μ := p1bv_holo_trans
      (zr_holo_symm (X := sphere3) (N := t4kM a) (p1bu1_holo_M a))
      (p1bv_holo_trans (zr_holo_symm (X := sphere3) (N := p1bxMd e) (p1bxMd_holo e))
        (p1bu1_holo_M a'))
    have hgoal : P1bwtAtN C c' a' η' (p1b3Rho C (fun _ => a') 0 u')
        (zwPull μ.symm (zwPull (t4kM a).symm (F.pullbackForm ζ))) := by
      refine ⟨fun q => zy_anti_pull jStd _ μ.symm hol.symm ?_, fun hΛ'' => ?_⟩
      · have h := hAt.1 (μ.symm q)
        rw [← hu, μ.apply_symm_apply] at h
        exact h
      · exact p1bx23_ne h1 hΛ hΛ' hs μ hD hu H hAt.1 (hAt.2 hΛ)
    exact (congrArg (P1bwtAtN C c' a' η' (p1b3Rho C (fun _ => a') 0 u'))
      ((congrArg (zwPull (t4kM a').symm) e1).trans (e2 (F.pullbackForm ζ)))).mpr hgoal

end GWMemoir
