import GWMemoir.P1BunT35
import GWMemoir.P1BunZ12

/-!
# The fibre charts of `N_{s,j}` are the pull-back of `(0,1)`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the morphisms
of `W` are `ξ' ↦ ξ' ∘ Tφ`), §2.4 (Theorem 2.50, pp. 49–52) and §4 (the bundle `W`, pp. 101–121).

On the overlap of `N_{s,j}` with the smooth chart the fibre of `N_{s,j}` is realised by the forms
`ζ` along the glued stable map `u = M_c ∘ G ∘ M_a⁻¹` (`GWMemoir.p1bz12Glu`) and the fibre of the
smooth chart by the forms along `M_p ∘ ex_id(ξ)` (`GWMemoir.p1bz10Sm`).  The isomorphism of the
stable maps is `M_{W(a)}⁻¹`, and

  `NB ((dM_p Γ)⁻¹ M_{W(a)}^* ζ) = B (M_a^* ((dM_c)⁻¹ ζ))`,

so the fibre maps of `GWMemoir.P1BunT35` are the pull-back of forms.

* **`p1bv_geo_core`**: this identity;
* `p1bv_geo_out`, `p1bv_geo_into`: the two directions on representatives, for the realisation
  `p1bz12Glu`;
* **`p1bv_geo_N_out`**, **`p1bv_geo_N_into`**: `A` and `B` of `N_{s,j}` are the pull-back of forms
  along every isomorphism of the stable maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The identity on forms -/

section Core

variable {a : ℂ} {s : Fin 3} {η : Section E2 twoSpheres} {c p : p1Conf3}
  {ξ : Section E2 sphere3} (H : P1Bu1Base a s η (p1bu1Aut c p) ξ)

/-- `𝓛(y) = dM_p Γ(ex(y, ξ y), y)`. -/
def p1bvLS (p : p1Conf3) (ξ : Section E2 sphere3) (y : S2) : E2 →L[ℝ] E2 :=
  ((p1MobAut p).d (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)).comp
    (ncM_localAddition.transport jStd (ncMU y) (ξ y))

include H

/-- `M_p(ex_id ξ (y)) = u(M_{W(a)} y)`. -/
lemma p1bv_geo_u (y : S2) : p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩) =
    p1bz12U a η (p1MobAut c) (p1nsMW s a y) := by
  rw [← H.hex y]
  change p1Mob p (p1MobInv p (p1Mob c (p1bu1G a η (p1nsTh s a y)))) = _
  rw [p1Mob_p1MobInv]
  rfl

/-- `L⁻¹(y) 𝓛(y)⁻¹ = (dM_c)⁻¹` at `u(M_{W(a)} y)`. -/
lemma p1bv_geo_L {y : S2} {Ki : E2 →L[ℝ] E2}
    (hK : (p1bvLS p ξ y).comp Ki = ContinuousLinearMap.id ℝ E2) :
    (p1bu1NLi a s η (p1bu1Aut c p) ξ y).comp Ki =
      p1bz12Di η (p1MobAut c) a (p1nsMW s a y) := by
  set q : S2 := ncM_localAddition.ex ⟨ncMU y, ξ y⟩ with hq
  have hψ : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1Aut c p).ψ q =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ (p1Mob p q)).comp ((p1MobAut p).d q) :=
    mfderiv_comp (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) q
      (((p1MobAut c).smooth_ψ _).mdifferentiableAt (by simp))
      (((p1MobAut p).smooth_φ _).mdifferentiableAt (by simp))
  have e1 : p1bu1NLi a s η (p1bu1Aut c p) ξ y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ (p1Mob p q)).comp (p1bvLS p ξ y) := by
    have h : (p1bu1Aut c p).φ (p1bu1G a η (p1nsTh s a y)) = q := H.hex y
    rw [p1bu1NLi, h, hψ]
    exact ContinuousLinearMap.comp_assoc _ _ _
  have e2 : (p1bu1NLi a s η (p1bu1Aut c p) ξ y).comp Ki =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ (p1Mob p q) : E2 →L[ℝ] E2) :=
    ContinuousLinearMap.ext fun v => (congrArg (fun T : E2 →L[ℝ] E2 => T (Ki v)) e1).trans
      (congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ (p1Mob p q) : E2 →L[ℝ] E2)
        (congrArg (fun T : E2 →L[ℝ] E2 => T v) hK))
  rw [e2]
  let dψ : S2 → (E2 →L[ℝ] E2) := fun r => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ r
  exact congrArg dψ (p1bv_geo_u H y)

/-- **`NB (𝓛⁻¹ M_{W(a)}^* ζ) = B (M_a^* ((dM_c)⁻¹ ζ))`.** -/
theorem p1bv_geo_core {Ki : S2 → E2 →L[ℝ] E2}
    (hK : ∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2) (ζ : Form E2 sphere3) :
    p1bu1NB H (p1bu1Mz Ki (zwPull (p1nsMW s a) ζ)) =
      (p1bu1TrN H.ha η H.hU).B (p1bz12Pl η (p1MobAut c) a ζ) := by
  have e1 : p1bu1Mz (p1bu1NLi a s η (p1bu1Aut c p) ξ)
      (p1bu1Mz Ki (zwPull (p1nsMW s a) ζ)) =
      zwPull (p1nsMW s a) (p1bu1Mz (p1bz12Di η (p1MobAut c) a) ζ) := by
    refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
    exact congrArg (fun T : E2 →L[ℝ] E2 => T (ζ (p1nsMW s a y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y v))) (p1bv_geo_L H (hK y))
  have e2 : (p1nseThi s a).trans (p1nsMW s a) = t4kM a := Diffeomorph.ext fun z => by
    change p1nsMW s a ((p1nsMW s a).symm (t4kM a z)) = t4kM a z
    exact (p1nsMW s a).apply_symm_apply _
  change p1bu1FB (p1bu1TrN H.ha η H.hU) s (p1bu1Mz (p1bu1NLi a s η (p1bu1Aut c p) ξ) _) = _
  rw [e1, p1bz12Pl, ← e2, zwPull_trans]
  rfl

/-- `M_{W(a)}^* ζ` is anti-linear along `M_p ∘ ex_id(ξ)` for `ζ` anti-linear along `u`. -/
theorem p1bv_pull_anti {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η (p1MobAut c) y) y) (y : S2) :
    zwPull (p1nsMW s a) ζ y ∈ sphere3.antiLinearForms jStd
      (p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)) y := by
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have hM : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y : E2 →L[ℝ] E2) (jStdMap y v) =
      jStdMap (p1nsMW s a y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y v) :=
    ((p1MobAut (p1nsW s a)).holo y v).symm
  have h3 : jStd.J (p1bz12U a η (p1MobAut c) (p1nsMW s a y)) (ζ (p1nsMW s a y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y v)) = -(ζ (p1nsMW s a y)
        (jStdMap (p1nsMW s a y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y v))) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y v))
      (hz (p1nsMW s a y))
  rw [p1bv_geo_u H y]
  change jStd.J _ (ζ (p1nsMW s a y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y v)) =
    -(ζ (p1nsMW s a y)
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y : E2 →L[ℝ] E2) (jStdMap y v)))
  rw [hM, h3]

/-- `𝓛⁻¹ M_{W(a)}^* ζ` is anti-linear along the identity for `ζ` anti-linear along `u`. -/
theorem p1bv_geo_anti {Ki : S2 → E2 →L[ℝ] E2}
    (hK : ∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2)
    (hK' : ∀ y, (Ki y).comp (p1bvLS p ξ y) = ContinuousLinearMap.id ℝ E2)
    {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η (p1MobAut c) y) y) :
    IsAntiOff jStd sphere3 ncMU (p1bu1Mz Ki (zwPull (p1nsMW s a) ζ)) := by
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
  set w : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y v
  have hM : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y : E2 →L[ℝ] E2) (jStdMap y v) =
      jStdMap (p1nsMW s a y) w := ((p1MobAut (p1nsW s a)).holo y v).symm
  have h3 : jStd.J (p1bz12U a η (p1MobAut c) (p1nsMW s a y)) (ζ (p1nsMW s a y) w) =
      -(ζ (p1nsMW s a y) (jStdMap (p1nsMW s a y) w)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (hz (p1nsMW s a y))
  change jStd.J y (Ki y (ζ (p1nsMW s a y) w)) = -(Ki y (ζ (p1nsMW s a y)
    ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) y : E2 →L[ℝ] E2) (jStdMap y v))))
  rw [hKJ, hM, p1bv_geo_u H y, h3, map_neg]

/-- **The pull-back in the direction of `NA`.** -/
theorem p1bv_geo_out {Ki : S2 → E2 →L[ℝ] E2}
    (hK : ∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2)
    (hK' : ∀ y, (Ki y).comp (p1bvLS p ξ y) = ContinuousLinearMap.id ℝ E2)
    {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U a η (p1MobAut c) y) y) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold
      ((p1bu1TrN H.ha η H.hU).B (p1bz12Pl η (p1MobAut c) a ζ) : Form E2 sphTree2.X) ∧
    p1bu1NA H ((p1bu1TrN H.ha η H.hU).B (p1bz12Pl η (p1MobAut c) a ζ)) =
      p1bu1Mz Ki (zwPull (p1nsMW s a) ζ) := by
  rw [← p1bv_geo_core H hK ζ]
  exact ⟨p1bvNB_anti (π := (⟨fun _ => a, fun _ => p1bu1Aut c p⟩ : P1BvPar 0)) (l := 0) H
    (p1bv_geo_anti H hK hK' hz), p1bu1_NAB H _⟩

end Core

/-! ## 2. The realisation of the smooth chart -/

section Sm

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- The section of a point of the smooth chart. -/
abbrev p1bvXi (z : (p1gbΨ D In h322 .sm).O) : Section E2 sphere3 :=
  p1H0Sec D.hAs D.δs D.h0s D.hmonos (p1ssXi D.hAs D.δs D.h0s D.hmonos z).1

/-- **The realisation `p1bz10Sm` in terms of inverses `𝓛⁻¹` of `𝓛 = dM_p Γ`.** -/
theorem p1bv_sm_rep (z : (p1gbΨ D In h322 .sm).O) :
    ∃ Ki : S2 → E2 →L[ℝ] E2,
      (∀ y, (p1bvLS z.1 (p1bvXi D In h322 z) y).comp (Ki y) = ContinuousLinearMap.id ℝ E2) ∧
      (∀ y, (Ki y).comp (p1bvLS z.1 (p1bvXi D In h322 z) y) = ContinuousLinearMap.id ℝ E2) ∧
      ∀ (v : (p1gbBsm D In h322).rep.L z) (ζ : Form E2 sphere3),
        (p1bz10Sm D In h322 z).Rep v ζ ↔
          (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1SmU D.hAs D.δs D.h0s D.hmonos z.1
            (p1ssXi D.hAs D.δs D.h0s D.hmonos z) y) y) ∧
          IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s) (hmono := D.hmonos)
            (p1bu1Mz Ki ζ) v.1.down.1 := by
  have hS := p1Sm_section_eq D.hAs D.GS D.δs D.h0s D.hmonos z.1
    (((mem_ball_zero_iff.1 z.2.down.2).trans_le
      ((min_le_right _ _).trans ((s2RegRad_le_eta D.As).trans (s2EtaRad_le jStd D.As)))) :
        ‖z.2.down.1‖ < s2Rad jStd D.As)
  have hU := fun y => (hS.2 y).1
  exact ⟨_, fun y => (p1bz10_tr (p1MobAut z.1) ncM_localAddition (ncMU y)
      (p1bvXi D In h322 z y) (hU y)).choose_spec.1,
    fun y => (p1bz10_tr (p1MobAut z.1) ncM_localAddition (ncMU y)
      (p1bvXi D In h322 z y) (hU y)).choose_spec.2, fun v ζ => Iff.rfl⟩

end Sm

/-! ## 3. Realisations along equal stable maps -/

section Cast

variable {L : Type 1} {g₀ : L} {J : L → L}

/-- The forms do not change along equal maps. -/
lemma p1bv_cast_map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (h : u = u')
    (e : P1Bz10At L g₀ J X u = P1Bz10At L g₀ J X u') (P : P1Bz10At L g₀ J X u) (v : L)
    (ζ : Form E2 X) : (e.mp P).Rep v ζ ↔ P.Rep v ζ := by
  subst h; rfl

/-- The forms along a stable map equal to `α₀`, read from the isomorphisms with source `α₀`. -/
lemma p1bv_cast_out {m : ℕ} {d : ℝ} {α α₀ β : StableMap omS2 m 3 d} (h : α = α₀)
    (e : P1Bz10At L g₀ J α.dom α.u = P1Bz10At L g₀ J α₀.dom α₀.u)
    (P : P1Bz10At L g₀ J α₀.dom α₀.u) {v : L} {ζ : Form E2 α.dom} (hv : (e.mpr P).Rep v ζ)
    (f : α.Iso β) : ∃ (f₀ : α₀.Iso β) (ζ₀ : Form E2 α₀.dom), P.Rep v ζ₀ ∧
      f.symm.φ.pullbackForm ζ = f₀.symm.φ.pullbackForm ζ₀ := by
  subst h; exact ⟨f, ζ, hv, rfl⟩

/-- The same for the isomorphisms with target `α₀`. -/
lemma p1bv_cast_into {m : ℕ} {d : ℝ} {α α₀ β : StableMap omS2 m 3 d} (h : α = α₀)
    (e : P1Bz10At L g₀ J α.dom α.u = P1Bz10At L g₀ J α₀.dom α₀.u)
    (P : P1Bz10At L g₀ J α₀.dom α₀.u) {v : L} {ζ : Form E2 β.dom}
    (hv : ∀ f₀ : β.Iso α₀, P.Rep v (f₀.symm.φ.pullbackForm ζ)) (f : β.Iso α) :
    (e.mpr P).Rep v (f.symm.φ.pullbackForm ζ) := by
  subst h; exact hv f

end Cast

/-! ## 4. The charts `N_{s,j}` -/

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "FS" => s2FibSc jStd D.hAs D.δs D.h0s D.hmonos

/-- The object of `N_{s,j}` at `(a, η)`, `a ≠ 0`. -/
abbrev p1bvObN (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 ≠ 0) : StableMap omS2 3 3 D.d :=
  p1NGluObjEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff
    p1NLoc_affine (D.cN s j) (D.hRN s j).glu x.down.2 ha0
    (p1ng_small_of p1nf_small ha0 (saA1_half D.hG
      ((mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
        isCutoff_stdCutoff).1 x.down.2).1)) s D.d

/-- An isomorphism from the object of `(a, η)` to one of the smooth chart is `M_{W(a)}⁻¹`. -/
lemma p1bv_iso_N {s : Fin 3} {j : Fin nN} {x : (p1gbΨ D In h322 (.N s j)).O}
    (ha0 : x.down.1.1 ≠ 0) {z : (p1gbΨ D In h322 .sm).O}
    (f : (p1bvObN In h322 s j x ha0).Iso (p1bz7Ob D .sm z)) (y : S2) :
    f.symm.φ.φ y = p1nsMW s x.down.1.1 y := by
  have ha := saA1_half D.hG ((mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
        isCutoff_stdCutoff).1 x.down.2).1
  have h1 : f.φ.φ (p1nsMW s x.down.1.1 y) = y := by
    have h := p1nst_domIso_apply (w := nodeSa_marked x.down.1.1 ∘ p1NLab s)
      (p1nstW s x.down.1.1 ha0 ha) (p1Pt_p1nstW s ha0 ha) f.φ (p1nsMW s x.down.1.1 y)
    refine h.trans ?_
    rw [p1nsMW_apply, p1nsW_eq s ⟨ha0, ha⟩]
    exact p1MobInv_p1Mob _ _
  change f.φ.φ.symm y = _
  rw [← h1]
  exact (f.φ.φ.symm_apply_apply _).trans (congrArg _ h1).symm

/-- The pull-back along the isomorphism is `M_{W(a)}^*`. -/
lemma p1bv_pull_N {s : Fin 3} {j : Fin nN} {x : (p1gbΨ D In h322 (.N s j)).O}
    (ha0 : x.down.1.1 ≠ 0) {z : (p1gbΨ D In h322 .sm).O}
    (f : (p1bvObN In h322 s j x ha0).Iso (p1bz7Ob D .sm z)) (ζ : Form E2 sphere3) :
    (f.symm.φ.pullbackForm ζ : Form E2 sphere3) = zwPull (p1nsMW s x.down.1.1) ζ := by
  have e : (f.symm.φ.φ : S2 → S2) = p1nsMW s x.down.1.1 := funext (p1bv_iso_N In h322 ha0 f)
  refine funext fun y : S2 => ?_
  let G : (S2 → S2) → (E2 →L[ℝ] E2) := fun g =>
    (ζ (g y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y : E2 →L[ℝ] E2)
  exact congrArg G e

variable (s : Fin 3) (j : Fin nN) (hrN : D.rN s j ≤ p1bzRadF NF)

/-- The glued section of a point of `N_{s,j}`. -/
abbrev p1bvEtaN (x : (p1gbΨ D In h322 (.N s j)).O) : Section E2 twoSpheres :=
  p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2

lemma p1bv_ob_N (x : (p1gbΨ D In h322 (.N s j)).O) (ha0 : x.down.1.1 ≠ 0) :
    p1bz7Ob D (.N s j) x = p1bvObN In h322 s j x ha0 := p1nfObj_of_ne s (D.hRN s j) x.down ha0

/-- The map of the object is `M_c ∘ G ∘ M_a⁻¹`. -/
lemma p1bv_hu_N (x : (p1gbΨ D In h322 (.N s j)).O) (ha : x.down.1.1 ∈ t4kΛ) :
    p1bz12U x.down.1.1 (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) =
      p1NMapSa p1NLoc (D.cN s j) stdCutoff x.down.1.1 (p1bvEtaN In h322 s j x) :=
  funext fun y => by
    change p1Mob (D.cN s j) (p1NGl stdCutoff x.down.1.1 (p1NPre p1NLoc
      (p1bvEtaN In h322 s j x)) ((t4kM x.down.1.1).symm y)) = _
    rw [t4kM_symm_eq ha]
    rfl

/-- **The realisation of `N_{s,j}` read on the smooth chart**: if `v` represents `ζ`, the
pull-back of `ζ` to the smooth chart is `M_{W(a)}^* ζ₀` and `B (M_a^* ((dM_c)⁻¹ ζ₀))` represents
the forms of `v`. -/
theorem p1bv_real_N_out {x : (p1gbΨ D In h322 (.N s j)).O} (ha : x.down.1.1 ∈ t4kΛ)
    {z : (p1gbΨ D In h322 .sm).O} (f : (p1bz7Ob D (.N s j) x).Iso (p1bz7Ob D .sm z))
    {v : (p1gb10B NF In h322 s j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.N s j) x).dom}
    (hv : (p1bz12N NF In h322 s j hrN x).Rep v ζ) :
    ∃ ζ₀ : Form E2 sphere3,
      (∀ y : S2, ζ₀ y ∈ sphere3.antiLinearForms jStd
        (p1bz12U x.down.1.1 (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) y) y) ∧
      IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0) (hmono := NF.C.hmono)
        ((p1bu1TrN ha (p1bvEtaN In h322 s j x) (p1bu1_hU _)).B
          (p1bz12Pl (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) x.down.1.1 ζ₀) :
            Form E2 sphTree2.X) (v.1.down : (ntFib NF.C) 0).1 ∧
      (f.symm.φ.pullbackForm ζ : Form E2 sphere3) = zwPull (p1nsMW s x.down.1.1) ζ₀ := by
  have ha0 := ha.1
  rw [p1bz12N, dif_neg ha0] at hv
  obtain ⟨f₀, ζ₀, h, e⟩ := p1bv_cast_out (p1bv_ob_N In h322 s j x ha0)
    (by rw [p1bv_ob_N In h322 s j x ha0]) _ hv f
  have h' := (p1bv_cast_map (X := sphere3) (p1bv_hu_N In h322 s j x ha)
    (congrArg (P1Bz10At _ _ _ sphere3) (p1bv_hu_N In h322 s j x ha)) _ v ζ₀).1 h
  exact ⟨ζ₀, h'.1, h'.2, e.trans (p1bv_pull_N In h322 ha0 f₀ ζ₀)⟩

/-- **The converse**: `v` represents the pull-back of `ζ` when it does so for `ζ₀` with
`M_{W(a)}^* ζ₀ = ζ`. -/
theorem p1bv_real_N_into {x : (p1gbΨ D In h322 (.N s j)).O} (ha : x.down.1.1 ∈ t4kΛ)
    {z : (p1gbΨ D In h322 .sm).O} (f : (p1bz7Ob D .sm z).Iso (p1bz7Ob D (.N s j) x))
    {v : (p1gb10B NF In h322 s j).rep.L x} {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd ((p1bz7Ob D .sm z).u y) y)
    (hv : ∀ ζ₀ : Form E2 sphere3, (∀ y : S2, ζ₀ y ∈ sphere3.antiLinearForms jStd
        (p1bz12U x.down.1.1 (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) y) y) →
      zwPull (p1nsMW s x.down.1.1) ζ₀ = ζ →
      IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0) (hmono := NF.C.hmono)
        ((p1bu1TrN ha (p1bvEtaN In h322 s j x) (p1bu1_hU _)).B
          (p1bz12Pl (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) x.down.1.1 ζ₀) :
            Form E2 sphTree2.X) (v.1.down : (ntFib NF.C) 0).1) :
    (p1bz12N NF In h322 s j hrN x).Rep v (f.symm.φ.pullbackForm ζ) := by
  have ha0 := ha.1
  rw [p1bz12N, dif_neg ha0]
  refine p1bv_cast_into (p1bv_ob_N In h322 s j x ha0) (by rw [p1bv_ob_N In h322 s j x ha0]) _
    (fun f₀ => ?_) f
  have hz₀ : ∀ y : S2, (f₀.symm.φ.pullbackForm ζ : Form E2 sphere3) y ∈
      sphere3.antiLinearForms jStd (p1bz12U x.down.1.1 (p1bvEtaN In h322 s j x)
        (p1MobAut (D.cN s j)) y) y := fun y => by
    rw [p1bv_hu_N In h322 s j x ha]
    have h := f₀.symm.φ.pullbackForm_mem jStd (hz (f₀.symm.φ.φ y))
    rwa [f₀.symm.comm y] at h
  refine (p1bv_cast_map (X := sphere3) (p1bv_hu_N In h322 s j x ha)
    (congrArg (P1Bz10At _ _ _ sphere3) (p1bv_hu_N In h322 s j x ha)) _ v _).2
    ⟨hz₀, hv _ hz₀ ?_⟩
  · refine (p1bv_pull_N In h322 ha0 f₀.symm _).symm.trans ?_
    exact pullbackForm_symm_trans f₀.symm ζ

/-- **`A` of `N_{s,j}` is the pull-back of forms**: if `v` represents `ζ` then `A(x) v` represents
`f_* ζ`, for every isomorphism `f` from the stable map of `x` to one of the smooth chart. -/
theorem p1bv_geo_N_out {x : (p1gbΨ D In h322 (.N s j)).O} {z : (p1gbΨ D In h322 .sm).O}
    {L : (ΦN).X 0 →L[ℝ] (FS) 0} (hL : P1BvKN NF s j x.down.1 L)
    (f : (p1bz7Ob D (.N s j) x).Iso (p1bz7Ob D .sm z))
    (v : (p1gb10B NF In h322 s j).rep.L x) (ζ : Form E2 (p1bz7Ob D (.N s j) x).dom)
    (hv : (p1bz12N NF In h322 s j hrN x).Rep v ζ) (w : (p1gbBsm D In h322).rep.L z)
    (hw : w.1.down = L v.1.down) :
    (p1bz10Sm D In h322 z).Rep w (f.symm.φ.pullbackForm ζ) := by
  have hx : x ∈ p1g2V D (.N s j) := ⟨z, ⟨f⟩⟩
  have hzx := p1nstTau_eq_of_iso (Φ := p1g2Psi D (.N s j)) (Φ₀ := p1g2Psi D .sm) (q := x)
    (z := z) f
  subst hzx
  have H := p1bv_base_N s j hx
  obtain ⟨ζ₀, hz, hr, e⟩ := p1bv_real_N_out NF In h322 s j hrN H.ha f hv
  obtain ⟨Ki, hK, hK', hrep⟩ := p1bv_sm_rep D In h322
    (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D .sm) x)
  obtain ⟨hF, hNA⟩ := p1bv_geo_out H hK hK' hz
  refine (hrep w _).2 ⟨fun y => ?_, ?_⟩
  · rw [e]; exact p1bv_pull_anti H hz y
  · rw [e, hw, ← hNA]
    exact hL x hx rfl _ _ hF hr

/-- **`B` of `N_{s,j}` is the pull-back of forms.** -/
theorem p1bv_geo_N_into {x : (p1gbΨ D In h322 (.N s j)).O} {z : (p1gbΨ D In h322 .sm).O}
    {M : (FS) 0 →L[ℝ] (ΦN).X 0} (hM : P1BvKNi NF s j x.down.1 M)
    (f : (p1bz7Ob D .sm z).Iso (p1bz7Ob D (.N s j) x))
    (w : (p1gbBsm D In h322).rep.L z) (ζ : Form E2 (p1bz7Ob D .sm z).dom)
    (hw : (p1bz10Sm D In h322 z).Rep w ζ) (v : (p1gb10B NF In h322 s j).rep.L x)
    (hv : v.1.down = M w.1.down) :
    (p1bz12N NF In h322 s j hrN x).Rep v (f.symm.φ.pullbackForm ζ) := by
  have hx : x ∈ p1g2V D (.N s j) := ⟨z, ⟨f.symm⟩⟩
  have hzx := p1nstTau_eq_of_iso (Φ := p1g2Psi D (.N s j)) (Φ₀ := p1g2Psi D .sm) (q := x)
    (z := z) f.symm
  subst hzx
  have H := p1bv_base_N s j hx
  obtain ⟨Ki, hK, hK', hrep⟩ := p1bv_sm_rep D In h322
    (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D .sm) x)
  obtain ⟨hz, hr⟩ := (hrep w ζ).1 hw
  refine p1bv_real_N_into NF In h322 s j hrN H.ha f hz fun ζ₀ h₀ e => ?_
  subst e
  have h := hM x hx rfl _ _ (p1bv_geo_anti H hK hK' h₀) hr
  rw [hv, ← p1bv_geo_core H hK ζ₀]
  exact h

end N

end GWMemoir
