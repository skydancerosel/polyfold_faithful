import GWMemoir.P1BunT56

/-!
# The ambient fibre maps of the corner charts are the pull-back of forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3 (Theorem 3.5) and Lemma 3.17
(pp. 72–74): the bundle over the space of stable maps is acted on by the isomorphisms through the
push-forward of `(0,1)`-forms.  At a point `x = ((a₁, a₂), y)` of `C_{s,j}` with `a₁, a₂ ≠ 0` the
fibre is realised by the forms along `M_κ ∘ G₁₁`, and an isomorphism to a stable map of the smooth
chart is `M_{W(a₂)}⁻¹`.

* `p1bvc_geo_anti`, `p1bvc_geo_NA`, `p1bvc_geo_NB`: the fibre maps on the realised forms;
* **`p1bv_geo_C_out`**, **`p1bv_geo_C_into`**: the ambient fibre maps of `C_{s,j}` and their
  inverses are the pull-back of forms along every isomorphism;
* **`p1bv_cor`**: `P1BvCor` for the realisation `p1byCor`;
* **`p1bv_exists_data_all`**: the ambient fibre maps of all nodal charts with the section
  conditions (`P1Bt5Data`), whose fibre charts are the pull-back of forms (`P1Bz7ChGeo`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The fibre maps on realised forms -/

section Core

variable {η : Section E2 chain3.X} {a₁ a₂ : ℂ} {W : S2D} {κ p : p1Conf3} {ξ : Section E2 sphere3}
  (hη : ∀ y, IsUnit (p1byLg η y)) (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)
  (H : P1BvtBase a₁ (W.trans (p1tsS a₁)) (p1bvcEta a₂ η) (p1bu1Aut κ p) ξ)

/-- `R = M_{c₁}⁻¹ ∘ M_{a₁}⁻¹`. -/
def p1bvcR (a₁ : ℂ) : S2D := (t4kM a₁).symm.trans (p1byS2 a₁).symm

lemma p1bvcR_holo (a : ℂ) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvcR a) y).comp (jStdMap y) =
      (jStdMap (p1bvcR a y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvcR a) y) :=
  p1bv_holo_trans (zr_holo_symm (X := sphere3) (N := t4kM a) (p1bu1_holo_M a))
    (zr_holo_symm (X := sphere3) (N := p1byS2 a) (sdlJ_scale_holo _)) y

include ha₁ ha₂ in
/-- The map of the realisation, read in the coordinates of the one-node gluing. -/
lemma p1bvc_geo_u (y : S2) : p1bz12U a₁ (p1bvcEta a₂ η) (p1MobAut κ) y =
    p1Mob κ (p1cgGl11 (p1byU η) stdCutoff a₁ a₂ (p1bvcR a₁ y)) := by
  have h := p1bvc_gl η ha₁ ha₂ (p1bvcR a₁ y)
  have e : p1byS2 a₁ (p1bvcR a₁ y) = (t4kM a₁).symm y := (p1byS2 a₁).apply_symm_apply _
  rw [e] at h
  exact congrArg (p1Mob κ) h

include ha₁ ha₂ in
/-- `(dM_κ)⁻¹` on `R^* ζ`. -/
lemma p1bvc_geo_Pl (ζ : Form E2 sphere3) :
    p1bz12Pl (p1bvcEta a₂ η) (p1MobAut κ) a₁ (zwPull (p1bvcR a₁) ζ) =
      zwPull (p1byS2 a₁).symm (p1byDi (X := sphere3) (p1MobAut κ)
        (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) ζ) := by
  set G := p1cgGl11 (p1byU η) stdCutoff a₁ a₂
  have e1 : p1bu1Mz (p1bz12Di (p1bvcEta a₂ η) (p1MobAut κ) a₁) (zwPull (p1bvcR a₁) ζ) =
      zwPull (p1bvcR a₁) (p1byDi (X := sphere3) (p1MobAut κ) G ζ) := by
    refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
    let dψ : S2 → (E2 →L[ℝ] E2) := fun r => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut κ).ψ r
    exact congrArg (fun r : S2 => dψ r (ζ (p1bvcR a₁ y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvcR a₁) y v))) (p1bvc_geo_u (κ := κ) ha₁ ha₂ y)
  have e2 : zwPull (p1bvcR a₁) (p1byDi (X := sphere3) (p1MobAut κ) G ζ) =
      zwPull (t4kM a₁).symm (zwPull (p1byS2 a₁).symm
        (p1byDi (X := sphere3) (p1MobAut κ) G ζ)) := zwPull_trans _ _ _
  rw [p1bz12Pl, e1, e2]
  exact p1bu1_pull_pull_symm (t4kM a₁) _

include ha₁ in
/-- `(M_{a₁} ∘ Θ)^* R^* ζ = W^* ζ`. -/
lemma p1bvc_geo_pull (ζ : Form E2 sphere3) :
    zwPull (p1bvtMh a₁ (W.trans (p1tsS a₁))) (zwPull (p1bvcR a₁) ζ) = zwPull W ζ := by
  have e : (p1bvtMh a₁ (W.trans (p1tsS a₁))).trans (p1bvcR a₁) = W := by
    refine Diffeomorph.ext fun y => ?_
    change (p1byS2 a₁).symm ((t4kM a₁).symm (t4kM a₁ (p1tsS a₁ (W y)))) = W y
    rw [(t4kM a₁).symm_apply_apply, p1bvc_S_eq ha₁, (p1byS2 a₁).symm_apply_apply]
  rw [← zwPull_trans, e]

/-- `ζ` anti-linear along `M_κ ∘ G₁₁`. -/
def P1bvcAnti (κ : p1Conf3) (a₁ a₂ : ℂ) (η : Section E2 chain3.X) (ζ : Form E2 sphere3) : Prop :=
  ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd
    (p1Mob κ (p1cgGl11 (p1byU η) stdCutoff a₁ a₂ y)) y

include ha₁ ha₂ in
lemma p1bvc_geo_hz {ζ : Form E2 sphere3} (hz : P1bvcAnti κ a₁ a₂ η ζ) (y : S2) :
    zwPull (p1bvcR a₁) ζ y ∈ sphere3.antiLinearForms jStd
      (p1bz12U a₁ (p1bvcEta a₂ η) (p1MobAut κ) y) y := by
  rw [p1bvc_geo_u ha₁ ha₂]
  exact zy_anti_pull jStd _ (p1bvcR a₁) (p1bvcR_holo a₁) (hz _)

variable {Ki : S2 → E2 →L[ℝ] E2}
  (hK : ∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2)
  (hK' : ∀ y, (Ki y).comp (p1bvLS p ξ y) = ContinuousLinearMap.id ℝ E2)

include ha₁ ha₂ H in
/-- `W^* ζ` is anti-linear along the map of the smooth chart. -/
theorem p1bvc_geo_anti {ζ : Form E2 sphere3} (hz : P1bvcAnti κ a₁ a₂ η ζ) (y : S2) :
    zwPull W ζ y ∈ sphere3.antiLinearForms jStd
      (p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)) y := by
  rw [← p1bvc_geo_pull ha₁ ζ]
  exact p1bvt_geo_pull H (p1bvc_geo_hz ha₁ ha₂ hz) y

include ha₁ ha₂ H hK hK' in
/-- `𝓛⁻¹ W^* ζ` is anti-linear along the identity. -/
theorem p1bvc_geo_antiK {ζ : Form E2 sphere3} (hz : P1bvcAnti κ a₁ a₂ η ζ) :
    IsAntiOff jStd sphere3 ncMU (p1bu1Mz Ki (zwPull W ζ)) := by
  rw [← p1bvc_geo_pull ha₁ ζ]
  exact p1bvt_geo_anti H hK hK' (p1bvc_geo_hz ha₁ ha₂ hz)

include hK in
/-- **`Up (NB (𝓛⁻¹ W^* ζ)) = B₁₁ ((dM_κ)⁻¹ ζ)`.** -/
theorem p1bvc_geo_NB (ζ : Form E2 sphere3) :
    p1bvcUp a₂ (p1bvtNB H (p1bu1Mz Ki (zwPull W ζ))) = p1byB11 hη ha₁ ha₂
      (p1byDi (X := sphere3) (p1MobAut κ) (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) ζ) := by
  rw [← p1bvc_geo_pull ha₁ ζ, p1bvt_geo_core H hK, p1bvc_geo_Pl ha₁ ha₂,
    p1bvc_B11 hη ha₁ ha₂ H.hU]

include hK in
/-- **`NA (Dn (B₁₁ ((dM_κ)⁻¹ ζ))) = 𝓛⁻¹ W^* ζ`.** -/
theorem p1bvc_geo_NA (ζ : Form E2 sphere3) :
    p1bvtNA H (p1bvcDn a₂ (p1byB11 hη ha₁ ha₂
      (p1byDi (X := sphere3) (p1MobAut κ) (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) ζ))) =
      p1bu1Mz Ki (zwPull W ζ) := by
  rw [← p1bvc_geo_NB hη ha₁ ha₂ H hK, p1bvc_Dn_Up ha₂, p1bvt_NAB]

include H hK hK' in
/-- `B₁₁ ((dM_κ)⁻¹ ζ)` is anti-linear. -/
theorem p1bvc_geo_antiB {ζ : Form E2 sphere3} (hz : P1bvcAnti κ a₁ a₂ η ζ) :
    IsAntiOff jStd chain3.X ntCentre3.fold (p1byB11 hη ha₁ ha₂
      (p1byDi (X := sphere3) (p1MobAut κ) (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) ζ)) := by
  rw [← p1bvc_geo_NB hη ha₁ ha₂ H hK]
  exact p1bvcUp_anti ha₂ (p1bvtNB_anti
    (π := (⟨fun _ => a₁, fun _ => W.trans (p1tsS a₁), fun _ => p1bu1Aut κ p⟩ : P1BvtPar 0))
    (l := 0) H (p1bvc_geo_antiK ha₁ ha₂ H hK hK' hz))

end Core

/-! ## 2. Realisations along equal stable maps with forgotten points -/

section Cast

variable {L : Type 1} {g₀ : L} {J : L → L} {d : ℝ} {lab : Fin 3 ↪ Fin 5}

/-- Forms on an object equal to `α₀`, for the isomorphisms with this object as source. -/
lemma p1bvEq_out {α α₀ : StableMap omS2 5 3 d} (hα : α = α₀) {U' : α₀.dom.S → S2}
    (hU : α₀.u = U') (P : P1Bz10At L g₀ J α₀.dom U')
    (hs : ∀ x, (α.dom.forgetMarked lab).IsUnstableComponent x → 0 < α.dom.area omS2 α.u x)
    (hs₀ : ∀ x, (α₀.dom.forgetMarked lab).IsUnstableComponent x → 0 < α₀.dom.area omS2 α₀.u x)
    {β : StableMap omS2 3 3 d} {v : L} {ζ : Form E2 α.dom}
    (hv : (p1bz13Eq hα (p1bz13Map hU P)).Rep v ζ) (f : (α.forgetMarked lab hs).Iso β) :
    ∃ (f₀ : (α₀.forgetMarked lab hs₀).Iso β) (ζ₀ : Form E2 α₀.dom), P.Rep v ζ₀ ∧
      f.symm.φ.pullbackForm (show Form E2 (α.forgetMarked lab hs).dom from ζ) =
        f₀.symm.φ.pullbackForm (show Form E2 (α₀.forgetMarked lab hs₀).dom from ζ₀) := by
  subst hα; subst hU; exact ⟨f, ζ, hv, rfl⟩

/-- The same for the isomorphisms with this object as target. -/
lemma p1bvEq_into {α α₀ : StableMap omS2 5 3 d} (hα : α = α₀) {U' : α₀.dom.S → S2}
    (hU : α₀.u = U') (P : P1Bz10At L g₀ J α₀.dom U')
    (hs : ∀ x, (α.dom.forgetMarked lab).IsUnstableComponent x → 0 < α.dom.area omS2 α.u x)
    (hs₀ : ∀ x, (α₀.dom.forgetMarked lab).IsUnstableComponent x → 0 < α₀.dom.area omS2 α₀.u x)
    {β : StableMap omS2 3 3 d} {v : L} {ζ : Form E2 β.dom}
    (hv : ∀ f₀ : β.Iso (α₀.forgetMarked lab hs₀), P.Rep v (f₀.symm.φ.pullbackForm ζ))
    (f : β.Iso (α.forgetMarked lab hs)) :
    (p1bz13Eq hα (p1bz13Map hU P)).Rep v (f.symm.φ.pullbackForm ζ) := by
  subst hα; subst hU; exact hv f

end Cast

/-! ## 3. The corner charts -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)
local notation "FS" => s2FibSc jStd D.hAs D.δs D.h0s D.hmonos
local notation "repC" => IsFormRep (A := D.CC.ntAtlas) (δ := D.CC.δ) (h0 := D.CC.h0)
  (hmono := D.CC.hmono)

variable {s : Fin 3} {j : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}

/-- The object of `C_{s,j}` at `((a₁, a₂), y)`, `a₁, a₂ ≠ 0`, with the stabilization points. -/
abbrev p1bvObC (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) : StableMap omS2 5 3 (D.CC.δ 0) :=
  p1CObj11 ((D.hRC s j).adm _ (p1co_lt (p1cuPt x.down))) isCutoff_stdCutoff (D.κC s j) h1
    (p1co_half₁ (p1cuPt x.down)) h2 (p1co_half₂ (p1cuPt x.down))

lemma p1bvObC_eq (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    p1bz13ObC In h322 s j x = p1bvObC In h322 h1 h2 := p1CObj_of_11 _ _ _ h1 h2

lemma p1bvObC_stable (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    ∀ y, ((p1bvObC In h322 h1 h2).dom.forgetMarked (p1cdLab (p1cdTau s))).IsUnstableComponent y →
      0 < (p1bvObC In h322 h1 h2).dom.area omS2 (p1bvObC In h322 h1 h2).u y :=
  p1CObj11_forget _ _ _ _ _ _ _ _

/-- An isomorphism from the object of `((a₁, a₂), y)` to one of the smooth chart is
`M_{W(a₂)}⁻¹`. -/
lemma p1bv_iso_C (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) {z : (p1gbΨ D In h322 .sm).O}
    (f : ((p1bvObC In h322 h1 h2).forgetMarked (p1cdLab (p1cdTau s))
      (p1bvObC_stable In h322 h1 h2)).Iso (p1bz7Ob D .sm z)) (y : S2) :
    f.symm.φ.φ y = p1bvWC (p1cdTau s) x.down.1.1.2 y := by
  set M := p1bvWC (p1cdTau s) x.down.1.1.2 with hM
  have g1 := p1co_half₁ (p1cuPt x.down)
  have g2 := p1co_half₂ (p1cuPt x.down)
  have h : f.φ.φ (M y) = y := by
    have h := p1nst_domIso_apply
      (w := p1cdW (nodeSa_c x.down.1.1.1) (nodeSa_c x.down.1.1.2) ∘ p1cdLab (p1cdTau s))
      (hw := (p1cdW_injective (p1cdPar_c h1 g1) (p1cdPar_c h2 g2)).comp
        (p1cdLab (p1cdTau s)).injective)
      (p1cstW (p1cdTau s) h1 g1 h2 g2) (p1Pt_p1cstWc _ _ _) f.φ (M y)
    refine h.trans ?_
    have e : M y = p1Mob (p1cstW (p1cdTau s) h1 g1 h2 g2) y :=
      congrArg (fun W : p1Conf3 => p1Mob W y) (p1cstW_eq_csW (p1cdTau s) h1 g1 h2 g2).symm
    rw [e]
    exact p1MobInv_p1Mob _ _
  change f.φ.φ.symm y = _
  rw [← h]
  exact (f.φ.φ.symm_apply_apply _).trans (congrArg _ h).symm

/-- The pull-back along the isomorphism is `M_{W(a₂)}^*`. -/
lemma p1bv_pull_C (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) {z : (p1gbΨ D In h322 .sm).O}
    (f : ((p1bvObC In h322 h1 h2).forgetMarked (p1cdLab (p1cdTau s))
      (p1bvObC_stable In h322 h1 h2)).Iso (p1bz7Ob D .sm z)) (ζ : Form E2 sphere3) :
    (f.symm.φ.pullbackForm ζ : Form E2 sphere3) =
      zwPull (p1bvWC (p1cdTau s) x.down.1.1.2) ζ := by
  have e : (f.symm.φ.φ : S2 → S2) = p1bvWC (p1cdTau s) x.down.1.1.2 :=
    funext (p1bv_iso_C In h322 h1 h2 f)
  refine funext fun y : S2 => ?_
  let G : (S2 → S2) → (E2 →L[ℝ] E2) := fun g =>
    (ζ (g y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y : E2 →L[ℝ] E2)
  exact congrArg G e

/-- The realisation over `(a₁, a₂)` on the object `p1bvObC`. -/
def p1bvCP (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
      (p1bvObC In h322 h1 h2).dom ((p1MobAut (D.κC s j)).φ ∘
        p1cgGl11 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1 x.down.1.1.2) :=
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  let P := p1byAt CF In h322 s j x (p1byA11 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1
    (p1by_half In h322 s j x) hr.2 h1 h2)
  ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

lemma p1bvCP_u (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    (p1bvObC In h322 h1 h2).u = (p1MobAut (D.κC s j)).φ ∘
      p1cgGl11 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1 x.down.1.1.2 :=
  congrArg (fun L => p1CMap11 L (D.κC s j) stdCutoff x.down.1.1.1 x.down.1.1.2
    (ntKEta D.CC x.down.1.2)) D.hL

lemma p1bvCP_eq (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    p1byAt11 CF In h322 hrC s j x h1 h2 = p1bz13Eq (p1bvObC_eq In h322 h1 h2)
      (p1bz13Map (p1bvCP_u In h322 h1 h2) (p1bvCP CF In h322 hrC h1 h2)) := rfl

/-- The forms of the realisation over `(a₁, a₂)`. -/
lemma p1bvCP_rep (h1 : x.down.1.1.1 ∈ t4kΛ) (h2 : x.down.1.1.2 ∈ t4kΛ)
    (v : (p1bcCB CF In h322 s j).rep.L x) (ζ : Form E2 sphere3) :
    (p1bvCP CF In h322 hrC h1.1 h2.1).Rep v ζ ↔
      P1bvcAnti (D.κC s j) x.down.1.1.1 x.down.1.1.2 (ntKEta D.CC x.down.1.2) ζ ∧
      repC (p1byB11 (η := ntKEta D.CC x.down.1.2) (p1bvC_isUnit _) h1 h2
        (p1byDi (X := sphere3) (p1MobAut (D.κC s j)) (p1cgGl11 (p1byU (ntKEta D.CC x.down.1.2))
          stdCutoff x.down.1.1.1 x.down.1.1.2) ζ)) (v.1.down : (ntFib D.CC) 0).1 := by
  constructor
  · rintro ⟨h, hr⟩
    exact ⟨fun y => (NodalSurface.mem_antiLinearForms _ _).2 fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (h y), hr⟩
  · rintro ⟨h, hr⟩
    exact ⟨fun y => ContinuousLinearMap.ext ((NodalSurface.mem_antiLinearForms _ _).1 (h y)), hr⟩

lemma p1bvC_rep_ne (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0)
    {v : (p1bcCB CF In h322 s j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    {NF : P1GBNFit D} {TF : P1GBTFit D} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
    (hrT : ∀ j, D.rT j ≤ p1bwTRad TF) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ ↔ (p1byAt11 CF In h322 hrC s j x h1 h2).Rep v ζ := by
  have h0 : ¬ x.down.1.1 = 0 := fun h => h1 (congrArg Prod.fst h)
  have e1 : p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x = p1byCor CF In h322 hrC s j x h0 := dif_neg h0
  rw [e1]
  have e2 : (p1byCor CF In h322 hrC s j x h0).Rep v ζ =
      (if h1 : x.down.1.1.1 = 0 then
        if h2 : x.down.1.1.2 = 0 then absurd (Prod.ext h1 h2) h0
        else p1byAt01 CF In h322 hrC s j x h1 h2
      else if h2 : x.down.1.1.2 = 0 then p1byAt10 CF In h322 hrC s j x h1 h2
        else p1byAt11 CF In h322 hrC s j x h1 h2 :
        P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x)
          (p1bz13JC CF In h322 s j x) (p1bz13ObC In h322 s j x).dom
            (p1bz13ObC In h322 s j x).u).Rep v ζ := rfl
  rw [e2, dif_neg h1, dif_neg h2]

/-- **The realisation of `C_{s,j}` read on the smooth chart.** -/
theorem p1bv_real_C_out (h1 : x.down.1.1.1 ∈ t4kΛ) (h2 : x.down.1.1.2 ∈ t4kΛ)
    {z : (p1gbΨ D In h322 .sm).O} (f : (p1bz7Ob D (.C s j) x).Iso (p1bz7Ob D .sm z))
    {v : (p1bcCB CF In h322 s j).rep.L x} {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    (hv : (p1byAt11 CF In h322 hrC s j x h1.1 h2.1).Rep v ζ) :
    ∃ ζ₀ : Form E2 sphere3,
      P1bvcAnti (D.κC s j) x.down.1.1.1 x.down.1.1.2 (ntKEta D.CC x.down.1.2) ζ₀ ∧
      repC (p1byB11 (η := ntKEta D.CC x.down.1.2) (p1bvC_isUnit _) h1 h2
        (p1byDi (X := sphere3) (p1MobAut (D.κC s j)) (p1cgGl11 (p1byU (ntKEta D.CC x.down.1.2))
          stdCutoff x.down.1.1.1 x.down.1.1.2) ζ₀)) (v.1.down : (ntFib D.CC) 0).1 ∧
      (f.symm.φ.pullbackForm ζ : Form E2 sphere3) =
        zwPull (p1bvWC (p1cdTau s) x.down.1.1.2) ζ₀ := by
  rw [p1bvCP_eq] at hv
  obtain ⟨f₀, ζ₀, h, e⟩ := p1bvEq_out (p1bvObC_eq In h322 h1.1 h2.1) (p1bvCP_u In h322 h1.1 h2.1) _
    (p1CObj_forget _ _ _ _) (p1bvObC_stable In h322 h1.1 h2.1) hv f
  have h' := (p1bvCP_rep CF In h322 hrC h1 h2 v ζ₀).1 h
  exact ⟨ζ₀, h'.1, h'.2, e.trans (p1bv_pull_C In h322 h1.1 h2.1 f₀ ζ₀)⟩

/-- **The converse.** -/
theorem p1bv_real_C_into (h1 : x.down.1.1.1 ∈ t4kΛ) (h2 : x.down.1.1.2 ∈ t4kΛ)
    {z : (p1gbΨ D In h322 .sm).O} (f : (p1bz7Ob D .sm z).Iso (p1bz7Ob D (.C s j) x))
    {v : (p1bcCB CF In h322 s j).rep.L x} {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd ((p1bz7Ob D .sm z).u y) y)
    (hv : ∀ ζ₀ : Form E2 sphere3,
      P1bvcAnti (D.κC s j) x.down.1.1.1 x.down.1.1.2 (ntKEta D.CC x.down.1.2) ζ₀ →
      zwPull (p1bvWC (p1cdTau s) x.down.1.1.2) ζ₀ = ζ →
      repC (p1byB11 (η := ntKEta D.CC x.down.1.2) (p1bvC_isUnit _) h1 h2
        (p1byDi (X := sphere3) (p1MobAut (D.κC s j)) (p1cgGl11 (p1byU (ntKEta D.CC x.down.1.2))
          stdCutoff x.down.1.1.1 x.down.1.1.2) ζ₀)) (v.1.down : (ntFib D.CC) 0).1) :
    (p1byAt11 CF In h322 hrC s j x h1.1 h2.1).Rep v (f.symm.φ.pullbackForm ζ) := by
  rw [p1bvCP_eq]
  refine p1bvEq_into (p1bvObC_eq In h322 h1.1 h2.1) (p1bvCP_u In h322 h1.1 h2.1) _
    (p1CObj_forget _ _ _ _) (p1bvObC_stable In h322 h1.1 h2.1) (fun f₀ => ?_) f
  have hz₀ : P1bvcAnti (D.κC s j) x.down.1.1.1 x.down.1.1.2 (ntKEta D.CC x.down.1.2)
      (f₀.symm.φ.pullbackForm ζ : Form E2 sphere3) := fun y => by
    have h := f₀.symm.φ.pullbackForm_mem jStd (hz (f₀.symm.φ.φ y))
    rw [f₀.symm.comm y] at h
    exact (congrArg (fun U : S2 → S2 => (f₀.symm.φ.pullbackForm ζ : Form E2 sphere3) y ∈
      sphere3.antiLinearForms jStd (U y) y) (p1bvCP_u In h322 h1.1 h2.1)).mp h
  refine (p1bvCP_rep CF In h322 hrC h1 h2 v _).2 ⟨hz₀, hv _ hz₀ ?_⟩
  refine (p1bv_pull_C In h322 h1.1 h2.1 f₀.symm _).symm.trans ?_
  exact pullbackForm_symm_trans f₀.symm ζ

/-- **`A` of `C_{s,j}` is the pull-back of forms.** -/
theorem p1bv_geo_C_out {z : (p1gbΨ D In h322 .sm).O} (hx : x ∈ p1g2V D (.C s j))
    (h1 : x.down.1.1.1 ∈ t4kΛ) (h2 : x.down.1.1.2 ∈ t4kΛ)
    {L : (ΦC).X 0 →L[ℝ] (FS) 0} (hL : P1BvKC s j x.down.1 L)
    (f : (p1bz7Ob D (.C s j) x).Iso (p1bz7Ob D .sm z))
    (v : (p1bcCB CF In h322 s j).rep.L x) (ζ : Form E2 (p1bz7Ob D (.C s j) x).dom)
    (hv : (p1byAt11 CF In h322 hrC s j x h1.1 h2.1).Rep v ζ) (w : (p1gbBsm D In h322).rep.L z)
    (hw : w.1.down = L v.1.down) :
    (p1bz10Sm D In h322 z).Rep w (f.symm.φ.pullbackForm ζ) := by
  have hzx := p1nstTau_eq_of_iso (Φ := p1g2Psi D (.C s j)) (Φ₀ := p1g2Psi D .sm) (q := x)
    (z := z) f
  subst hzx
  have H := p1bv_base_C s j hx
  have hη : ∀ y, IsUnit (p1byLg (ntKEta D.CC x.down.1.2) y) := p1bvC_isUnit _
  obtain ⟨ζ₀, hz, hr, e⟩ := p1bv_real_C_out CF In h322 hrC h1 h2 f hv
  obtain ⟨Ki, hK, hK', hrep⟩ := p1bv_sm_rep D In h322
    (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D .sm) x)
  refine (hrep w _).2 ⟨fun y => ?_, ?_⟩
  · rw [e]; exact p1bvc_geo_anti h1 h2 H hz y
  · rw [e, hw, ← p1bvc_geo_NA hη h1 h2 H hK ζ₀]
    exact hL x hx rfl _ _ (p1bvc_geo_antiB hη h1 h2 H hK hK' hz) hr

/-- **`B` of `C_{s,j}` is the pull-back of forms.** -/
theorem p1bv_geo_C_into {z : (p1gbΨ D In h322 .sm).O} (hx : x ∈ p1g2V D (.C s j))
    (h1 : x.down.1.1.1 ∈ t4kΛ) (h2 : x.down.1.1.2 ∈ t4kΛ)
    {M : (FS) 0 →L[ℝ] (ΦC).X 0} (hM : P1BvKCi s j x.down.1 M)
    (f : (p1bz7Ob D .sm z).Iso (p1bz7Ob D (.C s j) x))
    (w : (p1gbBsm D In h322).rep.L z) (ζ : Form E2 (p1bz7Ob D .sm z).dom)
    (hw : (p1bz10Sm D In h322 z).Rep w ζ) (v : (p1bcCB CF In h322 s j).rep.L x)
    (hv : v.1.down = M w.1.down) :
    (p1byAt11 CF In h322 hrC s j x h1.1 h2.1).Rep v (f.symm.φ.pullbackForm ζ) := by
  have hzx := p1nstTau_eq_of_iso (Φ := p1g2Psi D (.C s j)) (Φ₀ := p1g2Psi D .sm) (q := x)
    (z := z) f.symm
  subst hzx
  have H := p1bv_base_C s j hx
  have hη : ∀ y, IsUnit (p1byLg (ntKEta D.CC x.down.1.2) y) := p1bvC_isUnit _
  obtain ⟨Ki, hK, hK', hrep⟩ := p1bv_sm_rep D In h322
    (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D .sm) x)
  obtain ⟨hz, hr⟩ := (hrep w ζ).1 hw
  refine p1bv_real_C_into CF In h322 hrC h1 h2 f hz fun ζ₀ h₀ e => ?_
  subst e
  have h := hM x hx rfl _ _ (p1bvc_geo_antiK h1 h2 H hK hK' h₀) hr
  rw [hv, ← p1bvc_geo_NB hη h1 h2 H hK ζ₀]
  exact h

/-! ## 4. The data of all charts -/

variable {NF : P1GBNFit D} {TF : P1GBTFit D} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
  (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)

/-- **`P1BvCor` for the realisation `p1byCor`.** -/
theorem p1bv_cor : Nonempty (P1BvCor (NF := NF) (TF := TF) CF In h322 hrN hrT hrC
    (p1byCor CF In h322 hrC)) := by
  choose HC hC using fun s j => p1bv_exists_HC In (D := D) s j
  exact ⟨{
    HC := HC
    secC := fun s j x hx => p1bv_HC_sec CF In h322 hrC s j hx (hC s j x hx).1
    out := fun s j x z f v ζ hv w hw => by
      have hx : x ∈ p1g2V D (.C s j) := ⟨z, ⟨f⟩⟩
      obtain ⟨h1, h2⟩ := p1bv_Λ_C s j hx
      exact p1bv_geo_C_out CF In h322 hrC hx h1 h2 (hC s j x hx).1 f v ζ
        ((p1bvC_rep_ne CF In h322 hrC h1.1 h2.1 hrN hrT).1 hv) w hw
    into := fun s j x z f w ζ hw v hv => by
      have hx : x ∈ p1g2V D (.C s j) := ⟨z, ⟨f.symm⟩⟩
      obtain ⟨h1, h2⟩ := p1bv_Λ_C s j hx
      exact (p1bvC_rep_ne CF In h322 hrC h1.1 h2.1 hrN hrT).2
        (p1bv_geo_C_into CF In h322 hrC hx h1 h2 (hC s j x hx).2 f w ζ hw v hv) }⟩

set_option hygiene false in
local notation "CW" => p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
  (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H

/-- **The ambient fibre maps of all nodal charts**, with the section conditions (`P1Bt5Data`),
whose fibre charts are the pull-back of forms (`P1Bz7ChGeo`) for the realisation `p1byReal`. -/
theorem p1bv_exists_data_all : ∃ H : P1Bt5Data NF In h322,
    P1Bz7ChGeo (p1byReal CF In h322 hrN hrT hrC) (p1bt3Φ (CW)) (p1bt3Φi (CW)) := by
  obtain ⟨HK⟩ := p1bv_cor CF In h322 hrC (NF := NF) (TF := TF) hrN hrT
  exact p1bv_exists_data CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC) HK

/-- **The explicit bundle transitions with their complex linearity**, from the local
representatives of the transitions off the smooth chart (`P1Bz8LocW`) alone. -/
theorem p1bv_ordTrans (HL : P1Bz8LocW CF In h322 hrN hrT hrC (p1byReal CF In h322 hrN hrT hrC)) :
    ∃ T, P1ordTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
        (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC)) T ∧
      P1Bu1CxFor (p1ohJA CF In h322 hrN hrT hrC) T := by
  obtain ⟨H, HG⟩ := p1bv_exists_data_all CF In h322 hrC hrN hrT
  exact ⟨_, p1by_ordTrans' CF In h322 hrN hrT hrC H HG HL⟩

end C

end GWMemoir
