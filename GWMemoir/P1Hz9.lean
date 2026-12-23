import GWMemoir.P1Hz8

/-!
# The fibres of the bundle over a twisted chart on the chain as spaces of forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8) and
Theorem 1.10 (p. 8), for the bundle data `p1hzBd` of `GWMemoir.P1Hz7`.

* `p1hz_class00`, `p1hz_class10`, `p1hz_class01`, `p1hz_class11`, **`p1hz_at_class`**: at every
  point of the chart the relation of `p1hzAt` is a linear bijection of the fibre onto the space of
  the `(0,1)`-forms of class `(2, δ₀)` along the map of the object;
* **`p1hzBd_class`**: the same for the fibre `K_x` of the bundle;
* **`p1hz_exists_bundle`**: at every twisted centre of the class `[ℙ¹]` there is a chart with bundle
  data satisfying all conditions `P1hmBd.Ok 6` whose fibres are these spaces.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Casts -/

section Cast

variable {L : Type 1} [AddCommGroup L] [Module ℝ L] {g : L} {J : L → L}

lemma p1hz_at_map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (e : u = u')
    (P : P1htReal L g J X u) {δ : ℝ} (H : P1WiAt X u δ P.Rep) :
    P1WiAt X u' δ (p1hzMap e P).Rep := by
  subst e; exact H

lemma p1hz_at_obj {n k : ℕ} {d : ℝ} {α β : StableMap omS2 n k d} (e : α = β)
    (P : P1htReal L g J β.dom β.u) {δ : ℝ} (H : P1WiAt β.dom β.u δ P.Rep) :
    P1WiAt α.dom α.u δ (p1hzObj e P).Rep := by
  subst e; exact H

/-- The class on a sphere does not depend on the marked points. -/
lemma p1hz_at_sph {n : ℕ} (w : Fin n → S2) (hw : Injective w) {u : S2 → S2}
    (P : P1htReal L g J sphere3 u) {δ : ℝ} (H : P1WiAt sphere3 u δ P.Rep) :
    P1WiAt (p1nmSph w hw) u δ (p1hzSph w hw P).Rep :=
  P1WiBij.congr (V := Form E2 sphere3) H (fun _ =>
    ⟨fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩,
      fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩⟩) fun _ _ => Iff.rfl

end Cast

/-! ## 2. The four types -/

section Chart

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)
local notation "OC" => p1hhO C isCutoff_stdCutoff D

lemma p1hz_on00 {L : Type 1} [AddCommGroup L] [Module ℝ L] {g : L} {J : L → L} (x : OC)
    (P : P1htReal L g J chain3.X (D.A.act (p1hhU C x.1.2))) {δ : ℝ}
    (H : P1WiAt chain3.X (D.A.act (p1hhU C x.1.2)) δ P.Rep) :
    P1WiAt (p1hhObj00 h x).dom (p1hhObj00 h x).u δ (p1hzOn00 h x P).Rep := H

lemma p1hz_on10 {L : Type 1} [AddCommGroup L] [Module ℝ L] {g : L} {J : L → L} (x : OC)
    (h₁ : x.1.1.1 ≠ 0)
    (P : P1htReal L g J twoSpheres (p1hhMap10 D.A stdCutoff x.1.1.1 (p1hhU C x.1.2))) {δ : ℝ}
    (H : P1WiAt twoSpheres (p1hhMap10 D.A stdCutoff x.1.1.1 (p1hhU C x.1.2)) δ P.Rep) :
    P1WiAt (p1hhObj10 h x h₁).dom (p1hhObj10 h x h₁).u δ (p1hzOn10 h x h₁ P).Rep :=
  p1wi_at_set (X := twoSpheres) _ _ _ H

lemma p1hz_on01 {L : Type 1} [AddCommGroup L] [Module ℝ L] {g : L} {J : L → L} (x : OC)
    (h₂ : x.1.1.2 ≠ 0)
    (P : P1htReal L g J twoSpheres (p1hhMap01 D.A stdCutoff x.1.1.2 (p1hhU C x.1.2))) {δ : ℝ}
    (H : P1WiAt twoSpheres (p1hhMap01 D.A stdCutoff x.1.1.2 (p1hhU C x.1.2)) δ P.Rep) :
    P1WiAt (p1hhObj01 h x h₂).dom (p1hhObj01 h x h₂).u δ (p1hzOn01 h x h₂ P).Rep :=
  p1wi_at_set (X := twoSpheres) _ _ _ H

lemma p1hz_on11 {L : Type 1} [AddCommGroup L] [Module ℝ L] {g : L} {J : L → L} (x : OC)
    (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0)
    (P : P1htReal L g J sphere3 (p1hhMap11 D.A stdCutoff x.1.1.1 x.1.1.2 (p1hhU C x.1.2)))
    {δ : ℝ}
    (H : P1WiAt sphere3 (p1hhMap11 D.A stdCutoff x.1.1.1 x.1.1.2 (p1hhU C x.1.2)) δ P.Rep) :
    P1WiAt (p1hhObj11 h x h₁ h₂).dom (p1hhObj11 h x h₁ h₂).u δ (p1hzOn11 h x h₁ h₂ P).Rep :=
  p1hz_at_sph _ _ P H

/-- The reading of the fibre as a linear map. -/
def p1hzRdL (x : OC) : p1hzL x →ₗ[ℝ] (ntFib C) 0 where
  toFun v := v.1.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma p1hzRdL_surj (x : OC) (w : (ntFib C) 0)
    (hw : p1b3Rho C (p1bcCL C 0 x.1).1 0 w = w) : ∃ v, p1hzRdL x v = w :=
  ⟨⟨ULift.up w, (p1f_mem_LU (ΦC)).2 hw⟩, rfl⟩

lemma p1hz_adm_ch (T : P1hdTw chain3.X) : P1htAdm (X := chain3.X) (NTSph.comp chain3.k) T.c :=
  p1hz_adm T fun w => NTSph.contMDiff_comp chain3.k w

lemma p1hz_Tc_smooth (w : Bool) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1wiTc w : S2 → twoSpheres.S) := by
  cases w
  · exact ContMDiff.inr
  · exact ContMDiff.inl

lemma p1hz_adm_two (T : P1hdTw twoSpheres) : P1htAdm (X := twoSpheres) p1wiTc T.c :=
  p1hz_adm T p1hz_Tc_smooth

include F h in
/-- The untwisted map on the chain is of the class `3`. -/
lemma p1hz_base00 (x : OC) :
    P1WiBase (X := chain3.X) (NTSph.comp chain3.k) (p1byU (ntKEta C x.1.2)) := by
  have h1 := p1wi_base_of_stable C.h0 (α := p1hhObj00 h x) (c := NTSph.comp chain3.k)
    (p1wiComps_comp chain3.k) (NTSph.ntJ_comp chain3.k)
  have h2 := p1hz_untw (X := chain3.X) (p1wiComps_comp chain3.k) (p1hz_adm_ch D.A)
    (u := p1hhU C x.1.2) ⟨h1.cont, h1.reg, h1.node⟩
  rwa [← p1hz_U F x] at h2

include F h in
/-- The untwisted glued map of type `10` is of the class `3`. -/
lemma p1hz_base10 (x : OC) (h₁ : x.1.1.1 ≠ 0) : P1WiBase (X := twoSpheres) p1wiTc
    (p1cgGl10 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1) := by
  have h1 := p1wi_base_of_stable C.h0 (α := p1hhObj10 h x h₁) (c := p1wiTc)
    p1wiTc_comps p1wiTc_J
  have h2 := p1hz_untw (X := twoSpheres) p1wiTc_comps
    (p1hz_adm_two (p1hhT10 (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x))))
    (u := p1cgGl10 (p1hhU C x.1.2) stdCutoff x.1.1.1) ⟨h1.cont, h1.reg, h1.node⟩
  rwa [← p1hz_U F x] at h2

include F h in
/-- The untwisted glued map of type `01` is of the class `3`. -/
lemma p1hz_base01 (x : OC) (h₂ : x.1.1.2 ≠ 0) : P1WiBase (X := twoSpheres) p1wiTc
    (p1cgGl01 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.2) := by
  have h1 := p1wi_base_of_stable C.h0 (α := p1hhObj01 h x h₂) (c := p1wiTc)
    p1wiTc_comps p1wiTc_J
  have h2 := p1hz_untw (X := twoSpheres) p1wiTc_comps
    (p1hz_adm_two (p1hhT01 (p1hz_flat h) (p1hz_exp h h₂ (p1hh_lt₂ x))))
    (u := p1cgGl01 (p1hhU C x.1.2) stdCutoff x.1.1.2) ⟨h1.cont, h1.reg, h1.node⟩
  rwa [← p1hz_U F x] at h2

include h in
lemma p1hz_adm11 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) :
    P1htAdm (X := sphere3) p1htSc (p1hhC11 D.A x.1.1.1 x.1.1.2) :=
  p1hz_adm (p1hzT11 (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x)) (p1hz_c_le h h₁ (p1hh_lt₁ x))
    (p1hz_exp h h₂ (p1hh_lt₂ x))) fun _ => contMDiff_id

include F h in
/-- The untwisted glued map of type `11` is of the class `3`. -/
lemma p1hz_base11 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) :
    P1WiBase (X := sphere3) p1htSc
      (p1cgGl11 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 x.1.1.2) := by
  have h1 := p1wi_base_of_stable C.h0 (α := p1hhObj11 h x h₁ h₂)
    (c := fun _ : Unit => (id : S2 → S2)) p1wiComps_id fun _ _ => rfl
  have h2 := p1hz_untw (X := sphere3) p1wiComps_id (p1hz_adm11 h x h₁ h₂)
    (u := p1cgGl11 (p1hhU C x.1.2) stdCutoff x.1.1.1 x.1.1.2) ⟨h1.cont, h1.reg, h1.node⟩
  rwa [← p1hz_U F x] at h2

/-- **The fibres over `(0, 0, η)`.** -/
theorem p1hz_class00 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) :
    P1WiAt (p1hhObj5 h x).dom (p1hhObj5 h x).u (C.δ 0) (p1hzAt00 F h x h₁ h₂).Rep := by
  refine p1hz_at_obj (p1hhObj5_of_00 h x h₁ h₂) _ ?_
  have H := (p1hz_reg F x).1
  set η : Section E2 chain3.X := ntKEta C x.1.2 with hη
  have hu : p1byU η = ntExp ntCentre3 C.L η := by rw [F.hL]
  have hB : P1WiBase (X := chain3.X) (NTSph.comp chain3.k) (ntExp ntCentre3 C.L η) :=
    hu ▸ p1hz_base00 F h x
  have hs : Surjective (p1hzRdL x) := fun w => p1hzRdL_surj x w (by
    have e : (p1bcCL C 0 x.1).1 = 0 := funext fun i => by
      rcases p1bw9_fin2 i with rfl | rfl
      · exact h₁
      · exact h₂
    have e0 : x.1.1 = 0 := Prod.ext h₁ h₂
    change (ΦC).P x.1.1 0 w = w
    rw [e0]; exact (ΦC).zero w)
  have hJ := NTSph.ntJ_comp chain3.k
  have hT : P1WiTrs (X := chain3.X) (NTSph.comp chain3.k) ntCentre3.fold
      (ntExp ntCentre3 C.L η) fun y => C.L.transport jStd (ntCentre3.fold y) (η y) := by
    have h2 := p1wi_trs_N (p1wi_base_fold (c := ntCentre3)) hB η fun y => by
      change C.L.ex ⟨ntCentre3.fold y, η y⟩ = _; rw [F.hL]
    rw [F.hL] at h2 ⊢; exact h2
  have h2 := p1wi_at_val (h0 := C.h0) (hmono := C.hmono) (p1wiComps_comp chain3.k) hJ
    p1wi_base_fold hB (p1wi_atl_tree C) (fun z => Ring.mul_inverse_cancel _ (H.unit z))
    (fun z => Ring.inverse_mul_cancel _ (H.unit z))
    (fun z => C.L.transport_comp_J jStd (ntCentre3.fold z) (η z)) hT
    ((fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono).subtype.comp (p1hzRdL x)) fun v =>
      ⟨fun hv => (hs ⟨v, hv⟩).imp fun l hl => congrArg Subtype.val hl,
        fun ⟨l, hl⟩ => hl ▸ (p1hzRdL x l).2⟩
  have h3 := p1ht_at_act (X := chain3.X) (p1wiComps_comp chain3.k) (p1hz_adm_ch D.A) hJ hB C.h0 h2
  exact p1hz_on00 h x _ (p1hz_at_map (X := chain3.X) (p1hz_map00 F x) (p1hzR00 F h x h₁ h₂) h3)

/-- The class for the realisation of type `10`. -/
theorem p1hz_classR10 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) :
    P1WiAt twoSpheres (fun y => p1Mob (p1hhC10 D.A x.1.1.1 y)
      (p1cgGl10 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 y)) (C.δ 0) (p1hzR10 F h x h₁ h₂).Rep :=
        by
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  have ha : x.1.1.1 ∈ t4kΛ := ⟨h₁, p1hh_half₁ x⟩
  have hE := p1hz_base00 F h x
  have hG := p1hz_base10 F h x h₁
  have K := p1hzC10 (p := p1bcCL C 0 x.1) F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1
    (p1hz_half x) hr.2 (p1hz_base00 F h x) h₁ h₂ (p1hz_base10 F h x h₁)
  exact p1hz_real_at (X := twoSpheres) p1wiTc_comps p1wiTc_J hG F.h1 hd.2.1 (p1hz_half x)
    (p1hzRd x) (p1hzRdL x) (fun _ => rfl) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl) _
    (p1hzA10 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
    (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x) (p1hhT10 (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁
      x))) (p1hz_mdiff10 F h x h₁)
    (p1hz_H10 _ _ (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x))) (p1hzRd_g F h x) K (p1hzRdL_surj x)
      (p1hz_adm_two (p1hhT10 (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x))))

/-- **The fibres over `(a₁, 0, η)`**, `a₁ ≠ 0`. -/
theorem p1hz_class10 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) :
    P1WiAt (p1hhObj5 h x).dom (p1hhObj5 h x).u (C.δ 0) (p1hzAt10 F h x h₁ h₂).Rep := by
  have k1 := p1hz_at_map (X := twoSpheres) (p1hz_map10 F x) (p1hzR10 F h x h₁ h₂)
    (p1hz_classR10 F h x h₁ h₂)
  have k2 := p1hz_on10 h x h₁ (p1hzMap (p1hz_map10 F x) (p1hzR10 F h x h₁ h₂)) k1
  exact p1hz_at_obj (p1hhObj5_of_10 h x h₁ h₂)
    (p1hzOn10 h x h₁ (p1hzMap (p1hz_map10 F x) (p1hzR10 F h x h₁ h₂))) k2

/-- The class for the realisation of type `01`. -/
theorem p1hz_classR01 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) :
    P1WiAt twoSpheres (fun y => p1Mob (p1hhC01 D.A x.1.1.2 y)
      (p1cgGl01 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.2 y)) (C.δ 0) (p1hzR01 F h x h₁ h₂).Rep :=
        by
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  have ha : x.1.1.2 ∈ t4kΛ := ⟨h₂, p1hh_half₂ x⟩
  have hE := p1hz_base00 F h x
  have hG := p1hz_base01 F h x h₂
  have K := p1hzC01 (p := p1bcCL C 0 x.1) F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1
    (p1hz_half x) hr.2 (p1hz_base00 F h x) h₁ h₂ (p1hz_base01 F h x h₂)
  exact p1hz_real_at (X := twoSpheres) p1wiTc_comps p1wiTc_J hG F.h1 hd.2.1 (p1hz_half x)
    (p1hzRd x) (p1hzRdL x) (fun _ => rfl) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl) _
    (p1hzA01 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
    (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x) (p1hhT01 (p1hz_flat h) (p1hz_exp h h₂ (p1hh_lt₂
      x))) (p1hz_mdiff01 F h x h₂)
    (p1hz_H01 _ _ (p1hz_flat h) (p1hz_exp h h₂ (p1hh_lt₂ x))) (p1hzRd_g F h x) K (p1hzRdL_surj x)
      (p1hz_adm_two (p1hhT01 (p1hz_flat h) (p1hz_exp h h₂ (p1hh_lt₂ x))))

/-- **The fibres over `(0, a₂, η)`**, `a₂ ≠ 0`. -/
theorem p1hz_class01 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) :
    P1WiAt (p1hhObj5 h x).dom (p1hhObj5 h x).u (C.δ 0) (p1hzAt01 F h x h₁ h₂).Rep := by
  have k1 := p1hz_at_map (X := twoSpheres) (p1hz_map01 F x) (p1hzR01 F h x h₁ h₂)
    (p1hz_classR01 F h x h₁ h₂)
  have k2 := p1hz_on01 h x h₂ (p1hzMap (p1hz_map01 F x) (p1hzR01 F h x h₁ h₂)) k1
  exact p1hz_at_obj (p1hhObj5_of_01 h x h₁ h₂)
    (p1hzOn01 h x h₂ (p1hzMap (p1hz_map01 F x) (p1hzR01 F h x h₁ h₂))) k2

/-- The class for the realisation of type `11`. -/
theorem p1hz_classR11 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) :
    P1WiAt sphere3 (fun y => p1Mob (p1hhC11 D.A x.1.1.1 x.1.1.2 y)
      (p1cgGl11 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 x.1.1.2 y)) (C.δ 0) (p1hzR11 F h x h₁
        h₂).Rep := by
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  have ha₁ : x.1.1.1 ∈ t4kΛ := ⟨h₁, p1hh_half₁ x⟩
  have ha₂ : x.1.1.2 ∈ t4kΛ := ⟨h₂, p1hh_half₂ x⟩
  have hE := p1hz_base00 F h x
  have hG := p1hz_base10 F h x h₁
  have hU := p1hz_base11 F h x h₁ h₂
  have K := p1hzC11 (p := p1bcCL C 0 x.1) F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1
    (p1hz_half x) hr.2 (p1hz_base00 F h x) h₁ h₂ (p1hz_base10 F h x h₁) (p1hz_base11 F h x h₁ h₂)
  exact p1hz_real_at (X := sphere3) p1wiComps_id p1htSc_J hU F.h1 hd.2.1 (p1hz_half x)
    (p1hzRd x) (p1hzRdL x) (fun _ => rfl) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl) _
    (p1hzA11 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
    (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x) (p1hzT11 (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁
      x)) (p1hz_c_le h h₁ (p1hh_lt₁ x))
      (p1hz_exp h h₂ (p1hh_lt₂ x))) (p1hz_mdiff11 F h x h₁ h₂)
    (p1hz_H11' (p1by_unit F.hL hr.1) ha₁ ha₂ (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x))
      (p1hz_exp h h₂ (p1hh_lt₂ x)) (p1hz_c_le h h₁ (p1hh_lt₁ x)) _ rfl) (p1hzRd_g F h x) K
        (p1hzRdL_surj x) (p1hz_adm11 h x h₁ h₂)

/-- **The fibres over `(a₁, a₂, η)`**, `a₁, a₂ ≠ 0`. -/
theorem p1hz_class11 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) :
    P1WiAt (p1hhObj5 h x).dom (p1hhObj5 h x).u (C.δ 0) (p1hzAt11 F h x h₁ h₂).Rep := by
  have k1 := p1hz_at_map (X := sphere3) (p1hz_map11 F x) (p1hzR11 F h x h₁ h₂)
    (p1hz_classR11 F h x h₁ h₂)
  have k2 := p1hz_on11 h x h₁ h₂ (p1hzMap (p1hz_map11 F x) (p1hzR11 F h x h₁ h₂)) k1
  exact p1hz_at_obj (p1hhObj5_of_11 h x h₁ h₂)
    (p1hzOn11 h x h₁ h₂ (p1hzMap (p1hz_map11 F x) (p1hzR11 F h x h₁ h₂))) k2

/-- **At every point of the chart the fibre is the space of the `(0,1)`-forms of class `(2, δ₀)`**
along the map of the object. -/
theorem p1hz_at_class (x : OC) :
    P1WiAt (p1hhObj h x).dom (p1hhObj h x).u (C.δ 0) (p1hzAt F h x).Rep := by
  have H : P1WiAt (p1hhObj5 h x).dom (p1hhObj5 h x).u (C.δ 0) (p1hzAt5 F h x).Rep := by
    by_cases h₁ : x.1.1.1 = 0
    · by_cases h₂ : x.1.1.2 = 0
      · rw [p1hzAt5, dif_pos h₁, dif_pos h₂]; exact p1hz_class00 F h x h₁ h₂
      · rw [p1hzAt5, dif_pos h₁, dif_neg h₂]; exact p1hz_class01 F h x h₁ h₂
    · by_cases h₂ : x.1.1.2 = 0
      · rw [p1hzAt5, dif_neg h₁, dif_pos h₂]; exact p1hz_class10 F h x h₁ h₂
      · rw [p1hzAt5, dif_neg h₁, dif_neg h₂]; exact p1hz_class11 F h x h₁ h₂
  exact p1wi_at_forget (X := (p1hhObj5 h x).dom) (p1cdLab D.lab) H

/-! ## 3. The bundle -/

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hhOb C isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

local notation "𝒜" => p1hzBd F h haut hs

/-- The representation of forms by the vectors of the fibre `K_x`. -/
theorem p1hz_hpRep_iff (x : (𝒜).toB.O) (v : (𝒜).toB.p ⁻¹' {x})
    (ξ : Form E2 ((𝒜).toB.ob x).dom) :
    P1hpRep (𝒜).toB x v ξ ↔ (p1hzAt F h (ULift.down x)).Rep ((𝒜).D.fiber x v) ξ := by
  obtain ⟨k, rfl⟩ := v
  exact p1hpRep_iff (p1hzBd_good F h haut hs) k ξ

/-- **The fibre of the bundle over `x` is the space of the `(0,1)`-forms of class `(2, δ₀)`** along
the map of the object over `x`. -/
theorem p1hzBd_class (x : (𝒜).toB.O) :
    letI := (𝒜).D.addK x
    letI := (𝒜).D.modK x
    P1WiAt ((𝒜).toB.ob x).dom ((𝒜).toB.ob x).u (C.δ 0) (P1hpRep (𝒜).toB x) := by
  let := (𝒜).D.addK x
  let := (𝒜).D.modK x
  exact P1WiAt.congr (p1ht_bij_equiv (p1hz_at_class F h (ULift.down x))
    ((𝒜).D.fiber x).toLinearEquiv) fun v ζ => (p1hz_hpRep_iff F h haut hs x v ζ).symm

end Chart

/-- **The bundle over a chart at every twisted centre of the class `[ℙ¹]` on the chain**: all
conditions `P1hmBd.Ok` with index `6`, with fibres the spaces of the `(0,1)`-forms of class
`(2, δ₀)`. -/
theorem p1hz_exists_bundle : ∃ C : NTChart chain3 ntCentre3, (∀ j, C.A.s0 j = 1) ∧
    C.L = p1NLoc ∧ C.δ = nodeWeights ∧ ∀ (A : P1hdTw chain3.X), P1hhCls A →
      ∀ (lab : Equiv.Perm (Fin 3)) (t : ℝ), 0 < t →
        ∃ (D : P1hhDat) (f : (chain3Dom lab).Iso (chain3Dom lab)) (h : P1hhOK C D)
          (F : P1hzFit C D.r)
          (haut : ∀ α ∈ ⋃ _ : Unit, p1hhOb C isCutoff_stdCutoff h,
            ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α),
          let B := p1hzBd F h haut (subset_iUnion (fun _ : Unit =>
            p1hhOb C isCutoff_stdCutoff h) ())
          D.lab = lab ∧ D.r ≤ t ∧ D.s ≤ t ∧
            (∀ y : chain3.X.S, p1hhV D.A y = p1hhV A (f.φ y)) ∧ B.Ok 6 ∧
            ∀ x : B.toB.O,
              letI := B.D.addK x
              letI := B.D.modK x
              P1WiAt (B.toB.ob x).dom (B.toB.ob x).u (C.δ 0) (P1hpRep B.toB x) := by
  obtain ⟨C, h1, hL, hδ, H⟩ := p1hz_exists_ok
  refine ⟨C, h1, hL, hδ, fun A hA lab t ht => ?_⟩
  obtain ⟨D, f, h, F, haut, hl, hr, hs, hV, hO⟩ := H A hA lab t ht
  exact ⟨D, f, h, F, haut, hl, hr, hs, hV, hO, fun x => p1hzBd_class F h haut _ x⟩

end GWMemoir
