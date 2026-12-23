import GWMemoir.P1Kg2
import GWMemoir.P1Kd2

/-!
# The charts on the chain of the small families and the charts with a constant twist

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 2.55 and
Proposition 3.12.

* `p1kg_glu_iff`, `p1kg_zero_rep`: for a constant twist the relation "the vector represents the
  form" along `M_c ∘ G` is the one of the untwisted chart;
* `p1kg_eqRep`, `p1kg_objRep`: this relation on equal objects;
* `p1kg_C_obj5`: for a constant twist the object is the one of the untwisted chart;
* `p1kg_C_rep`: the two relations agree at every point;
* **`p1kg_C`**: the two charts at the same centre are comparable, with forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Constant twists -/

section Const

variable {m : ℕ} {Y : NodalSurface m} {c : Y.S → p1Conf3} {κ : p1Conf3} (hc : ∀ y, c y = κ)

include hc in
lemma p1kg_Di_const (G : Y.S → S2) (ζ : Form E2 Y) :
    (fun y => (p1htDi c G y).comp (ζ y)) = p1byDi (p1MobAut κ) G ζ := by
  obtain rfl : c = fun _ => κ := funext hc
  rfl

include hc in
/-- The anti-linearity along `M_c ∘ G` and along `G`. -/
lemma p1kg_anti_const (G : Y.S → S2) (ζ : Form E2 Y) (y : Y.S) :
    ζ y ∈ Y.antiLinearForms jStd (p1Mob κ (G y)) y ↔
      (p1htDi c G y).comp (ζ y) ∈ Y.antiLinearForms jStd (G y) y := by
  have e : p1Mob κ (G y) = p1Mob (c y) (G y) := by rw [hc]
  rw [e]
  exact ⟨p1htDi_anti (X := Y) (c := c) (u := G) (y := y) (ζ := ζ y),
    p1ka3_anti_of_Di (X := Y) (c := c) (u := G) (y := y) (ζ := ζ y)⟩

variable {C : NTChart chain3 ntCentre3}

include hc in
/-- The relation along the glued maps. -/
lemma p1kg_glu_iff (G : Y.S → S2) (B : Form E2 Y → Form E2 chain3.X)
    (w : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0) (ζ : Form E2 Y) :
    ((∀ y : Y.S, (jStd.J ((p1MobAut κ).φ (G y))).comp (ζ y) = -((ζ y).comp (Y.j.J y))) ∧
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (B (p1byDi (p1MobAut κ) G ζ)) w) ↔
    ((∀ y : Y.S, (jStd.J (p1bxId.φ (G y))).comp ((p1htDi c G y).comp (ζ y)) =
        -(((p1htDi c G y).comp (ζ y)).comp (Y.j.J y))) ∧
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (B (p1byDi p1bxId G fun y => (p1htDi c G y).comp (ζ y))) w) := by
  rw [p1hz_Di_id, p1kg_Di_const hc]
  refine and_congr_left fun _ => forall_congr' fun y => ?_
  have h := p1kg_anti_const hc G ζ y
  rw [NodalSurface.mem_antiLinearForms, NodalSurface.mem_antiLinearForms] at h
  constructor
  · exact fun k => ContinuousLinearMap.ext (h.1 fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) k)
  · exact fun k => ContinuousLinearMap.ext (h.2 fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) k)

/-- The relation of the untwisted chart over `a = 0` on the chain. -/
lemma p1kg_zero_rep {c : NTCentre chain3} {C : NTChart chain3 c} (hcap : NTNodeDiscs c)
    {y : (ntEuSc C) 0} (H : NTZeroHypO C hcap y) (N : HolAutS2) {L : Type 1} {g₀ : L} {J : L → L}
    (rd : L → (ntFib C) 0) (hinj : Injective rd) (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (hg : rd g₀ = ntN C hcap y) (v : L) (ζ : Form E2 chain3.X) :
    (p1bz13Zero C hcap H N rd hinj hrJ hg).Rep v ζ ↔
      (∀ z, ζ z ∈ chain3.X.antiLinearForms jStd (N.φ (ntExp c C.L (ntKEta C y) z)) z) ∧
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (fun z => (Ring.inverse (C.L.transport jStd (c.fold z) (ntKEta C y z))).comp
            (p1byDi N (ntExp c C.L (ntKEta C y)) ζ z)) (rd v).1 := by
  have key : ∀ Ki : chain3.X.S → E2 →L[ℝ] E2,
      (∀ z, (Ki z).comp ((N.d (C.L.ex ⟨c.fold z, ntKEta C y z⟩)).comp
        (C.L.transport jStd (c.fold z) (ntKEta C y z))) = ContinuousLinearMap.id ℝ E2) →
      (fun z => (Ki z).comp (ζ z)) = fun z =>
        (Ring.inverse (C.L.transport jStd (c.fold z) (ntKEta C y z))).comp
            (p1byDi N (ntExp c C.L (ntKEta C y)) ζ z) := by
    intro Ki hK
    funext z
    refine ContinuousLinearMap.ext fun w => ?_
    set Γ := C.L.transport jStd (c.fold z) (ntKEta C y z) with hΓ
    set p := C.L.ex ⟨c.fold z, ntKEta C y z⟩ with hp
    have h1 : N.d p (Γ (Ring.inverse Γ ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ p) : E2 →L[ℝ] E2)
        (ζ z w)))) = ζ z w := by
      have h2 := congrArg (fun T : E2 →L[ℝ] E2 =>
        T ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ p) : E2 →L[ℝ] E2) (ζ z w)))
        (Ring.mul_inverse_cancel _ (H.unit z))
      refine (congrArg (N.d p) h2).trans ?_
      have h3 := N.d_dψ (N.φ p) (ζ z w)
      rw [N.left] at h3
      exact h3
    have h4 := congrArg (fun T : E2 →L[ℝ] E2 => T (Ring.inverse Γ
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ p) : E2 →L[ℝ] E2) (ζ z w)))) (hK z)
    exact (congrArg (Ki z) h1).symm.trans h4
  have hex : ∃ Ki : chain3.X.S → E2 →L[ℝ] E2,
      (∀ z, (Ki z).comp ((N.d (C.L.ex ⟨c.fold z, ntKEta C y z⟩)).comp
        (C.L.transport jStd (c.fold z) (ntKEta C y z))) = ContinuousLinearMap.id ℝ E2) ∧
      ((p1bz13Zero C hcap H N rd hinj hrJ hg).Rep v ζ ↔
        (∀ z, ζ z ∈ chain3.X.antiLinearForms jStd (N.φ (ntExp c C.L (ntKEta C y) z)) z) ∧
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (fun z => (Ki z).comp (ζ z)) (rd v).1) :=
    ⟨_, fun z => (p1bz10_tr N C.L (c.fold z) (ntKEta C y z) (H.unit z)).choose_spec.2, Iff.rfl⟩
  obtain ⟨Ki, h1, h2⟩ := hex
  rw [h2, key Ki h1]

end Const

/-! ## 2. Equal objects -/

section Eq

variable {L : Type 1} {g₀ g : L} {J : L → L} {n : ℕ} {d : ℝ} {α β : StableMap omS2 n 3 d}

lemma p1kg_form_ex (e : α = β) (ζ : Form E2 α.dom) : ∃ ζ₀ : Form E2 β.dom, HEq ζ ζ₀ := by
  subst e; exact ⟨ζ, HEq.rfl⟩

lemma p1kg_eqRep (e : α = β) (P : P1Bz10At L g₀ J β.dom β.u) (v : L) {ζ : Form E2 α.dom}
    {ζ₀ : Form E2 β.dom} (h : HEq ζ ζ₀) : (p1bz13Eq e P).Rep v ζ ↔ P.Rep v ζ₀ := by
  subst e; obtain rfl := eq_of_heq h; exact Iff.rfl

lemma p1kg_objRep [Zero L] (e : α = β) (P : P1htReal L g J β.dom β.u) (v : L) {ζ : Form E2 α.dom}
    {ζ₀ : Form E2 β.dom} (h : HEq ζ ζ₀) : (p1hzObj e P).Rep v ζ ↔ P.Rep v ζ₀ := by
  subst e; obtain rfl := eq_of_heq h; exact Iff.rfl

lemma p1kg_mapRep [Zero L] {m : ℕ} {Y : NodalSurface m} {u u' : Y.S → S2} (e : u = u')
    (P : P1htReal L g J Y u) (v : L) (ζ : Form E2 Y) : (p1hzMap e P).Rep v ζ ↔ P.Rep v ζ := by
  subst e; exact Iff.rfl

/-- The relation on an equal object, read along the map of this object. -/
lemma p1kg_eqMap (e : α = β) {G : β.dom.S → S2} (hG : β.u = G)
    (P : P1Bz10At L g₀ J β.dom G) (v : L) {ζ : Form E2 α.dom}
    {ζ₀ : Form E2 β.dom} (h : HEq ζ ζ₀) :
    (p1bz13Eq e (p1bz13Map hG P)).Rep v ζ ↔ P.Rep v ζ₀ := by
  subst e; subst hG; obtain rfl := eq_of_heq h; exact Iff.rfl

/-- On equal objects with unique isomorphisms the pull-back is the form itself. -/
lemma p1kg_heq (e : α = β) (hu : ∀ g : α.Iso α, g = StableMap.Iso.refl α) (f : α.Iso β)
    (ζ : Form E2 α.dom) : HEq ζ (f.symm.φ.pullbackForm ζ) := by
  subst e
  rw [hu f]
  exact heq_of_eq (NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ).symm

end Eq

/-! ## 3. The objects and the forms -/

section Tw

variable {A : P1hdTw chain3.X} {κ : p1Conf3} (hT : ∀ y, A.c y = κ)

include hT in
lemma p1kg_C10 (a : ℂ) (y : twoSpheres.S) : p1hhC10 A a y = κ := by
  rcases y with y | y
  · exact p1kg_hfC (fun z => by rcases z with z | z <;> exact hT _) a _
  · exact hT _

include hT in
lemma p1kg_C01 (a : ℂ) (y : twoSpheres.S) : p1hhC01 A a y = κ := by
  rcases y with y | y
  · exact hT _
  · exact p1kg_hfC (fun z => by rcases z with z | z <;> exact hT _) a _

include hT in
lemma p1kg_C11 (a b : ℂ) (y : S2) : p1hhC11 A a b y = κ := by
  unfold p1hhC11
  split_ifs
  · exact p1kg_hfC (fun z => by rcases z with z | z <;> exact hT _) a _
  · exact hT _

end Tw

section CW

variable {X : P1zbFam} (HX : P1zbIn X) (s : Fin 3) (j : Fin X.nC) {D : P1hhDat}

section Small

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)
  {s : Fin 3} {j : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}
  {NF : P1GBNFit D} {TF : P1GBTFit D} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
  (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)

/-- The relation of an untwisted chart at the points `(0, a₂)`. -/
lemma p1kg_rep01 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0)
    (v : (p1bcCB CF In h322 s j).rep.L x) (ζ : Form E2 (p1bz7Ob D (.C s j) x).dom) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ ↔ (p1byAt01 CF In h322 hrC s j x h1 h2).Rep v ζ := by
  have h0 : ¬ x.down.1.1 = 0 := fun h => h2 (congrArg Prod.snd h)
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
  rw [e2, dif_pos h1, dif_neg h2]

/-- The relation of an untwisted chart at the points `(0, 0)`. -/
lemma p1kg_rep00 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 = 0) (h0 : x.down.1.1 = 0)
    (v : (p1bcCB CF In h322 s j).rep.L x) (ζ : Form E2 (p1bz7Ob D (.C s j) x).dom) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ ↔ (p1bz13Eq (p1CObj_of_00 (D.hRC s j) isCutoff_stdCutoff
        (p1cuPt x.down) h1 h2) (p1bz13Forget (n := 5) (p1bz13C00 CF In h322 s j
          ((hrC s j).trans (p1bw12Rad_le_C D)) x h0) (Function.Embedding.refl _))).Rep v ζ := by
  have e1 : p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x = p1bz13C0 CF In h322 s j ((hrC s j).trans (p1bw12Rad_le_C D)) x h0 := dif_pos h0
  rw [e1]
  exact Iff.rfl

variable {Dh : P1hhDat} (F : P1hzFit D.CC Dh.r) (h : P1hhOK D.CC Dh)
  (hT : ∀ y, Dh.A.c y = D.κC s j) (y : p1hhO D.CC isCutoff_stdCutoff Dh)

lemma p1kg_on00 {L : Type 1} [Zero L] {g : L} {J : L → L} (P) (v : L)
    (ζ : Form E2 (p1hhObj00 h y).dom) :
    (p1hzOn00 (g := g) (J := J) h y P).Rep v ζ ↔ P.Rep v ζ := Iff.rfl

lemma p1kg_on01 {L : Type 1} [Zero L] {g : L} {J : L → L} (h₂) (P) (v : L)
    (ζ : Form E2 (p1hhObj01 h y h₂).dom) :
    (p1hzOn01 (g := g) (J := J) h y h₂ P).Rep v ζ ↔ P.Rep v ζ := Iff.rfl

lemma p1kg_on10 {L : Type 1} [Zero L] {g : L} {J : L → L} (h₁) (P) (v : L)
    (ζ : Form E2 (p1hhObj10 h y h₁).dom) :
    (p1hzOn10 (g := g) (J := J) h y h₁ P).Rep v ζ ↔ P.Rep v ζ := Iff.rfl

lemma p1kg_on11 {L : Type 1} [Zero L] {g : L} {J : L → L} (h₁ h₂) (P) (v : L)
    (ζ : Form E2 (p1hhObj11 h y h₁ h₂).dom) :
    (p1hzOn11 (g := g) (J := J) h y h₁ h₂ P).Rep v ζ ↔ P.Rep v ζ := Iff.rfl

lemma p1kg_ch01 {L : Type 1} [Zero L] {g : L} {J : L → L} (h₁ : y.1.1.1 = 0) (h₂ : y.1.1.2 ≠ 0)
    {u : twoSpheres.S → S2} (e : u = p1hhMap01 Dh.A stdCutoff y.1.1.2 (p1hhU D.CC y.1.2))
    (R : P1htReal L g J twoSpheres u) (v : L)
    {ζ : Form E2 (p1hhObj5 h y).dom} {ζ₀ : Form E2 (p1hhObj01 h y h₂).dom} (k : HEq ζ ζ₀) :
    (p1hzObj (p1hhObj5_of_01 h y h₁ h₂) (p1hzOn01 h y h₂ (p1hzMap e R))).Rep v ζ ↔ R.Rep v ζ₀ := by
  refine (p1kg_objRep _ _ v k).trans ?_
  refine (p1kg_on01 h y h₂ (p1hzMap e R) v ζ₀).trans ?_
  exact p1kg_mapRep (Y := twoSpheres) e R v ζ₀

lemma p1kg_ch10 {L : Type 1} [Zero L] {g : L} {J : L → L} (h₁ : y.1.1.1 ≠ 0) (h₂ : y.1.1.2 = 0)
    {u : twoSpheres.S → S2} (e : u = p1hhMap10 Dh.A stdCutoff y.1.1.1 (p1hhU D.CC y.1.2))
    (R : P1htReal L g J twoSpheres u) (v : L)
    {ζ : Form E2 (p1hhObj5 h y).dom} {ζ₀ : Form E2 (p1hhObj10 h y h₁).dom} (k : HEq ζ ζ₀) :
    (p1hzObj (p1hhObj5_of_10 h y h₁ h₂) (p1hzOn10 h y h₁ (p1hzMap e R))).Rep v ζ ↔ R.Rep v ζ₀ := by
  refine (p1kg_objRep _ _ v k).trans ?_
  refine (p1kg_on10 h y h₁ (p1hzMap e R) v ζ₀).trans ?_
  exact p1kg_mapRep (Y := twoSpheres) e R v ζ₀

lemma p1kg_ch11 {L : Type 1} [Zero L] {g : L} {J : L → L} (h₁ : y.1.1.1 ≠ 0) (h₂ : y.1.1.2 ≠ 0)
    {u : S2 → S2} (e : u = p1hhMap11 Dh.A stdCutoff y.1.1.1 y.1.1.2 (p1hhU D.CC y.1.2))
    (R : P1htReal L g J sphere3 u) (v : L)
    {ζ : Form E2 (p1hhObj5 h y).dom} {ζ₀ : Form E2 (p1hhObj11 h y h₁ h₂).dom} (k : HEq ζ ζ₀) :
    (p1hzObj (p1hhObj5_of_11 h y h₁ h₂) (p1hzOn11 h y h₁ h₂ (p1hzMap e R))).Rep v ζ ↔ R.Rep v ζ₀ := by
  refine (p1kg_objRep _ _ v k).trans ?_
  refine (p1kg_on11 h y h₁ h₂ (p1hzMap e R) v ζ₀).trans ?_
  exact p1kg_mapRep (Y := sphere3) e R v ζ₀

lemma p1kg_tw01 (h₁ : y.1.1.1 = 0) (h₂ : y.1.1.2 ≠ 0) (v : p1hzL y)
    {ζ : Form E2 (p1hhObj h y).dom} {ζ₀ : Form E2 (p1hhObj01 h y h₂).dom} (k : HEq ζ ζ₀) :
    (p1hzAt F h y).Rep v ζ ↔ (p1hzR01 F h y h₁ h₂).Rep v ζ₀ := by
  change (p1hzAt5 F h y).Rep v ζ ↔ _
  rw [p1hzAt5, dif_pos h₁, dif_neg h₂, p1hzAt01]
  exact p1kg_ch01 h y h₁ h₂ (p1hz_map01 F y) (p1hzR01 F h y h₁ h₂) v k

lemma p1kg_tw10 (h₁ : y.1.1.1 ≠ 0) (h₂ : y.1.1.2 = 0) (v : p1hzL y)
    {ζ : Form E2 (p1hhObj h y).dom} {ζ₀ : Form E2 (p1hhObj10 h y h₁).dom} (k : HEq ζ ζ₀) :
    (p1hzAt F h y).Rep v ζ ↔ (p1hzR10 F h y h₁ h₂).Rep v ζ₀ := by
  change (p1hzAt5 F h y).Rep v ζ ↔ _
  rw [p1hzAt5, dif_neg h₁, dif_pos h₂, p1hzAt10]
  exact p1kg_ch10 h y h₁ h₂ (p1hz_map10 F y) (p1hzR10 F h y h₁ h₂) v k

lemma p1kg_tw11 (h₁ : y.1.1.1 ≠ 0) (h₂ : y.1.1.2 ≠ 0) (v : p1hzL y)
    {ζ : Form E2 (p1hhObj h y).dom} {ζ₀ : Form E2 (p1hhObj11 h y h₁ h₂).dom} (k : HEq ζ ζ₀) :
    (p1hzAt F h y).Rep v ζ ↔ (p1hzR11 F h y h₁ h₂).Rep v ζ₀ := by
  change (p1hzAt5 F h y).Rep v ζ ↔ _
  rw [p1hzAt5, dif_neg h₁, dif_neg h₂, p1hzAt11]
  exact p1kg_ch11 h y h₁ h₂ (p1hz_map11 F y) (p1hzR11 F h y h₁ h₂) v k

lemma p1kg_tw00 (h₁ : y.1.1.1 = 0) (h₂ : y.1.1.2 = 0) (v : p1hzL y)
    {ζ : Form E2 (p1hhObj h y).dom} {ζ₀ : Form E2 (p1hhObj00 h y).dom} (k : HEq ζ ζ₀) :
    (p1hzAt F h y).Rep v ζ ↔ (p1hzR00 F h y h₁ h₂).Rep v ζ₀ := by
  change (p1hzAt5 F h y).Rep v ζ ↔ _
  rw [p1hzAt5, dif_pos h₁, dif_pos h₂, p1hzAt00]
  refine (p1kg_objRep _ _ v k).trans ((p1kg_on00 h y _ v ζ₀).trans ?_)
  exact p1kg_mapRep _ _ v ζ₀

variable (x)

/-- The object of an untwisted chart over `(0, a₂)`, with the slice points. -/
abbrev p1kgOb01 (h2 : x.down.1.1.2 ≠ 0) : StableMap omS2 5 3 (D.CC.δ 0) :=
  p1CObj01 ((D.hRC s j).adm _ (p1co_lt (p1cuPt x.down))) isCutoff_stdCutoff (D.κC s j) h2
    (p1co_half₂ (p1cuPt x.down))

/-- The realisation of an untwisted chart over `(0, a₂)`. -/
def p1kgCP01 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0) :
    P1Bz10At ((p1bcCB CF In h322 s j).rep.L x) (p1bcCg CF In h322 s j x) (p1bz13JC CF In h322 s j x)
      (p1kgOb01 (x := x) In h322 h2).dom ((p1MobAut (D.κC s j)).φ ∘
        p1cgGl01 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.2) :=
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  let P := p1byAt CF In h322 s j x (p1byA01 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1
    (p1by_half In h322 s j x) hr.2 h1 h2)
  ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

lemma p1kg_at01 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0) :
    p1byAt01 CF In h322 hrC s j x h1 h2 = p1bz13Eq (p1CObj_of_01 _ _ _ h1 h2)
      (p1bz13Map (X := (p1kgOb01 (x := x) In h322 h2).dom)
        (congrArg (fun L => p1CMap01 L (D.κC s j) stdCutoff x.down.1.1.2
          (ntKEta D.CC x.down.1.2)) D.hL) (p1kgCP01 CF In h322 hrC x h1 h2)) := rfl

variable {x}

lemma p1kg_sm01 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0)
    (v : (p1bcCB CF In h322 s j).rep.L x) {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    {ζ₀ : Form E2 (p1kgOb01 In h322 x h2).dom} (k : HEq ζ ζ₀) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ ↔ (p1kgCP01 CF In h322 hrC x h1 h2).Rep v ζ₀ := by
  rw [p1kg_rep01 CF In h322 hrC hrN hrT h1 h2, p1kg_at01]
  exact p1kg_eqMap _ _ _ v k

lemma p1kg_sm10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0)
    (v : (p1bcCB CF In h322 s j).rep.L x) {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    {ζ₀ : Form E2 (p1bucOb10 (In := In) (h322 := h322) (x := x) h1).dom} (k : HEq ζ ζ₀) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ ↔ (p1bucCP10 CF In h322 hrC x h1 h2).Rep v ζ₀ := by
  rw [p1brc11_rep10 CF In h322 hrC h1 h2 hrN hrT, p1brc11_at10]
  exact p1kg_eqMap _ _ _ v k

lemma p1kg_sm11 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0)
    (v : (p1bcCB CF In h322 s j).rep.L x) {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    {ζ₀ : Form E2 (p1bvObC In h322 h1 h2).dom} (k : HEq ζ ζ₀) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ ↔ (p1bvCP CF In h322 hrC h1 h2).Rep v ζ₀ := by
  rw [p1bvC_rep_ne CF In h322 hrC h1 h2 hrN hrT, p1bvCP_eq]
  exact p1kg_eqMap _ _ _ v k

lemma p1kg_sm00 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 = 0) (h0 : x.down.1.1 = 0)
    (v : (p1bcCB CF In h322 s j).rep.L x) {ζ : Form E2 (p1bz7Ob D (.C s j) x).dom}
    {ζ₀ : Form E2 (p1bucOb00 (In := In) (h322 := h322) (x := x)).dom} (k : HEq ζ ζ₀) :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) x).Rep v ζ ↔ (p1bz13C00 CF In h322 s j
          ((hrC s j).trans (p1bw12Rad_le_C D)) x h0).Rep v ζ₀ := by
  rw [p1kg_rep00 CF In h322 hrC hrN hrT h1 h2 h0]
  exact p1kg_eqRep _ _ v k

variable (x₀ : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0) (hx1 : x₀ ∈ p1hhO D.CC isCutoff_stdCutoff Dh)
  (hx2 : x₀ ∈ p1cuO D.CC isCutoff_stdCutoff (D.rC s j))
  (v : p1fLU (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)) x₀.1)

include hT in
lemma p1kg_md01 (h₁ : x₀.1.1 = 0) (h₂ : x₀.1.2 ≠ 0) (ζ : Form E2 twoSpheres) :
    (p1kgCP01 CF In h322 hrC (ULift.up ⟨x₀, hx2⟩) h₁ h₂).Rep v ζ ↔
      (p1hzR01 F h ⟨x₀, hx1⟩ h₁ h₂).Rep v ζ :=
  p1kg_glu_iff (Y := twoSpheres) (p1kg_C01 hT x₀.1.2)
    (p1cgGl01 (p1byU (ntKEta D.CC x₀.2)) stdCutoff x₀.1.2) _ _ ζ

include hT in
lemma p1kg_md10 (h₁ : x₀.1.1 ≠ 0) (h₂ : x₀.1.2 = 0) (ζ : Form E2 twoSpheres) :
    (p1bucCP10 CF In h322 hrC (ULift.up ⟨x₀, hx2⟩) h₁ h₂).Rep v ζ ↔
      (p1hzR10 F h ⟨x₀, hx1⟩ h₁ h₂).Rep v ζ :=
  p1kg_glu_iff (Y := twoSpheres) (p1kg_C10 hT x₀.1.1)
    (p1cgGl10 (p1byU (ntKEta D.CC x₀.2)) stdCutoff x₀.1.1) _ _ ζ

include hT in
lemma p1kg_md11 (h₁ : x₀.1.1 ≠ 0) (h₂ : x₀.1.2 ≠ 0) (ζ : Form E2 sphere3) :
    (p1bvCP CF In h322 hrC (x := ULift.up ⟨x₀, hx2⟩) h₁ h₂).Rep v ζ ↔
      (p1hzR11 F h ⟨x₀, hx1⟩ h₁ h₂).Rep v ζ :=
  p1kg_glu_iff (Y := sphere3) (p1kg_C11 hT x₀.1.1 x₀.1.2)
    (p1cgGl11 (p1byU (ntKEta D.CC x₀.2)) stdCutoff x₀.1.1 x₀.1.2) _ _ ζ

include hT in
lemma p1kg_md00 (h₁ : x₀.1.1 = 0) (h₂ : x₀.1.2 = 0) (h0 : x₀.1 = 0) (ζ : Form E2 chain3.X) :
    (p1bz13C00 CF In h322 s j ((hrC s j).trans (p1bw12Rad_le_C D)) (ULift.up ⟨x₀, hx2⟩) h0).Rep v ζ ↔
      (p1hzR00 F h ⟨x₀, hx1⟩ h₁ h₂).Rep v ζ := by
  refine (p1kg_zero_rep _ _ _ _ _ _ _ v ζ).trans ?_
  rw [← p1kg_Di_const (c := Dh.A.c) hT]
  exact and_congr_left fun _ => forall_congr' fun z => p1kg_anti_const hT _ ζ z

/-- The case `00`. -/
lemma p1kg_eq00 (h₁ : x₀.1.1 = 0) (h₂ : x₀.1.2 = 0) (ζ : Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom)
    (ζ' : Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom) (hζ : HEq ζ ζ') : ∃ ζ₀ : Form E2 chain3.X,
      @HEq (Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom) ζ (Form E2 (p1bucOb00 (In := In) (h322 := h322) (x := ULift.up ⟨x₀, hx2⟩)).dom) ζ₀ ∧
        @HEq (Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom) ζ' (Form E2 (p1hhObj00 h ⟨x₀, hx1⟩ ).dom) ζ₀ := by
  obtain ⟨ζ₀, k⟩ := p1kg_form_ex (p1CObj_of_00 (D.hRC s j) isCutoff_stdCutoff
    (p1cuPt ⟨x₀, hx2⟩) h₁ h₂) ζ
  exact ⟨ζ₀, k, hζ.symm.trans k⟩

include hT in
lemma p1kg_C_rep00 (h₁ : x₀.1.1 = 0) (h₂ : x₀.1.2 = 0) (h0 : x₀.1 = 0)
    {ζ : Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom}
    {ζ' : Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom} (hζ : HEq ζ ζ') :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) (ULift.up ⟨x₀, hx2⟩)).Rep v ζ ↔ (p1hzAt F h ⟨x₀, hx1⟩).Rep v ζ' := by
  obtain ⟨ζ₀, k, k'⟩ := p1kg_eq00 In h322 h x₀ hx1 hx2 h₁ h₂ ζ ζ' hζ
  have e1 := p1kg_sm00 CF In h322 hrC (x := ULift.up ⟨x₀, hx2⟩) hrN hrT h₁ h₂ h0 v k
  have e2 := p1kg_md00 CF In h322 hrC F h hT x₀ hx1 hx2 v h₁ h₂ h0 ζ₀
  have e3 := p1kg_tw00 F h ⟨x₀, hx1⟩ h₁ h₂ v k'
  exact e1.trans (e2.trans e3.symm)

/-- The case `01`. -/
lemma p1kg_eq01 (h₁ : x₀.1.1 = 0) (h₂ : x₀.1.2 ≠ 0) (ζ : Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom)
    (ζ' : Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom) (hζ : HEq ζ ζ') : ∃ ζ₀ : Form E2 twoSpheres,
      @HEq (Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom) ζ (Form E2 (p1kgOb01 In h322 (ULift.up ⟨x₀, hx2⟩) h₂).dom) ζ₀ ∧
        @HEq (Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom) ζ' (Form E2 (p1hhObj01 h ⟨x₀, hx1⟩ h₂).dom) ζ₀ := by
  obtain ⟨ζ₀, k⟩ := p1kg_form_ex (p1CObj_of_01 (D.hRC s j) isCutoff_stdCutoff
    (p1cuPt ⟨x₀, hx2⟩) h₁ h₂) ζ
  exact ⟨ζ₀, k, hζ.symm.trans k⟩

include hT in
lemma p1kg_C_rep01 (h₁ : x₀.1.1 = 0) (h₂ : x₀.1.2 ≠ 0)
    {ζ : Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom}
    {ζ' : Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom} (hζ : HEq ζ ζ') :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) (ULift.up ⟨x₀, hx2⟩)).Rep v ζ ↔ (p1hzAt F h ⟨x₀, hx1⟩).Rep v ζ' := by
  obtain ⟨ζ₀, k, k'⟩ := p1kg_eq01 In h322 h x₀ hx1 hx2 h₁ h₂ ζ ζ' hζ
  have e1 := p1kg_sm01 CF In h322 hrC (x := ULift.up ⟨x₀, hx2⟩) hrN hrT h₁ h₂ v k
  have e2 := p1kg_md01 CF In h322 hrC F h hT x₀ hx1 hx2 v h₁ h₂ ζ₀
  have e3 := p1kg_tw01 F h ⟨x₀, hx1⟩ h₁ h₂ v k'
  exact e1.trans (e2.trans e3.symm)

/-- The case `10`. -/
lemma p1kg_eq10 (h₁ : x₀.1.1 ≠ 0) (h₂ : x₀.1.2 = 0) (ζ : Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom)
    (ζ' : Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom) (hζ : HEq ζ ζ') : ∃ ζ₀ : Form E2 twoSpheres,
      @HEq (Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom) ζ (Form E2 (p1bucOb10 (In := In) (h322 := h322) (x := ULift.up ⟨x₀, hx2⟩) h₁).dom) ζ₀ ∧
        @HEq (Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom) ζ' (Form E2 (p1hhObj10 h ⟨x₀, hx1⟩ h₁).dom) ζ₀ := by
  obtain ⟨ζ₀, k⟩ := p1kg_form_ex (p1CObj_of_10 (D.hRC s j) isCutoff_stdCutoff
    (p1cuPt ⟨x₀, hx2⟩) h₁ h₂) ζ
  exact ⟨ζ₀, k, hζ.symm.trans k⟩

include hT in
lemma p1kg_C_rep10 (h₁ : x₀.1.1 ≠ 0) (h₂ : x₀.1.2 = 0)
    {ζ : Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom}
    {ζ' : Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom} (hζ : HEq ζ ζ') :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) (ULift.up ⟨x₀, hx2⟩)).Rep v ζ ↔ (p1hzAt F h ⟨x₀, hx1⟩).Rep v ζ' := by
  obtain ⟨ζ₀, k, k'⟩ := p1kg_eq10 In h322 h x₀ hx1 hx2 h₁ h₂ ζ ζ' hζ
  have e1 := p1kg_sm10 CF In h322 hrC (x := ULift.up ⟨x₀, hx2⟩) hrN hrT h₁ h₂ v k
  have e2 := p1kg_md10 CF In h322 hrC F h hT x₀ hx1 hx2 v h₁ h₂ ζ₀
  have e3 := p1kg_tw10 F h ⟨x₀, hx1⟩ h₁ h₂ v k'
  exact e1.trans (e2.trans e3.symm)

/-- The case `11`. -/
lemma p1kg_eq11 (h₁ : x₀.1.1 ≠ 0) (h₂ : x₀.1.2 ≠ 0) (ζ : Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom)
    (ζ' : Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom) (hζ : HEq ζ ζ') : ∃ ζ₀ : Form E2 sphere3,
      @HEq (Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom) ζ (Form E2 (p1bvObC In h322 (x := ULift.up ⟨x₀, hx2⟩) h₁ h₂).dom) ζ₀ ∧
        @HEq (Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom) ζ' (Form E2 (p1hhObj11 h ⟨x₀, hx1⟩ h₁ h₂).dom) ζ₀ := by
  obtain ⟨ζ₀, k⟩ := p1kg_form_ex (p1CObj_of_11 (D.hRC s j) isCutoff_stdCutoff
    (p1cuPt ⟨x₀, hx2⟩) h₁ h₂) ζ
  exact ⟨ζ₀, k, hζ.symm.trans k⟩

include hT in
lemma p1kg_C_rep11 (h₁ : x₀.1.1 ≠ 0) (h₂ : x₀.1.2 ≠ 0)
    {ζ : Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom}
    {ζ' : Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom} (hζ : HEq ζ ζ') :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) (ULift.up ⟨x₀, hx2⟩)).Rep v ζ ↔ (p1hzAt F h ⟨x₀, hx1⟩).Rep v ζ' := by
  obtain ⟨ζ₀, k, k'⟩ := p1kg_eq11 In h322 h x₀ hx1 hx2 h₁ h₂ ζ ζ' hζ
  have e1 := p1kg_sm11 CF In h322 hrC (x := ULift.up ⟨x₀, hx2⟩) hrN hrT h₁ h₂ v k
  have e2 := p1kg_md11 CF In h322 hrC F h hT x₀ hx1 hx2 v h₁ h₂ ζ₀
  have e3 := p1kg_tw11 F h ⟨x₀, hx1⟩ h₁ h₂ v k'
  exact e1.trans (e2.trans e3.symm)

include hT in
/-- **The two relations "the vector represents the form" agree**, for a constant twist. -/
theorem p1kg_C_rep {ζ : Form E2 (p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩)).dom}
    {ζ' : Form E2 (p1hhObj h ⟨x₀, hx1⟩).dom} (hζ : HEq ζ ζ') :
    (p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)
      (.C s j) (ULift.up ⟨x₀, hx2⟩)).Rep v ζ ↔ (p1hzAt F h ⟨x₀, hx1⟩).Rep v ζ' := by
  by_cases h₁ : x₀.1.1 = 0
  · by_cases h₂ : x₀.1.2 = 0
    · exact p1kg_C_rep00 CF In h322 hrC hrN hrT F h hT x₀ hx1 hx2 v h₁ h₂ (Prod.ext h₁ h₂) hζ
    · exact p1kg_C_rep01 CF In h322 hrC hrN hrT F h hT x₀ hx1 hx2 v h₁ h₂ hζ
  · by_cases h₂ : x₀.1.2 = 0
    · exact p1kg_C_rep10 CF In h322 hrC hrN hrT F h hT x₀ hx1 hx2 v h₁ h₂ hζ
    · exact p1kg_C_rep11 CF In h322 hrC hrN hrT F h hT x₀ hx1 hx2 v h₁ h₂ hζ

include hT in
/-- **For a constant twist the object with the slice points is the one of the untwisted chart.** -/
theorem p1kg_C_obj5 :
    p1hhObj5 h ⟨x₀, hx1⟩ = p1bz13ObC In h322 s j (ULift.up ⟨x₀, hx2⟩) := by
  have h10 := p1kg_C10 hT
  have h01 := p1kg_C01 hT
  have h11 := p1kg_C11 hT
  by_cases h₁ : x₀.1.1 = 0
  · by_cases h₂ : x₀.1.2 = 0
    · rw [p1hhObj5_of_00 h _ h₁ h₂]
      refine Eq.trans ?_ (p1CObj_of_00 _ _ _ h₁ h₂).symm
      have e : Dh.A.act (p1hhU D.CC x₀.2) = p1CMapE00 D.CC (D.κC s j) x₀.2 :=
        funext fun y => congrArg (fun k => p1Mob k (p1hhU D.CC x₀.2 y)) (hT y)
      have key : ∀ (u u' : chain3.X.S → S2) (_ : u = u') (h1 h2 h3 h4),
          p1CObj00 ((D.CC).δ 0) u h1 h2 = p1CObj00 ((D.CC).δ 0) u' h3 h4 := by
        rintro u _ rfl _ _ _ _; rfl
      exact key _ _ e _ _ _ _
    · rw [p1hhObj5_of_01 h _ h₁ h₂]
      refine Eq.trans ?_ (p1CObj_of_01 _ _ _ h₁ h₂).symm
      have e : p1hhMap01 Dh.A stdCutoff x₀.1.2 (p1hhU D.CC x₀.2) =
          p1CMap01 (D.CC).L (D.κC s j) stdCutoff x₀.1.2 (ntocEta D.CC x₀.2) :=
        funext fun y => congrArg (fun k => p1Mob k (p1cgGl01 (p1hhU D.CC x₀.2) stdCutoff x₀.1.2 y))
          (h01 _ y)
      have key : ∀ (u u' : twoSpheres.S → S2) (_ : u = u') (z : Fin 5 → twoSpheres.S)
          (hz hz' : P1NMarkAdm z) (h1 h2 h3 h4),
          p1NObjM ((D.CC).δ 0) u z hz h1 h2 = p1NObjM ((D.CC).δ 0) u' z hz' h3 h4 := by
        rintro u _ rfl _ _ _ _ _ _ _; rfl
      exact key _ _ e _ _ _ _ _ _ _
  · by_cases h₂ : x₀.1.2 = 0
    · rw [p1hhObj5_of_10 h _ h₁ h₂]
      refine Eq.trans ?_ (p1CObj_of_10 _ _ _ h₁ h₂).symm
      have e : p1hhMap10 Dh.A stdCutoff x₀.1.1 (p1hhU D.CC x₀.2) =
          p1CMap10 (D.CC).L (D.κC s j) stdCutoff x₀.1.1 (ntocEta D.CC x₀.2) :=
        funext fun y => congrArg (fun k => p1Mob k (p1cgGl10 (p1hhU D.CC x₀.2) stdCutoff x₀.1.1 y))
          (h10 _ y)
      have key : ∀ (u u' : twoSpheres.S → S2) (_ : u = u') (z : Fin 5 → twoSpheres.S)
          (hz hz' : P1NMarkAdm z) (h1 h2 h3 h4),
          p1NObjM ((D.CC).δ 0) u z hz h1 h2 = p1NObjM ((D.CC).δ 0) u' z hz' h3 h4 := by
        rintro u _ rfl _ _ _ _ _ _ _; rfl
      exact key _ _ e _ _ _ _ _ _ _
    · rw [p1hhObj5_of_11 h _ h₁ h₂]
      refine Eq.trans ?_ (p1CObj_of_11 _ _ _ h₁ h₂).symm
      have e : p1hhMap11 Dh.A stdCutoff x₀.1.1 x₀.1.2 (p1hhU D.CC x₀.2) =
          p1CMap11 (D.CC).L (D.κC s j) stdCutoff x₀.1.1 x₀.1.2 (ntocEta D.CC x₀.2) :=
        funext fun y => congrArg (fun k => p1Mob k (p1cgGl11 (p1hhU D.CC x₀.2) stdCutoff x₀.1.1 x₀.1.2 y))
          (h11 _ _ y)
      have key : ∀ (u u' : S2 → S2) (_ : u = u') (g g') (z : Fin 5 → S2) (hz hz' : Injective z)
          (h5 h5') (h1 h2 h3 h4),
          p1NObjSphM (a := x₀.1.1) h₁ g ((D.CC).δ 0) u z hz h5 h1 h2 =
            p1NObjSphM h₁ g' ((D.CC).δ 0) u' z hz' h5' h3 h4 := by
        rintro u _ rfl _ _ _ _ _ _ _ _ _ _ _; rfl
      exact key _ _ e _ _ _ _ _ _ _ _ _ _ _

include In h322 hT in
/-- **For a constant twist the object is the one of the untwisted chart.** -/
theorem p1kg_C_obj (hl : Dh.lab = p1cdTau s) :
    p1hhObj h ⟨x₀, hx1⟩ = p1bz7Ob D (.C s j) (ULift.up ⟨x₀, hx2⟩) := by
  have key : ∀ (α α' : StableMap omS2 5 3 (D.CC.δ 0)) (_ : α = α') (τ τ' : Equiv.Perm (Fin 3))
      (_ : τ = τ') (s s'), α.forgetMarked (p1cdLab τ) s = α'.forgetMarked (p1cdLab τ') s' := by
    rintro α _ rfl τ _ rfl _ _; rfl
  exact key _ _ (p1kg_C_obj5 In h322 h hT x₀ hx1 hx2) _ _ hl _ _

end Small

/-- The realisation of the fibres of a chart on the chain of a small family. -/
abbrev p1kgCR (x' : (p1gbΨ X.F HX.choose HX.choose_spec (.C s j)).O) :=
  p1bz13At (NF := X.NF) (TF := X.TF) X.CF HX.choose HX.choose_spec X.hrN X.hrT X.hrC
    (p1byCor X.CF HX.choose HX.choose_spec X.hrC) (.C s j) x'

set_option maxHeartbeats 1000000 in
/-- **A chart on the chain of a family and the chart with the constant twist** at the same centre
are comparable, with forms. -/
theorem p1kg_C (F : P1hzFit X.F.CC D.r) (h : P1hhOK X.F.CC D) (hT : ∀ y, D.A.c y = X.F.κC s j)
    (hl : D.lab = p1cdTau s) (hr : D.r ≤ X.F.rC s j)
    {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (X.F.CC.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hs : p1hhOb X.F.CC isCutoff_stdCutoff h ⊆ ⋃ i, Ob i) :
    P1kgIncl (p1zbW X HX (.C s j)) (p1hzBd F h haut hs).toB := by
  have gA := p1zbW_good HX (.C s j)
  have gB := p1hzBd_good F h haut hs
  have hc1 : Continuous fun x : (parDom (ℂ × ℂ) (ntEuSc X.F.CC)) 0 => ‖x.1‖ := continuous_fst.norm
  have hc2 : Continuous fun x : (parDom (ℂ × ℂ) (ntEuSc X.F.CC)) 0 => ‖x.2‖ := continuous_snd.norm
  refine p1kg_loc_incl (Rp := fun y v ζ => (p1kgCR HX s j y).Rep v ζ)
    (Rp' := fun y v ζ => (p1hzAt F h y.down).Rep v ζ) gA gB
    (G := {x | ‖x.1‖ < D.s} ∩ {x | ‖x.2‖ < D.r})
    ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const))
    (fun x => ?_) (fun y y' hy => ?_) fun y y' hy v w hvw => ?_
  · constructor
    · rintro ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩
      exact ⟨⟨⟨⟨m1, m2⟩, lt_of_lt_of_le m3 hr⟩, m4⟩, m5, m3⟩
    · rintro ⟨⟨⟨⟨m1, m2⟩, -⟩, m4⟩, m5, m3⟩
      exact ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩
  · obtain ⟨⟨y, hy1⟩⟩ := y
    obtain ⟨⟨y', hy2⟩⟩ := y'
    obtain rfl : y = y' := hy
    exact p1kg_iso_of_eq (p1kg_C_obj HX.choose HX.choose_spec h hT y hy2 hy1 hl).symm
  · obtain ⟨⟨y, hy1⟩⟩ := y
    obtain ⟨⟨y', hy2⟩⟩ := y'
    obtain rfl : y = y' := hy
    obtain rfl : v = w := Subtype.ext (ULift.ext _ _ hvw)
    have e := (p1kg_C_obj HX.choose HX.choose_spec h hT y hy2 hy1 hl).symm
    constructor
    · intro f ζ hv
      exact (p1kg_C_rep X.CF HX.choose HX.choose_spec X.hrC X.hrN X.hrT F h hT y hy2 hy1 v
        (p1kg_heq e (gA.rigid (ULift.up ⟨y, hy1⟩)) f ζ)).1 hv
    · intro f ζ hv
      exact (p1kg_C_rep X.CF HX.choose HX.choose_spec X.hrC X.hrN X.hrT F h hT y hy2 hy1 v
        (p1kg_heq e.symm (gB.rigid (ULift.up ⟨y, hy2⟩)) f ζ).symm).2 hv

end CW

end GWMemoir
