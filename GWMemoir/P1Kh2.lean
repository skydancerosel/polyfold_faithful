import GWMemoir.P1Kh1
import GWMemoir.P1Kf1
import GWMemoir.P1WId26

/-!
# Nodal values and the Cauchy–Riemann form on the charts at twisted centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.3 (pp. 7–8).  A
`(0,1)`-form of class `(2, δ₀)` need not have a limit at a nodal point; its value there is set to
`0` (`GWMemoir.p1wiOff`).

For the charts of the types `N`, `T`, `C` at twisted centres and at smooth centres:

* `P1khNul`: the relation "`v` represents `ζ`" of a realisation does not see the values of `ζ` at
  the nodal points; `P1khNul.map`, …: changes of the surface;
* **`p1kh_N_nul`**, **`p1kh_T_nul`**, **`p1kh_C_nul`**: this holds at every point of the charts;
* **`p1kh_N_sph`**, **`p1kh_T_sph`**, **`p1kh_C_sph`**: the domains of the objects consist of
  spheres, so `∂̄_J u` off the nodal points is of class `(2, δ₀)` (`GWMemoir.P1WiDb.of_comps`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Realisations -/

/-- Compositions with linear maps commute with the change of the nodal values. -/
lemma p1kh_off_comp {m : ℕ} {X : NodalSurface m} (R : X.S → E2 →L[ℝ] E2) (ζ : Form E2 X) :
    (fun y => (R y).comp (p1wiOff X ζ y) : Form E2 X) = p1wiOff X fun y => (R y).comp (ζ y) := by
  funext y
  by_cases hy : y ∈ X.nodalPts
  · rw [p1wi_off_zero _ hy, p1wi_off_zero _ hy, ContinuousLinearMap.comp_zero]
  · rw [p1wi_off_eq _ hy, p1wi_off_eq _ hy]

/-- A twist of the forms keeps the property. -/
theorem p1kh_nul_tw {L : Type*} {m : ℕ} {X : NodalSurface m} {Rep : L → Form E2 X → Prop}
    (R : X.S → E2 →L[ℝ] E2) (H : P1WiNul X Rep) :
    P1WiNul X fun v ζ => Rep v fun y => (R y).comp (ζ y) := fun v ζ hv => by
  have h := H v _ hv
  rw [← p1kh_off_comp] at h
  exact h

section Real

variable {L : Type 1} [Zero L] {g₀ : L} {J : L → L}

/-- **The relation of a realisation does not see the values at the nodal points.** -/
def P1khNul {m : ℕ} {X : NodalSurface m} {u : X.S → S2} (P : P1Bz10At L g₀ J X u) : Prop :=
  P1WiNul X P.Rep

lemma P1khNul.mapEq {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} {P : P1htReal L g₀ J X u}
    (h : P1khNul P.toP1Bz10At) (e : u = u') : P1khNul (P.mapEq e).toP1Bz10At := by
  subst e; exact h

lemma P1khNul.objEq {m n : ℕ} {d : ℝ} {α α' : StableMap omS2 m n d}
    {P : P1htReal L g₀ J α.dom α.u} (h : P1khNul P.toP1Bz10At) (e : α = α') :
    P1khNul (P.objEq e).toP1Bz10At := by
  subst e; exact h

lemma P1khNul.hzMap {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} {P : P1htReal L g₀ J X u}
    (h : P1khNul P.toP1Bz10At) (e : u = u') : P1khNul (p1hzMap e P).toP1Bz10At := by
  subst e; exact h

lemma p1kh_nul_hzMap {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (e : u = u')
    (P : P1htReal L g₀ J X u) (h : P1WiNul X P.Rep) : P1WiNul X (p1hzMap e P).Rep := by
  subst e; exact h

lemma P1khNul.hzObj {m n : ℕ} {d : ℝ} {α β : StableMap omS2 m n d}
    {P : P1htReal L g₀ J β.dom β.u} (h : P1khNul P.toP1Bz10At) (e : α = β) :
    P1khNul (p1hzObj e P).toP1Bz10At := by
  subst e; exact h

lemma P1khNul.map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (e : u' = u)
    {P : P1Bz10At L g₀ J X u} (h : P1khNul P) : P1khNul (p1bz13Map e P) := by
  subst e; exact h

lemma P1khNul.eq {m : ℕ} {d : ℝ} {α β : StableMap omS2 m 3 d} (e : α = β)
    {P : P1Bz10At L g₀ J β.dom β.u} (h : P1khNul P) : P1khNul (p1bz13Eq e P) := by
  subst e; exact h

lemma P1khNul.forget {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {P : P1Bz10At L g₀ J X u}
    (h : P1khNul P) (ι : Fin n ↪ Fin m) : P1khNul (p1bz13Forget P ι) := h

lemma P1khNul.set {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {P : P1Bz10At L g₀ J X u}
    (h : P1khNul P) (z : Fin n → X.S) (hz : Injective z) (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) :
    P1khNul (p1bz13Set P z hz hzn) := h

lemma P1khNul.two {u : S2 ⊕ S2 → S2} {P : P1Bz10At L g₀ J sphTree2.X u} (h : P1khNul P) :
    P1khNul (p1bz13Two P) := p1wi_nul_two h

/-- A domain without nodes. -/
lemma P1khNul.smooth {m : ℕ} {X : NodalSurface m} {u : X.S → S2} (h : ∀ x, x ∉ X.nodalPts)
    (P : P1Bz10At L g₀ J X u) : P1khNul P := p1wi_nul_smooth h _

end Real

section Tree

variable {L : Type 1} [Zero L] {g₀ g : L} {J : L → L}

/-- The relation on a tree of spheres, with an arbitrary family of linear maps. -/
theorem p1kh_nul_val {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (u : T.X.S → S2)
    (K : T.X.S → E2 →L[ℝ] E2) {L : Type*} (rd : L → (ntFib C) 0) :
    P1WiNul T.X fun v (ζ : Form E2 T.X) =>
      (∀ z, ζ z ∈ T.X.antiLinearForms jStd (u z) z) ∧
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (fun z => (K z).comp (ζ z)) (rd v).1 := fun v ζ hv =>
  ⟨fun z => p1wi_off_anti (hv.1 z), p1wi_rep_off (p1wi_atl_tree C) (fun x hx => by
    rw [p1wi_off_eq _ hx]) hv.2⟩

/-- Two spheres, over `a = 0`. -/
theorem p1kh_nul_real0 (C : NTChart sphTree2 ntCentre2) {x : (ntEuSc C) 0}
    (H : NTZeroHypO C ntNodeDiscs_centre2 x) (hL : C.L = p1NLoc) (A : P1hdTw twoSpheres)
    (rd : L → (ntFib C) 0) (hinj : Injective rd) (hr0 : rd 0 = 0)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (hsec : rd g₀ = ntN C ntNodeDiscs_centre2 x)
    (hg : rd g = rd g₀ + p1htOp C A x) :
    P1khNul (p1htReal0 C H hL A (J := J) rd hinj hr0 hrJ hsec hg).toP1Bz10At :=
  p1kh_nul_tw (X := sphTree2.X)
    (fun y => p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L (ntKEta C x)) y)
    (p1kh_nul_val C (ntExp ntCentre2 C.L (ntKEta C x))
      (fun y => Ring.inverse (C.L.transport jStd (ntCentre2.fold y) (ntKEta C x y))) rd)

/-- The chain, over `a = 0`. -/
theorem p1kh_nul_C0 (C : NTChart chain3 ntCentre3) {x : (ntEuSc C) 0}
    (H : NTZeroHypO C ntNodeDiscs_centre3 x) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
    (A : P1hdTw chain3.X) (rd : L → (ntFib C) 0) (hinj : Injective rd) (hr0 : rd 0 = 0)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (hsec : rd g₀ = ntN C ntNodeDiscs_centre3 x)
    (hg : rd g = rd g₀ + p1hzOp A C h1 x) :
    P1khNul (p1hzReal0 C H h1 hL A (J := J) rd hinj hr0 hrJ hsec hg).toP1Bz10At :=
  p1kh_nul_tw (X := chain3.X)
    (fun y => p1htDi (X := chain3.X) A.c (ntExp ntCentre3 C.L (ntKEta C x)) y)
    (p1kh_nul_val C (ntExp ntCentre3 C.L (ntKEta C x))
      (fun y => Ring.inverse (C.L.transport jStd (ntCentre3.fold y) (ntKEta C x y))) rd)

/-- The chain, over `a ≠ 0`, for the three types of gluings. -/
theorem p1kh_nul_C {C : NTChart chain3 ntCentre3} {a : Fin chain3.k → ℂ} {m : ℕ}
    {X : NodalSurface m} {G : X.S → S2} (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C)
    (hh : ∀ j, ‖a j‖ < 1 / 2) (rd : L → (ntFib C) 0) (hinj : Injective rd) (hr0 : rd 0 = 0)
    (hfix : ∀ v, p1b3Rho C a 0 (rd v) = rd v) (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (Q : P1byGl C a X G (rd g₀)) (E : P1hzGl Q) {A : P1hdTw chain3.X} {s₁ : ℝ}
    (hA : P1hhFlat A (p1hfRho s₁)) (hR : ∀ j, a j ≠ 0 → s₁ + 1 ≤ glLength (a j) / 2)
    {η : Section E2 chain3.X} {x : (ntEuSc C) 0}
    (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1)
    (B : P1hdTw X) (hu : ∀ y ∉ X.nodalPts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y)
    (hZ : Q.H (p1hzS A η) = fun y => p1htZ X B.c y (G y))
    (hg : rd g = rd g₀ + p1hzOp A C h1 x)
    (hQ0 : ∀ ν : Form E2 X, (∀ x ∉ X.nodalPts, ν x = 0) → ∀ x ∉ chain3.X.nodalPts, Q.B ν x = 0) :
    P1khNul (p1hzReal h1 hs hh (J := J) rd hinj hr0 hfix hrJ Q E hA hR hx B hu hZ
      hg).toP1Bz10At :=
  p1kh_nul_tw (fun y => p1htDi B.c G y) (p1wi_nul_glu Q E.add hQ0 p1bxId rd
    (Rep := fun v ζ => (∀ y : X.S, (jStd.J (p1bxId.φ (G y))).comp (ζ y) =
        -((ζ y).comp (X.j.J y))) ∧
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (Q.B (p1byDi p1bxId G ζ)) (rd v).1) fun _ _ => Iff.rfl)

end Tree

/-- Surfaces without nodes have no nodal points. -/
lemma p1kh_no_nodal {m : ℕ} {X : NodalSurface m} (h : X.nodes = ∅) (x : X.S) :
    x ∉ X.nodalPts := by
  rintro ⟨q, hq, -⟩; rw [h] at hq; exact absurd hq (notMem_empty q)

lemma p1kh_sph_sphere : P1WiSph sphere3 := ⟨Unit, fun _ => id, p1wiComps_id, fun _ _ => rfl⟩

/-! ## 2. The charts of type `N` -/

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D)

local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D

theorem p1kh_N_sph (x : OO) : P1WiSph (p1hfObj hO x).dom := by
  by_cases ha0 : x.1.1 = 0
  · rw [p1hfObj_of_zero hO x ha0]; exact p1wiSph_two
  · rw [p1hfObj_of_ne hO x ha0]; exact p1kh_sph_sphere

lemma p1kh_N_nul0 (x : OO) (ha0 : x.1.1 = 0) : P1khNul (p1htAtZero F hO x ha0).toP1Bz10At := by
  have k1 : P1khNul (p1htAtTree F hO x ha0).toP1Bz10At :=
    p1kh_nul_real0 F.C (p1ht_hyp F x) F.hL D.A (L := P1htL F x) (g₀ := p1htg₀ F x)
      (g := p1htg F hO x) (J := p1htJ F x) (fun v => v.1.down)
      (fun _ _ h => Subtype.ext (ULift.ext _ _ h)) rfl (fun _ => rfl) (p1htG₀_zero F x ha0) rfl
  have k2 := k1.mapEq (p1ht_map0 F x)
  have k3 : P1khNul (p1htAtObj0 F hO x ha0).toP1Bz10At := p1wi_nul_two k2
  exact k3.objEq (p1hfObj_of_zero hO x ha0).symm

/-- **At every point of the chart the relation does not see the values at the nodal points.** -/
theorem p1kh_N_nul (x : OO) : P1khNul (p1htAt F hO x).toP1Bz10At := by
  by_cases ha0 : x.1.1 = 0
  · unfold p1htAt
    rw [dif_pos ha0]
    exact p1kh_N_nul0 F hO x ha0
  · refine .smooth (fun y => p1kh_no_nodal ?_ y) _
    rw [p1hfObj_of_ne hO x ha0]; rfl

end N

/-! ## 3. The charts of type `T` -/

section T

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

local notation "OT" => p1hgO C isCutoff_stdCutoff D

theorem p1kh_T_sph (x : OT) : P1WiSph (p1hyOb hle hE h x).dom := by
  by_cases ha0 : x.1.1.2 p1nbJ = 0
  · rw [p1hyOb, p1hgObj_of_zero h (p1hgParC hle hE x) ha0]; exact p1wiSph_two
  · rw [p1hyOb, p1hgObj_of_ne h (p1hgParC hle hE x) ha0]; exact p1kh_sph_sphere

/-- **At every point of the chart the relation does not see the values at the nodal points.** -/
theorem p1kh_T_nul (x : OT) : P1khNul (p1hyAt F hle hE h x) := by
  by_cases ha0 : x.1.1.2 p1nbJ = 0
  · have h1 : P1khNul (p1hyAt0 F h x ha0) :=
      p1kh_nul_real0 C (p1hy_hyp F x).1 F.hL D.A (g₀ := p1hyg₀ F x) (g := p1hyg F h x)
        (J := p1hyJ C x.1.1) (fun v => v.1.down) (p1hy_rd_inj _) rfl (fun _ => rfl)
        (p1hyg₀_zero F x ha0) rfl
    unfold p1hyAt
    rw [dif_pos ha0]
    exact (((h1.two.map (p1hy_map0 F hle x.1.2)).set
      (X := twoSpheres) (p1TripMarked D.l (p1hgParC hle hE x).κ)
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).not_nodal).forget p1TripLab).eq
        (p1hgObj_of_zero h (p1hgParC hle hE x) ha0)
  · refine .smooth (fun y => p1kh_no_nodal ?_ y) _
    rw [p1hyOb, p1hgObj_of_ne h (p1hgParC hle hE x) ha0]; rfl

end T

/-! ## 4. The charts of type `C` -/

section C

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)

local notation "OC" => p1hhO C isCutoff_stdCutoff D

theorem p1kh_C_sph (x : OC) : P1WiSph (p1hhObj h x).dom := by
  have h5 : P1WiSph (p1hhObj5 h x).dom := by
    by_cases h₁ : x.1.1.1 = 0 <;> by_cases h₂ : x.1.1.2 = 0
    · rw [p1hhObj5_of_00 h x h₁ h₂]; exact p1wiSph_chain
    · rw [p1hhObj5_of_01 h x h₁ h₂]; exact p1wiSph_two
    · rw [p1hhObj5_of_10 h x h₁ h₂]; exact p1wiSph_two
    · rw [p1hhObj5_of_11 h x h₁ h₂]; exact p1kh_sph_sphere
  exact h5

lemma P1khNul.on00 {L : Type 1} [Zero L] {g : L} {J : L → L} (x : p1hhO C isCutoff_stdCutoff D)
    {P : P1htReal L g J chain3.X (D.A.act (p1hhU C x.1.2))}
    (h' : P1khNul P.toP1Bz10At) : P1khNul (p1hzOn00 h x P).toP1Bz10At := h'

lemma p1kh_nul_on10 {L : Type 1} [AddCommGroup L] [Module ℝ L] {g : L} {J : L → L}
    (x : p1hhO C isCutoff_stdCutoff D) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0)
    {u : twoSpheres.S → S2} (e : u = p1hhMap10 D.A stdCutoff x.1.1.1 (p1hhU C x.1.2))
    (P : P1htReal L g J twoSpheres u) (H : P1WiNul twoSpheres P.Rep) :
    P1khNul (p1hzObj (p1hhObj5_of_10 h x h₁ h₂) (p1hzOn10 h x h₁ (p1hzMap e P))).toP1Bz10At := by
  subst e
  exact P1khNul.hzObj (P := p1hzOn10 h x h₁ P) (p1wi_nul_set (X := twoSpheres) _ _ _ H)
    (p1hhObj5_of_10 h x h₁ h₂)

lemma p1kh_nul_on01 {L : Type 1} [AddCommGroup L] [Module ℝ L] {g : L} {J : L → L}
    (x : p1hhO C isCutoff_stdCutoff D) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0)
    {u : twoSpheres.S → S2} (e : u = p1hhMap01 D.A stdCutoff x.1.1.2 (p1hhU C x.1.2))
    (P : P1htReal L g J twoSpheres u) (H : P1WiNul twoSpheres P.Rep) :
    P1khNul (p1hzObj (p1hhObj5_of_01 h x h₁ h₂) (p1hzOn01 h x h₂ (p1hzMap e P))).toP1Bz10At := by
  subst e
  exact P1khNul.hzObj (P := p1hzOn01 h x h₂ P) (p1wi_nul_set (X := twoSpheres) _ _ _ H)
    (p1hhObj5_of_01 h x h₁ h₂)

lemma p1kh_C_nulR00 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) :
    P1khNul (p1hzR00 F h x h₁ h₂).toP1Bz10At := by
  unfold p1hzR00
  exact p1kh_nul_C0 C (p1hz_reg F x).1 F.h1 F.hL D.A
      (g₀ := p1hzg₀ F x) (g := p1hzg F h x) (J := p1hzJ x) (p1hzRd x) (p1hzRd_inj x) rfl
      (fun _ => rfl) (p1hzRd_zero F x h₁ h₂) (p1hzRd_g F h x)

lemma p1kh_C_nul00 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) :
    P1khNul (p1hzAt00 F h x h₁ h₂).toP1Bz10At :=
  P1khNul.hzObj (P := p1hzOn00 h x (p1hzMap (p1hz_map00 F x) (p1hzR00 F h x h₁ h₂)))
    (P1khNul.on00 h x (P := p1hzMap (p1hz_map00 F x) (p1hzR00 F h x h₁ h₂))
      (P1khNul.hzMap (P := p1hzR00 F h x h₁ h₂) (p1kh_C_nulR00 F h x h₁ h₂)
        (p1hz_map00 F x))) (p1hhObj5_of_00 h x h₁ h₂)

lemma p1kh_C_nulR10 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) :
    P1khNul (p1hzR10 F h x h₁ h₂).toP1Bz10At := by
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  unfold p1hzR10
  exact p1kh_nul_C (g₀ := p1hzg₀ F x) (g := p1hzg F h x) (J := p1hzJ x) F.h1
      hd.2.1 (p1hz_half x) (p1hzRd x) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl)
      (p1byA10 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hzA10 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x)
      (p1hhT10 (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x))) (p1hz_mdiff10 F h x h₁)
      (p1hz_H10 _ _ (p1hz_flat h) (p1hz_exp h h₁ (p1hh_lt₁ x))) (p1hzRd_g F h x)
      fun _ hν => p1wi_B10_nul _ ⟨h₁, p1hh_half₁ x⟩ hν

lemma p1kh_C_nul10 (x : OC) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) :
    P1khNul (p1hzAt10 F h x h₁ h₂).toP1Bz10At :=
  p1kh_nul_on10 h x h₁ h₂ (p1hz_map10 F x) (p1hzR10 F h x h₁ h₂) (p1kh_C_nulR10 F h x h₁ h₂)

lemma p1kh_C_nulR01 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) :
    P1khNul (p1hzR01 F h x h₁ h₂).toP1Bz10At := by
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  unfold p1hzR01
  exact p1kh_nul_C (g₀ := p1hzg₀ F x) (g := p1hzg F h x) (J := p1hzJ x) F.h1
      hd.2.1 (p1hz_half x) (p1hzRd x) (p1hzRd_inj x) rfl (p1hzRd_fix x) (fun _ => rfl)
      (p1byA01 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hzA01 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂)
      (p1hz_flat h) (p1hz_thin' h x) (p1hz_isRep x)
      (p1hhT01 (p1hz_flat h) (p1hz_exp h h₂ (p1hh_lt₂ x))) (p1hz_mdiff01 F h x h₂)
      (p1hz_H01 _ _ (p1hz_flat h) (p1hz_exp h h₂ (p1hh_lt₂ x))) (p1hzRd_g F h x)
      fun _ hν => p1wi_B01_nul _ ⟨h₂, p1hh_half₂ x⟩ hν

lemma p1kh_C_nul01 (x : OC) (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) :
    P1khNul (p1hzAt01 F h x h₁ h₂).toP1Bz10At :=
  p1kh_nul_on01 h x h₁ h₂ (p1hz_map01 F x) (p1hzR01 F h x h₁ h₂) (p1kh_C_nulR01 F h x h₁ h₂)

/-- **At every point of the chart the relation does not see the values at the nodal points.** -/
theorem p1kh_C_nul (x : OC) : P1khNul (p1hzAt F h x).toP1Bz10At := by
  have h5 : P1khNul (p1hzAt5 F h x).toP1Bz10At := by
    unfold p1hzAt5
    split_ifs with h₁ h₂ h₂
    · exact p1kh_C_nul00 F h x h₁ h₂
    · exact p1kh_C_nul01 F h x h₁ h₂
    · exact p1kh_C_nul10 F h x h₁ h₂
    · refine .smooth (fun y => p1kh_no_nodal ?_ y) _
      rw [p1hhObj5_of_11 h x h₁ h₂]; rfl
  exact h5

end C

end GWMemoir
