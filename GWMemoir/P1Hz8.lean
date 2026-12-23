import GWMemoir.P1Hz7
import GWMemoir.P1Ht14
import GWMemoir.P1WId21

/-!
# The gluing of type `11` and the class of the forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8), for the
gluings of forms on the chain of three spheres (`GWMemoir.P1BunY6`).

* **`p1hz_class_H11`**, **`p1hz_class_B11`**: the gluing of type `11` and its splitting keep the
  class `(2, δ)`, as those of types `10` and `01` (`GWMemoir.P1WId21`);
* `P1hzGlC`, **`p1hzC10`**, **`p1hzC01`**, **`p1hzC11`**: the same for the gluings of a tree chart;
* `p1hz_adm`, `p1hz_untw`: a twist is admissible, and the untwisted map is of the class of the
  twisted map;
* **`p1hz_real_class`**, **`p1hz_real_at`**: the relation of the realisation `p1hzReal` is a linear
  bijection onto the
  forms of class `(2, δ₀)` along the twisted map.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Type `11` -/

section T11

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))
  (hE : P1WiBase (X := chain3.X) (NTSph.comp chain3.k) (p1byU η)) {δ : ℝ} (hδ : 0 ≤ δ)
  {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)
  (hG : P1WiBase (X := twoSpheres) p1wiTc (p1cgGl10 (p1byU η) stdCutoff a₁))
  (hU : P1WiBase (X := sphere3) p1htSc (p1cgGl11 (p1byU η) stdCutoff a₁ a₂))

lemma p1hz_no {z : S2} : ¬ (False ∧ z = -pt 2 ∨ False ∧ z = pt 2) := by simp

include hU in
lemma p1hz_vq11 (z : S2) : P1WiVQ (False ∧ z = -pt 2 ∨ False ∧ z = pt 2)
    (p1NGl stdCutoff a₂ (p1cgGl10 (p1byU η) stdCutoff a₁)) z :=
  ⟨fun h => absurd h p1hz_no, fun _ => hU.reg () z (p1ht_sph_nodal z)⟩

include hG in
lemma p1hz_W11 (z : S2) (hz : z ≠ pt 2) : P1WiVQ (False ∧ z = -pt 2)
    (fun y => p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl y)) z :=
  (hG.vq true z).imp ⟨fun h => absurd (p1wi_tw.1 h) hz, fun h => h.1.elim⟩

include hG in
/-- The identity along `G₁₀`. -/
lemma p1hz_id11 (z : S2) (hz : z ≠ pt 2) : P1WiLQ (False ∧ z = -pt 2)
    (fun y => p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl y))
    (fun y => p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl y))
    (fun _ => ContinuousLinearMap.id ℝ E2) z := by
  have h := ((p1wi_trs_d p1bxId hG).lq true z).imp (n' := False ∧ z = -pt 2)
    ⟨fun h => absurd (p1wi_tw.1 h) hz, fun h => h.1.elim⟩
  have e : ∀ y : S2, p1bxId.d y = ContinuousLinearMap.id ℝ E2 := fun y =>
    mfderiv_id (I := 𝓘(ℝ, E2)) (M := S2)
  refine ⟨fun h' => h'.1.elim, fun h' => (h.2 h').congr (Eventually.of_forall fun y => e _)⟩

include hE hδ hG hU in
/-- **The gluing of type `11` keeps the class `(2, δ)`.** -/
theorem p1hz_class_H11 {F : Form E2 chain3.X} (h : P1WiClass chain3.X ntCentre3.fold δ F) :
    P1WiClass sphere3 (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) δ (p1byH11 hη ha₁ ha₂ F) := by
  have hq := ((p1wi_class_Q (p1wiComps_comp chain3.k) (NTSph.ntJ_comp chain3.k)
    (p1wi_base_fold (c := ntCentre3)) hδ).1 h).2
  have hq' := ((p1wi_class_Q p1wiTc_comps p1wiTc_J hG hδ).1 (p1wi_H10 hη hE hδ ha₁ hG h)).2
  refine (p1ht_class_sph hU hδ).2 ⟨fun z => ?_, fun z => ?_⟩
  · have h1 := p1by_H11_J hη ha₁ ha₂ F
    rw [p1wi_anti_Jv h, p1by_H11_neg, p1by_H11_j] at h1
    exact (congrFun h1 z).symm
  · have h1 := p1wi_tr_H (v₁ := fun y => p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl y))
      (N₁ := False) (N₂ := False) (δ := δ) ha₂ (p1byFr2 (η := η) ha₁) (p1hz_vq11 hU)
      (p1hz_W11 hG) (p1hz_id11 hG) (F := p1byY11 hη ha₁ F)
      (fun z hz => (hq' true z).imp ⟨fun h => absurd (p1wi_tw.1 h) hz, fun h => h.1.elim⟩)
      (fun z hz => ((p1wi_fold2 ▸ hq 2 z : P1WiQ _ δ (fun _ => pt 2) _ z)).imp
        ⟨fun h => absurd (p1wi_ch2.1 h) hz, fun h => h.1.elim⟩) z
    exact h1.2 p1hz_no

include hE hδ hG hU in
/-- **The splitting of type `11` keeps the class `(2, δ)`.** -/
theorem p1hz_class_B11 {g : Form E2 sphere3}
    (h : P1WiClass sphere3 (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) δ g) :
    P1WiClass chain3.X ntCentre3.fold δ (p1byB11 hη ha₁ ha₂ g) := by
  have hc := (p1ht_class_sph hU hδ).1 h
  have h0 : ∀ z, P1WiQ (False ∧ z = -pt 2 ∨ False ∧ z = pt 2) δ
      (p1NGl stdCutoff a₂ (p1cgGl10 (p1byU η) stdCutoff a₁)) g z := fun z =>
    ⟨fun h' => absurd h' p1hz_no, fun _ => hc.2 z⟩
  have hL := p1wi_tr_B_inl (v₁ := fun y => p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl y))
    (N₁ := False) (N₂ := False) ha₂ (p1byFr2 (η := η) ha₁) hδ (p1hz_vq11 hU) (p1hz_W11 hG)
    (p1hz_id11 hG) h0
  have hR := p1wi_tr_B_inr (N₁ := False) (N₂ := False) ha₂ (p1byFr2 (η := η) ha₁) hδ
    (p1hz_vq11 hU) h0
  set c : Form E2 twoSpheres := (p1byT2 ha₁ ha₂ η).B g with hcdef
  have hg : ∀ z, P1WiQ (False ∧ z = -pt 2 ∨ True ∧ z = pt 2) δ
      (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η))) (zwPull (p1byS2 a₁).symm (p1byL c)) z := fun z => by
    have h1 := (hL ((p1byS2 a₁).symm z)).pull (p1byS2 a₁).symm (p1wi_hd_S' a₁)
    refine (h1.congr (Eventually.of_forall fun y => ?_) (EventuallyEq.refl _ _)).imp ?_
    · change p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)) (p1byS2 a₁ ((p1byS2 a₁).symm y)) = _
      rw [Diffeomorph.apply_symm_apply]
    · rw [p1wi_S_symm_pt2]
      simp
  refine (p1wi_class_Q (p1wiComps_comp chain3.k) (NTSph.ntJ_comp chain3.k)
    (p1wi_base_fold (c := ntCentre3)) hδ).2 ⟨fun w z hz => ?_, fun w z => ?_⟩
  · have h1 := p1buc14_antiB11 hη ha₁ ha₂ (h := g) hc.1 _ ((p1wi_off_iff _).2 hz)
    have e : chain3.X.j.J (NTSph.comp chain3.k w z) = jStdMap z := NTSph.ntJ_comp chain3.k w z
    rw [NodalSurface.mem_antiLinearForms, e] at h1
    exact ContinuousLinearMap.ext h1
  · fin_cases w
    · have h1 := p1wi_tr_B_inl (v₁ := id) (N₁ := False) (N₂ := True) ha₁ (p1byFr0 hη) hδ
        (p1wi_vq10 hG) (p1wi_W10 hE)
        (fun z hz => ((p1wi_fold0 ▸ (p1wi_trs_Li hη hE).lq 0 z :
          P1WiLQ _ _ id _ z)).imp ⟨fun h => absurd (p1wi_ch0.1 h) hz, fun h => h.1.elim⟩) hg z
      have h2 := h1.imp (n' := NTSph.comp chain3.k 0 z ∈ chain3.X.nodalPts)
        (by rw [p1wi_ch0]; simp)
      exact p1wi_fold0 ▸ h2
    · have h1 := p1wi_tr_B_inr (N₁ := False) (N₂ := True) ha₁ (p1byFr0 hη) hδ
        (p1wi_vq10 hG) hg z
      have h2 := h1.imp (n' := NTSph.comp chain3.k 1 z ∈ chain3.X.nodalPts)
        (by rw [p1wi_ch1]; simp)
      exact p1wi_fold1 ▸ h2
    · have h2 := (hR z).imp (n' := NTSph.comp chain3.k 2 z ∈ chain3.X.nodalPts)
        (by rw [p1wi_ch2]; simp)
      exact p1wi_fold2 ▸ h2

lemma p1hz_B11_smul (r : ℝ) (g : Form E2 sphere3) :
    p1byB11 hη ha₁ ha₂ (r • g) = r • p1byB11 hη ha₁ ha₂ g := by
  set c : Form E2 twoSpheres := (p1byT2 ha₁ ha₂ η).B g with hc
  have e0 : (p1byT2 ha₁ ha₂ η).B (r • g) = r • c := p1wi_B_smul _ r g
  have e : (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL (r • c))) =
      r • (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL c)) :=
    p1wi_B_pull_smul (p1byT0 hη ha₁) (p1byS2 a₁).symm r (p1byL c)
  rw [p1byB11, e0, p1byZ11, e]
  exact p1by_ext3 rfl rfl rfl

end T11

/-! ## 2. Twists -/

section Tw

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S}

/-- A twist is admissible. -/
lemma p1hz_adm (T : P1hdTw X) (hc : ∀ w, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (c w)) :
    P1htAdm c T.c where
  smooth w := ContMDiff.comp (I' := 𝓘(ℝ, E2)) (g := T.c) (f := c w) T.smooth (hc w)
  const x hx := by
    obtain ⟨p, hp, hxp⟩ := hx
    obtain ⟨c₀, h⟩ := T.const p hp
    exact ⟨c₀, h x hxp⟩

/-- The untwisted map is of the class of the twisted map. -/
lemma p1hz_untw (hC : P1WiComps c) {κ : X.S → p1Conf3} (hκ : P1htAdm c κ) {u : X.S → S2}
    (h : P1WiBase c fun y => p1Mob (κ y) (u y)) : P1WiBase c u := by
  have h1 := p1ht_base_inv hC hκ h
  have e : (fun y => p1MobInv (κ y) (p1Mob (κ y) (u y))) = u :=
    funext fun y => p1MobInv_p1Mob _ _
  rwa [e] at h1

end Tw

/-! ## 3. The realisation over `a ≠ 0` -/

section Real

variable {C : NTChart chain3 ntCentre3} {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m}
  {G : X.S → S2}

/-- **The relation of `p1hzReal` is a linear bijection onto the forms of class `(2, δ₀)`**. -/
theorem p1hz_real_class {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
    (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) (hB : P1WiBase c G) (h1 : ∀ o, C.A.s0 o = 1)
    (hs : ‖a‖ < ntSpA1 C) (hh : ∀ j, ‖a j‖ < 1 / 2) {s : (ntFib C) 0} (Q : P1byGl C a X G s)
    (hQH : ∀ F, P1WiClass chain3.X ntCentre3.fold (C.δ 0) F → P1WiClass X G (C.δ 0) (Q.H F))
    (hQB : ∀ g, P1WiClass X G (C.δ 0) g → P1WiClass chain3.X ntCentre3.fold (C.δ 0) (Q.B g))
    (hQa : ∀ g g', Q.B (g + g') = Q.B g + Q.B g') (hQs : ∀ (r : ℝ) g, Q.B (r • g) = r • Q.B g)
    {L : Type 1} [AddCommGroup L] [Module ℝ L] (rd : L →ₗ[ℝ] (ntFib C) 0)
    (hfix : ∀ v, p1b3Rho C a 0 (rd v) = rd v)
    (hrd : ∀ w, p1b3Rho C a 0 w = w → ∃ v, rd v = w) {κ : X.S → p1Conf3} (hκ : P1htAdm c κ)
    {Rep : L → Form E2 X → Prop}
    (hRep : ∀ v ζ, Rep v ζ ↔
      (∀ y : X.S, (jStd.J (G y)).comp ((p1htDi κ G y).comp (ζ y)) =
        -(((p1htDi κ G y).comp (ζ y)).comp (X.j.J y))) ∧
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (Q.B (p1byDi p1bxId G fun y => (p1htDi κ G y).comp (ζ y))) (rd v).1) :
    P1WiAt X (fun y => p1Mob (κ y) (G y)) (C.δ 0) Rep := by
  have h2 := p1wi_at_glu hC hJ hB h1 hs hh Q hQH hQB hQa hQs p1bxId rd hfix hrd
    (Rep := fun v ζ => (∀ y : X.S, (jStd.J (p1bxId.φ (G y))).comp (ζ y) =
        -((ζ y).comp (X.j.J y))) ∧
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (Q.B (p1byDi p1bxId G ζ)) (rd v).1) fun v ζ => Iff.rfl
  exact P1WiAt.congr (p1ht_at_act hC hκ hJ hB C.h0 h2) fun v ζ => (hRep v ζ).symm

/-- A gluing whose maps keep the class `(2, δ₀)`, with a linear splitting. -/
structure P1hzGlC {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    {s : (ntFib C) 0} (Q : P1byGl C a X G s) : Prop where
  H : ∀ F, P1WiClass chain3.X ntCentre3.fold (C.δ 0) F → P1WiClass X G (C.δ 0) (Q.H F)
  B : ∀ g, P1WiClass X G (C.δ 0) g → P1WiClass chain3.X ntCentre3.fold (C.δ 0) (Q.B g)
  smul : ∀ (r : ℝ) g, Q.B (r • g) = r • Q.B g

/-- **The realisation `p1hzReal`** is a linear bijection onto the forms of class `(2, δ₀)`. -/
theorem p1hz_real_at {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
    (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) (hGB : P1WiBase c G) (h1 : ∀ o, C.A.s0 o = 1)
    (hs : ‖a‖ < ntSpA1 C) (hh : ∀ j, ‖a j‖ < 1 / 2)
    {L : Type 1} [AddCommGroup L] [Module ℝ L] {g₀ g : L} {J : L → L} (rd : L → (ntFib C) 0)
    (rdL : L →ₗ[ℝ] (ntFib C) 0) (hrdL : ∀ v, rdL v = rd v)
    (hinj : Injective rd) (hr0 : rd 0 = 0) (hfix : ∀ v, p1b3Rho C a 0 (rd v) = rd v)
    (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (Q : P1byGl C a X G (rd g₀)) (E : P1hzGl Q)
    {A : P1hdTw chain3.X} {s₁ : ℝ} (hA : P1hhFlat A (p1hfRho s₁))
    (hR : ∀ j, a j ≠ 0 → s₁ + 1 ≤ glLength (a j) / 2) {η : Section E2 chain3.X}
    {x : (ntEuSc C) 0}
    (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1)
    (B : P1hdTw X) (hu : ∀ y ∉ X.nodalPts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y)
    (hZ : Q.H (p1hzS A η) = fun y => p1htZ X B.c y (G y))
    (hg : rd g = rd g₀ + p1hzOp A C h1 x)
    (K : P1hzGlC Q) (hrd : ∀ w, p1b3Rho C a 0 w = w → ∃ v, rd v = w) (hκ : P1htAdm c B.c) :
    P1WiAt X (fun y => p1Mob (B.c y) (G y)) (C.δ 0)
      (p1hzReal h1 hs hh rd hinj hr0 hfix hrJ Q E hA hR hx B hu hZ hg).Rep := by
  obtain rfl : (rdL : L → (ntFib C) 0) = rd := funext hrdL
  exact p1hz_real_class hC hJ hGB h1 hs hh Q K.H K.B E.add K.smul rdL hfix hrd hκ fun v ζ => Iff.rfl

end Real

/-! ## 4. The gluings of the tree chart keep the class -/

section Gl

variable {C : NTChart chain3 ntCentre3} {hcap : NTNodeDiscs ntCentre3}
  {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0} (hL : C.L = p1NLoc)
  (hs0 : ∀ o, C.A.s0 o = 1) (hb : NTCapBall C (ntPtdRad C hcap))
  (hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
  (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
  (H : NTZeroHypO C hcap p.2) (hh : ∀ j, ‖p.1 j‖ < 1 / 2)
  (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))
  (hE : P1WiBase (X := chain3.X) (NTSph.comp chain3.k) (p1byU (ntKEta C p.2)))

include hE

theorem p1hzC10 (h1 : p.1 p1ccrMG ≠ 0) (h2 : p.1 p1ccrGG = 0)
    (hG : P1WiBase (X := twoSpheres) p1wiTc
      (p1cgGl10 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrMG))) :
    P1hzGlC (p1byA10 hL hs0 hb hp hpa hO H hh Hc h1 h2) :=
  ⟨fun _ h => p1wi_H10 (p1by_unit hL H) hE C.h0 ⟨h1, hh _⟩ hG h,
    fun _ h => p1wi_B10 (p1by_unit hL H) hE C.h0 ⟨h1, hh _⟩ hG h,
    p1wi_B10_smul (p1by_unit hL H) ⟨h1, hh _⟩⟩

theorem p1hzC01 (h1 : p.1 p1ccrMG = 0) (h2 : p.1 p1ccrGG ≠ 0)
    (hG : P1WiBase (X := twoSpheres) p1wiTc
      (p1cgGl01 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrGG))) :
    P1hzGlC (p1byA01 hL hs0 hb hp hpa hO H hh Hc h1 h2) :=
  ⟨fun _ h => p1wi_H01 (p1by_unit hL H) hE C.h0 ⟨h2, hh _⟩ hG h,
    fun _ h => p1wi_B01 (p1by_unit hL H) hE C.h0 ⟨h2, hh _⟩ hG h,
    p1wi_B01_smul (p1by_unit hL H) ⟨h2, hh _⟩⟩

theorem p1hzC11 (h1 : p.1 p1ccrMG ≠ 0) (h2 : p.1 p1ccrGG ≠ 0)
    (hG : P1WiBase (X := twoSpheres) p1wiTc
      (p1cgGl10 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrMG)))
    (hU : P1WiBase (X := sphere3) p1htSc
      (p1cgGl11 (p1byU (ntKEta C p.2)) stdCutoff (p.1 p1ccrMG) (p.1 p1ccrGG))) :
    P1hzGlC (p1byA11 hL hs0 hb hp hpa hO H hh Hc h1 h2) :=
  ⟨fun F h => by
      have e : (p1byA11 hL hs0 hb hp hpa hO H hh Hc h1 h2).H =
        p1byH11 (p1by_unit hL H) ⟨h1, hh _⟩ ⟨h2, hh _⟩ := by dsimp only [p1byA11]
      have h3 := p1hz_class_H11 (p1by_unit hL H) hE C.h0 ⟨h1, hh _⟩ ⟨h2, hh _⟩ hG hU h
      rw [e]
      exact h3,
    fun _ h => p1hz_class_B11 (p1by_unit hL H) hE C.h0 ⟨h1, hh _⟩ ⟨h2, hh _⟩ hG hU h,
    p1hz_B11_smul (p1by_unit hL H) ⟨h1, hh _⟩ ⟨h2, hh _⟩⟩

end Gl

end GWMemoir
