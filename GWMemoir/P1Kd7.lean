import GWMemoir.P1Kd6
import GWMemoir.P1BunWa10

/-!
# The forms of a chart on the chain over `a₂ ≠ 0` in the normal form with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §2.6 (the hat
gluings) and Theorem 3.13 (p. 72).  Over `a₂ ≠ 0` a point of a chart on the chain of three spheres is
a glued section `η₂ = p1bvcEta a₂ η` on two spheres with the gluing parameter `a₁`, and a form `F`
on the chain is the form `p1bvcDn a₂ F` on two spheres.

* **`p1kd7_Om`**, **`p1kd7_Gl`**: the glued forms of the types `01` and `11` are the glued forms of
  `p1bvcDn a₂ F` along `η₂`;
* **`p1kd7_out`**: a form represented by `w` in the chart on the chain is represented by `w'` in the
  normal form with one node, `w'` the image of `w` under the gluing at the second node;
* **`p1kd7_back`**: the converse, with the splitting at the second node;
* **`p1kd7_anti`**: a form represented in the interior sense is represented by the vector `ρ_a u`
  with an anti-linear form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The glued forms -/

section Form

variable (η : Section E2 chain3.X) (F : Form E2 chain3.X) {a₁ a₂ : ℂ}

/-- **The glued form at the second node** in the chart at the glued map. -/
lemma p1kd7_Pf (h2 : a₂ ∈ t4kΛ) (y : S2) :
    p1bucPf a₂ (p1cgW2 (p1byU η)) (p1byPull1 (p1bucL η F)) y =
      (p1bxFr (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) y)).comp
        (p1bu1Glu a₂ (p1byPull1 F) y) := by
  have hR : ∀ z, p1cgW2 (p1byU η) (Sum.inl z) = p1byU η (NTSph.comp chain3.k 1 (gwIso_R z)) :=
    fun z => by rw [p1cg_R_eq_flip]; rfl
  have hTp : ∀ z : S2, p1bucTp (p1cgW2 (p1byU η)) (p1byPull1 (p1bucL η F)) z =
      p1byPull1 F (Sum.inl z) := fun z => by
    change (p1bxTo (p1cgW2 (p1byU η) (Sum.inl z))).comp _ = _
    rw [hR]
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (fun L : E2 →L[ℝ] E2 => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z v))
      (p1buc8_To_ghost η F (v := 1) (by decide) (gwIso_R z))
  have hTm : p1bucTm (p1cgW2 (p1byU η)) (p1byPull1 (p1bucL η F)) = p1byCmp 2 F :=
    funext fun w => p1buc8_To_ghost η F (v := 2) (by decide) w
  by_cases h : zyB a₂ y = 1
  · rw [p1buc6_far (Or.inr h)]
    have hg : p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) y = p1cgW2 (p1byU η) (Sum.inl y) := by
      rw [← p1buc6_Pm1 h2.1]; exact p1buc6_mfar (Or.inr h)
    have hG : p1bu1Glu a₂ (p1byPull1 F) y = p1byPull1 F (Sum.inl y) := by
      change zyB a₂ y • p1byPull1 F (Sum.inl y) + (1 - zyB a₂ y) • zyQ a₂ (p1byPull1 F) y = _
      rw [h, one_smul, sub_self, zero_smul, add_zero]
    have hy : (p1bxTo (p1cgW2 (p1byU η) (Sum.inl y))).comp
        (p1byPull1 (p1bucL η F) (Sum.inl y)) = p1byPull1 F (Sum.inl y) := hTp y
    rw [hg, hG, ← hy, ← ContinuousLinearMap.comp_assoc]
    refine Eq.symm ((congrArg (fun T : E2 →L[ℝ] E2 => T.comp _) (p1bxFr_To ?_)).trans
      (ContinuousLinearMap.id_comp _))
    rw [hR]; exact p1by_src_ghost η (by decide) _
  · rw [p1buc6_ne h2.1 h, hTp, hTm]
    rfl

/-- **Type `01`.** -/
theorem p1kd7_Om (h2 : a₂ ∈ t4kΛ) : p1bucOm (p1bvcEta a₂ η) (p1bvcDn a₂ F) =
    p1byTwo (p1byCmp 0 (p1bucL η F))
      (p1byRot (p1bucPf a₂ (p1cgW2 (p1byU η)) (p1byPull1 (p1bucL η F)))) := by
  funext y
  rcases y with z | w
  · change (p1bu1M (p1bvcEta a₂ η) z).comp (p1byCmp 0 F z) = _
    rw [p1bvc_M]; rfl
  · refine ContinuousLinearMap.ext fun v => ?_
    set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R w v with hv'
    change p1bxKM (p1bvcEta a₂ η) w (p1bu1Glu a₂ (p1byPull1 F) (gwIso_R w) v') =
      p1bucPf a₂ (p1cgW2 (p1byU η)) (p1byPull1 (p1bucL η F)) (gwIso_R w) v'
    rw [p1kd7_Pf η F h2]
    have e : p1bxKM (p1bvcEta a₂ η) w =
        p1bxFr (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) (gwIso_R w)) := by
      have h := p1bvc_pre_inr η a₂ w
      rw [p1cgGl01_inr] at h
      exact congrArg p1bxFr h
    rw [e]; rfl

/-- Off the unit disc the second cut-off is `1`. -/
lemma p1kd7_b_far (h2 : a₂ ∈ t4kΛ) {z : S2} (hz : ¬ P1byNr z) : zyB a₂ z = 1 := by
  by_cases h : z = -pt 2
  · rw [h]; exact t4kG_neg _
  · have h1 := (p1bvc_far h2 hz).resolve_left h
    rw [zyB, t4kG_of h]
    exact nodeSec_b_eq_one isCutoff_stdCutoff
      (norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) h1)) h1

/-- **Type `11`.** -/
theorem p1kd7_Gl (h1 : a₁ ∈ t4kΛ) (h2 : a₂ ∈ t4kΛ) :
    p1bucGl a₁ a₂ (p1byU η) (p1bucL η F) = zwPull (p1byS2 a₁)
      (p1bucPf a₁ (p1bxPre (p1bvcEta a₂ η)) (p1bucOm (p1bvcEta a₂ η) (p1bvcDn a₂ F))) := by
  have hB : ∀ w, p1byU η (NTSph.comp chain3.k 1 w) ∈ (φp).source :=
    fun w => p1by_src_ghost η (by decide) w
  set U := p1byU η
  set Φ := p1bucL η F
  set η₂ := p1bvcEta a₂ η
  set Ω := p1bucOm η₂ (p1bvcDn a₂ F) with hΩ
  have hΩr : ∀ w, Ω (Sum.inr w) = p1byRot (p1bucPf a₂ (p1cgW2 U) (p1byPull1 Φ)) w := fun w => by
    rw [hΩ, p1kd7_Om η F h2]; rfl
  have hΩl : ∀ z, Ω (Sum.inl z) = p1byCmp 0 Φ z := fun z => by
    rw [hΩ, p1kd7_Om η F h2]; rfl
  refine funext fun z : S2 => ?_
  by_cases hz : P1byNr z
  · rw [(p1buc7_near h1 hB h2.2 hz).2, p1buc7_S h1]
    have hb : zyB a₁ (t4kI a₁ (gwIso_R z)) = 0 := by
      rw [← p1buc7_S_pt h1]; exact p1by_b_S h1 hz
    have e := p1buc6_far' (W := p1bxPre η₂) (Φ := Ω) h1.2 (w := gwIso_R z)
      (p1bxPre_inr_source η₂ _) (Or.inr hb)
    rw [p1buc6_Mf1 h1.1, hΩr] at e
    have e2 := congrFun (p1byRot_rot (p1bucPf a₂ (p1cgW2 U) (p1byPull1 Φ))) z
    rw [← e2]
    exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2)) e.symm
  · have hb := p1kd7_b_far h2 hz
    rw [p1bucGl, p1buc6_far (Or.inr hb)]
    have hI : t4kI a₁ (p1byS2 a₁ z) = gwIso_R z := by
      rw [p1buc7_S_pt h1, t4kI_invol h1]
    have hpre : ∀ w, p1bxPre η₂ (Sum.inr w) = p1NGl stdCutoff a₂ (p1cgW2 U) (gwIso_R w) :=
      fun w => (p1bvc_pre_inr η a₂ w).trans (p1cgGl01_inr _ _ _ _)
    have key : p1bucPf a₁ (p1cgW1 U) (p1byPull0 Φ) (p1byS2 a₁ z) =
        p1bucPf a₁ (p1bxPre η₂) Ω (p1byS2 a₁ z) := by
      refine p1buc6_congr h1.2 ((p1bvc_pre_inl η a₂ _).symm) (hΩl _).symm fun _ _ => ?_
      rw [hI]
      constructor
      · have hg : p1NGl stdCutoff a₂ (p1cgW2 U) z = p1cgW2 U (Sum.inl z) := by
          rw [← p1buc6_Pm1 h2.1]; exact p1buc6_mfar (Or.inr hb)
        rw [hpre, gwIso_R_R, hg]
        change p1cgCmp U 1 (gwIso_R z) = p1cgCmp U 1 (rotS ntFlip z)
        rw [p1cg_R_eq_flip]
      · rw [hΩr]
        have e3 := congrFun (p1byRot_rot (p1byCmp 1 Φ)) (gwIso_R z)
        have e4 : p1bucPf a₂ (p1cgW2 U) (p1byPull1 Φ) (gwIso_R (gwIso_R z)) =
            p1byRot (p1byCmp 1 Φ) (gwIso_R (gwIso_R z)) := by
          rw [p1buc6_far (Or.inr (by rw [gwIso_R_R]; exact hb))]; rfl
        refine e3.symm.trans ?_
        exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (gwIso_R z) : E2 →L[ℝ] E2)) e4.symm
    exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 a₁) z : E2 →L[ℝ] E2)) key

end Form

/-! ## 2. The change of the normal form -/

section Change

variable {d : ℝ} {α : StableMap omS2 3 3 d}

/-- **A form in one normal form read in another one.** -/
lemma p1kd7_iso_out {X X' : NodalSurface 3} (N : X'.Iso X) {c : X.S → p1Conf3} {V : X.S → S2}
    {Ψ : Form E2 X} {c' : X'.S → p1Conf3} {V' : X'.S → S2} {Ψ' : Form E2 X'} {ζ : Form E2 α.dom}
    (hV : ∀ y, p1Mob (c' y) (V' y) = p1Mob (c (N.φ y)) (V (N.φ y)))
    (hΨ : ∀ y, ((p1MobAut (c' y)).d (V' y)).comp (Ψ' y) =
      N.pullbackForm (fun y => ((p1MobAut (c y)).d (V y)).comp (Ψ y)) y)
    (H : P1hnOut X c V α Ψ ζ) : P1hnOut X' c' V' α Ψ' ζ := by
  obtain ⟨f, f1, f2⟩ := H
  refine ⟨N.trans f, fun y => (f1 (N.φ y)).trans (hV y).symm, fun y => ?_⟩
  rw [NodalSurface.Iso.pullbackForm_trans, hΨ y]
  exact congrArg (fun ξ : Form E2 X => N.pullbackForm ξ y) (funext f2)

/-- The normal form depends only on the marked points, the parameters, the map and the form. -/
lemma p1kd7_two_congr {m m' : Fin 3 → S22} (hm : P1NMarkAdm m) (hm' : P1NMarkAdm m') (e : m = m')
    {c c' : S22 → p1Conf3} (e1 : c = c') {V V' : S22 → S2} (e2 : V = V')
    {Ψ Ψ' : Form E2 twoSpheres} (e3 : Ψ = Ψ') {ζ : Form E2 α.dom}
    (H : P1hnOut (p1NDomM m hm) c V α Ψ ζ) : P1hnOut (p1NDomM m' hm') c' V' α Ψ' ζ := by
  subst e e1 e2 e3; exact H

/-- The marked points on the glued sphere. -/
abbrev p1kdQ (τ : Equiv.Perm (Fin 3)) (a₁ a₂ : ℂ) (i : Fin 3) : S2 :=
  p1ng1Inv (nodeSa_c a₁) (p1ttU (p1tcMC τ (nodeSa_c a₂) i))

/-- The marked points on the nodal sphere. -/
abbrev p1kdZ (τ : Equiv.Perm (Fin 3)) (a₂ : ℂ) (i : Fin 3) : S22 :=
  Sum.inr (p1ttU (p1tcMC τ (nodeSa_c a₂) i))

/-- **The scaling between the two models of the glued sphere.** -/
theorem p1kd7_sc (τ : Equiv.Perm (Fin 3)) {a₁ a₂ : ℂ} (h1 : a₁ ∈ t4kΛ) (h2 : a₂ ∈ t4kΛ) :
    ∃ (hQ : Injective (p1kdQ τ a₁ a₂))
      (hm : Injective fun i => p1cdW (nodeSa_c a₁) (nodeSa_c a₂) (p1cdLab τ i))
      (N : (p1nmSph _ hQ).Iso (p1nmSph _ hm)), ∀ y : S2, N.φ y = (p1byS2 a₁).symm y := by
  have hc₁ := nodeSa_c_ne_zero a₁
  have hS : ∀ z : ℂ, (p1byS2 a₁).symm (nodeU_chart.symm z) =
      nodeU_chart.symm ((nodeSa_c a₁)⁻¹ * z) := fun z => by
    have h : p1byS2 a₁ (nodeU_chart.symm ((nodeSa_c a₁)⁻¹ * z)) = nodeU_chart.symm z := by
      rw [sdlJ_scale_chi, mul_inv_cancel_left₀ hc₁]
    rw [← h, (p1byS2 a₁).symm_apply_apply]
  have hm : ∀ i, (p1byS2 a₁).symm (p1kdQ τ a₁ a₂ i) =
        p1cdW (nodeSa_c a₁) (nodeSa_c a₂) (p1cdLab τ i) := fun i => by
    rw [p1kdQ, p1tc1_inv_U, hS, inv_mul_cancel_left₀ hc₁, p1cdW, p1cdLab_apply, p1cdV_lab]
    rfl
  have hinj := (p1cdW_injective (p1cdPar_c h1.1 h1.2) (p1cdPar_c h2.1 h2.2)).comp
    (p1cdLab τ).injective
  have hQ : Injective (p1kdQ τ a₁ a₂) := fun i j e => hinj (by
    have e' := congrArg (p1byS2 a₁).symm e
    exact (hm i).symm.trans (e'.trans (hm j)))
  let f := p1tdSphIso (hu := hQ) (hv := hinj) (p1byS2 a₁).symm
    (zr_holo_symm (X := sphere3) (N := p1byS2 a₁) (sdlJ_scale_holo _)) hm
  exact ⟨hQ, hinj, ⟨f.φ, f.holo, f.marked, f.nodes⟩, fun y => rfl⟩

lemma p1kd7_adm (τ : Equiv.Perm (Fin 3)) {a₂ : ℂ} (h2 : a₂ ∈ t4kΛ) :
    P1NMarkAdm fun i => p1cdZ01 (nodeSa_c a₂) (p1cdLab τ i) :=
  have hA := p1cdAdm01 (p1cdPar_c h2.1 h2.2)
  ⟨hA.inj.comp (p1cdLab τ).injective, fun _ => hA.not_nodal _,
    p1co01F_ghost τ (p1cdPar_c h2.1 h2.2)⟩

lemma p1kd7_admZ (τ : Equiv.Perm (Fin 3)) {a₂ : ℂ} (h2 : a₂ ∈ t4kΛ) :
    P1NMarkAdm (p1kdZ τ a₂) := by
  have e : (fun i => p1cdZ01 (nodeSa_c a₂) (p1cdLab τ i)) = p1kdZ τ a₂ :=
    funext fun i => p1bwt_marks01 τ a₂ i
  rw [← e]; exact p1kd7_adm τ h2

variable {A : P1hdTw chain3.X} {ρ : ℝ} (hA : P1hhFlat A ρ) (hρ1 : ρ ≤ 1)
  {C : NTChart chain3 ntCentre3} {CT : NTChart sphTree2 ntCentre2}
  {τ : Equiv.Perm (Fin 3)} {a : ℂ × ℂ} {η : Section E2 chain3.X} (h2 : a.2 ∈ t4kΛ)
  (h1 : ‖a.1‖ < 1 / 2) (t1 : a.1 ≠ 0 → Real.exp (-Real.pi * glLength a.1) ≤ ρ)
  (t2 : Real.exp (-Real.pi * glLength a.2) ≤ ρ)

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
set_option hygiene false in
local notation "repT" => IsFormRep (A := CT.ntAtlas) (δ := CT.δ) (h0 := CT.h0) (hmono := CT.hmono)

lemma p1kd7_tw01 (t2 : Real.exp (-Real.pi * glLength a.2) ≤ ρ) :
    (p1hwT01 hA a.2).c = p1hhC01 A a.2 := by rw [p1hwT01_eq hA t2]; rfl

include hρ1 in
/-- The parameters of the twist over `a₁ ≠ 0`. -/
lemma p1kd7_tw11 (t1 : Real.exp (-Real.pi * glLength a.1) ≤ ρ)
    (t2 : Real.exp (-Real.pi * glLength a.2) ≤ ρ) (y : S2) :
    p1hhC11 A a.1 a.2 y = p1hfC (p1hwT01 hA a.2) a.1 (p1byS2 a.1 y) :=
  p1hw_C11 hA (p1hw_c_le hρ1 t1) (p1hw_c_le hρ1 t2) t2 y

lemma p1kd7_pull {a₁ a₂ : ℂ} {hQ : Injective (p1kdQ τ a₁ a₂)}
    {hm : Injective fun i => p1cdW (nodeSa_c a₁) (nodeSa_c a₂) (p1cdLab τ i)}
    (N : (p1nmSph _ hQ).Iso (p1nmSph _ hm)) (hN : ∀ y : S2, N.φ y = (p1byS2 a₁).symm y)
    (ξ : Form E2 sphere3) (y : S2) : N.pullbackForm ξ y = zwPull (p1byS2 a₁).symm ξ y := by
  have key : ∀ (φ ψ : S2 → S2), φ = ψ →
      (ξ (φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y : E2 →L[ℝ] E2) =
        (ξ (ψ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y : E2 →L[ℝ] E2) := by
    rintro φ _ rfl; rfl
  exact key _ _ (funext hN)

lemma p1kd7_pull' {a₁ a₂ : ℂ} {hQ : Injective (p1kdQ τ a₁ a₂)}
    {hm : Injective fun i => p1cdW (nodeSa_c a₁) (nodeSa_c a₂) (p1cdLab τ i)}
    (N : (p1nmSph _ hQ).Iso (p1nmSph _ hm)) (hN : ∀ y : S2, N.φ y = (p1byS2 a₁).symm y)
    (ξ : Form E2 sphere3) (y : S2) : N.symm.pullbackForm ξ y = zwPull (p1byS2 a₁) ξ y := by
  have key : ∀ (φ ψ : S2 → S2), φ = ψ →
      (ξ (φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y : E2 →L[ℝ] E2) =
        (ξ (ψ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y : E2 →L[ℝ] E2) := by
    rintro φ _ rfl; rfl
  refine key _ _ (funext fun y : S2 => ?_)
  have e := N.φ.apply_symm_apply y
  have e' : (p1byS2 a₁).symm (N.φ.symm y) = y := (hN _).symm.trans e
  exact (((p1byS2 a₁).apply_symm_apply _).symm).trans (congrArg (p1byS2 a₁) e')

/-- The pull-back of `dM ∘ Ψ` along a diffeomorphism. -/
lemma p1kd7_dM (S : S2D) {c c' : S2 → p1Conf3} {V V' : S2 → S2} {Ψ : Form E2 sphere3} (y : S2)
    (hc : c (S y) = c' y) (hV : V (S y) = V' y) :
    zwPull S (fun y : S2 => ((p1MobAut (c y)).d (V y)).comp (Ψ y)) y =
      ((p1MobAut (c' y)).d (V' y)).comp (zwPull S Ψ y) := by
  rw [← hc, ← hV]; rfl

include hρ1 h2 h1 t1 t2 in
/-- **From the chart on the chain to the normal form with one node.** -/
theorem p1kd7_out {w : (ntFib C) 0} {w' : (ntFib CT) 0}
    (hU : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F → repC F w.1 →
      repT (p1bvcDn a.2 F : Form E2 sphTree2.X) w'.1) {ζ : Form E2 α.dom}
    (H : P1kdOut C A τ a η w α ζ) :
    P1kbOut CT (p1hwT01 hA a.2) (p1kdZ τ a.2) (p1kdQ τ a.1 a.2) a.1 (p1bvcEta a.2 η) w' α ζ := by
  constructor
  · intro h
    obtain ⟨hm, F, ⟨F1, F2⟩, F3⟩ := H.t01 h h2.1
    refine ⟨p1kd7_admZ τ h2, p1bvcDn a.2 F, p1bvcDn_anti h2 F1, hU F F1 F2, ?_⟩
    exact p1kd7_two_congr hm _ (funext fun i => p1bwt_marks01 τ a.2 i) (p1kd7_tw01 hA t2).symm
      (funext fun y => p1bwt_u01 η a.2 y) (p1kd7_Om η F h2).symm F3
  · intro h
    have hΛ : a.1 ∈ t4kΛ := ⟨h, h1⟩
    obtain ⟨hm, F, ⟨F1, F2⟩, F3⟩ := H.t11 h h2.1
    obtain ⟨hQ, hm', N, hN⟩ := p1kd7_sc τ hΛ h2
    refine ⟨hQ, p1bvcDn a.2 F, p1bvcDn_anti h2 F1, hU F F1 F2, ?_⟩
    have hS : ∀ y : S2, p1byS2 a.1 ((p1byS2 a.1).symm y) = y := (p1byS2 a.1).apply_symm_apply
    have hc : ∀ y : S2, p1hhC11 A a.1 a.2 ((p1byS2 a.1).symm y) = p1hfC (p1hwT01 hA a.2) a.1 y :=
      fun y => by rw [p1kd7_tw11 hA hρ1 (t1 h) t2, hS]
    have hV : ∀ y : S2, p1cgGl11 (p1byU η) stdCutoff a.1 a.2 ((p1byS2 a.1).symm y) =
        p1NGl stdCutoff a.1 (p1bxPre (p1bvcEta a.2 η)) y := fun y => by
      have := p1bvc_gl η hΛ h2 ((p1byS2 a.1).symm y)
      rw [hS] at this
      exact this.symm
    refine p1kd7_iso_out N (fun y : S2 => ?_) (fun y : S2 => ?_) F3
    · rw [hN]; exact (congrArg₂ p1Mob (hc y) (hV y)).symm
    · refine Eq.trans ?_ (p1kd7_pull N hN _ y).symm
      refine Eq.trans ?_ (p1kd7_dM (p1byS2 a.1).symm y (hc y) (hV y)).symm
      rw [p1kd7_Gl η F hΛ h2, p1bu1_pull_symm_pull]

include hρ1 h2 h1 t1 t2 in
/-- **The converse**, with the splitting at the second node. -/
theorem p1kd7_back {u : (ntFib CT) 0} {w : (ntFib C) 0}
    (hU : ∀ ν : Form E2 twoSpheres,
      IsAntiOff jStd sphTree2.X ntCentre2.fold (ν : Form E2 sphTree2.X) →
      repT (ν : Form E2 sphTree2.X) u.1 → repC (p1bvcUp a.2 ν) w.1) {ζ : Form E2 α.dom}
    (H : P1kbOut CT (p1hwT01 hA a.2) (p1kdZ τ a.2) (p1kdQ τ a.1 a.2) a.1 (p1bvcEta a.2 η) u α ζ) :
    P1kdOut C A τ a η w α ζ := by
  refine ⟨fun _ h => absurd h h2.1, fun h _ => ?_, fun _ h => absurd h h2.1, fun h _ => ?_⟩
  · obtain ⟨hm, ν, F1, F2, F3⟩ := H.zero h
    refine ⟨p1kd7_adm τ h2, p1bvcUp a.2 ν, ⟨p1bvcUp_anti h2 F1, hU ν F1 F2⟩, ?_⟩
    refine p1kd7_two_congr hm _ (funext fun i => (p1bwt_marks01 τ a.2 i).symm) (p1kd7_tw01 hA t2)
      (funext fun y => (p1bwt_u01 η a.2 y).symm) ?_ F3
    rw [← p1kd7_Om η _ h2, p1bvc_Dn_Up h2]
  · have hΛ : a.1 ∈ t4kΛ := ⟨h, h1⟩
    obtain ⟨hm, ν, F1, F2, F3⟩ := H.ne h
    obtain ⟨hQ, hm', N, hN⟩ := p1kd7_sc τ hΛ h2
    refine ⟨hm', p1bvcUp a.2 ν, ⟨p1bvcUp_anti h2 F1, hU ν F1 F2⟩, ?_⟩
    have hN' : ∀ y : S2, N.symm.φ y = p1byS2 a.1 y := fun y => by
      have e' : (p1byS2 a.1).symm (N.φ.symm y) = y :=
        (hN _).symm.trans (N.φ.apply_symm_apply y)
      exact (((p1byS2 a.1).apply_symm_apply _).symm).trans (congrArg (p1byS2 a.1) e')
    refine p1kd7_iso_out N.symm (fun y : S2 => ?_) (fun y : S2 => ?_) F3
    · rw [hN']
      exact congrArg₂ p1Mob (p1kd7_tw11 hA hρ1 (t1 h) t2 y) (p1bvc_gl η hΛ h2 y).symm
    · rw [p1kd7_Gl η _ hΛ h2, p1bvc_Dn_Up h2]
      refine Eq.trans ?_ (p1kd7_pull' N hN _ y).symm
      exact (p1kd7_dM (p1byS2 a.1) y (p1kd7_tw11 hA hρ1 (t1 h) t2 y).symm
        (p1bvc_gl η hΛ h2 y)).symm

end Change

/-! ## 3. The anti-linear representative -/

section Anti

variable {d : ℝ} {α : StableMap omS2 3 3 d} {C : NTChart sphTree2 ntCentre2}
  {T : P1hdTw twoSpheres} {m : Fin 3 → S22} {Q : Fin 3 → S2} {a : ℂ} {η : Section E2 twoSpheres}

/-- The transport is invertible on the two spheres. -/
lemma p1kd7_hun (hL : C.L = p1NLoc) (η : Section E2 twoSpheres) (z : sphTree2.X.S) :
    IsUnit (C.L.transport jStd (ntCentre2.fold z) (η z)) := by
  rw [hL]; exact p1bu1_isUnit_NLoc _ _

/-- **A form represented in the interior sense** is represented by `ρ_a u` with an anti-linear
form. -/
theorem p1kd7_anti (hL : C.L = p1NLoc) (hs0 : ∀ o, C.A.s0 o = 1) (h1 : ‖a‖ < 1 / 2)
    (hs : ‖a‖ < ntSpA1 C)
    (NF0 : a = 0 → ∃ (hz : P1NMarkAdm m) (f : (p1NDomM _ hz).Iso α.dom),
      ∀ y : S22, α.u (f.φ y) = p1Mob (T.c y) (p1bxPre η y))
    (NF1 : a ≠ 0 → ∃ (hQ : Injective Q) (f : (p1nmSph _ hQ).Iso α.dom),
      ∀ y : S2, α.u (f.φ y) = p1Mob (p1hfC T a y) (p1NGl stdCutoff a (p1bxPre η) y))
    {u : (ntFib C) 0} {ζ : Form E2 α.dom}
    (hζ : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y) (H : P1kbInt C T m Q a η u α ζ) :
    P1kbOut C T m Q a η (p1b3Rho C (fun _ => a) 0 u) α ζ := by
  constructor
  · intro h
    obtain ⟨hz, f, hf⟩ := NF0 h
    obtain ⟨hz', G, m3, m4⟩ := H.zero h
    have hζ' : ∀ y : S2 ⊕ S2, f.pullbackForm ζ y ∈ sphTree2.X.antiLinearForms jStd
        (p1Mob (T.c y) (p1bxPre η y)) y := fun y => by
      have := f.pullbackForm_mem jStd (hζ (f.φ y))
      rwa [hf] at this
    have m6 := p1ka3_zero_in (w := u) hL T η (p1kd7_hun hL η) (ζ := f.pullbackForm ζ) hζ' m3
      (m4 f hf)
    obtain ⟨-, F, F1, F2, F3⟩ := p1ka3_zero_out hL T η (p1kd7_hun hL η) m6.1 m6.2
    refine ⟨hz, F, F1, ?_, f, hf, F3⟩
    rw [h]
    have e : p1b3Rho C (fun _ => (0 : ℂ)) 0 u = u := p1b3Rho_zero C u
    rw [e]; exact F2
  · intro h
    obtain ⟨hz, f, hf⟩ := NF1 h
    obtain ⟨hz', G, m3, m4⟩ := H.ne h
    have hΛ : a ∈ t4kΛ := ⟨h, h1⟩
    have e : ∀ ξ : Form E2 sphere3, zwPull (t4kM a) (zwPull (t4kM a).symm ξ) = ξ := fun ξ =>
      p1bu1_pull_symm_pull (t4kM a).symm ξ
    have hζ' : ∀ y : S2, zwPull (t4kM a).symm (f.pullbackForm ζ) y ∈
        sphere3.antiLinearForms jStd (p1Mob (p1htCc T a y) (p1bz12U a η p1bxId y)) y := by
      refine p1by_push_anti (t4kM a) (p1bu1_holo_M a)
        (u := fun y => p1Mob (p1hfC T a y) (p1NGl stdCutoff a (p1bxPre η) y)) (fun y => ?_)
        fun y => ?_
      · have e' := (t4kM a).symm_apply_apply y
        exact congrArg₂ p1Mob (congrArg (p1hfC T a) e')
          (congrArg (p1NGl stdCutoff a (p1bxPre η)) e')
      · have := f.pullbackForm_mem jStd (hζ (f.φ y))
        rwa [hf] at this
    have m6 := p1ka3_ne_in hΛ T η hs0 hs (w := u) (ζ := zwPull (t4kM a).symm (f.pullbackForm ζ))
      hζ' m3 fun z => (congrFun (e _) z).trans (m4 f hf z)
    obtain ⟨-, F, F1, F2, F3⟩ := p1ka3_ne_out hΛ T η m6.1 m6.2
    exact ⟨hz, F, F1, F2, f, hf, fun z => (congrFun (e _) z).symm.trans (F3 z)⟩

end Anti

end GWMemoir
