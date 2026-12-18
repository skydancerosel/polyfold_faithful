import GWMemoir.P1CSmTo14

/-!
# The corner charts and the smooth chart: continuity of the pointwise data, marked values

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (p. 72), for the
chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The section part of `τ_C` is a pointwise function of `a₁`, `a₂`, the triple `p`, the point `y`
of `S²` and the three sections `A_x`, `Z₁`, `Z₂` (`GWMemoir.P1CSmTo14`).  This file proves the
continuity used for the openness of the overlap, and the values of the glued map at the marked
points.

* **`p1cs_continuous_Az`**, **`p1cs_continuous_Z1z`**, **`p1cs_continuous_Z2z`**: the three
  sections are continuous (for `0 < |a₁|, |a₂| < 1/2`);
* **`continuousAt_p1csYS`**, `continuousAt_p1csIP`: the normalized point and `⟪y, Y⟫` are
  continuous in `(a₁, a₂, p, y, A, Z₁, Z₂)` where `0 < |a₁|, |a₂| < 1/2` and `K ≠ 0`;
* `p1cs_continuous_Yz`: `y ↦ Y_x(y)` is continuous;
* **`p1cst_U_marked`**: `u_q(M_{W_C}(eᵢ))` is the `i`-th value `p1cEv`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Continuity in `y` -/

section Inputs

variable (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3))

local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

lemma continuous_p1csS_Th (a₁ a₂ : ℂ) : Continuous fun y => p1tsS a₁ (p1csTh τ a₂ y) :=
  (p1tsS a₁).continuous.comp (continuous_p1csTh τ a₂)

/-- **`y ↦ A_x(y)` is continuous.** -/
theorem p1cs_continuous_Az (x : DC 0) : Continuous (p1csAz C τ x) :=
  (p1csAf_continuous (ntocEta_spec C x.2).1).comp (continuous_p1csS_Th τ _ _)

/-- **`y ↦ Z₁(y)` is continuous** for `0 < |a₁| < 1/2`. -/
theorem p1cs_continuous_Z1z {x : DC 0} (ha : x.1.1 ∈ t4kΛ) : Continuous (p1csZ1z C τ x) := by
  have hz := p1csZ1_continuous (ntocEta_spec C x.2).1
  have hG := p1ns_continuous_nodeSec_G isCutoff_stdCutoff ha.1 ha.2
    (hz.comp continuous_inl) (hz.comp continuous_inr)
  exact hG.comp (continuous_p1csS_Th τ _ _)

/-- **`y ↦ Z₂(y)` is continuous** for `0 < |a₂| < 1/2`. -/
theorem p1cs_continuous_Z2z {x : DC 0} (ha : x.1.2 ∈ t4kΛ) : Continuous (p1csZ2z C τ x) := by
  have hz := p1csZ2_continuous (ntocEta_spec C x.2).1
  have hG := p1ns_continuous_nodeSec_G isCutoff_stdCutoff ha.1 ha.2
    (hz.comp continuous_inl) (hz.comp continuous_inr)
  exact hG.comp (continuous_p1csTh τ _)

end Inputs

/-! ## 2. The normalized point as a function of `(a₁, a₂, p, y, A, Z₁, Z₂)` -/

section YS

variable (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

/-- `(a, y) ↦ Θ_C(a)(y)` is continuous at `0 < |a| < 1/2`. -/
lemma continuousAt_p1csTh2 {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    ContinuousAt (fun q : ℂ × S2 => p1csTh τ q.1 q.2) (a, y) :=
  (contMDiffAt_p1csMobW τ ha y).continuousAt

/-- **The blended point is continuous** in `(a₁, a₂, p, y, A, Z₁, Z₂)` where
`0 < |a₁|, |a₂| < 1/2`. -/
theorem continuousAt_p1csKw {w : P1csW} (ha₁ : w.1 ∈ t4kΛ) (ha₂ : w.2.1 ∈ t4kΛ) :
    ContinuousAt (fun w : P1csW => p1csKE stdCutoff w.1 (p1csTh τ w.2.1 w.2.2.2.1)
      w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2) w := by
  have hpr : Continuous fun w : P1csW => ((w.2.1, w.2.2.2.1) : ℂ × S2) :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hth : ContinuousAt (fun w : P1csW => p1csTh τ w.2.1 w.2.2.2.1) w :=
    ContinuousAt.comp (g := fun q : ℂ × S2 => p1csTh τ q.1 q.2)
      (f := fun w : P1csW => ((w.2.1, w.2.2.2.1) : ℂ × S2))
      (continuousAt_p1csTh2 τ ha₂ w.2.2.2.1) hpr.continuousAt
  have hA : Continuous fun w : P1csW => w.2.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd)))
  have hZ1 : Continuous fun w : P1csW => w.2.2.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd))))
  have hZ2 : Continuous fun w : P1csW => w.2.2.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd))))
  have hin : ContinuousAt (fun w : P1csW =>
      ((w.1, p1csTh τ w.2.1 w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2) :
        ℂ × S2 × E3 × E2 × E2)) w :=
    continuousAt_fst.prodMk (hth.prodMk (hA.continuousAt.prodMk
      (hZ1.continuousAt.prodMk hZ2.continuousAt)))
  have hKE0 := (contMDiffAt_p1csKE (β := stdCutoff) isCutoff_stdCutoff ha₁
    (p1csTh τ w.2.1 w.2.2.2.1) w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2).continuousAt
  exact ContinuousAt.comp (g := fun q : ℂ × S2 × E3 × E2 × E2 =>
      p1csKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (f := fun w : P1csW =>
      ((w.1, p1csTh τ w.2.1 w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2) :
        ℂ × S2 × E3 × E2 × E2)) hKE0 hin

/-- **The normalized point is continuous** where `0 < |a₁|, |a₂| < 1/2` and `p1csKE ≠ 0`. -/
theorem continuousAt_p1csYS {w : P1csW} (ha₁ : w.1 ∈ t4kΛ) (ha₂ : w.2.1 ∈ t4kΛ)
    (hK : p1csKE stdCutoff w.1 (p1csTh τ w.2.1 w.2.2.2.1) w.2.2.2.2.1 w.2.2.2.2.2.1
      w.2.2.2.2.2.2 ≠ 0) :
    ContinuousAt (p1csYS τ κ) w := by
  have hKE := continuousAt_p1csKw τ ha₁ ha₂
  have hr : ContinuousAt (fun w : P1csW =>
      retr (p1csKE stdCutoff w.1 (p1csTh τ w.2.1 w.2.2.2.1) w.2.2.2.2.1 w.2.2.2.2.2.1
        w.2.2.2.2.2.2)) w :=
    ContinuousAt.comp (g := retr) (ncM_contMDiffAt_retr hK).continuousAt hKE
  have hm : ContinuousAt (fun w : P1csW =>
      p1Mob κ (retr (p1csKE stdCutoff w.1 (p1csTh τ w.2.1 w.2.2.2.1) w.2.2.2.2.1
        w.2.2.2.2.2.1 w.2.2.2.2.2.2))) w :=
    ContinuousAt.comp (g := p1Mob κ) (contMDiff_p1Mob_left κ).continuous.continuousAt hr
  have hp1 : Continuous fun w : P1csW => w.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hp : ContinuousAt (fun w : P1csW =>
      ((w.2.2.1, p1Mob κ (retr (p1csKE stdCutoff w.1 (p1csTh τ w.2.1 w.2.2.2.1) w.2.2.2.2.1
        w.2.2.2.2.2.1 w.2.2.2.2.2.2))) : p1Conf3 × S2)) w :=
    hp1.continuousAt.prodMk hm
  have hinv : Continuous (fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) :=
    contMDiff_p1MobInv.continuous
  exact ContinuousAt.comp (g := fun q : p1Conf3 × S2 => p1MobInv q.1 q.2)
    (f := fun w : P1csW =>
      ((w.2.2.1, p1Mob κ (retr (p1csKE stdCutoff w.1 (p1csTh τ w.2.1 w.2.2.2.1) w.2.2.2.2.1
        w.2.2.2.2.2.1 w.2.2.2.2.2.2))) : p1Conf3 × S2)) hinv.continuousAt hp

theorem continuousAt_p1csIP {w : P1csW} (ha₁ : w.1 ∈ t4kΛ) (ha₂ : w.2.1 ∈ t4kΛ)
    (hK : p1csKE stdCutoff w.1 (p1csTh τ w.2.1 w.2.2.2.1) w.2.2.2.2.1 w.2.2.2.2.2.1
      w.2.2.2.2.2.2 ≠ 0) :
    ContinuousAt (p1csIP τ κ) w := by
  have hy : Continuous fun w : P1csW => ((w.2.2.2.1 : S2) : E3) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))
  have hY : ContinuousAt (fun w : P1csW => ((p1csYS τ κ w : S2) : E3)) w :=
    continuous_subtype_val.continuousAt.comp (continuousAt_p1csYS τ κ ha₁ ha₂ hK)
  exact hy.continuousAt.inner hY

end YS

section Yz

variable (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **`y ↦ Y_x(y)` is continuous** for `0 < |a₁|, |a₂| < 1/2`. -/
lemma p1cs_continuous_Yz {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) :
    Continuous (p1csYz C τ κ x) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hf : Continuous fun y : S2 => ((x.1.1, x.1.2, p1csConf κ τ (p1cevLin C τ x), y,
      p1csAz C τ x y, p1csZ1z C τ x y, p1csZ2z C τ x y) : P1csW) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_id.prodMk ((p1cs_continuous_Az C τ x).prodMk
        ((p1cs_continuous_Z1z C τ ha.1).prodMk (p1cs_continuous_Z2z C τ ha.2))))))
  exact ContinuousAt.comp (g := p1csYS τ κ)
    (f := fun y : S2 => ((x.1.1, x.1.2, p1csConf κ τ (p1cevLin C τ x), y,
      p1csAz C τ x y, p1csZ1z C τ x y, p1csZ2z C τ x y) : P1csW))
    (continuousAt_p1csYS τ κ ha.1 ha.2 (p1csKE_z_ne_zero C τ ha y)) hf.continuousAt

end Yz

/-! ## 3. The values at the marked points -/

section Marked

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) {κ : p1Conf3} {r : ℝ}
  (hR : P1coRad C κ r) {β : ℝ → ℝ} (hβ : IsCutoff β) (τ : Equiv.Perm (Fin 3))

include hL hR hβ in
/-- **The values of `u_q` at the marked points of the glued sphere**: `u_q(M_{W_C}(eᵢ))` is the
`i`-th value `p1cEv`. -/
lemma p1cst_U_marked (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) (i : Fin 3) :
    p1cstU C κ β q.1 (p1Mob (p1cstWq τ q h₁ h₂) (pt i)) = p1cEv C κ τ q.1 i := by
  rw [p1Mob_eval, p1Pt_p1cstW]
  have key : ∀ (O : StableMap omS2 3 3 (C.δ 0)) (D : NodalSurface 3) (f : D.S → S2),
      O.dom = D → HEq O.u f → O.u (O.dom.marked i) = f (D.marked i) := by
    intro O D f hd hu
    subst hd
    rw [eq_of_heq hu]
  have e := key (p1CObjF hR hβ q τ) _ (p1cstU C κ β q.1) (p1cst_obj_ne hR hβ τ q h₁ h₂).1
    (p1cst_obj_ne hR hβ τ q h₁ h₂).2
  exact e.symm.trans (p1cEv_marked hL hβ hR q τ i)

end Marked

end GWMemoir
