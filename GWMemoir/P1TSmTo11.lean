import GWMemoir.P1TSmTo10

/-!
# The charts at `D₁₂₃` and the smooth chart: continuity of the pointwise data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (p. 72), for the
chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

The section part of the chart map is a pointwise function of `a`, `κ`, the triple `p`, the point
`y` of `S²` and the two sections `A_z`, `Z_z` (`GWMemoir.P1TSmTo9`).  This file proves the
continuity used for the openness of the overlap.

* `continuous_p1tsTh`: `y ↦ Θ_T(a, κ)(y)` is continuous;
* **`p1ts_continuous_Az`**, **`p1ts_continuous_Zz`**: `y ↦ A_z(y)` and (for `0 < |a| < 1/2`)
  `y ↦ Z_z(y)` are continuous;
* **`continuousAt_p1tsYS`**, `continuousAt_p1tsIP`: the normalized point and the inner product
  are continuous in `(a, κ, p, y, A, Z)` where `0 < |a| < 1/2`, `P1TripLam l κ` and `K ≠ 0`;
* `p1ts_continuous_Yz`: `y ↦ Y_z(y)` is continuous;
* `p1tst_U_marked`: `u_x(M_{W_T}(eᵢ))` is the `i`-th value `p1tstEv`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Continuity in `y` -/

lemma continuous_p1tsTh (l a κ : ℂ) : Continuous (p1tsTh l a κ) :=
  (p1tsS a).continuous.comp (contMDiff_p1Mob_left (p1tsV1 l κ)).continuous

section Inputs

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

local notation "DT" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- **`y ↦ A_z(y)` is continuous.** -/
theorem p1ts_continuous_Az (l κ₀ : ℂ) (z : DT 0) : Continuous (p1tsAz C hle l κ₀ z) := by
  have hψ : Continuous p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff.continuous
  have h := hψ.smul (p1ns_continuous_incD (p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) (p1nbIncl C hle z.2)).1)
  exact h.comp (continuous_p1tsTh l _ _)

/-- **`y ↦ Z_z(y)` is continuous** for `0 < |a| < 1/2`. -/
theorem p1ts_continuous_Zz (l κ₀ : ℂ) (z : DT 0) (ha : z.1.2 p1nbJ ∈ t4kΛ) :
    Continuous (p1tsZz C hle l κ₀ z) := by
  have hχ : Continuous p1nsChit := (contMDiff_p1nsCut _ _).continuous
  have hz := p1ns_zeta_continuous hχ (fun y hy => p1nsChit_eq_zero hy)
    (p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle z.2)).1
  have hG := p1ns_continuous_nodeSec_G isCutoff_stdCutoff ha.1 ha.2
    (hz.comp continuous_inl) (hz.comp continuous_inr)
  exact hG.comp (continuous_p1tsTh l _ _)

end Inputs

/-! ## 2. The normalized point as a function of `(a, κ, p, y, A, Z)` -/

section YS

variable (l : ℂ) (c : p1Conf3)

/-- **The normalized point is continuous** where `0 < |a| < 1/2`, `P1TripLam l κ` and
`p1nsKE ≠ 0`. -/
theorem continuousAt_p1tsYS {w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2} (ha : w.1 ∈ t4kΛ)
    (hκ : P1TripLam l w.2.1)
    (hK : p1nsKE stdCutoff w.1 (p1tsThf l (w.1, w.2.1, w.2.2.2.1)) w.2.2.2.2.1 w.2.2.2.2.2 ≠ 0) :
    ContinuousAt (p1tsYS l c) w := by
  have hpr : Continuous fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 =>
      ((w.1, w.2.1, w.2.2.2.1) : ℂ × ℂ × S2) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hth : ContinuousAt (fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 =>
      p1tsThf l (w.1, w.2.1, w.2.2.2.1)) w :=
    ContinuousAt.comp (g := p1tsThf l) (contMDiffAt_p1tsThf l ha hκ w.2.2.2.1).continuousAt
      hpr.continuousAt
  have hA : Continuous fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 => w.2.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd)))
  have hZ : Continuous fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 => w.2.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      continuous_snd)))
  have hin : ContinuousAt (fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 =>
      ((w.1, p1tsThf l (w.1, w.2.1, w.2.2.2.1), w.2.2.2.2.1, w.2.2.2.2.2) :
        ℂ × S2 × E3 × E2)) w :=
    continuousAt_fst.prodMk (hth.prodMk (hA.continuousAt.prodMk hZ.continuousAt))
  have hKE0 := (contMDiffAt_p1nsKE (β := stdCutoff) isCutoff_stdCutoff ha.1
    (p1tsThf l (w.1, w.2.1, w.2.2.2.1)) w.2.2.2.2.1 w.2.2.2.2.2).continuousAt
  have hKE : ContinuousAt (fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 =>
      p1nsKE stdCutoff w.1 (p1tsThf l (w.1, w.2.1, w.2.2.2.1)) w.2.2.2.2.1 w.2.2.2.2.2) w :=
    ContinuousAt.comp (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 =>
        ((w.1, p1tsThf l (w.1, w.2.1, w.2.2.2.1), w.2.2.2.2.1, w.2.2.2.2.2) :
          ℂ × S2 × E3 × E2)) hKE0 hin
  have hr : ContinuousAt (fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 =>
      retr (p1nsKE stdCutoff w.1 (p1tsThf l (w.1, w.2.1, w.2.2.2.1)) w.2.2.2.2.1
        w.2.2.2.2.2)) w :=
    ContinuousAt.comp (g := retr) (ncM_contMDiffAt_retr hK).continuousAt hKE
  have hm : ContinuousAt (fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 =>
      p1Mob c (retr (p1nsKE stdCutoff w.1 (p1tsThf l (w.1, w.2.1, w.2.2.2.1)) w.2.2.2.2.1
        w.2.2.2.2.2))) w :=
    ContinuousAt.comp (g := p1Mob c) (contMDiff_p1Mob_left c).continuous.continuousAt hr
  have hp1 : Continuous fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 => w.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hp : ContinuousAt (fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 =>
      ((w.2.2.1, p1Mob c (retr (p1nsKE stdCutoff w.1 (p1tsThf l (w.1, w.2.1, w.2.2.2.1))
        w.2.2.2.2.1 w.2.2.2.2.2))) : p1Conf3 × S2)) w :=
    hp1.continuousAt.prodMk hm
  have hinv : Continuous (fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) :=
    contMDiff_p1MobInv.continuous
  have hfin := ContinuousAt.comp (g := fun q : p1Conf3 × S2 => p1MobInv q.1 q.2)
    (f := fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 =>
      ((w.2.2.1, p1Mob c (retr (p1nsKE stdCutoff w.1 (p1tsThf l (w.1, w.2.1, w.2.2.2.1))
        w.2.2.2.2.1 w.2.2.2.2.2))) : p1Conf3 × S2)) hinv.continuousAt hp
  exact hfin

theorem continuousAt_p1tsIP {w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2} (ha : w.1 ∈ t4kΛ)
    (hκ : P1TripLam l w.2.1)
    (hK : p1nsKE stdCutoff w.1 (p1tsThf l (w.1, w.2.1, w.2.2.2.1)) w.2.2.2.2.1 w.2.2.2.2.2 ≠ 0) :
    ContinuousAt (p1tsIP l c) w := by
  have hy : Continuous fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 => ((w.2.2.2.1 : S2) : E3) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))
  have hY : ContinuousAt (fun w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 =>
      ((p1tsYS l c w : S2) : E3)) w :=
    continuous_subtype_val.continuousAt.comp (continuousAt_p1tsYS l c ha hκ hK)
  exact hy.continuousAt.inner hY

end YS

section Yz

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

local notation "DT" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- **`y ↦ Y_z(y)` is continuous** for `0 < |a| < 1/2` and `P1TripLam l (κ₀ + λ)`. -/
lemma p1ts_continuous_Yz (l κ₀ : ℂ) (c : p1Conf3) {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ)
    (hκ : P1TripLam l (κ₀ + z.1.1)) : Continuous (p1tsYz C hle l κ₀ c z) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hf : Continuous fun y : S2 => ((z.1.2 p1nbJ, κ₀ + z.1.1,
      p1tsConf c (p1tstMk C l κ₀ z), y, p1tsAz C hle l κ₀ z y, p1tsZz C hle l κ₀ z y) :
        ℂ × ℂ × p1Conf3 × S2 × E3 × E2) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_id.prodMk ((p1ts_continuous_Az C hle l κ₀ z).prodMk
        (p1ts_continuous_Zz C hle l κ₀ z hΛ)))))
  exact ContinuousAt.comp (g := p1tsYS l c)
    (continuousAt_p1tsYS l c hΛ hκ (p1tsKE_z_ne_zero C hle l κ₀ hΛ y)) hf.continuousAt

end Yz

/-! ## 3. The values at the marked points -/

section Marked

variable {l κ : ℂ} {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (h : P1TripLam l κ) (hR : P1NFRad hA δ h0 hmono hD c r)

include hR in
/-- **The values of `u_x` at the marked points of the glued sphere**: `u_x(M_{W_T}(eᵢ))` is the
`i`-th value `p1tstEv`. -/
lemma p1tst_U_marked (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) (i : Fin 3) :
    p1nstU c β x (p1Mob (p1tstWx h x ha0) (pt i)) =
      p1tstEv hA δ h0 hmono hD l κ c x.1.2 i := by
  rw [p1Mob_eval, p1Pt_p1tstW]
  have key : ∀ (O : StableMap omS2 3 3 (δ 0)) (D : NodalSurface 3) (f : D.S → S2),
      O.dom = D → HEq O.u f → O.u (O.dom.marked i) = f (D.marked i) := by
    intro O D f hd hu
    subst hd
    rw [eq_of_heq hu]
  have e := key (p1TripObjF h hR x) _ (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2))
    (p1TripObjF_dom_ne h hR x ha0)
    (show HEq (p1TripObjF h hR x).u (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2))
      from (p1TripObjF_u h hR x).symm ▸ (p1TripObj_ne_dom_u h hR x ha0).2)
  exact e.symm.trans (p1tst_obj_ev h hR x i)

end Marked

end GWMemoir
