import GWMemoir.P1Hm8
import GWMemoir.P1Hg4
import GWMemoir.P1Hh6
import GWMemoir.P1TSmTo2

/-!
# The evaluation maps on the charts at a twisted triple point and on the twisted chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (the evaluation
maps are sc-smooth), for stable maps into `S²` of genus `0` with three marked points and class
`[ℙ¹]`: the values at the three marked points on the charts `p1hgUnif` (one ghost sphere with three
marked points) and `p1hhUnif` (the chain of three spheres) at twisted centres.

On the ghost sphere with three marked points the last one, `χ⁻¹(l(κ₀ + λ))`, moves with the modulus.
The value there is `M_{A(y)}(ex(e₂, η(y)))` at `y = χ⁻¹(l(κ₀ + λ))`: the section enters through the
sc-smooth map `(λ, a, η) ↦ η(y)` (`p1te_D123_sc`), and the twist through the smooth function
`λ ↦ A(y)`.  On the chain the marked points are fixed.

* `p1hxT A l κ₀`: `(λ, w) ↦ (M_{A(yᵢ)}(ex(e₂, wᵢ)))ᵢ`, of class `C^∞` (**`contMDiff_p1hxT`**);
  **`p1hx_hgEv_eq`**: the evaluation is `p1hxT` after an sc-smooth map (**`p1hx_mk_isScSmooth`**);
* **`p1hx_hg_ev`**: the evaluation is sc-smooth on `p1hgUnif`;
* `p1hxC A τ`, **`contMDiff_p1hxC`**, **`p1hx_hh_ev`**: the same on `p1hhUnif`;
* **`p1hx_hg_evObj`**, **`p1hx_hh_evObj`**: the statements in the form of `P1hmBd.Ok.ev`, for the
  charts in a family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The smooth part at a triple point -/

/-- The three marked points of the ghost sphere are smooth functions of the modulus. -/
lemma p1hx_contMDiff_gh (l : ℂ) (i : Fin 3) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ fun k : ℂ => (Sum.inr (p1tstGh l k i) : twoSpheres.S) := by
  fin_cases i
  · exact (contMDiff_const (c := (Sum.inr (nodeU_chart.symm l) : twoSpheres.S)))
  · exact (contMDiff_const (c := (Sum.inr (-pt 2 : S2) : twoSpheres.S)))
  · exact p1em2_contMDiff_ghost l

/-- **The twisted values at the marked points of the ghost**:
`(λ, w) ↦ (M_{A(yᵢ)}(ex(e₂, wᵢ)))ᵢ`, `yᵢ` the marked points for the modulus `κ₀ + λ`. -/
def p1hxT (A : P1hdTw twoSpheres) (l κ₀ : ℂ) (w : ℂ × (E2 × E2 × E2)) : Fin 3 → S2 := fun i =>
  p1Mob (A.c (Sum.inr (p1tstGh l (κ₀ + w.1) i))) (p1NLoc.ex ⟨pt 2, p1tstPr i w.2⟩)

/-- **`p1hxT` is `C^∞`.** -/
theorem contMDiff_p1hxT (A : P1hdTw twoSpheres) (l κ₀ : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ × (E2 × E2 × E2)) (powModel E2 3) ∞ (p1hxT A l κ₀) := by
  refine p1ev_contMDiff_pi fun i => ?_
  have h1 : ContMDiff 𝓘(ℝ, ℂ × (E2 × E2 × E2)) 𝓘(ℝ, ℂ) ∞
      fun w : ℂ × (E2 × E2 × E2) => κ₀ + w.1 :=
    (contDiff_const.add contDiff_fst).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℂ × (E2 × E2 × E2)) 𝓘(ℝ, E2) ∞
      fun w : ℂ × (E2 × E2 × E2) => p1tstPr i w.2 :=
    ((p1tstPr i).contDiff.comp contDiff_snd).contMDiff
  exact fun w => p1hd_mob_smoothAt
    ((A.smooth.comp ((p1hx_contMDiff_gh l i).comp h1)) w)
    (((p1cev_contMDiff_ex (pt 2)).comp h2) w)

/-! ## 2. The evaluation at a triple point -/

section T

variable (C : NTChart sphTree2 ntCentre2)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The modulus and the values of the section at the marked points:
`(λ, a, x) ↦ (λ, (η_x(yᵢ))ᵢ)`. -/
def p1hxMk (l κ₀ : ℂ) (z : (parDom (ℂ × V) (ntEuSc C)) 0) : ℂ × (E2 × E2 × E2) :=
  (z.1.1, p1tstMk C l κ₀ z)

/-- **`p1hxMk` is sc-smooth** on the domain `{κ₀ + λ ∈ Λ₀} × U`. -/
theorem p1hx_mk_isScSmooth (l : ℂ) {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀)
    (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ) {U : Set ((parDom V (ntEuSc C)) 0)}
    (hU : IsOpen U) :
    IsScSmooth (E := parDom (ℂ × V) (ntEuSc C)) (F := ScBanach.const (ℂ × (E2 × E2 × E2)))
      (p1trcDom Λ₀ κ₀ U) (p1hxMk C l κ₀) := by
  have hDom := p1trcDom_isScDomain (V := V) (E := ntEuSc C) (κ₀ := κ₀) hU hΛ
  have h1 : IsScSmooth (E := parDom (ℂ × V) (ntEuSc C)) (F := ScBanach.const ℂ) univ
      fun z => z.1.1 :=
    p1cev_clm_isScSmooth (W := parDom (ℂ × V) (ntEuSc C))
      ((ContinuousLinearMap.fst ℝ ℂ V).comp (ContinuousLinearMap.fst ℝ (ℂ × V) ((ntEuSc C) 0)))
  have h2 := h1.comp hDom (isScDomain_univ _) (isScSmooth_id hDom) (mapsTo_univ _ _)
  have hp := h2.scPair hDom (p1tst_mk_isScSmooth C l hΛ hΛl κ₀ hU)
  exact (p1cev_clm_isScSmooth (W := (ScBanach.const ℂ).prod (ScBanach.const (E2 × E2 × E2)))
    (ContinuousLinearMap.id ℝ (ℂ × (E2 × E2 × E2)))).comp hDom (isScDomain_univ _) hp
      (mapsTo_univ _ _)

variable (hle : P1NBLe C) (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hgDat}

/-- **The evaluation is `p1hxT` after `p1hxMk`.** -/
theorem p1hx_hgEv_eq (z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :
    p1hgEv D (D.κ₀ + z.1.1) (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1nbIncl C hle z.2)) = p1hxT D.A D.l D.κ₀ (p1hxMk C D.l D.κ₀ z) := by
  funext i
  rw [p1tst_eta_incl C hle, p1hxT, p1hxMk, p1tstPr_mk]
  rfl

variable (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

/-- **The evaluation at the three marked points is sc-smooth on the chart at a twisted triple
point.** -/
theorem p1hx_hg_ev : (p1hgUnif C hle hE h1 hβ h).P.IsScSmoothMap (powMPolyfold E2 S2 3) fun z =>
    (ULift.up fun i => ((p1hgUnif C hle hE h1 hβ h).obj z).1.u
      (((p1hgUnif C hle hE h1 hβ h).obj z).1.dom.marked i) : ULift.{1} (Fin 3 → S2)) := by
  have hU : IsOpen (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) D.s {x | ‖x‖ < D.r}) :=
    isOpen_ppDom (isOpen_lt continuous_norm continuous_const)
  have hl : ball D.κ₀ D.t ⊆ {κ | P1TripLam D.l κ} := by
    obtain ⟨_, _, _, hR⟩ := h
    exact hR.lam
  have e : (fun z : (p1hgUnif C hle hE h1 hβ h).O =>
      (ULift.up fun i => ((p1hgUnif C hle hE h1 hβ h).obj z).1.u
        (((p1hgUnif C hle hE h1 hβ h).obj z).1.dom.marked i) : ULift.{1} (Fin 3 → S2))) =
      fun z => ULift.up (p1hxT D.A D.l D.κ₀ (p1hxMk C D.l D.κ₀ z.down.1)) :=
    funext fun z => congrArg ULift.up ((funext fun i => p1hg_ev C hle hE hβ h z.down i).trans
      (p1hx_hgEv_eq C hle z.down.1))
  rw [e]
  exact p1tst_retract_comp (p1hg_isScRetract C hβ D) (p1hgO0 C hβ D) Homeomorph.ulift
    (p1trcDom_isScDomain hU isOpen_ball) (p1t1O_sub_cr C hβ le_rfl le_rfl)
    (p1hx_mk_isScSmooth C D.l isOpen_ball hl D.κ₀ hU)
    (G := fun w => ULift.up (p1hxT D.A D.l D.κ₀ w)) (contMDiff_p1hxT D.A D.l D.κ₀)

/-- **The evaluation of the chart in a family is sc-smooth**, in the form of `P1hmBd.Ok.ev`. -/
theorem p1hx_hg_evObj {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hs : p1hgOb C hle hE hβ h ⊆ ⋃ i, Ob i) {Φ : (t4gCat Ob haut).Uniformizer}
    (hΦ : Φ = t4gLiftU (hfin' := t4gOb_finite Ob haut) hs (p1hgUnif C hle hE h1 hβ h)) :
    Φ.P.IsScSmoothMap (powMPolyfold E2 S2 3)
      fun x => ULift.up (evObj (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)) (Φ.obj x)) := by
  subst hΦ
  exact p1hx_hg_ev C hle hE h1 hβ h

end T

/-! ## 3. The evaluation on the chain -/

/-- **The twisted values at the marked points of the chain**:
`w ↦ (M_{A(y_l)}(ex(c.fold(y_l), w_l)))_l`. -/
def p1hxC (A : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3)) (w : Fin 3 → E2) : Fin 3 → S2 := fun l =>
  p1Mob (A.c (p1cevPt τ l)) (p1NLoc.ex ⟨ntCentre3.fold (p1cevPt τ l), w l⟩)

/-- **`p1hxC` is `C^∞`.** -/
theorem contMDiff_p1hxC (A : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3)) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) (powModel E2 3) ∞ (p1hxC A τ) := by
  refine p1ev_contMDiff_pi fun l => ?_
  have hp : ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w : Fin 3 → E2 => w l :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E2) l).contDiff.contMDiff
  exact (contMDiff_p1Mob_left _).comp ((p1cev_contMDiff_ex _).comp hp)

section C

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hhDat}
  (h : P1hhOK C D) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)

include hL in
/-- **The evaluation is `p1hxC` after the linear part of the untwisted one.** -/
theorem p1hx_hhEv_eq (q : p1hhO C hβ D) :
    p1hhEv C D q.1.2 = p1hxC D.A D.lab (p1cevLin C D.lab q.1) := by
  funext i
  rw [p1hhEv_eq q hL i, p1cEv_apply, p1Mob_std]
  rfl

/-- **The evaluation at the three marked points is sc-smooth on the chart at the twisted chain.** -/
theorem p1hx_hh_ev : (p1hhUnif C hβ h h1 hL).P.IsScSmoothMap (powMPolyfold E2 S2 3) fun z =>
    (ULift.up fun i => ((p1hhUnif C hβ h h1 hL).obj z).1.u
      (((p1hhUnif C hβ h h1 hL).obj z).1.dom.marked i) : ULift.{1} (Fin 3 → S2)) := by
  have e : (fun z : (p1hhUnif C hβ h h1 hL).O =>
      (ULift.up fun i => ((p1hhUnif C hβ h h1 hL).obj z).1.u
        (((p1hhUnif C hβ h h1 hL).obj z).1.dom.marked i) : ULift.{1} (Fin 3 → S2))) =
      fun z => ULift.up (p1hxC D.A D.lab (p1cevLin C D.lab z.down.1)) :=
    funext fun z => congrArg ULift.up ((funext fun i => p1hhObj_ev h z.down hL i).trans
      (p1hx_hhEv_eq C hβ hL z.down))
  rw [e]
  exact p1cev_retract_comp (p1hh_isScRetract C hβ D) (p1hhO0 C hβ D) Homeomorph.ulift
    (p1cevLin C D.lab) (G := fun w => ULift.up (p1hxC D.A D.lab w)) (contMDiff_p1hxC D.A D.lab)

/-- **The evaluation of the chart in a family is sc-smooth**, in the form of `P1hmBd.Ok.ev`. -/
theorem p1hx_hh_evObj {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hs : p1hhOb C hβ h ⊆ ⋃ i, Ob i) {Φ : (t4gCat Ob haut).Uniformizer}
    (hΦ : Φ = t4gLiftU (hfin' := t4gOb_finite Ob haut) hs (p1hhUnif C hβ h h1 hL)) :
    Φ.P.IsScSmoothMap (powMPolyfold E2 S2 3)
      fun x => ULift.up (evObj (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)) (Φ.obj x)) := by
  subst hΦ
  exact p1hx_hh_ev C hβ h h1 hL

end C

end GWMemoir
