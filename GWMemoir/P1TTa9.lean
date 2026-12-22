import GWMemoir.P1TTa8
import GWMemoir.P1NN43
import GWMemoir.P1TSmInv8

/-!
# The transition between two charts at `D₁₂₃` in the coordinates `(κ, a, η)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps).

The chart `T` at `D₁₂₃` has the points `z = (λ, a, η)`, `κ = κ₀ + λ`, `η(inl e₀) = 0`.

* `p1ttJ`: `(λ, a, η) ↦ (a, η)`, the point of the splicing of `twoSpheres`;
* `p1ttFm`: the ambient map `z ↦ (κ′ - κ₁, a′, η′)`, `(a′, η′) = F(a, η)`,
  `κ′ = κ + (κ - 1) τ c_{a′} / λ′`; **`isScSmooth_p1ttFm`**;
* `P1ttRad`, **`p1tt_exists_rad`**: a radius function of the centres with the lifts;
* `P1ttLift.rel0`: the relation of the maps over `a = 0` with the domain map of the lift.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The radius function -/

section Rad

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGC : GlueCharts A) (hσD : P1NSigDisc A) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **`R` is a radius function for the lifts between the charts at `D₁₂₃`**: at isomorphic points
over `a = 0` with `‖x₀‖ < R(c)`, `‖x₀′‖ < R(c′)` there is a lift `P1ttLift`, with the domain map
`M_e` at the point. -/
def P1ttRad (R : p1Conf3 → ℝ) : Prop :=
  (∀ c, 0 < R c) ∧ ∀ (l l' : ℂ) (_ : l ≠ 0) (_ : Real.exp (-2 * Real.pi) < ‖l'‖)
    (c c' : p1Conf3) (x₀ x₀' : EU 0) (e : p1Conf3), ‖x₀‖ < R c → ‖x₀'‖ < R c' →
      P1ttRel0 hA hD l l' c c' x₀ x₀' e → ηe x₀' (Sum.inl (pt 0)) = 0 →
      ∀ N₂ : Set (EU 0), IsOpen N₂ → x₀' ∈ N₂ →
      ∃ (v : EU 0 → ℂ × ℂ) (M : ℝ) (Vw : Set (ℂ × ℂ)) (N : Set (ℂ × ℂ × ℂ))
        (V : Set (((ScBanach.const ℂ).prod EU) 0))
        (F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0),
        P1ttLift hA hD hGC hσD hβ l l' c c' N₂ x₀ x₀' v M Vw N V F ∧
          ∀ a y, p1ttD (a, v x₀) y = p1Mob e y

/-- **There is a radius function.** -/
theorem p1tt_exists_rad (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) {κw Dw : ℝ}
    (hW : P1ndtWt δ κw Dw) (hs1 : ∀ j, A.s0 j = 1) :
    ∃ R : p1Conf3 → ℝ, P1ttRad hA hD hGC hσD hβ R := by
  obtain ⟨r₁, hr₁, H⟩ := p1tt_lift hA hD hGC hσD hδ0 hδ hW hs1 hβ
  choose R hR0 hR1 HR using H
  exact ⟨R, hR0, fun l l' hl hl' c c' x₀ x₀' e hx hx' => HR c' l l' hl hl' c x₀ x₀' e
    (hx.trans_le (hR1 c)) hx'⟩

/-- The relation with the parameters of a lift over `a = 0`. -/
theorem P1ttLift.rel0 {hA : IsStdNeck A} {hD : P1NDense hA δ h0 hmono} {hGC : GlueCharts A}
    {hσD : P1NSigDisc A} {hβ : IsCutoff β} {l l' : ℂ} (hl : l ≠ 0) (hl' : l' ≠ 0)
    {c c' : p1Conf3} {N₂ : Set ((p1NEuSc hA δ h0 hmono hD) 0)}
    {x₀ x₀' : (p1NEuSc hA δ h0 hmono hD) 0} {v : (p1NEuSc hA δ h0 hmono hD) 0 → ℂ × ℂ} {M : ℝ}
    {Vw : Set (ℂ × ℂ)} {N : Set (ℂ × ℂ × ℂ)}
    {V : Set (((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0)}
    {F : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →
      ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (L : P1ttLift hA hD hGC hσD hβ l l' c c' N₂ x₀ x₀' v M Vw N V F)
    {q : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0} (hq : q ∈ V) (ha : q.1 = 0) :
    P1ttRel0 hA hD l l' c c' q.2 (F q).2
      (p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA l l') v q)) := by
  have hP : (p1ttPar (p1ttA l l') v q).1 = 0 := by
    rw [← L.fst q hq]; exact (L.zero_iff q hq).1 ha
  refine ⟨p1tt_cf_pt2 _, fun y => ?_, fun z => ?_⟩
  · change p1Mob c' (p1NPre p1NLoc _ (Sum.inl y)) = _
    rw [L.rel_zero_main q hq ha, p1ng1Tg, p1Mob_p1MobInv]
    rfl
  · change p1Mob c' (p1NPre p1NLoc _ (Sum.inr _)) = _
    rw [L.rel_zero_ghost q hq ha, p1ng1Tg, p1Mob_p1MobInv, p1ttC_zero hl hl' hP]
    rfl

end Rad

/-! ## 2. The ambient map -/

section Amb

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option quotPrecheck false in
local notation "EN" => (ScBanach.const ℂ).prod EU2
set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- **The point `(a, η)`** of a point `(λ, a, η)`. -/
def p1ttJ (z : ET 0) : EN 0 := (z.1.2 p1nbJ, p1nbIncl C hle z.2)

lemma isScSmooth_p1ttJ : IsScSmooth (E := ET) (F := EN) univ (p1ttJ C hle) := by
  have hU : IsScDomain ET univ := isScDomain_univ _
  have h1 : IsScSmooth (E := ET) (F := ScBanach.const ℂ) univ fun z => z.1.2 p1nbJ := by
    have e1 := (ScBanach.prodFstOp (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ)))
      (ntEuSc C)).isScSmooth hU
    exact IsScSmooth.comp hU (isScDomain_univ _)
      ((ScOperator.ofConst ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) p1nbJ).comp
        (ContinuousLinearMap.snd ℝ ℂ (Fin sphTree2.k → ℂ)))).isScSmooth (isScDomain_univ _)) e1
      (mapsTo_univ _ _)
  have h2 : IsScSmooth (E := ET) (F := blocks C.A C.δ C.h0 C.hmono) univ fun z => z.2.1 := by
    have e1 := (ScBanach.prodSndOp (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ)))
      (ntEuSc C)).isScSmooth hU
    exact IsScSmooth.comp hU (isScDomain_univ _)
      ((p1ncbIncl (nt_isScSubspace_Eu C)).isScSmooth (isScDomain_univ _)) e1 (mapsTo_univ _ _)
  have h3 : IsScSmooth (E := ET) (F := EU2) univ fun z => p1nbIncl C hle z.2 := by
    refine IsScSmooth.congr hU (fun z _ => ?_) (isScSmooth_scCod
      (p1n_isScSubspace_Eu (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) isOpen_univ h2
      fun z _ => hle z.2.1 z.2.2)
    have e := scCod_val (E := ET) (p1n_isScSubspace_Eu (p1nb_isStdNeck C) C.δ C.h0 C.hmono
      (p1nb_dense C)) (f := fun z : ET 0 => z.2.1) (x := z) (hle z.2.1 z.2.2)
    exact Subtype.ext (e.trans (p1nbIncl_val C hle z.2).symm)
  exact h1.scPair hU h3

/-- The blocks of `F(a, η)`. -/
def p1ttFv (F : EN 0 → EN 0) (z : ET 0) : (blocks C.A C.δ C.h0 C.hmono) 0 :=
  (F (p1ttJ C hle z)).2.1

/-- **The ambient map** `(λ, a, η) ↦ (κ′ - κ₁, a′, η′)`, `(a′, η′) = F(a, η)`, `κ = κ₀ + λ`,
`κ′ = κ + (κ - 1) τ c_{a′} / λ′`. -/
def p1ttFm (l' κ₀ κ₁ : ℂ) (P : EN 0 → ℂ × ℂ × ℂ) (F : EN 0 → EN 0) (z : ET 0) : ET 0 :=
  ((p1ttKp l' (P (p1ttJ C hle z)) (κ₀ + z.1.1) - κ₁, fun _ => (F (p1ttJ C hle z)).1),
    scCod (nt_isScSubspace_Eu C) (p1ttFv C hle F) z)

variable {C hle}

/-- **The ambient map is sc-smooth.** -/
theorem isScSmooth_p1ttFm {l' κ₀ κ₁ : ℂ} {P : EN 0 → ℂ × ℂ × ℂ} {F : EN 0 → EN 0}
    {V : Set (EN 0)} (hV : IsOpen V) (hP : IsScSmooth (F := ScBanach.const (ℂ × ℂ × ℂ)) V P)
    (hF : IsScSmooth (E := EN) (F := EN) V F) (hE : ∀ q ∈ V, (F q).2.1 ∈ ntEu C) :
    IsOpen (p1ttJ C hle ⁻¹' V) ∧
      IsScSmooth (E := ET) (F := ET) (p1ttJ C hle ⁻¹' V) (p1ttFm C hle l' κ₀ κ₁ P F) := by
  have hJ := isScSmooth_p1ttJ C hle
  have hUo : IsOpen (p1ttJ C hle ⁻¹' V) :=
    hV.preimage (continuousOn_univ.1 (hJ 0).continuousOn_base)
  have hUd : IsScDomain ET (p1ttJ C hle ⁻¹' V) := p1nsi_isScDomain hUo
  have hVd : IsScDomain EN V := p1nsi_isScDomain hV
  have hJ' := hJ.of_subset hUd (subset_univ _)
  have hPJ := hP.comp hUd hVd hJ' fun z hz => hz
  have hFJ := hF.comp hUd hVd hJ' fun z hz => hz
  refine ⟨hUo, ?_⟩
  have h1 : IsScSmooth (E := ET) (F := ScBanach.const ℂ) (p1ttJ C hle ⁻¹' V)
      fun z => (F (p1ttJ C hle z)).1 :=
    IsScSmooth.comp hUd (isScDomain_univ _)
      ((ScBanach.prodFstOp (ScBanach.const ℂ) EU2).isScSmooth (isScDomain_univ _)) hFJ
      (mapsTo_univ _ _)
  have h2 : IsScSmooth (E := ET) (F := blocks C.A C.δ C.h0 C.hmono) (p1ttJ C hle ⁻¹' V)
      fun z => (F (p1ttJ C hle z)).2.1 := by
    have e1 := IsScSmooth.comp hUd (isScDomain_univ _)
      ((ScBanach.prodSndOp (ScBanach.const ℂ) EU2).isScSmooth (isScDomain_univ _)) hFJ
      (mapsTo_univ _ _)
    exact IsScSmooth.comp hUd (isScDomain_univ _) ((p1ncbIncl (p1n_isScSubspace_Eu
      (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))).isScSmooth (isScDomain_univ _)) e1
      (mapsTo_univ _ _)
  have h3 : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ)))
      (p1ttJ C hle ⁻¹' V) fun z => z.1 :=
    (ScBanach.prodFstOp (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) (ntEuSc C)).isScSmooth hUd
  have h4 := (h1.scPair hUd h3).scPair hUd hPJ
  have h5 : ContDiffOn ℝ ∞ (fun q : (ℂ × (ℂ × (Fin sphTree2.k → ℂ))) × (ℂ × ℂ × ℂ) =>
      ((p1ttKp l' q.2 (κ₀ + q.1.2.1) - κ₁, fun _ => q.1.1) : ℂ × (Fin sphTree2.k → ℂ))) univ := by
    refine ContDiff.contDiffOn ?_
    have k1 : ContDiff ℝ ∞ fun q : (ℂ × (ℂ × (Fin sphTree2.k → ℂ))) × (ℂ × ℂ × ℂ) =>
        κ₀ + q.1.2.1 := contDiff_const.add (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
    have k2 : ContDiff ℝ ∞ fun q : (ℂ × (ℂ × (Fin sphTree2.k → ℂ))) × (ℂ × ℂ × ℂ) =>
        q.2.2.2 * sdnl_cZ q.2.1 / l' :=
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).mul
        (sdnl_contDiff_cZ.comp (contDiff_fst.comp contDiff_snd))).div_const _
    exact ((k1.add ((k1.sub contDiff_const).mul k2)).sub contDiff_const).prodMk
      (contDiff_pi.2 fun _ => contDiff_fst.comp contDiff_fst)
  have h5' : IsScSmooth
      (E := ((ScBanach.const ℂ).prod (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ)))).prod
        (ScBanach.const (ℂ × ℂ × ℂ))) (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) univ
      (fun q : (ℂ × (ℂ × (Fin sphTree2.k → ℂ))) × (ℂ × ℂ × ℂ) =>
        ((p1ttKp l' q.2 (κ₀ + q.1.2.1) - κ₁, fun _ => q.1.1) : ℂ × (Fin sphTree2.k → ℂ))) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) h5
  have h6 := h5'.comp hUd (isScDomain_univ _) h4 (mapsTo_univ _ _)
  exact h6.scPair hUd (isScSmooth_scCod (nt_isScSubspace_Eu C) hUo h2 fun z hz => hE _ hz)

lemma p1ttFv_cod {F : EN 0 → EN 0} {z : ET 0} (hE : p1ttFv C hle F z ∈ ntEu C) :
    (scCod (nt_isScSubspace_Eu C) (p1ttFv C hle F) z).1 = p1ttFv C hle F z :=
  scCod_val (E := ET) (F := blocks C.A C.δ C.h0 C.hmono) (nt_isScSubspace_Eu C)
    (f := p1ttFv C hle F) (x := z) hE

lemma p1ttFm_snd {l' κ₀ κ₁ : ℂ} {P : EN 0 → ℂ × ℂ × ℂ} {F : EN 0 → EN 0} {z : ET 0} :
    (p1ttFm C hle l' κ₀ κ₁ P F z).2 = scCod (nt_isScSubspace_Eu C) (p1ttFv C hle F) z := rfl

lemma p1ttFm_val {l' κ₀ κ₁ : ℂ} {P : EN 0 → ℂ × ℂ × ℂ} {F : EN 0 → EN 0} {z : ET 0}
    (hE : p1ttFv C hle F z ∈ ntEu C) :
    (p1ttFm C hle l' κ₀ κ₁ P F z).2.1 = p1ttFv C hle F z := by
  rw [p1ttFm_snd]; exact p1ttFv_cod hE

lemma p1ttJ_fst (z : ET 0) : (p1ttJ C hle z).1 = z.1.2 p1nbJ := rfl

lemma p1ttJ_snd (z : ET 0) : (p1ttJ C hle z).2 = p1nbIncl C hle z.2 := rfl

lemma p1ttJ_snd_val (z : ET 0) : (p1ttJ C hle z).2.1 = z.2.1 := p1nbIncl_val C hle z.2

lemma p1ttFm_par {l' κ₀ κ₁ : ℂ} {P : EN 0 → ℂ × ℂ × ℂ} {F : EN 0 → EN 0} {z : ET 0} :
    (p1ttFm C hle l' κ₀ κ₁ P F z).1 =
      (p1ttKp l' (P (p1ttJ C hle z)) (κ₀ + z.1.1) - κ₁, fun _ => (F (p1ttJ C hle z)).1) := rfl

lemma p1ttJ_Fm_fst {l' κ₀ κ₁ : ℂ} {P : EN 0 → ℂ × ℂ × ℂ} {F : EN 0 → EN 0} {z : ET 0} :
    (p1ttJ C hle (p1ttFm C hle l' κ₀ κ₁ P F z)).1 = (F (p1ttJ C hle z)).1 := by
  rw [p1ttJ_fst, p1ttFm_par]

lemma p1ttJ_Fm_snd {l' κ₀ κ₁ : ℂ} {P : EN 0 → ℂ × ℂ × ℂ} {F : EN 0 → EN 0} {z : ET 0}
    (hE : p1ttFv C hle F z ∈ ntEu C) :
    (p1ttJ C hle (p1ttFm C hle l' κ₀ κ₁ P F z)).2 = (F (p1ttJ C hle z)).2 :=
  Subtype.ext ((p1ttJ_snd_val _).trans (p1ttFm_val hE))

/-- `J` of the ambient map is `F ∘ J`. -/
lemma p1ttJ_Fm {l' κ₀ κ₁ : ℂ} {P : EN 0 → ℂ × ℂ × ℂ} {F : EN 0 → EN 0} {z : ET 0}
    (hE : p1ttFv C hle F z ∈ ntEu C) :
    p1ttJ C hle (p1ttFm C hle l' κ₀ κ₁ P F z) = F (p1ttJ C hle z) :=
  Prod.ext p1ttJ_Fm_fst (p1ttJ_Fm_snd hE)

end Amb

end GWMemoir
