import GWMemoir.P1TTa9

/-!
# The transition between two charts at `D₁₂₃` over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps).

For two charts `T`, `T′` at `D₁₂₃` on one tree chart, with parameters `(λ, κ₀, c)`,
`(λ′, κ₁, c′)`:

* `p1ttG`, **`p1ttG_isScSmoothOn`**: the chart map of an sc-smooth ambient map;
* `p1ttDomU`: the part of the domain of a lift with image in `T′`; `p1tt_mem_O`;
* **`p1tt_iso_of_lift`**: the ambient map of a lift identifies the objects;
* **`p1tt_isoLift`**, **`p1tt_scLocAt`**: the transition is a local sc-diffeomorphism at the points
  over `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff stdCutoff)

noncomputable section

namespace GWMemoir

section Pair

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hβ : IsCutoff stdCutoff)
  {l l' : ℂ} {Λ₀ Λ₁ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (hΛ' : Λ₁ ⊆ {κ | P1TripLam l' κ})
  {κ₀ κ₁ : ℂ} {c c' : p1Conf3} {r r' ρ ρ' : ℝ}
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
  (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hR' : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c' r')
  (hS' : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r')
  (hE : P1TripObjE0 C) (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀) (hρ : 0 < ρ)
  (hΛo' : IsOpen Λ₁) (hκ' : κ₁ ∈ Λ₁) (hρ' : 0 < ρ')
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i)
  (hT' : p1t1Ob C hle hβ hΛ' κ₁ ρ' hR' ⊆ ⋃ i, Ob i)

set_option hygiene false in
local notation "Φ₁" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
set_option hygiene false in
local notation "Φ₂" => p1tstT C hle hβ hΛ' hR' hS' hE h1 hΛo' hκ' hρ' hT' (haut := haut)
set_option hygiene false in
local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "EN" => (ScBanach.const ℂ).prod EU2
set_option hygiene false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)
set_option hygiene false in
local notation "ηe" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)

/-! ## 1. The chart map of an ambient map -/

open Classical in
/-- **The chart map of an ambient map** `F`: `q ↦ F(q)` where `F(q)` lies in the set of `T′`. -/
def p1ttG (q₀' : (Φ₂).O) (F : ET 0 → ET 0) (q : (Φ₁).O) : (Φ₂).O :=
  if hq : F q.down.1 ∈ p1t1O C hβ Λ₁ κ₁ r' ρ' then ULift.up ⟨_, hq⟩ else q₀'

lemma p1ttG_val {q₀' : (Φ₂).O} {F : ET 0 → ET 0} {q : (Φ₁).O}
    (hq : F q.down.1 ∈ p1t1O C hβ Λ₁ κ₁ r' ρ') :
    (p1ttG C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT' (haut := haut)
      q₀' F q).down.1 = F q.down.1 := by
  have e : p1ttG C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT'
      (haut := haut) q₀' F q = (ULift.up ⟨_, hq⟩ : ULift.{1} (p1t1O C hβ Λ₁ κ₁ r' ρ')) :=
    dif_pos hq
  rw [e]

/-- **The chart map of an sc-smooth ambient map is sc-smooth.** -/
theorem p1ttG_isScSmoothOn (q₀' : (Φ₂).O) {V : Set (ET 0)} (hVo : IsOpen V) {F : ET 0 → ET 0}
    (hF : IsScSmooth (E := ET) (F := ET) V F)
    (hFO : ∀ x ∈ V, x ∈ p1t1O C hβ Λ₀ κ₀ r ρ → F x ∈ p1t1O C hβ Λ₁ κ₁ r' ρ') :
    (Φ₁).P.IsScSmoothOn (Φ₂).P
      (p1ttG C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT' q₀' F)
      {q : (Φ₁).O | q.down.1 ∈ V} := by
  have hc : Continuous fun q : (Φ₁).O => q.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUo : IsOpen {q : (Φ₁).O | q.down.1 ∈ V} := hVo.preimage hc
  have hcont : ContinuousOn
      (p1ttG C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT' (haut := haut) q₀' F)
      {q : (Φ₁).O | q.down.1 ∈ V} := by
    have hind : Topology.IsInducing
        (fun z : ULift.{1} (p1t1O C hβ Λ₁ κ₁ r' ρ') => z.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    exact ((hF 0).continuousOn_base.comp hc.continuousOn fun q hq => hq).congr fun q hq =>
      p1ttG_val C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT'
        (hFO _ hq q.down.2)
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun q hq => ?_
  set φ := saURetractChart (p1t1_isScRetract C hβ hΛo κ₀ r ρ) (p1t1O0 C hβ hκ hR.pos hρ)
  set ψ := saURetractChart (p1t1_isScRetract C hβ hΛo' κ₁ r' ρ') (p1t1O0 C hβ hκ' hR'.pos hρ')
  have hφ : (Φ₁).P.IsChart φ := (Φ₁).P.isChart_of_mem (mem_singleton _)
  have hψ : (Φ₂).P.IsChart ψ := (Φ₂).P.isChart_of_mem (mem_singleton _)
  refine ⟨φ, ψ, {q : (Φ₁).O | q.down.1 ∈ V}, hφ, hψ, hUo, hq, fun p hp => ⟨hp, trivial⟩,
    fun _ _ => mem_univ _, ?_⟩
  have hrt := p1t1_isScRetract C hβ hΛo κ₀ r ρ
  rw [univ_prod_univ] at hrt
  obtain ⟨R, hRe⟩ := hrt
  have himg : φ '' {q : (Φ₁).O | q.down.1 ∈ V} = p1t1O C hβ Λ₀ κ₀ r ρ ∩ V := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.down.2, hp⟩
    · rintro ⟨hx, hxV⟩
      exact ⟨ULift.up ⟨x, hx⟩, hxV, rfl⟩
  have hRr : (R.restrict hVo).retract = φ '' {q : (Φ₁).O | q.down.1 ∈ V} := by
    rw [ScRetraction.restrict_retract, hRe, himg]
  have hC : φ.model.C = univ := univ_prod_univ
  rw [hC]
  refine (isScSmoothRetractMap_iff_exists ⟨R.restrict hVo, hRr⟩).2
    ⟨fun _ _ => (p1ttG C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT'
      (haut := haut) q₀' F _).down.2, R.restrict hVo, hRr, ?_⟩
  have hdom := (R.restrict hVo).isScDomain
  have hmem : ∀ x ∈ (R.restrict hVo).U, R.restrict hVo x ∈ p1t1O C hβ Λ₀ κ₀ r ρ ∩ V :=
    fun x hx => by
      rw [← himg, ← hRr]; exact mem_image_of_mem _ hx
  have h2 := hF.comp hdom (p1nsi_isScDomain hVo) (R.restrict hVo).isScSmooth
    fun x hx => (hmem x hx).2
  refine IsScSmooth.congr hdom (fun x hx => ?_) h2
  obtain ⟨p, hp, hpx⟩ := himg.symm ▸ hmem x hx
  change F (R.restrict hVo x) =
    (p1ttG C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT' (haut := haut)
      q₀' F (φ.symm (R.restrict hVo x))).down.1
  rw [← hpx, φ.symm_apply_apply (mem_univ p)]
  exact (p1ttG_val C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT'
    (hFO _ hp p.down.2)).symm

/-! ## 2. The ambient map of a lift -/

variable {x₀ x₀' : EU2 0} {v : EU2 0 → ℂ × ℂ} {M : ℝ} {Vw : Set (ℂ × ℂ)} {N : Set (ℂ × ℂ × ℂ)}
  {V : Set (EN 0)} {F : EN 0 → EN 0}
  (L : P1ttLift (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) hβ l l'
    c c' {x | ‖x‖ < r'} x₀ x₀' v M Vw N V F)

/-- The ambient map of a lift. -/
abbrev p1ttFL (l l' κ₀ κ₁ : ℂ) (v : EU2 0 → ℂ × ℂ) (F : EN 0 → EN 0) : ET 0 → ET 0 :=
  p1ttFm C hle l' κ₀ κ₁ (p1ttPar (p1ttA l l') v) F

/-- **The part of the domain of a lift with image in the set of `T′`**: `κ′ ∈ Λ₁` and `|a′|`
small. -/
def p1ttDomU (l l' κ₀ κ₁ : ℂ) (Λ₁ : Set ℂ) (ρ' : ℝ) (v : EU2 0 → ℂ × ℂ) (V : Set (EN 0))
    (F : EN 0 → EN 0) : Set (ET 0) :=
  p1ttJ C hle ⁻¹' V ∩ p1ttFL C hle l l' κ₀ κ₁ v F ⁻¹'
    {w | κ₁ + w.1.1 ∈ Λ₁ ∧ ‖w.1.2 p1nbJ‖ < min ρ' (ntSpA1 C)}

variable {C hle hβ}

include hEc L in
/-- **The values of a lift lie in `E_c`.** -/
theorem p1tt_mem_ntEu {q : EN 0} (hq : q ∈ V) : (F q).2.1 ∈ ntEu C := by
  obtain ⟨k1, -, k2, -⟩ := p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (F q).2
  exact hEc _ (F q).2.2 ⟨_, k1, k2, L.eta_zero q hq⟩

include hEc hΛo' L in
/-- **The domain is open and the ambient map is sc-smooth there.** -/
theorem p1tt_domU_smooth :
    IsOpen (p1ttDomU C hle l l' κ₀ κ₁ Λ₁ ρ' v V F) ∧
      IsScSmooth (E := ET) (F := ET) (p1ttDomU C hle l l' κ₀ κ₁ Λ₁ ρ' v V F)
        (p1ttFL C hle l l' κ₀ κ₁ v F) := by
  obtain ⟨hUo, hUs⟩ := isScSmooth_p1ttFm (hle := hle) (l' := l') (κ₀ := κ₀) (κ₁ := κ₁) L.isOpen
    L.par_smooth L.smooth fun q hq => p1tt_mem_ntEu hEc L hq
  have hWo : IsOpen {w : ET 0 | κ₁ + w.1.1 ∈ Λ₁ ∧ ‖w.1.2 p1nbJ‖ < min ρ' (ntSpA1 C)} :=
    (hΛo'.preimage (continuous_const.add (continuous_fst.comp continuous_fst))).inter
      (isOpen_lt ((continuous_apply p1nbJ).comp (continuous_snd.comp continuous_fst)).norm
        continuous_const)
  have h := (hUs 0).continuousOn_base.isOpen_inter_preimage hUo hWo
  exact ⟨h, hUs.of_subset (p1nsi_isScDomain h) inter_subset_left⟩

include hEc L in
/-- **The ambient map takes values in the set of `T′`.** -/
theorem p1tt_mem_O {z : ET 0} (hz : z ∈ p1ttDomU C hle l l' κ₀ κ₁ Λ₁ ρ' v V F) :
    p1ttFL C hle l l' κ₀ κ₁ v F z ∈ p1t1O C hβ Λ₁ κ₁ r' ρ' := by
  obtain ⟨hzV, hk, ha⟩ := hz
  have hE' := p1tt_mem_ntEu hEc L hzV
  have hy : F (p1ttJ C hle z) ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 hβ r' :=
    (mem_p1NO _ _ _ _ _ _ _ _ hβ).2 ⟨L.fst_lt _ hzV, L.proj _ hzV, L.snd_mem _ hzV⟩
  have hk' : p1ttKp l' (p1ttPar (p1ttA l l') v (p1ttJ C hle z)) (κ₀ + z.1.1) ∈ Λ₁ := by
    have h := hk
    rwa [p1ttFm_par, add_sub_cancel] at h
  have h := p1tv_mem_O C hβ (κ₀ := κ₁) (ρ := ρ') hk' hy (lt_of_lt_of_le ha (min_le_right _ _))
    (lt_of_lt_of_le ha (min_le_left _ _)) hE'
  have e : p1ttFL C hle l l' κ₀ κ₁ v F z = ((p1ttKp l' (p1ttPar (p1ttA l l') v (p1ttJ C hle z))
      (κ₀ + z.1.1) - κ₁, fun _ => (F (p1ttJ C hle z)).1), ⟨(F (p1ttJ C hle z)).2.1, hE'⟩) :=
    Prod.ext p1ttFm_par (Subtype.ext (p1ttFm_val hE'))
  rw [e]
  exact h

include hEc L in
/-- **The ambient map of a lift identifies the objects.** -/
theorem p1tt_iso_of_lift {q : (Φ₁).O} {q' : (Φ₂).O}
    (hq : q.down.1 ∈ p1ttDomU C hle l l' κ₀ κ₁ Λ₁ ρ' v V F)
    (hq' : q'.down.1 = p1ttFL C hle l l' κ₀ κ₁ v F q.down.1) :
    Nonempty (StableMap.Iso ((Φ₁).obj q).1 ((Φ₂).obj q').1) := by
  have hl := p1tco_lam_ne_zero (p1tstK_lam q)
  have hl' := p1tco_lam_ne_zero (p1tstK_lam q')
  have hV : p1ttJ C hle q.down.1 ∈ V := hq.1
  have hE' := p1tt_mem_ntEu hEc L hV
  have hX : (p1tstX q).1 = p1ttJ C hle q.down.1 := rfl
  have hX' : (p1tstX q').1 = F (p1ttJ C hle q.down.1) := by
    have e : (p1tstX q').1 = p1ttJ C hle q'.down.1 := rfl
    rw [e, hq']
    exact p1ttJ_Fm hE'
  have hk : p1tstK q' = p1ttKp l' (p1ttPar (p1ttA l l') v (p1ttJ C hle q.down.1)) (p1tstK q) := by
    change κ₁ + q'.down.1.1.1 = _
    rw [hq', p1ttFm_par]
    exact add_sub_cancel _ _
  rw [p1tstT_obj, p1tstT_obj]
  rw [← hX] at hV hX' hk
  by_cases ha : (p1tstX q).1.1 = 0
  · have ha' : (p1tstX q').1.1 = 0 := by rw [hX']; exact (L.zero_iff _ hV).1 ha
    refine p1tt_iso_zero (p1tstK_lam q) (p1tstK_lam q') hR hR' (p1tstX q) (p1tstX q') ha ha' ?_
      (e := p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA l l') v (p1tstX q).1)) ?_
    · rw [hk, p1ttKp, ← L.fst _ hV, ← hX', ha', sdnl_cZ_zero, mul_zero, zero_div, mul_zero,
        add_zero]
    · rw [hX']
      exact L.rel0 hl hl' hV ha
  · have ha' : (p1tstX q').1.1 ≠ 0 := by
      rw [hX']; exact fun h => ha ((L.zero_iff _ hV).2 h)
    obtain ⟨m1, m2, m3⟩ := L.marks hl hl' hV (p1tstK q)
    refine p1tt_iso_ne (p1tstK_lam q) (p1tstK_lam q') hR hR' (p1tstX q) (p1tstX q') ha ha'
      (dd := p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA l l') v (p1tstX q).1))
      (C := p1ttC l l' (p1ttPar (p1ttA l l') v (p1tstX q).1)) ?_ ?_ m2 m1 ?_
    · rw [hX']; exact L.rel_ne _ hV ha
    · rw [hX']; exact L.conj _ hV ha
    · rw [hk]; exact m3

/-! ## 3. The transition -/

include hEc hΛo' in
/-- **A lift of the identification of objects near a point over `a = 0`**, with the data. -/
theorem p1tt_exists_lift {R : p1Conf3 → ℝ}
    (hRad : P1ttRad (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) hβ R)
    (hr : r ≤ R c) (hr' : r' ≤ R c') {q₀ : (Φ₁).O} {q₀' : (Φ₂).O} (ha : (p1tstX q₀).1.1 = 0)
    (hiso : Nonempty (StableMap.Iso ((Φ₁).obj q₀).1 ((Φ₂).obj q₀').1)) :
    (p1tstX q₀').1.1 = 0 ∧ p1tstK q₀ = p1tstK q₀' ∧
    ∃ (e : p1Conf3) (v : EU2 0 → ℂ × ℂ) (M : ℝ) (Vw : Set (ℂ × ℂ)) (N : Set (ℂ × ℂ × ℂ))
      (V : Set (EN 0)) (F : EN 0 → EN 0),
      P1ttRel0 (p1nb_isStdNeck C) (p1nb_dense C) l l' c c' (p1tstX q₀).1.2 (p1tstX q₀').1.2 e ∧
      P1ttLift (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) hβ l l'
        c c' {x | ‖x‖ < r'} (p1tstX q₀).1.2 (p1tstX q₀').1.2 v M Vw N V F ∧
      (∀ a y, p1ttD (a, v (p1tstX q₀).1.2) y = p1Mob e y) ∧
      q₀.down.1 ∈ p1ttDomU C hle l l' κ₀ κ₁ Λ₁ ρ' v V F := by
  obtain ⟨f⟩ := id hiso
  obtain ⟨ha', hk, e, hrel⟩ := p1tt_rel0_of_iso (p1tstK_lam q₀) (p1tstK_lam q₀') hR hR'
    (p1tstX q₀) (p1tstX q₀') ha f
  have hl := p1tco_lam_ne_zero (p1tstK_lam q₀)
  obtain ⟨v, M, Vw, N, V, F, L, hD⟩ := hRad.2 l l' hl (p1tstK_lam q₀').2.2.1 c c' _ _ e
    ((p1to_lt (p1tstX q₀)).trans_le hr) ((p1to_lt (p1tstX q₀')).trans_le hr') hrel
    (p1to_eta_zero C hle hE _) {x | ‖x‖ < r'} (isOpen_lt continuous_norm continuous_const)
    (p1to_lt (p1tstX q₀'))
  refine ⟨ha', hk, e, v, M, Vw, N, V, F, hrel, L, hD, ?_⟩
  have hJ : p1ttJ C hle q₀.down.1 = ((0 : ℂ), (p1tstX q₀).1.2) := Prod.ext ha rfl
  have hV : p1ttJ C hle q₀.down.1 ∈ V := by rw [hJ]; exact L.mem
  have hF1 : (F (p1ttJ C hle q₀.down.1)).1 = 0 := by rw [hJ, L.base]
  refine ⟨hV, ?_, ?_⟩
  · rw [p1ttFm_par, add_sub_cancel, p1ttKp, ← L.fst _ hV, hF1, sdnl_cZ_zero, mul_zero, zero_div,
      mul_zero, add_zero]
    have h2 : p1tstK q₀' ∈ Λ₁ := q₀'.down.2.1.1
    rw [← hk] at h2
    exact h2
  · rw [p1ttFm_par]
    change ‖(F (p1ttJ C hle q₀.down.1)).1‖ < _
    rw [hF1, norm_zero]
    exact lt_min hρ' (ntSpA1_pos C)

include hEc in
/-- **Near a point over `a = 0` of the overlap the identification of objects lifts to an
sc-smooth map.** -/
theorem p1tt_isoLift {R : p1Conf3 → ℝ}
    (hRad : P1ttRad (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) hβ R)
    (hr : r ≤ R c) (hr' : r' ≤ R c') {q₀ : (Φ₁).O} {q₀' : (Φ₂).O} (ha : (p1tstX q₀).1.1 = 0)
    (hiso : Nonempty (StableMap.Iso ((Φ₁).obj q₀).1 ((Φ₂).obj q₀').1)) :
    P1nlIsoLift Φ₁ Φ₂ q₀ := by
  obtain ⟨-, -, e, v, M, Vw, N, V, F, -, L, -, hq₀⟩ := p1tt_exists_lift hΛ hΛ' hR hS hR' hS' hE hEc
    h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT' hRad hr hr' ha hiso
  obtain ⟨hUo, hUs⟩ := p1tt_domU_smooth (hle := hle) (κ₀ := κ₀) (κ₁ := κ₁) (ρ' := ρ') hEc hΛo' L
  refine ⟨{q : (Φ₁).O | q.down.1 ∈ p1ttDomU C hle l l' κ₀ κ₁ Λ₁ ρ' v V F},
    hUo.preimage (continuous_subtype_val.comp continuous_uliftDown), hq₀,
    p1ttG C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT' q₀'
      (p1ttFL C hle l l' κ₀ κ₁ v F),
    p1ttG_isScSmoothOn C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT' q₀' hUo hUs
      fun x hx _ => p1tt_mem_O hEc L hx, fun q hq => ?_⟩
  exact p1tt_iso_of_lift hΛ hΛ' hR hS hR' hS' hE hEc h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT' L hq
    (p1ttG_val C hle hβ hΛ hΛ' hR hS hR' hS' hE h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT'
      (p1tt_mem_O hEc L hq))

include hEc in
/-- **The transition is a local sc-diffeomorphism at the points over `a = 0`.** -/
theorem p1tt_scLocAt {R : p1Conf3 → ℝ}
    (hRad : P1ttRad (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) hβ R)
    (hr : r ≤ R c) (hr' : r' ≤ R c') {q₀ : (Φ₁).O} (hq₀ : q₀ ∈ p1nstV Φ₁ Φ₂)
    (ha : (p1tstX q₀).1.1 = 0) : P1nstScLocAt Φ₁ Φ₂ q₀ := by
  obtain ⟨q₀', hiso⟩ := hq₀
  have e : q₀' = p1nstTau Φ₁ Φ₂ q₀ := by
    obtain ⟨f⟩ := id hiso
    exact p1nstTau_eq_of_iso f
  subst e
  obtain ⟨f⟩ := id hiso
  have ha' := (p1tt_rel0_of_iso (p1tstK_lam q₀) (p1tstK_lam (p1nstTau Φ₁ Φ₂ q₀)) hR hR'
    (p1tstX q₀) (p1tstX (p1nstTau Φ₁ Φ₂ q₀)) ha f).1
  exact p1nl_scLocAt_of_isoLift
    (p1tt_isoLift hΛ hΛ' hR hS hR' hS' hE hEc h1 hΛo hκ hρ hΛo' hκ' hρ' hT hT' hRad hr hr' ha hiso)
    (p1tt_isoLift hΛ' hΛ hR' hS' hR hS hE hEc h1 hΛo' hκ' hρ' hΛo hκ hρ hT' hT hRad hr' hr ha'
      ⟨f.symm⟩)

end Pair

end GWMemoir
