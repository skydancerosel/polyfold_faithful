import GWMemoir.P1Hu3
import GWMemoir.P1Hk5
import GWMemoir.P1TTa10

/-!
# The transitions between two charts at twisted triple points at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13: two good uniformizing families at maps with one node and the three marked points on
the ghost sphere are compatible near every pair of points with `a = 0` and isomorphic objects.  The
two twists, the coordinates `l`, `l'`, the centres `κ₀`, `κ₀'` of the moduli and the radii are
arbitrary.

* `p1hu4_domU_smooth`, `p1hu4_mem_O`, `p1hu4_iso_of_lift`: the map
  `(λ, a, η) ↦ (κ' - κ₀', a', η')`, `κ' = κ + (κ - 1) τ c(a')/l'`, of a lift;
* **`p1hu4_isoLift`**: the sc-smooth lift of the isomorphisms near a nodal point;
* **`p1hu4_locAt`**: the local comparison at the points over `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

section Pair

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hE : P1TripObjE0 C}
  (hEc : P1TripEc C) {h1 : ∀ j, (ntA2 C).s0 j = 1} {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D')

set_option hygiene false in
local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "EN" => (ScBanach.const ℂ).prod EU2
set_option hygiene false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

variable {x₀ x₀' : EU2 0} {v : EU2 0 → ℂ × ℂ} {V : Set (EN 0)} {F : EN 0 → EN 0}
  (L : P1huLift (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) β hβ D.l D'.l
    D.A D'.A {x | ‖x‖ < D'.r} x₀ x₀' v V F)

include hEc L in
/-- The values of a lift lie in the space of the sections with `η(e₀) = 0`. -/
theorem p1hu4_mem_ntEu {q : EN 0} (hq : q ∈ V) : (F q).2.1 ∈ ntEu C := by
  obtain ⟨k1, -, k2, -⟩ := p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (F q).2
  exact hEc _ (F q).2.2 ⟨_, k1, k2, L.eta_zero q hq⟩

/-- The part of the domain of a lift with image in the set of the second chart. -/
abbrev p1hu4U (hle : P1NBLe C) (D D' : P1hgDat) (v : EU2 0 → ℂ × ℂ) (V : Set (EN 0))
    (F : EN 0 → EN 0) : Set (ET 0) :=
  p1ttDomU C hle D.l D'.l D.κ₀ D'.κ₀ (ball D'.κ₀ D'.t) D'.s v V F

/-- The ambient map of a lift. -/
abbrev p1hu4F (hle : P1NBLe C) (D D' : P1hgDat) (v : EU2 0 → ℂ × ℂ) (F : EN 0 → EN 0) :
    ET 0 → ET 0 :=
  p1ttFL C hle D.l D'.l D.κ₀ D'.κ₀ v F

include hEc L in
/-- **The domain is open and the ambient map is sc-smooth there.** -/
theorem p1hu4_domU_smooth :
    IsOpen (p1hu4U hle D D' v V F) ∧
      IsScSmooth (E := ET) (F := ET) (p1hu4U hle D D' v V F) (p1hu4F hle D D' v F) := by
  obtain ⟨hUo, hUs⟩ := isScSmooth_p1ttFm (hle := hle) (l' := D'.l) (κ₀ := D.κ₀) (κ₁ := D'.κ₀)
    L.isOpen L.par_smooth L.smooth fun q hq => p1hu4_mem_ntEu hEc L hq
  have hWo : IsOpen {w : ET 0 | D'.κ₀ + w.1.1 ∈ ball D'.κ₀ D'.t ∧
      ‖w.1.2 p1nbJ‖ < min D'.s (ntSpA1 C)} :=
    (isOpen_ball.preimage (continuous_const.add (continuous_fst.comp continuous_fst))).inter
      (isOpen_lt ((continuous_apply p1nbJ).comp (continuous_snd.comp continuous_fst)).norm
        continuous_const)
  have h := (hUs 0).continuousOn_base.isOpen_inter_preimage hUo hWo
  exact ⟨h, hUs.of_subset (p1nsi_isScDomain h) inter_subset_left⟩

/-- **The point `(κ - κ₀, a, v)` of the set of the chart** from a point `(a, v)` with `v ∈ E_c`. -/
theorem p1hu4_mem_pt (hβ : IsCutoff β) {κ : ℂ} (hκ : κ ∈ ball D'.κ₀ D'.t) {y : EN 0}
    (hy : y ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
      (p1nb_sigDisc C) C.hδ0 hβ D'.r)
    (haS : ‖y.1‖ < ntSpA1 C) (haρ : ‖y.1‖ < D'.s) (hE : y.2.1 ∈ ntEu C) :
    (((κ - D'.κ₀, fun _ => y.1), (⟨y.2.1, hE⟩ : (ntEuSc C) 0)) : ET 0) ∈ p1hgO C hβ D' := by
  have : Nonempty (Fin sphTree2.k) := ⟨p1nbJ⟩
  refine ⟨(p1tuO_mem_iff C hβ).2 ⟨?_, p1nb_mem_ntO C hβ hy haS hE, ?_⟩, ?_⟩
  · change D'.κ₀ + (κ - D'.κ₀) ∈ ball D'.κ₀ D'.t
    rwa [add_sub_cancel]
  · have hA := ((mem_p1NO _ _ _ _ _ _ _ _ hβ).1 hy).1
    change ‖(fun _ : Fin sphTree2.k => y.1)‖ < _
    rwa [pi_norm_const]
  · change ‖(fun _ : Fin sphTree2.k => y.1)‖ < D'.s
    rwa [pi_norm_const]

include hEc L in
/-- **The ambient map takes values in the set of the second chart.** -/
theorem p1hu4_mem_O {z : ET 0} (hz : z ∈ p1hu4U hle D D' v V F) :
    p1hu4F hle D D' v F z ∈ p1hgO C hβ D' := by
  obtain ⟨hzV, hk, ha⟩ := hz
  have hE' := p1hu4_mem_ntEu hEc L hzV
  have hy : F (p1ttJ C hle z) ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 hβ D'.r :=
    (mem_p1NO _ _ _ _ _ _ _ _ hβ).2 ⟨L.fst_lt _ hzV, L.proj _ hzV, L.snd_mem _ hzV⟩
  have hk' : p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle z)) (D.κ₀ + z.1.1) ∈
      ball D'.κ₀ D'.t := by
    have h := hk
    rwa [p1ttFm_par, add_sub_cancel] at h
  have h := p1hu4_mem_pt hβ hk' hy
    (lt_of_lt_of_le ha (min_le_right _ _)) (lt_of_lt_of_le ha (min_le_left _ _)) hE'
  have e : p1hu4F hle D D' v F z = ((p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle z))
      (D.κ₀ + z.1.1) - D'.κ₀, fun _ => (F (p1ttJ C hle z)).1), ⟨(F (p1ttJ C hle z)).2.1, hE'⟩) :=
    Prod.ext p1ttFm_par (Subtype.ext (p1ttFm_val hE'))
  rw [e]
  exact h

include hEc L in
/-- **The ambient map of a lift identifies the objects.** -/
theorem p1hu4_iso_of_lift {q : p1hgO C hβ D} {q' : p1hgO C hβ D'}
    (hq : q.1 ∈ p1hu4U hle D D' v V F) (hq' : q'.1 = p1hu4F hle D D' v F q.1) :
    Nonempty ((p1hgObj h (p1hgParC hle hE q)).Iso (p1hgObj h' (p1hgParC hle hE q'))) := by
  set p := p1hgParC hle hE q with hp
  set p' := p1hgParC hle hE q' with hp'
  have hl := p1tco_lam_ne_zero (p1hgOK_lam h p)
  have hl' := p1tco_lam_ne_zero (p1hgOK_lam h' p')
  have hV : p1ttJ C hle q.1 ∈ V := hq.1
  have hE' := p1hu4_mem_ntEu hEc L hV
  have hX : p.x.1 = p1ttJ C hle q.1 := rfl
  have hX' : p'.x.1 = F (p1ttJ C hle q.1) := by
    have e : p'.x.1 = p1ttJ C hle q'.1 := rfl
    rw [e, hq']
    exact p1ttJ_Fm hE'
  have hk : p'.κ = p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle q.1)) p.κ := by
    change D'.κ₀ + q'.1.1.1 = _
    rw [hq', p1ttFm_par]
    exact add_sub_cancel _ _
  rw [← hX] at hV hX' hk
  by_cases ha : p.x.1.1 = 0
  · have ha' : p'.x.1.1 = 0 := by rw [hX']; exact (L.zero_iff _ hV).1 ha
    refine p1hu3_iso_zero h h' p p' ha ha' ?_
      (e := p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v p.x.1)) ?_
    · rw [hk, p1ttKp, ← L.fst _ hV, ← hX', ha', sdnl_cZ_zero, mul_zero, zero_div, mul_zero,
        add_zero]
    · rw [hX']
      exact L.rel0 hl hl' hV ha
  · have ha' : p'.x.1.1 ≠ 0 := by
      rw [hX']; exact fun h => ha ((L.zero_iff _ hV).2 h)
    obtain ⟨m1, m2, m3⟩ := L.marks hl hl' hV p.κ
    refine p1hu3_iso_ne h h' p p' ha ha'
      (dd := p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v p.x.1))
      (C := p1ttC D.l D'.l (p1ttPar (p1ttA D.l D'.l) v p.x.1)) ?_ ?_ m2 m1 ?_
    · rw [hX']; exact L.rel_ne _ hV ha
    · rw [hX']; exact L.conj _ hV ha
    · rw [hk]; exact m3

variable {hδ : ∀ m, C.δ m < 2 * Real.pi} {κw Dw : ℝ} {hW : P1ndtWt C.δ κw Dw}

include hEc h1 hδ hW in
/-- **The lift of the isomorphisms near a nodal point.** -/
theorem p1hu4_isoLift
    (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hN' : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D'.r)
    (q : p1hgO C hβ D) (q' : p1hgO C hβ D') (hq : q.1.1.2 = 0)
    (hi : Nonempty ((p1hgObj h (p1hgParC hle hE q)).Iso (p1hgObj h' (p1hgParC hle hE q')))) :
    q'.1.1.2 = 0 ∧ ∃ (U : Set (ET 0)) (G : ET 0 → ET 0), IsOpen U ∧ q.1 ∈ U ∧
      IsScSmooth (E := ET) (F := ET) U G ∧ G q.1 = q'.1 ∧
      (∀ y ∈ U, y ∈ p1hgO C hβ D → G y ∈ p1hgO C hβ D') ∧
      ∀ (y : p1hgO C hβ D) (y' : p1hgO C hβ D'), y.1 ∈ U → y'.1 = G y.1 →
        Nonempty ((p1hgObj h (p1hgParC hle hE y)).Iso (p1hgObj h' (p1hgParC hle hE y'))) := by
  set p := p1hgParC hle hE q with hp
  set p' := p1hgParC hle hE q' with hp'
  have ha : p.x.1.1 = 0 := congrFun hq p1nbJ
  obtain ⟨f⟩ := id hi
  obtain ⟨ha', hk, e, hrel⟩ := p1hu3_rel_of_iso h h' p p' ha f
  have hl := p1tco_lam_ne_zero (p1hgOK_lam h p)
  obtain ⟨v, V, F, L⟩ := p1hu2_lift (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C)
    (p1nb_sigDisc C) h1 C.hδ0 hδ hW hβ hl (p1hgOK_lam h' p').2.2.1 D.A D'.A hrel p'.zero
    (fun s hs => h'.nondeg (p1nb_glueCharts C) h1 (p1hg_norm_lt p') p'.zero hs)
    (N₁ := {x | ‖x‖ < D.r}) (N₂ := {x | ‖x‖ < D'.r})
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_norm continuous_const)
    (fun x hx => hN x hx) (fun x hx => (hN' x hx).imp fun _ k => k.1) (p1hg_norm_lt p)
    (p1hg_norm_lt p')
  obtain ⟨hUo, hUs⟩ := p1hu4_domU_smooth (hle := hle) hEc L
  have hJ : p1ttJ C hle q.1 = ((0 : ℂ), p.x.1.2) := Prod.ext ha rfl
  have hV : p1ttJ C hle q.1 ∈ V := by rw [hJ]; exact L.mem
  have hF : F (p1ttJ C hle q.1) = ((0 : ℂ), p'.x.1.2) := by rw [hJ, L.base]
  have hF1 : (F (p1ttJ C hle q.1)).1 = 0 := by rw [hF]
  have hkp : p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle q.1)) (D.κ₀ + q.1.1.1) =
      D'.κ₀ + q'.1.1.1 := by
    rw [p1ttKp, ← L.fst _ hV, hF1, sdnl_cZ_zero, mul_zero, zero_div, mul_zero, add_zero]
    exact hk
  have hqU : q.1 ∈ p1hu4U hle D D' v V F := by
    refine ⟨hV, ?_, ?_⟩
    · rw [p1ttFm_par, add_sub_cancel, hkp]
      exact p'.mem
    · rw [p1ttFm_par]
      change ‖(F (p1ttJ C hle q.1)).1‖ < _
      rw [hF1, norm_zero]
      exact lt_min D'.spos (ntSpA1_pos C)
  have ha2 : q'.1.1.2 = 0 := funext fun j => by rw [p1nb_fin_eq j]; exact ha'
  refine ⟨ha2, _, _, hUo, hqU, hUs, ?_, fun y hy _ => p1hu4_mem_O hEc L hy,
    fun y y' hy hy' => p1hu4_iso_of_lift hEc h h' L hy hy'⟩
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [p1ttFm_par, hkp, add_sub_cancel_left, hF1]
    exact Prod.ext rfl ha2.symm
  · rw [p1ttFm_val (p1hu4_mem_ntEu hEc L hV)]
    change (F (p1ttJ C hle q.1)).2.1 = _
    rw [hF]
    exact p1nbIncl_val C hle q'.1.2

include hEc hδ hW in
/-- **Two charts at twisted triple points are locally comparable at the nodal points.** -/
theorem p1hu4_locAt
    (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hN' : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D'.r)
    (q : (p1hgUnif C hle hE h1 hβ h).O) (q' : (p1hgUnif C hle hE h1 hβ h').O)
    (hq : q.down.1.1.2 = 0)
    (hi : Nonempty (StableMap.Iso ((p1hgUnif C hle hE h1 hβ h).obj q).1
      ((p1hgUnif C hle hE h1 hβ h').obj q').1)) :
    P1zfLocAt (p1hgUnif C hle hE h1 hβ h).P (fun q => ((p1hgUnif C hle hE h1 hβ h).obj q).1)
      (p1hgUnif C hle hE h1 hβ h').P (fun q => ((p1hgUnif C hle hE h1 hβ h').obj q).1) q q' := by
  obtain ⟨hq', U, F, k1, k2, k3, k4, k5, k6⟩ :=
    p1hu4_isoLift (h1 := h1) (hδ := hδ) (hW := hW) hEc h h' hN hN' q.down q'.down hq hi
  obtain ⟨-, U', G, m1, m2, m3, m4, m5, m6⟩ :=
    p1hu4_isoLift (h1 := h1) (hδ := hδ) (hW := hW) hEc h' h hN' hN q'.down q.down hq'
      (hi.map fun f => f.symm)
  exact p1hk4_locAt (p1hg_isScRetract C hβ D) _ (p1hg_isScRetract C hβ D') _
    (ob₁ := fun q => p1hgObj h (p1hgParC hle hE q.down))
    (ob₂ := fun q => p1hgObj h' (p1hgParC hle hE q.down)) univ_prod_univ univ_prod_univ
    (fun x x' hx => ULift.ext _ _ ((p1hg_iso_iff C hle hE h1 hβ h _ _).1 hx))
    (fun x x' hx => ULift.ext _ _ ((p1hg_iso_iff C hle hE h1 hβ h' _ _).1 hx))
    k1 k2 k3 k4 k5 (fun x x' hx hx' => k6 x.down x'.down hx hx') m1 m2 m3 m5
    fun x x' hx hx' => m6 x.down x'.down hx hx'

end Pair

end GWMemoir
