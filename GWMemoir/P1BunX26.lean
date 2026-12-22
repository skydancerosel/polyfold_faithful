import GWMemoir.P1BunX25
import GWMemoir.P1BunX20

/-!
# The bundle transitions between two charts at `D₁₂₃` at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Theorem 1.10
(pp. 14–16) and Lemma 3.17 (pp. 72–74), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `P1bx26Rad C rb`: near `(0, x₀)`, `‖x₀‖`, `‖x₀′‖ < rb`, the fibre maps along the lifts `P1ttLift`
  exist; **`p1bx26_exists_rb`**: one radius for all families on the chosen tree chart;
* **`p1bx26_half_TT`**: at the points of `T_j` over `a = 0` the pull-back of forms to `T_{j'}` is
  an sc-smooth local fibre map;
* **`p1bx_small_TT`**: on families with small sizes this holds for all pairs (the field `TT` of
  `GWMemoir.P1bvgHalvesZ`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The radius -/

section Rad

variable (C : NTChart sphTree2 ntCentre2)

set_option hygiene false in
local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "ηe" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "QQ" => (parDom ℂ EU2) 0

/-- **The fibre maps along the lifts between two charts at `D₁₂₃`** exist near `(0, x₀)` for
`‖x₀‖`, `‖x₀′‖ < rb`. -/
def P1bx26Rad (rb : ℝ) : Prop :=
  ∀ (l l' : ℂ) (c c' : p1Conf3) (N₂ : Set (EU2 0)) (x₀ x₀' : EU2 0) (v : EU2 0 → ℂ × ℂ) (M : ℝ)
    (Vw : Set (ℂ × ℂ)) (N : Set (ℂ × ℂ × ℂ)) (V : Set (((ScBanach.const ℂ).prod EU2) 0))
    (F : ((ScBanach.const ℂ).prod EU2) 0 → ((ScBanach.const ℂ).prod EU2) 0),
    P1ttLift (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C)
      isCutoff_stdCutoff l l' c c' N₂ x₀ x₀' v M Vw N V F → ‖x₀‖ < rb → ‖x₀'‖ < rb →
    ∃ (G : Set QQ) (T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G ∧ ((0 : ℂ), x₀) ∈ G ∧
      G ⊆ V ∧ P1BvFib (V := ℂ) (W := EU2) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ q ∈ G, ∀ w, P1bxGoal C (p1bxTg c c')
        (p1bxMd (p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA l l') v q)))
        (p1bxMd (p1ttCg p1ttK1 p1ttK2 (p1ttDm l l') (p1ttPar (p1ttA l l') v q)))
        q.1 (F q).1 (ηe q.2) (ηe (F q).2) w (T q w)

/-- **One radius for the chosen tree chart.** -/
theorem p1bx26_exists_rb : ∃ rb > 0, ∀ C : NTChart sphTree2 ntCentre2, C = p1mob8CT →
    P1bx26Rad C rb := by
  have hδ : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1
  have hs1 : ∀ j, (ntA2 p1mob8CT).s0 j = 1 := p1nb_D123.choose_spec.1
  have hδ2 : ∀ m, p1mob8CT.δ m < 2 * Real.pi := by rw [hδ]; exact nodeWeights_spec.2.2
  obtain ⟨F₀, hF₀⟩ := p1fa_exists_fit p1faOne
  obtain ⟨rb, hrb, H⟩ := p1bx22_exists p1mob8CT p1mob9_hs0T F₀.D.hAs (p1nb_isStdNeck p1mob8CT) hδ2
    (p1nb_dense p1mob8CT) (p1nb_glueCharts p1mob8CT) hs1
  refine ⟨rb, hrb, ?_⟩
  rintro _ rfl l l' c c' N₂ x₀ x₀' v M Vw N V F L hx hx'
  obtain ⟨G, T, h1, h2, h3, h4, h5⟩ := H (p1bx22_of_ttLift L) hx (by rw [L.base]; exact hx')
  exact ⟨G, T, h1, h2, h3, h4, fun q hq w => (h5 q hq).2 w⟩

end Rad

/-! ## 2. The pull-back of forms over `a = 0` -/

section Half

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

/-- **The pull-back of forms from `T_j` to `T_{j'}` at the points over `a = 0`.** -/
theorem p1bx26_half_TT {rb : ℝ} (HL : P1bx26Rad D.CT rb) (hrb : ∀ j, D.rT j ≤ rb)
    {R : p1Conf3 → ℝ} (hR : P1ttRadD D R) (hr : ∀ j, D.rT j ≤ R (D.cT j)) (j j' : Fin nT)
    (x : (p1gbΨ D In h322 (.T j)).O) (ha : p1bvTa In h322 j x = 0)
    (hx : x ∈ p1bz8V D (.T j) (.T j')) :
    P1byHalf (p1bcTFam D.CT) (p1bcTFam D.CT) (p1bz8Tau D (.T j) (.T j'))
      (p1bz8V D (.T j) (.T j')) (fun y y' t => P1Bz7Real.Geo
        (p1byReal CF In h322 hrN hrT hrC) (i := .T j) (j := .T j') y y' t) x := by
  obtain ⟨x', e, v, M, Vw, N, V, F, ha', hk, hrel, L, hD, hUo, hUs, hxU, hτ⟩ :=
    p1tt_transition_TT hR hr hx ha
  have hn : ∀ {i : Fin nT} (y : (p1g2Psi D (.T i)).O), ‖(p1ttX D i y).2‖ < rb := fun {i} y => by
    have h : ‖(p1ttX D i y).2‖ = ‖y.down.1.2‖ := p1nb_norm_incl D.CT D.hle y.down.1.2
    rw [h]
    exact (p1bv_mem_T y).2.2.trans_le (hrb i)
  obtain ⟨G₀, T, hG₀, hm₀, hGV, hT, HT⟩ := HL _ _ _ _ _ _ _ _ _ _ _ _ _ L (hn x) (hn x')
  have hJ := isScSmooth_p1ttJ D.CT D.hle
  have hJo : IsOpen (p1ttJ D.CT D.hle ⁻¹' G₀) :=
    hG₀.preimage (continuousOn_univ.1 (hJ 0).continuousOn_base)
  set G := p1ttUD D j j' v V F ∩ p1ttJ D.CT D.hle ⁻¹' G₀ with hGdef
  have hG : IsOpen G := hUo.inter hJo
  have hGd : IsScDomain (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) G :=
    (relOpen_of_isOpen hG).isScDomain
  have hxG : x.down.1 ∈ G := by
    refine ⟨hxU, ?_⟩
    have h : p1ttJ D.CT D.hle x.down.1 = ((0 : ℂ), (p1ttX D j x).2) := Prod.ext ha rfl
    change p1ttJ D.CT D.hle x.down.1 ∈ G₀
    rw [h]; exact hm₀
  -- the gluing parameter of the image
  set b : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) 0 → (Fin sphTree2.k → ℂ) :=
    fun z => (p1ttFL D.CT D.hle (D.lT j) (D.lT j') (D.κT j) (D.κT j') v F z).1.2 with hb
  have hbs : IsScSmooth (E := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT))
      (F := ScBanach.const (Fin sphTree2.k → ℂ)) G b := by
    have h1 := hUs.of_subset hGd inter_subset_left
    have h2 : IsScSmooth (E := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT))
        (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) G fun z =>
          (p1ttFL D.CT D.hle (D.lT j) (D.lT j') (D.κT j) (D.κT j') v F z).1 :=
      IsScSmooth.comp hGd (isScDomain_univ _) ((ScBanach.prodFstOp
        (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) (ntEuSc D.CT)).isScSmooth
          (isScDomain_univ _)) h1 (mapsTo_univ _ _)
    exact IsScSmooth.comp hGd (isScDomain_univ _)
      ((ScOperator.ofConst (ContinuousLinearMap.snd ℝ ℂ (Fin sphTree2.k → ℂ))).isScSmooth
        (isScDomain_univ _)) h2 (mapsTo_univ _ _)
  have hbr : ∀ z ∈ G, ‖b z‖ < (p1b3Fam D.CT).r := fun z hz => by
    have h := hz.1.2.2
    refine lt_trans ?_ (p1bc_ntSpA1_lt_ntA0 D.CT)
    refine (pi_norm_lt_iff (ntSpA1_pos D.CT)).2 fun k => ?_
    rw [p1nb_fin_eq k]
    exact lt_of_lt_of_le h (min_le_right _ _)
  have hP := p1by_fib_P (V' := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc D.CT) (p1b3Fam D.CT) hG hbs
    hbr
  have hT' : P1BvFib (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc D.CT) (X := ntFib D.CT)
      (Y := ntFib D.CT) G fun z => T (p1ttJ D.CT D.hle z) :=
    p1by_fib_pre hG hG₀ (hJ.of_subset hGd (subset_univ _)) (fun z hz => hz.2) hT
  have hA : P1BvFib (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc D.CT)
      (X := (p1bcTFam D.CT).X) (Y := (p1bcTFam D.CT).X) G fun z =>
        ((p1b3Rho D.CT (b z) 0 : (ntFib D.CT) 0 →L[ℝ] (ntFib D.CT) 0)).comp
          (T (p1ttJ D.CT D.hle z)) := P1BvFib.comp hG hP hT'
  refine p1by_half_of_fib hG hxG hA fun y _ hyG y' hyy => ?_
  have hq : p1ttX D j y ∈ V := hyG.1.1
  have hy1 : y'.down.1 = p1ttFL D.CT D.hle (D.lT j) (D.lT j') (D.κT j) (D.κT j') v F y.down.1 := by
    rw [← hyy]; exact (hτ y hyG.1).2
  have hpt : p1ttX D j' y' = F (p1ttX D j y) := by
    rw [← hyy]; exact p1tt_tau_pt L hyG.1
  have hkap : p1ttK D j' y' = p1ttKp (D.lT j') (p1ttPar (p1ttA (D.lT j) (D.lT j')) v
      (p1ttX D j y)) (p1ttK D j y) := by
    rw [← hyy]; exact p1tt_tau_kappa L hyG.1
  have hby : b y.down.1 = fun _ => p1bvTa In h322 j' y' := by
    have h : b y.down.1 = y'.down.1.1.2 := congrArg (fun z => z.1.2) hy1.symm
    rw [h]
    exact funext fun k => by rw [p1nb_fin_eq k]
  have hA1 : ∀ ζ, ((p1b3Rho D.CT (b y.down.1) 0 : (ntFib D.CT) 0 →L[ℝ] (ntFib D.CT) 0)).comp
      (T (p1ttJ D.CT D.hle y.down.1)) ζ =
        p1b3Rho D.CT (fun _ => p1bvTa In h322 j' y') 0 (T (p1ttX D j y) ζ) := fun ζ => by
    rw [hby]; rfl
  have hη : p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
      (p1ttX D j y).2 = ntKEta D.CT y.down.1.2 := p1bw_kEta D.CT D.hle y.down.1.2
  have hη' : p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
      (F (p1ttX D j y)).2 = ntKEta D.CT y'.down.1.2 := by
    rw [← hpt]; exact p1bw_kEta D.CT D.hle y'.down.1.2
  have haF : (F (p1ttX D j y)).1 = p1bvTa In h322 j' y' := by rw [← hpt]; rfl
  refine ⟨fun ζ _ => ?_, fun t ht f w ξ hw => ?_⟩
  · refine (congrArg _ (hA1 ζ)).trans (Eq.trans ?_ (hA1 ζ).symm)
    refine (congrArg (fun Q : ScOperator (ntFib D.CT) (ntFib D.CT) => Q 0 _) (p1bv_P_T y')).trans ?_
    exact p1b3Rho_idem D.CT _ _
  · have hH := HT _ hyG.2 w.1.down
    have hH' : P1bxGoal D.CT (p1bxTg (D.cT j) (D.cT j'))
        (p1bxMd (p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA (D.lT j) (D.lT j')) v (p1ttX D j y))))
        (p1bxMd (p1ttCg p1ttK1 p1ttK2 (p1ttDm (D.lT j) (D.lT j'))
          (p1ttPar (p1ttA (D.lT j) (D.lT j')) v (p1ttX D j y))))
        (p1bvTa In h322 j y) (p1bvTa In h322 j' y') (ntKEta D.CT y.down.1.2)
        (ntKEta D.CT y'.down.1.2) w.1.down (T (p1ttX D j y) w.1.down) := by
      rw [← hη, ← hη', ← haF]; exact hH
    have htw := (ht w).trans (hA1 w.1.down)
    have hl := p1tco_lam_ne_zero (p1tuLam (D.hΛT j) (p1t1In y.down))
    have hl' := p1tco_lam_ne_zero (p1tuLam (D.hΛT j') (p1t1In y'.down))
    by_cases h0 : p1bvTa In h322 j y = 0
    · have h0' : p1bvTa In h322 j' y' = 0 := by rw [← haF]; exact (L.zero_iff _ hq).1 h0
      have hp0 : (p1ttPar (p1ttA (D.lT j) (D.lT j')) v (p1ttX D j y)).1 = 0 := by
        rw [← L.fst _ hq, haF]; exact h0'
      have htw' : (t w).1.down = T (p1ttX D j y) w.1.down := by
        rw [htw, h0']; exact p1b3Rho_zero D.CT _
      refine p1bx25_geo_zero TF In h322 hrT h0 h0' ?_
        (p1tt_cf_pt2 (p1ttPar (p1ttA (D.lT j) (D.lT j')) v (p1ttX D j y)))
        (div_ne_zero hl hl') (div_mul_cancel₀ _ hl')
        (Cd := p1bxMd (p1ttCg p1ttK1 p1ttK2 (p1ttDm (D.lT j) (D.lT j'))
          (p1ttPar (p1ttA (D.lT j) (D.lT j')) v (p1ttX D j y)))) ?_ ?_ ?_ ?_ f ξ hw
      · refine hkap.trans ?_
        rw [p1ttKp, hp0, sdnl_cZ_zero, mul_zero, zero_div, mul_zero, add_zero]
      · refine p1ng1_eq_of_chi (p1bxMd _).continuous (p1ttSc _).continuous (F := ∅) finite_empty
          fun z _ => ?_
        rw [p1ttSc_chi]
        exact p1ttC_zero hl hl' hp0 z
      · intro z
        have h := L.rel_zero_main _ hq h0 z
        rw [hη, hη'] at h
        exact h
      · intro z
        have h := L.rel_zero_ghost _ hq h0 z
        rw [hη, hη'] at h
        exact h
      · rw [htw']; exact hH'
    · have h0' : p1bvTa In h322 j' y' ≠ 0 := by
        rw [← haF]; exact fun h => h0 ((L.zero_iff _ hq).2 h)
      obtain ⟨m1, m2, m3⟩ := L.marks hl hl' hq (p1ttK D j y)
      refine p1bx25_geo_ne TF In h322 hrT h0 h0' (fun z => ?_) htw hH' f ξ hw
      have hconj := L.conj _ hq h0
      rw [haF] at hconj
      rw [← hkap] at m3
      exact p1bx24_Th (p1tuLam (D.hΛT j) (p1t1In y.down)) (p1tuLam (D.hΛT j') (p1t1In y'.down))
        h0 (p1bwT_half In h322 j y) h0' (p1bwT_half In h322 j' y') hconj m2 m1 m3 z

end Half

/-! ## 3. The families -/

/-- **The pull-back of forms between two charts at `D₁₂₃` at the points over `a = 0`**, on families
with small sizes. -/
theorem p1bx_small_TT : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)) (j j' : Fin F.nT)
    (x : (p1gbΨ F.D In h322 (.T j)).O), p1bvTa In h322 j x = 0 → x ∈ p1bz8V F.D (.T j) (.T j') →
    P1byHalf (p1bcTFam F.D.CT) (p1bcTFam F.D.CT) (p1bz8Tau F.D (.T j) (.T j'))
      (p1bz8V F.D (.T j) (.T j')) (fun y y' t => P1Bz7Real.Geo
        (p1byReal F.CF In h322 F.hrN F.hrT F.hrC) (i := .T j) (j := .T j') y y' t) x := by
  obtain ⟨rb, hrb, H⟩ := p1bx26_exists_rb
  obtain ⟨R, hR0, hR⟩ := p1tt_exists_rhoT
  refine ⟨{ p1faOne with T := fun _ c => min (R c) rb, hT := fun _ c _ _ => lt_min (hR0 c) hrb },
    fun F hF In h322 j j' x ha hx => ?_⟩
  exact p1bx26_half_TT F.CF In h322 F.hrN F.hrT F.hrC (H _ hF.CT)
    (fun i => (hF.rT i).trans (min_le_right _ _)) (hR F.D hF.CT)
    (fun i => (hF.rT i).trans (min_le_left _ _)) j j' x ha hx

end GWMemoir
