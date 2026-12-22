import GWMemoir.P1CCa17

/-!
# The corner charts near two nodes: the new section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 and
Lemmas 3.14–3.17, for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a stable map on the chain
`A – B – C`.

* `P1ccLoc`: the parameters `q(s) = (a₁'(s), a₂'(s), A(s), B(s))` and the section `X(s)` of the
  transition near `s₀`, sc-smooth in `s`, with the relation `P1ccRel` between the maps;
* **`p1cc_exists_loc`**: they exist near every isomorphism over `a₁ = a₂ = 0`, for points
  below a radius which is a function `R(κ)` of the triple of their own chart.  Theorem 2.57 is
  applied once at each of the two nodes, with the other parameter among the auxiliary ones.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The parameters and the new section of a transition near a point with two nodes**, along
sc-smooth `a(s) = (a₁, a₂)`, `x(s)`. -/
structure P1ccLoc {C : NTChart chain3 ntCentre3} (β : ℝ → ℝ) (κ κ' : p1Conf3) (D : HolAutS2)
    {S : ScBanach} (a : S 0 → ℂ × ℂ) (x : S 0 → (ntEuSc C) 0) (s₀ : S 0) (x₀' : (ntEuSc C) 0)
    (AB : ℂ × ℂ) (K1 K2 Dp Dm : ℂ × p1ccPar → ℂ) (M : ℝ) (Vw : Set p1ccPar)
    (L1 L2 Ep Em : ℂ × p1ccPar → ℂ) (M' : ℝ) (Vw' : Set p1ccPar) (N : Set (ℂ × p1ccPar))
    (V : Set (S 0)) (w : S 0 → ℂ × ℂ) (q : S 0 → ℂ × p1ccPar) (X : S 0 → (ntEuSc C) 0) :
    Prop where
  nd : P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N
  isOpen : IsOpen V
  mem : s₀ ∈ V
  q_smooth : IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) V q
  X_smooth : IsScSmooth V X
  q_zero : q s₀ = ((0 : ℂ), ((0 : ℂ), AB))
  X_zero : X s₀ = x₀'
  dom_zero : ∀ y, p1Mob (p1ttCf K1 K2 Dp (q s₀)) y = D.φ y
  q_mem : ∀ s ∈ V, q s ∈ N
  sol : ∀ s ∈ V, p1ccSol ((a s).1, (a s).2, (w s).1, (w s).2) (q s)
  mark : ∀ s ∈ V, p1ng1Tg κ κ' (p1ccUx (x s) (NTSph.comp chain3.k 0
      (p1Mob (p1ttCf K1 K2 Dp (q s)) (pt 0)))) = pt 0 ∧
    p1ng1Tg κ κ' (p1ccUx (x s) (NTSph.comp chain3.k 0
      (p1Mob (p1ttCf K1 K2 Dp (q s)) (pt 1)))) = pt 1
  neck₁ : P1mxNeckForm (p1ccB p1ccQp1 (p1ccQm1 mI kI)) K1 K2 Dp Dm M Vw q V
  neck₂ : P1mxNeckForm (p1ccB (p1ccQp2 mI kI) (p1ccQm2 kI)) L1 L2 Ep Em M' Vw'
    (fun s => p1ccSw (q s)) V
  cz₁ : ∀ s ∈ V, sdnl_cZ (a s).1 =
    Complex.exp (2 * Real.pi * (Dm (q s) - Dp (q s))) * sdnl_cZ (q s).1
  cz₂ : ∀ s ∈ V, sdnl_cZ (a s).2 = Complex.exp (2 * Real.pi *
    (Em (p1ccSw (q s)) - Ep (p1ccSw (q s)))) * sdnl_cZ (q s).2.1
  rel : ∀ s ∈ V, P1ccRel β (p1ng1Tg κ κ') (p1Mob (p1ttCf K1 K2 Dp (q s)))
    (p1Mob (p1ttCg K1 K2 Dm (q s))) (p1Mob (p1ttCg L1 L2 Em (p1ccSw (q s))))
    (p1Mob (p1ttCf L1 L2 Ep (p1ccSw (q s)))) (a s) ((q s).1, (q s).2.1)
    (p1ccUx (x s)) (p1ccUx (X s))

/-- A smooth map between finite-dimensional spaces along an sc-smooth map. -/
lemma p1cc_sm_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) {S : ScBanach} {U : Set (S 0)}
    (hU : IsOpen U) {z : S 0 → E} (hz : IsScSmooth (F := ScBanach.const E) U z) :
    IsScSmooth (F := ScBanach.const F) U fun s => f (z s) := by
  have h1 : IsScSmooth (E := ScBanach.const E) (F := ScBanach.const F) univ f :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) hf.contDiffOn
  exact h1.comp (p1nsi_isScDomain hU) (isScDomain_univ _) hz (mapsTo_univ _ _)

section Loc

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hs1 : ∀ j, C.A.s0 j = 1)

include hL in
/-- The relation at the centre in terms of `g = M_{κ'}⁻¹ M_κ`. -/
lemma P1ccRel0.toUx {κ κ' : p1Conf3} {x₀ x₀' : (ntEuSc C) 0} {D : HolAutS2}
    (h : P1ccRel0 C κ κ' x₀ x₀' D) :
    (∀ y, p1ccUx x₀' (NTSph.comp chain3.k 0 y) =
      p1ng1Tg κ κ' (p1ccUx x₀ (NTSph.comp chain3.k 0 (D.φ y)))) ∧
    ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ y, p1ccUx x₀' (NTSph.comp chain3.k v y) =
      p1ng1Tg κ κ' (p1ccUx x₀ (NTSph.comp chain3.k v y)) := by
  have key : ∀ {z z' : chain3.X.S}, p1CMapE00 C κ' x₀' z = p1CMapE00 C κ x₀ z' →
      p1ccUx x₀' z = p1ng1Tg κ κ' (p1ccUx x₀ z') := fun {z z'} e => by
    rw [p1cc_E00 hL, p1cc_E00 hL] at e
    rw [p1ng1Tg, ← e, p1MobInv_p1Mob]
  refine ⟨fun y => key (h.relA y), fun v hv y => ?_⟩
  obtain ⟨v, hv3⟩ := v
  have hv3' : v < 3 := hv3
  interval_cases v
  · exact absurd rfl hv
  · exact key (h.relB y)
  · exact key (h.relC y)

set_option maxHeartbeats 4000000 in
-- the assembly uses the data of the two neck steps and of the part away from the nodes
include hL hσ hs1 in
/-- **The new section near an isomorphism over `a₁ = a₂ = 0`.** -/
theorem p1cc_exists_loc {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ R : p1Conf3 → ℝ, (∀ κ, 0 < R κ) ∧ ∀ (κ κ' : p1Conf3) (x₀ x₀' : (ntEuSc C) 0) (D : HolAutS2),
      ‖x₀‖ < R κ → ‖x₀'‖ < R κ' → P1ccRel0 C κ κ' x₀ x₀' D →
      ∀ {S : ScBanach} {U : Set (S 0)}, IsOpen U → ∀ {a : S 0 → ℂ × ℂ},
        IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U a → ∀ {x : S 0 → (ntEuSc C) 0},
        IsScSmooth U x → ∀ {s₀ : S 0}, s₀ ∈ U → a s₀ = 0 → x s₀ = x₀ →
      ∃ AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X, V ⊆ U ∧
        P1ccLoc β κ κ' D a x s₀ x₀' AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X := by
  obtain ⟨ρ₁, hρ₁, N₁, N₂, hN₁o, hN₂o, hN₁, hN₂, hadm⟩ := p1cc_exists_adm hσ hs1
  choose ρ₂ hρ₂ hmov using fun κ' => p1cc_exists_moved hL hσ hs1 κ'
  refine ⟨fun κ => min ρ₁ (ρ₂ κ), fun κ => lt_min hρ₁ (hρ₂ κ),
    fun κ κ' x₀ x₀' D hx₀ hx₀' hrel {S} {U} hUo {a} has {x} hxs
    {s₀} hs₀ ha₀ hxs₀ => ?_⟩
  subst hxs₀
  set g := p1ng1Tg κ κ' with hg
  have hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g := contMDiff_p1ng1Tg κ κ'
  obtain ⟨rA, rG⟩ := hrel.toUx hL
  -- the moved points
  obtain ⟨Uw, w, hUw, hxUw, -, hws, hwne, hwD0, hwD1, hwm⟩ := hmov κ' κ (x s₀) x₀' D
    (hx₀'.trans_le (min_le_right _ _)) hrel
  have hxc : ContinuousOn x U := hxs.isSc1.isSc0.continuousOn_base
  set U₀ : Set (S 0) := U ∩ x ⁻¹' (Uw ∩ {v | ‖v‖ < ρ₁}) with hU₀
  have hU₀o : IsOpen U₀ := hxc.isOpen_inter_preimage hUo
    (hUw.inter (isOpen_lt continuous_norm continuous_const))
  have hs₀U : s₀ ∈ U₀ := ⟨hs₀, hxUw, hx₀.trans_le (min_le_left _ _)⟩
  have hU₀d := p1nsi_isScDomain hU₀o
  have has₀ : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U₀ a := has.of_subset hU₀d inter_subset_left
  have hxs₀ : IsScSmooth U₀ x := hxs.of_subset hU₀d inter_subset_left
  have hwx : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U₀ fun s => w (x s) :=
    IsScSmooth.comp hU₀d (p1nsi_isScDomain hUw) hws hxs₀ fun s hs => hs.2.1
  -- the parameters
  obtain ⟨K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, H⟩ :=
    p1cc_exists_nd (AB := p1ccAB (w (x s₀)).1 (w (x s₀)).2) (p1ccAB_ne hwne)
  set AB := p1ccAB (w (x s₀)).1 (w (x s₀)).2 with hAB
  have hzs : IsScSmooth (F := ScBanach.const (ℂ × ℂ × ℂ × ℂ)) U₀
      fun s => ((a s).1, (a s).2, (w (x s)).1, (w (x s)).2) := by
    have e1 := p1cc_sm_comp (f := fun v : ℂ × ℂ => (v.1, v.2, (0 : ℂ), (0 : ℂ)))
      (by fun_prop) hU₀o has₀
    have e2 := p1cc_sm_comp (f := fun v : ℂ × ℂ => ((0 : ℂ), (0 : ℂ), v.1, v.2))
      (by fun_prop) hU₀o hwx
    refine IsScSmooth.congr hU₀d (fun s _ => ?_) (e1.add hU₀d e2)
    change ((a s).1 + 0, (a s).2 + 0, 0 + (w (x s)).1, 0 + (w (x s)).2) = _
    simp only [add_zero, zero_add]
  obtain ⟨V₁, q, hV₁o, hs₀V₁, hV₁U, hqs, hq₀, hqN⟩ := p1cc_along hwne H hU₀o hzs hs₀U
    (by rw [ha₀]; rfl)
  have hV₁d := p1nsi_isScDomain hV₁o
  have hqc : ContinuousOn q V₁ := hqs.isSc1.isSc0.continuousOn_base
  have hN₀ : q s₀ ∈ N := (hqN s₀ hs₀V₁).1
  have hq1 : (q s₀).1 = 0 := by rw [hq₀]
  have hq2 : (q s₀).2.1 = 0 := by rw [hq₀]
  -- the domain map on `A` at the centre
  have hDA0 : ∀ y, p1Mob (p1ttCf K1 K2 Dp (q s₀)) y = D.φ y := by
    obtain ⟨m0, m1⟩ := H.marks hN₀ (hqN s₀ hs₀V₁).2
    refine fun y => (congrFun (p1Mob_unique (p1ttCf K1 K2 Dp (q s₀)) D fun i => ?_) y).symm
    rw [← p1Mob_eval]
    fin_cases i
    · exact hwD0.trans m0.symm
    · exact hwD1.trans m1.symm
    · exact hrel.fix.trans (p1tt_cf_zero_at hq1).symm
  have hmark : ∀ s ∈ V₁, g (p1ccUx (x s) (NTSph.comp chain3.k 0
      (p1Mob (p1ttCf K1 K2 Dp (q s)) (pt 0)))) = pt 0 ∧
      g (p1ccUx (x s) (NTSph.comp chain3.k 0
        (p1Mob (p1ttCf K1 K2 Dp (q s)) (pt 1)))) = pt 1 := fun s hs => by
    obtain ⟨m0, m1⟩ := H.marks (hqN s hs).1 (hqN s hs).2
    obtain ⟨n0, n1⟩ := hwm (x s) (hV₁U hs).2.1
    rw [m0, m1]
    refine ⟨?_, ?_⟩
    · exact (congrArg (p1MobInv κ') n0).trans (p1MobInv_eval κ' 0)
    · exact (congrArg (p1MobInv κ') n1).trans (p1MobInv_eval κ' 1)
  -- the change of target in the chart at `e₂`
  set Kc : Set E2 := (range fun y => (ntocEta C (x s₀) (NTSph.comp chain3.k 1 y) : E2)) ∪
    range fun y => (ntocEta C (x s₀) (NTSph.comp chain3.k 2 y) : E2) with hKc
  have hcg : ∀ v : Fin (chain3.k + 1), v ≠ 0 →
      Continuous fun y => (ntocEta C (x s₀) (NTSph.comp chain3.k v y) : E2) := fun v hv =>
    p1cs_continuous_ghost (ntocEta_spec C (x s₀)).1 hv
  have hgsrc : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ y,
      g ((φp).symm (ntocEta C (x s₀) (NTSph.comp chain3.k v y))) ∈ (φp).source := fun v hv y => by
    have e := rG v hv y
    rw [p1ccUx_gh (x s₀) hv] at e
    have h := p1ns_mem_source (p1cc_Ux_ne x₀' hv y)
    rw [e] at h
    exact h
  obtain ⟨O, Ge, hOo, hKO, hGes, hOs, hO⟩ := p1ng1_exists_ext hgs (K := Kc)
    ((isCompact_range (hcg 1 (by decide))).union (isCompact_range (hcg 2 (by decide)))) (by
      rintro v (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact hgsrc 1 (by decide) y
      · exact hgsrc 2 (by decide) y)
  have hxO1 : ∀ y, ntocEta C (x s₀) (NTSph.comp chain3.k 1 y) ∈ O := fun y =>
    hKO (Or.inl ⟨y, rfl⟩)
  have hxO2 : ∀ y, ntocEta C (x s₀) (NTSph.comp chain3.k 2 y) ∈ O := fun y =>
    hKO (Or.inr ⟨y, rfl⟩)
  obtain ⟨Xo, hXo, hXp⟩ := p1cc_exists_OA_open hσ hs1 hOo (x s₀) hxO1
  have hX1s : IsScSmooth V₁ fun s => Xo 0 (x s) :=
    IsScSmooth.comp hV₁d (isScDomain_univ _) (Xo.isScSmooth (isScDomain_univ _))
      (hxs₀.of_subset hV₁d hV₁U) (mapsTo_univ _ _)
  have hPBs : IsScSmooth V₁ fun s => p1ccPB hs1 (x s) :=
    IsScSmooth.comp hV₁d (isScDomain_univ _) (p1ccPB_smooth hs1 (isScDomain_univ _))
      (hxs₀.of_subset hV₁d hV₁U) (mapsTo_univ _ _)
  have hφr : ∀ v : E2, φp ((φp).symm v) = v := fun v =>
    (φp).right_inv (by rw [S2_target]; exact mem_univ _)
  have hsol := fun s hs => (hqN s hs).2
  have hA1 := p1csA1_isStdNeck C
  have hA2 := p1csA2_isStdNeck C
  have h1 := p1cc_s0A1 (C := C) hs1
  have h2 := p1cc_s0A2 (C := C) hs1
  obtain ⟨σ₁, hσ₁⟩ := p1ng1_exists_ht_gt (show (1599 / 1600 : ℝ) < 1 by norm_num)
  have hσmono : ∀ {σ : ℝ}, max 1 σ₁ ≤ σ → 1 ≤ σ ∧ 1599 / 1600 ≤ p1nsHt (p1ng1Pt σ 0) :=
    fun {σ} h => ⟨(le_max_left _ _).trans h, by
      rcases ((le_max_right _ _).trans h).eq_or_lt with e | e
      · rw [← e]; exact hσ₁.le
      · exact hσ₁.le.trans ((p1ng1_ht_pt_lt 0 0).2 e).le⟩
  -- the two neck steps
  obtain ⟨σ, hσ1, hneck1⟩ := p1mx_neck_tt hA1 (p1ccD1 C) h1 hA1 (p1ccD1 C) (p1csA1_glueCharts C)
    (p1n_sigDisc_of_one hA1 h1) h1 C.hδ0 C.hδ hW hβ hgs.continuous hOo hGes hOs hO H.co1 hV₁o
    (a := fun s => (a s).1) (p1cc_sm_comp contDiff_fst hV₁o (has₀.of_subset hV₁d hV₁U))
    (x := fun s => Xo 0 (x s)) hX1s (P := q) hqs (fun s hs => (hsol s hs).b1)
    (fun s hs => (hsol s hs).zero1.symm) hs₀V₁ hq₀
    (fun s hs => (hadm (x s) (hV₁U hs).2.2).2.2.2 _ (hXp (x s)).1
      ((hXp (x s)).2.1 _ (hadm (x s) (hV₁U hs).2.2).2.2.1))
    hN₁o hN₁ (x₀' := p1ccOA hσ 0 x₀') (hadm x₀' (hx₀'.trans_le (min_le_left _ _))).1
    (fun y => by
      change φp (p1NLoc.ex ⟨pt 2, _⟩) ∈ O
      rw [p1cc_ex_pt2, hφr]; exact hXo y) one_pos (max 1 σ₁)
  obtain ⟨σ', hσ1', hneck2⟩ := p1mx_neck_tt hA2 (p1ccD2 C) h2 hA2 (p1ccD2 C) (p1csA2_glueCharts C)
    (p1n_sigDisc_of_one hA2 h2) h2 C.hδ0 C.hδ hW hβ hgs.continuous hOo hGes hOs hO H.co2 hV₁o
    (a := fun s => (a s).2) (p1cc_sm_comp contDiff_snd hV₁o (has₀.of_subset hV₁d hV₁U))
    (x := fun s => p1ccPB hs1 (x s)) hPBs (P := fun s => p1ccSw (q s))
    (p1cc_sm_comp p1ccSw_contDiff hV₁o hqs) (fun s hs => (hsol s hs).b2)
    (fun s hs => (hsol s hs).zero2.symm) hs₀V₁ (by rw [hq₀]; rfl)
    (fun s hs => hN₂ _ (hadm (x s) (hV₁U hs).2.2).2.1)
    hN₂o (fun v hv => (hN₂ v hv).imp fun _ h => h.1) (x₀' := p1ccPB hs1 x₀')
    (hadm x₀' (hx₀'.trans_le (min_le_left _ _))).2.1
    (fun y => by
      rw [p1ccUx_PB_inr, p1ccUx_gh _ (by decide), hφr]; exact hxO2 y) one_pos (max 1 σ₁)
  -- the part away from the nodes
  obtain ⟨hs1a, hs1b⟩ := hσmono hσ1
  obtain ⟨hs2a, hs2b⟩ := hσmono hσ1'
  set τ : ℝ := max (p1nsHt (p1ng1Pt (σ + 1) 0)) (p1nsHt (p1ng1Pt (σ' + 1) 0)) with hτ
  have hτ1 : τ < 1 := max_lt (p1ng1_ht_pt_lt_one _) (p1ng1_ht_pt_lt_one _)
  have hτa : p1nsHt (p1ng1Pt (σ + 1) 0) ≤ τ := le_max_left _ _
  have hτb : p1nsHt (p1ng1Pt (σ' + 1) 0) ≤ τ := le_max_right _ _
  have hτ9 : 9 / 10 ≤ τ := by
    have := (p1ng1_ht_pt_lt 0 0).2 (by linarith : σ < σ + 1)
    linarith
  obtain ⟨b, hb⟩ := p1cc_exists_near H hτ1
  obtain ⟨V₂, hV₂o, hs₀V₂, hV₂V, T, hTs, hTf⟩ := p1cc_far hσ hs1 H hgs hOo hGes hOs hO hV₁o
    (hxs₀.of_subset hV₁d hV₁U) hqs (fun s hs => (hqN s hs).1) hs₀V₁ hq₀ (fun v hv y => by
      obtain ⟨v, hv3⟩ := v
      have hv3' : v < 3 := hv3
      interval_cases v
      · exact absurd rfl hv
      · exact hxO1 y
      · exact hxO2 y) (x₀' := x₀') (fun y => by rw [hDA0]; exact rA y)
    (fun s hs => (hmark s hs).1) (fun s hs => (hmark s hs).2) hτ1
  -- the neighbourhood
  set r : ℝ := min (min (glSmall (2 * b + 2)) (glSmall (2 * σ + 4)))
    (min (glSmall (2 * σ' + 4)) (1 / 2)) with hr
  have hr0 : 0 < r := lt_min (lt_min (glSmall_pos _) (glSmall_pos _))
    (lt_min (glSmall_pos _) (by norm_num))
  have hqA : ContinuousAt q s₀ := hqc.continuousAt (hV₁o.mem_nhds hs₀V₁)
  have haA : ContinuousAt a s₀ :=
    (has.isSc1.isSc0.continuousOn_base : ContinuousOn a U).continuousAt (hUo.mem_nhds hs₀)
  have ev1 := hqA.eventually (hq₀ ▸ (p1cc_exists_ht H).and hb)
  have ev2 : ∀ᶠ s in 𝓝 s₀, ‖(q s).1‖ < r ∧ ‖(q s).2.1‖ < r :=
    (hqA.fst.norm.eventually (gt_mem_nhds (by
      change ‖(q s₀).1‖ < r; rw [hq1, norm_zero]; exact hr0))).and
      (hqA.snd.fst.norm.eventually (gt_mem_nhds (by
        change ‖(q s₀).2.1‖ < r; rw [hq2, norm_zero]; exact hr0)))
  have ev3 : ∀ᶠ s in 𝓝 s₀, ‖a s‖ < r := haA.norm.eventually (gt_mem_nhds (by
    change ‖a s₀‖ < r; rw [ha₀, norm_zero]; exact hr0))
  obtain ⟨V₃, hV₃, hV₃o, hs₀V₃⟩ := eventually_nhds_iff.1 (ev1.and (ev2.and ev3))
  set U₂ := V₂ ∩ V₃ with hU₂
  have hU₂o : IsOpen U₂ := hV₂o.inter hV₃o
  have hU₂d := p1nsi_isScDomain hU₂o
  have hs₀U₂ : s₀ ∈ U₂ := ⟨hs₀V₂, hs₀V₃⟩
  have hTs' : IsScSmooth U₂ T := hTs.of_subset hU₂d inter_subset_left
  -- the section at the centre
  have hB0 := H.base_B hN₀ hq1
  have hB0' := H.base_B' hN₀ hq1
  have hC0 := H.base_C hN₀ (by rw [hq1, sdnl_cZ_zero, zero_mul])
  have hF0 := hTf s₀ hs₀V₂
  have tA : ∀ y, p1nsHt y ≤ τ → ntocEta C (T s₀) (NTSph.comp chain3.k 0 y) =
      ntocEta C x₀' (NTSph.comp chain3.k 0 y) := fun y hy =>
    p1cc_eta_of_Ux ((hF0.A y hy).trans (by rw [hDA0]; exact (rA y).symm))
  have tB : ∀ y, p1nsHt y ≤ τ → -τ ≤ p1nsHt y → ntocEta C (T s₀) (NTSph.comp chain3.k 1 y) =
      ntocEta C x₀' (NTSph.comp chain3.k 1 y) := fun y hy hy' =>
    p1cc_eta_of_Ux ((hF0.B y hy hy').trans (by rw [hB0]; exact (rG 1 (by decide) y).symm))
  have tC : ∀ y, p1nsHt y ≤ τ → ntocEta C (T s₀) (NTSph.comp chain3.k 2 y) =
      ntocEta C x₀' (NTSph.comp chain3.k 2 y) := fun y hy =>
    p1cc_eta_of_Ux ((hF0.C y hy).trans (by rw [hC0]; exact (rG 2 (by decide) y).symm))
  -- the two steps
  obtain ⟨V₄, hV₄o, hs₀V₄, hV₄U, P₁, hP₁s, hP₁0, hnf₁, hP₁⟩ := hneck1 hU₂o hs₀U₂
    (T := fun s => p1ccOA hσ 0 (T s))
    (IsScSmooth.comp hU₂d (isScDomain_univ _) ((p1ccOA hσ).isScSmooth (isScDomain_univ _)) hTs'
      (mapsTo_univ _ _))
    (fun s hs => p1cc_band₁ hσ (hTf s hs.1) (by linarith) hτa (hXp (x s)).2.2.1
      (hXp (x s)).2.2.2 (hV₃ s hs.2).1.1.1)
    (p1cc_low₁ hσ hτa hτ9 tA tB)
    (fun s hs t => by
      have h3 := p1cc_ht_pt (by linarith : 0 ≤ s) t
      rw [← hq₀]
      refine ⟨?_, ?_⟩
      · rw [p1ccUx_OA_inl, (hXp (x s₀)).2.2.1, hDA0]; exact rA _
      · rw [p1ccUx_OA_inr hσ _ (by linarith), hB0, (hXp (x s₀)).2.2.2 _ (by linarith)]
        exact rG 1 (by decide) _)
  obtain ⟨V₅, hV₅o, hs₀V₅, hV₅U, P₂, hP₂s, hP₂0, hnf₂, hP₂⟩ := hneck2 hU₂o hs₀U₂
    (T := fun s => p1ccPB hs1 (T s))
    (IsScSmooth.comp hU₂d (isScDomain_univ _) (p1ccPB_smooth hs1 (isScDomain_univ _)) hTs'
      (mapsTo_univ _ _))
    (fun s hs => p1cc_band₂ hs1 (hTf s hs.1) hs2b hτb (H.compat (hqN s (hV₂V hs.1)).1)
      (hV₃ s hs.2).1.1.2)
    (p1cc_low₂ hs1 hτb tB tC)
    (fun s hs t => by
      have h3 := p1cc_ht_pt (by linarith : 0 ≤ s) t
      have e0 : ((0 : ℂ), ((0 : ℂ), AB)) = p1ccSw (q s₀) := by rw [hq₀]; rfl
      rw [e0]
      refine ⟨?_, ?_⟩
      · rw [p1ccUx_PB_inl hs1 _ h3, hB0', p1ccUx_PB_inl hs1 _ h3]
        exact rG 1 (by decide) _
      · rw [p1ccUx_PB_inr, p1ccUx_PB_inr, hC0]
        exact rG 2 (by decide) _)
  set V := V₄ ∩ V₅ with hV
  have hVo : IsOpen V := hV₄o.inter hV₅o
  have hVd := p1nsi_isScDomain hVo
  have hVU₂ : V ⊆ U₂ := fun s hs => (hV₄U hs.1).2
  have hVV₁ : V ⊆ V₁ := fun s hs => (hV₄U hs.1).1
  have hrelV : ∀ s ∈ V, P1ccRel β g (p1Mob (p1ttCf K1 K2 Dp (q s)))
      (p1Mob (p1ttCg K1 K2 Dm (q s))) (p1Mob (p1ttCg L1 L2 Em (p1ccSw (q s))))
      (p1Mob (p1ttCf L1 L2 Ep (p1ccSw (q s)))) (a s) ((q s).1, (q s).2.1)
      (p1ccUx (x s)) (p1ccUx (p1ccIns hσ hs1 (T s) (P₁ s) (P₂ s))) := fun s hs => by
    obtain ⟨⟨⟨htB, htE⟩, hbs⟩, ⟨q1r, q2r⟩, har⟩ := hV₃ s (hVU₂ hs).2
    obtain ⟨-, -, -, cz1, low1, sd1, gl1⟩ := hP₁ s hs.1
    obtain ⟨-, -, -, cz2, low2, sd2, gl2⟩ := hP₂ s hs.2
    have hN' := (hqN s (hVV₁ hs)).1
    have hS := hsol s (hVV₁ hs)
    have z1 : (q s).1 = 0 ↔ (a s).1 = 0 := hS.zero1
    have z2 : (q s).2.1 = 0 ↔ (a s).2 = 0 := hS.zero2
    have hrr : ∀ c : ℂ, ‖c‖ < r → c ≠ 0 → 2 * b + 2 < glLength c ∧ 2 * σ + 4 < glLength c ∧
        2 * σ' + 4 < glLength c ∧ ‖c‖ < 1 / 2 := fun c hc h0 =>
      ⟨lt_glLength h0 (hc.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
        lt_glLength h0 (hc.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
        lt_glLength h0 (hc.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
        hc.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have a1r : ‖(a s).1‖ < r := (norm_fst_le _).trans_lt har
    have a2r : ‖(a s).2‖ < r := (norm_snd_le _).trans_lt har
    refine P1ccPre.rel (hσ := hσ) (hs1 := hs1) (σ := σ) (σ' := σ') (b := b) (τ := τ)
      (X₁ := Xo 0 (x s)) ?_ hβ hgs.continuous (p1mx_continuous_mob _) (p1mx_continuous_mob _)
    refine
      { far := hTf s (hVU₂ hs).1
        sig₁ := ⟨hs1a, hs1b⟩
        sig₂ := ⟨hs2a, hs2b⟩
        tau₁ := hτa
        tau₂ := hτb
        compat := H.compat hN'
        low₁ := low1
        low₂ := low2
        srcA := (hXp (x s)).2.2.1
        srcB := (hXp (x s)).2.2.2
        side₁ := fun h => ⟨p1tt_cf_zero_at (z1.2 h), H.base_B hN' (z1.2 h) _, sd1 h⟩
        side₂ := fun h => ⟨?_, H.base_C hN' (by rw [z2.2 h, sdnl_cZ_zero, mul_zero]) _, sd2 h⟩
        glue₁ := fun h => gl1 h
        glue₂ := fun h => gl2 h
        htB := htB
        htE := htE
        bA := fun y hy => (hbs y (hy.le.trans hτa)).1
        bB := fun y hy => (hbs y (hy.le.trans hτa)).2.1
        bE := fun y hy => (hbs y (hy.le.trans hτb)).2.2.1
        bC := fun y hy => (hbs y (hy.le.trans hτb)).2.2.2
        len₁ := fun h => ?_
        len₂ := fun h => ?_
        conj₁ := fun h => p1tt_conj (H.la1 _ hN') (fun e => h (z1.1 e)) h cz1
        conj₂ := fun h => p1tt_conj (H.la2 _ hN') (fun e => h (z2.1 e)) h cz2 }
    · have e := H.compat hN' (-pt 2)
      rw [gwIso_R_neg_pt2, p1tt_cf_zero_at (show (p1ccSw (q s)).1 = 0 from z2.2 h)] at e
      rw [← gwIso_R_R (p1Mob (p1ttCg K1 K2 Dm (q s)) (-pt 2)), ← e, gwIso_R_pt2]
    · have h' : (q s).1 ≠ 0 := fun e => h (z1.1 e)
      obtain ⟨c1, -, -, c4⟩ := hrr _ a1r h
      obtain ⟨-, d2, -, d4⟩ := hrr _ q1r h'
      exact ⟨h', by linarith, by linarith, c4, d4⟩
    · have h' : (q s).2.1 ≠ 0 := fun e => h (z2.1 e)
      obtain ⟨c1, -, -, c4⟩ := hrr _ a2r h
      obtain ⟨-, -, d3, d4⟩ := hrr _ q2r h'
      exact ⟨h', by linarith, by linarith, c4, d4⟩
  have hs₀V : s₀ ∈ V := ⟨hs₀V₄, hs₀V₅⟩
  refine ⟨AB, K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, V, fun s => w (x s), q,
    fun s => p1ccIns hσ hs1 (T s) (P₁ s) (P₂ s), fun s hs => (hV₁U (hVV₁ hs)).1,
    { nd := H
      isOpen := hVo
      mem := hs₀V
      q_smooth := hqs.of_subset hVd hVV₁
      X_smooth := p1ccIns_smooth hσ hs1 hVd (hTs'.of_subset hVd hVU₂)
        (hP₁s.of_subset hVd inter_subset_left) (hP₂s.of_subset hVd inter_subset_right)
      q_zero := hq₀
      X_zero := ?_
      dom_zero := hDA0
      q_mem := fun s hs => (hqN s (hVV₁ hs)).1
      sol := fun s hs => hsol s (hVV₁ hs)
      mark := fun s hs => hmark s (hVV₁ hs)
      neck₁ := ?_
      neck₂ := ?_
      cz₁ := fun s hs => (hP₁ s hs.1).2.2.2.1
      cz₂ := fun s hs => (hP₂ s hs.2).2.2.2.1
      rel := hrelV }⟩
  · have hR := hrelV s₀ hs₀V
    have a1 : (a s₀).1 = 0 := by rw [ha₀]; rfl
    have a2 : (a s₀).2 = 0 := by rw [ha₀]; rfl
    refine p1cc_eq_of_Ux fun v y => ?_
    obtain ⟨v, hv3⟩ := v
    have hv3' : v < 3 := hv3
    interval_cases v
    · exact (hR.A a1 y).trans (by rw [hDA0]; exact (rA y).symm)
    · exact (hR.B a1 a2 y).trans (by rw [hB0]; exact (rG 1 (by decide) y).symm)
    · exact (hR.C a2 y).trans (by rw [hC0]; exact (rG 2 (by decide) y).symm)
  · obtain ⟨ε, h₁, hh, hP⟩ := hnf₁
    exact ⟨ε, h₁, hh, fun s hs => hP s hs.1⟩
  · obtain ⟨ε, h₁, hh, hP⟩ := hnf₂
    exact ⟨ε, h₁, hh, fun s hs => hP s hs.2⟩

end Loc

end GWMemoir
