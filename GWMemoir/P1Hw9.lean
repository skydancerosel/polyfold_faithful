import GWMemoir.P1Hw8
import GWMemoir.P1Hv2

/-!
# The lift to a twisted chart on the chain of three spheres near `a₁ ≠ 0 = a₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Lemmas 3.14–3.17.

* `p1hw_cut_far`: the twist of the chain near the slice points `e₀`, `e₁` of the first sphere does
  not depend on `a₁`;
* **`p1hw_liftC`**: the lift of a family of twisted maps near one node (`P1hwSrc`) to a twisted
  chart on the chain, near a point with `a₁ ≠ 0`, `a₂ = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The slice points -/

/-- **The twist near the slice points of the first sphere.** -/
theorem p1hw_cut_far {A : P1hdTw chain3.X} {ρ : ℝ} (hA : P1hhFlat A ρ) (hρ1 : ρ ≤ 1) {i : Fin 3}
    (hi : i ≠ 2) {a : ℂ} (ha : Real.exp (-Real.pi * glLength a) ≤ ρ) :
    ∀ᶠ y in 𝓝 (pt i : S2), p1hfC (p1hhT1 A) a y = p1hhCmp A 0 y := by
  have hn : ‖nodeU_chart (pt i : S2)‖ = 1 := by
    fin_cases i
    · exact (congrArg norm nodeU_chart_pt0).trans norm_one
    · exact (congrArg norm nodeU_chart_pt1).trans Complex.norm_I
    · exact absurd rfl hi
  filter_upwards [(p1hf_isOpen_far (‖nodeSa_c a‖ / ρ)).mem_nhds
    (Or.inr (by rw [hn]; exact (p1hf_c_div_lt ha).trans_le hρ1))] with y hy
  exact p1hfC_main hA.fst ha (hy.imp id fun h => le_of_lt h)

/-- The slice points lie below the neck. -/
lemma p1hw_low {i : Fin 3} (hi : i ≠ 2) : ∀ᶠ y in 𝓝 (pt i : S2), p1nsHt y ≤ 4 / 5 := by
  have h : p1nsHt (pt i : S2) < 4 / 5 := by
    fin_cases i
    · exact p1nsHt_pt0.trans_lt (by norm_num)
    · exact p1nsHt_pt1.trans_lt (by norm_num)
    · exact absurd rfl hi
  exact (contMDiff_p1nsHt.continuous.continuousAt.eventually (gt_mem_nhds h)).mono
    fun y hy => le_of_lt hy

/-- **The bound of the radius at the second node**: the sections of the chain with `|ξ| < r` have a
small reading at the node of the last two spheres.  It does not depend on a twist. -/
def P1hwNkB (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (r : ℝ) : Prop :=
  ∃ N₂ : Set ((p1ccE2 C) 0), IsOpen N₂ ∧
    (∀ v ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt2 C v) ζ ∧
      ∀ z, ‖ζ z‖ ≤ 1 / 4) ∧ ∀ ξ : (ntEuSc C) 0, ‖ξ‖ < r → p1ccPB h1 ξ ∈ N₂

lemma P1hwNkB.mono {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {r r' : ℝ}
    (h : P1hwNkB C h1 r) (hr : r' ≤ r) : P1hwNkB C h1 r' :=
  let ⟨N, h2, h3, h4⟩ := h; ⟨N, h2, h3, fun ξ hξ => h4 ξ (hξ.trans_le hr)⟩

/-- **The bound holds for a small radius.** -/
theorem p1hw_exists_nkB (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)
    (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) : ∃ r > 0, P1hwNkB C h1 r := by
  obtain ⟨ρ, hρ, N₁, N₂, -, hN₂, -, hadm, h⟩ := p1cc_exists_adm (C := C) hσ h1
  exact ⟨ρ, hρ, N₂, hN₂, hadm, fun ξ hξ => (h ξ hξ).2.1⟩

/-! ## 2. The lift -/

section LiftC

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hL : C.L = p1NLoc)
  (hD : P1NDense hA C.δ C.h0 C.hmono) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {A' : P1hdTw chain3.X} {ρ' : ℝ} (hA' : P1hhFlat A' ρ') (hρ1 : ρ' ≤ 1) {σ' : ℝ}
  (hσ' : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ' → Real.exp (-Real.pi * glLength a) ≤ ρ')

set_option maxHeartbeats 3200000 in
-- the domain maps, the lift and the relation are combined
include hG hs1 h1 hσ hW hρ1 hσ' in
/-- The lift to a twisted chart on the chain, before the projection. -/
theorem p1hw_liftC_core {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
    {cs ds : Q → S2 → p1Conf3} {Λs : Set Q} {b : S 0 → Q} {Ts : S 0 → P1hdTw twoSpheres} {ρ : ℝ}
    (HS : P1hwSrc U s₀ V θ a c x cs ds Λs b Ts ρ) {e f : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2) (hf2 : p1Mob f (pt 2) = pt 2)
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {a₀' : ℂ} {ξ₀' : (ntEuSc C) 0} (h₁ : a₀' ≠ 0) (hlt : ‖a₀'‖ < ntSpA1 C) (hltσ : ‖a₀'‖ < σ')
    (hcc : p1Mob e (nodeU_chart.symm (nodeSa_c a₀')) = nodeU_chart.symm (c s₀))
    (hbV : ∀ y, p1Mob (p1hfC (p1hhT1 A') a₀' y) (p1nc1V a₀' ξ₀' y) =
      p1Mob (cs (b s₀) (p1Mob e y)) (V s₀ (p1Mob e y)))
    (hbu : ∀ y, p1Mob (p1hhCmp A' 2 y) (p1nc1U ξ₀' y) =
      p1Mob (ds (b s₀) (p1Mob f y)) ((φp).symm (θ s₀ (p1Mob f y))))
    (hn : ∀ i : Fin 3, i ≠ 2 → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1hhCmp A' 0)
        (p1ccOA hσ 0 ξ₀')) (pt i)))
    {N₂ : Set ((p1ccE2 C) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt2 C x) ζ)
    (hx₀' : p1ccPB h1 ξ₀' ∈ N₂) :
    ∃ (V₄ : Set (S 0)) (P : S 0 → ℂ × P1tcW) (A₁ : S 0 → ℂ) (ξ : S 0 → (ntEuSc C) 0),
      IsOpen V₄ ∧ s₀ ∈ V₄ ∧ V₄ ⊆ U ∧ IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) V₄ P ∧
      IsScSmooth (F := ScBanach.const ℂ) V₄ A₁ ∧ IsScSmooth V₄ ξ ∧ (P s₀).1 = 0 ∧ A₁ s₀ = a₀' ∧
      ((∀ y, p1nc1V a₀' (ξ s₀) y = p1nc1V a₀' ξ₀' y) ∧ ∀ y, p1nc1U (ξ s₀) y = p1nc1U ξ₀' y) ∧
      ∀ s ∈ V₄, A₁ s ∈ p1hwL σ' ∧
        P1hwRel (Ts s) (p1hwT10 hA' (A₁ s)) (P1ncPair (V s) (fun y => (φp).symm (θ s y)) (c s))
          (P1ncPair (p1nc1V (A₁ s) (ξ s)) (p1nc1U (ξ s)) (nodeSa_c (A₁ s))) (a s) (P s).1 f
          (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) := by
  have hs₀ := HS.src.far.mem
  have hsl := HS.fm.slice (HS.b_mem s₀ hs₀)
  have hbΛ : a₀' ∈ t4kΛ := ⟨h₁, ntSpA1_half C hlt⟩
  have hbL : a₀' ∈ p1hwL σ' := ⟨hbΛ, hltσ⟩
  have ht₀ := p1hw_thin_L hσ' hbL
  -- the moved points
  have hloc : ∀ i : Fin 3, i ≠ 2 → (fun y => p1Mob (p1hfC (p1hhT1 A') a₀' y) (p1nc1V a₀' ξ₀' y))
      =ᶠ[𝓝 (pt i : S2)] p1hk1U (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1hhCmp A' 0)
        (p1ccOA hσ 0 ξ₀') := fun i hi => by
    filter_upwards [p1hw_low hi, p1hw_cut_far hA' hρ1 hi ht₀] with y hy hy'
    rw [hy', p1nc1_V_low hbΛ _ hy]
    exact congrArg (p1Mob _) (p1ccUx_OA_inl hσ ξ₀' y).symm
  have key : ∀ i : Fin 3, i ≠ 2 → ∃ (O : Set (S 0)) (w : S 0 → ℂ), IsOpen O ∧ s₀ ∈ O ∧ O ⊆ U ∧
      IsScSmooth (F := ScBanach.const ℂ) O w ∧ p1ttU (w s₀) = p1Mob e (pt i) ∧
      ∀ s ∈ O, p1Mob (cs (b s) (p1ttU (w s))) (V s (p1ttU (w s))) =
        p1Mob (p1hhCmp A' 0 (pt i)) (pt i) := fun i hi => by
    have hi2 : (pt i : S2) ≠ pt 2 := fun h => hi (pt_injective h)
    have hq2 : p1Mob e (pt i) ≠ pt 2 := fun h => hi2 (p1Mob_injective e (h.trans he2.symm))
    have hbase : p1Mob (cs (b s₀) (p1Mob e (pt i))) (V s₀ (p1Mob e (pt i))) =
        p1Mob (p1hhCmp A' 0 (pt i)) (pt i) := by
      rw [← hbV, (p1hw_cut_far hA' hρ1 hi ht₀).self_of_nhds,
        p1nc1_V_low hbΛ _ (p1hw_low hi).self_of_nhds]
      exact congrArg (p1Mob _) ((p1ccUx_OA_inl hσ ξ₀' _).symm.trans (p1nc1_OA_fix hσ ξ₀' hi))
    have hmd := (p1hk2_mdiff (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)
      (p1csA1_glueCharts C) (p1cc_s0A1 h1) (p1hhCmp_smooth A' 0) (p1ccOA hσ 0 ξ₀') hi2)
    have hinj := p1hk3_inj_comp (e := e) (P := pt i) (Q := p1Mob e (pt i))
      (U := fun y => p1Mob (cs (b s₀) y) (V s₀ y))
      (U' := fun y => p1Mob (p1hfC (p1hhT1 A') a₀' y) (p1nc1V a₀' ξ₀' y)) rfl hbV
      (hmd.congr_of_eventuallyEq (hloc i hi)) (by rw [(hloc i hi).mfderiv_eq]; exact hn i hi)
    exact p1hw_moved_src hA C.δ C.h0 C.hmono hD hG hs1 HS.fm.isOpen HS.fm.main_smooth HS.src.far
      HS.b_smooth (HS.b_mem s₀ hs₀) hsl hq2 hbase hinj
  obtain ⟨O₀, w₀, hO₀, hsO₀, hO₀U, hw₀, hb₀, hv₀⟩ := key 0 (by decide)
  obtain ⟨O₁, w₁, hO₁, hsO₁, -, hw₁, hb₁, hv₁⟩ := key 1 (by decide)
  have hU₁o := hO₀.inter hO₁
  have hU₁d := p1nsi_isScDomain hU₁o
  have hs₁ : s₀ ∈ O₀ ∩ O₁ := ⟨hsO₀, hsO₁⟩
  have hU₁ : O₀ ∩ O₁ ⊆ U := inter_subset_left.trans hO₀U
  have HS₁ := HS.mono hU₁o hs₁ hU₁
  have hsr := HS₁.src
  have hws : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) (O₀ ∩ O₁) fun s => (w₀ s, w₁ s) := by
    have e1 := p1cc_sm_comp (f := fun v : ℂ => (v, (0 : ℂ))) (by fun_prop) hU₁o
      (hw₀.of_subset hU₁d inter_subset_left)
    have e2 := p1cc_sm_comp (f := fun v : ℂ => ((0 : ℂ), v)) (by fun_prop) hU₁o
      (hw₁.of_subset hU₁d inter_subset_right)
    refine IsScSmooth.congr hU₁d (fun s _ => ?_) (e1.add hU₁d e2)
    change (w₀ s + 0, 0 + w₁ s) = _
    rw [add_zero, zero_add]
  -- the domain maps
  obtain ⟨V₂, P, c', hV₂, Hd⟩ := p1nc1_dom hU₁o hs₁ hsr.a_smooth hsr.c_smooth hws hsr.c_ne
    hsr.a_zero (fun h => by
      have h' : p1Mob e (pt 0) = p1Mob e (pt 1) := by rw [← hb₀, ← hb₁]; exact congrArg p1ttU h
      exact absurd (pt_injective (p1Mob_injective e h')) (by decide)) (e := e) (f := f)
    (nodeSa_c_ne_zero a₀') he2 hb₀.symm hb₁.symm hcc hf2 hf
  -- the parameter `a₁′`
  obtain ⟨V₃, A₁, hV₃o, hs₃, hV₃, hA₁s, hA₁0, hA₁⟩ := p1nc1_par_a hbΛ
    (p1tc1_cZ_small C h1 h₁ hlt) Hd.isOpen Hd.mem Hd.c'_smooth Hd.c'_base
  have hV₃d := p1nsi_isScDomain hV₃o
  have Hd₁ := (Hd.mono hV₃o hs₃ hV₃).congr' (c₁ := fun s => nodeSa_c (A₁ s))
    (IsScSmooth.congr hV₃d (fun s hs => (hA₁ s hs).2) (Hd.c'_smooth.of_subset hV₃d hV₃))
    fun s hs => (hA₁ s hs).2
  have HP := Hd₁.par
  have h31 : V₃ ⊆ O₀ ∩ O₁ := hV₃.trans hV₂
  -- the target maps
  obtain ⟨Λt, hbt, hΛt, HF'⟩ := p1hw_fm_cut hA' hσ' hbL
  set q₀ : ℂ × P1ncW := p1hwPk (P s₀) (c s₀) (nodeSa_c (A₁ s₀)) with hq₀
  have hDA₀ : ∀ y, p1Mob (p1ncCA q₀) y = p1Mob e y := Hd₁.DA_base
  have hDC₀ : ∀ y, p1Mob (p1hwCC q₀) y = p1Mob f y := Hd₁.DC_base
  have hΛp : IsOpen (Λs ×ˢ Λt) := HS.fm.isOpen.prod HF'.isOpen
  obtain ⟨g, Λ', hκ', HG⟩ := p1hw_targets (Q := Q × ℂ)
    ((HS.fm.comp (R := Q × ℂ) (φ := Prod.fst) contDiff_fst).mono hΛp fun q hq => hq.1)
    ((HF'.comp (R := Q × ℂ) (φ := Prod.snd) contDiff_snd).mono hΛp fun q hq => hq.2)
    (q₀ := q₀) (HP.P_mem s₀ HP.mem) (κ₀ := (b s₀, A₁ s₀))
    ⟨HS.b_mem s₀ hs₀, by rw [hA₁0]; exact hbt⟩ ((hDA₀ _).trans he2) ((hDC₀ _).trans hf2)
  set κf : S 0 → (ℂ × P1ncW) × (Q × ℂ) := fun s =>
    (p1hwPk (P s) (c s) (nodeSa_c (A₁ s)), (b s, A₁ s)) with hκf
  have hκfs : IsScSmooth (F := ScBanach.const ((ℂ × P1ncW) × (Q × ℂ))) V₃ κf :=
    HP.P_smooth.scPair hV₃d ((HS₁.b_smooth.of_subset hV₃d h31).scPair hV₃d hA₁s)
  have hκc : ContinuousOn κf V₃ := (hκfs 0).continuousOn_base
  have hA₁c : ContinuousOn A₁ V₃ := (hA₁s 0).continuousOn_base
  set V₃' : Set (S 0) := (V₃ ∩ κf ⁻¹' Λ') ∩ (V₃ ∩ A₁ ⁻¹' Λt) with hV₃'
  have hV₃'o : IsOpen V₃' := (hκc.isOpen_inter_preimage hV₃o HG.isOpen).inter
    (hA₁c.isOpen_inter_preimage hV₃o HF'.isOpen)
  have hs₃' : s₀ ∈ V₃' := ⟨⟨hs₃, hκ'⟩, hs₃, by change A₁ s₀ ∈ Λt; rw [hA₁0]; exact hbt⟩
  have h33 : V₃' ⊆ V₃ := fun s hs => hs.1.1
  have Hd₂ := Hd₁.mono hV₃'o hs₃' h33
  have hV₃'d := p1nsi_isScDomain hV₃'o
  have HS₂ := HS₁.mono hV₃'o hs₃' (h33.trans h31)
  have hGA : ∀ s y v v', v' = p1hwG (fun (q : (ℂ × P1ncW) × (Q × ℂ)) y => cs q.2.1 y)
      (fun q y => p1hfC (p1hhT1 A') q.2.2 y)
      (fun q => p1ncCA q.1) (κf s) y v ↔ p1Mob (p1hfC (p1hhT1 A') (A₁ s) y) v' =
        p1Mob (cs (b s) (p1Mob (p1ncDA (P s) (c s) (nodeSa_c (A₁ s))) y)) v :=
    fun s y v v' => p1hwG_iff
  have hGC' : ∀ s y v v', v' = p1hwG (fun (q : (ℂ × P1ncW) × (Q × ℂ)) y => ds q.2.1 y)
      (fun _ y => p1hhCmp A' 2 y)
      (fun q => p1hwCC q.1) (κf s) y v ↔ p1Mob (p1hhCmp A' 2 y) v' =
        p1Mob (ds (b s) (p1tcC (P s) y)) v := fun s y v v' => p1hwG_iff
  have hfix : ∀ s ∈ V₃', ∀ i : Fin 3, i ≠ 2 → ∀ v, v = p1Mob (p1ncDA (P s) (c s)
      (nodeSa_c (A₁ s))) (pt i) → p1Mob (cs (b s) v) (V s v) = p1Mob (p1hhCmp A' 0 (pt i)) (pt i) →
      p1Mob (p1hfC (p1hhT1 A') (A₁ s) (pt i)) (pt i) = p1Mob (cs (b s) (p1Mob (p1ncDA (P s) (c s)
        (nodeSa_c (A₁ s))) (pt i))) (V s (p1Mob (p1ncDA (P s) (c s) (nodeSa_c (A₁ s))) (pt i))) :=
      fun s hs i hi v hv h => by
    rw [← hv, h, (p1hw_cut_far hA' hρ1 hi (p1hw_thin_L hσ' (hΛt hs.2.2))).self_of_nhds]
  have hbV' : ∀ y, p1Mob (p1hfC (p1hhT1 A') (A₁ s₀) y) (p1nc1V (A₁ s₀) ξ₀' y) =
      p1Mob (cs (b s₀) (p1Mob e y)) (V s₀ (p1Mob e y)) := by rw [hA₁0]; exact hbV
  have hx₀V := fun y => (hGA s₀ y (V s₀ (p1Mob (p1ncCA q₀) y)) (p1nc1V (A₁ s₀) ξ₀' y)).2
    ((hbV' y).trans (by rw [← hDA₀ y]; rfl))
  have hx₀u := fun y => (hGC' s₀ y _ _).2 ((hbu y).trans (by rw [← hDC₀ y]; rfl))
  -- the lift
  obtain ⟨V₄, hV₄o, hs₄, hV₄, ξ, hξ, -, Hξ⟩ := p1he_toC hA hG hs1 HG h1 hσ hD hW HS₂.src Hd₂.par
    (hA₁s.of_subset hV₃'d h33) (fun s hs => (hA₁ s (h33 hs)).1) (fun s hs => rfl)
    (l := κf) (hκfs.of_subset hV₃'d h33) (fun s hs => hs.1.2)
    (fun s hs => ((hGA s _ _ _).2 (hfix s hs 0 (by decide) _ (Hd₂.A0 s hs).symm
      (hv₀ s (h31 (h33 hs)).1))).symm)
    (fun s hs => ((hGA s _ _ _).2 (hfix s hs 1 (by decide) _ (Hd₂.A1 s hs).symm
      (hv₁ s (h31 (h33 hs)).2))).symm) hN₂o hadm₂ hx₀'
    hx₀V hx₀u
  have hV₄d := p1nsi_isScDomain hV₄o
  have Hd₃ := Hd₂.mono hV₄o hs₄ hV₄
  have HS₃ := HS₂.mono hV₄o hs₄ hV₄
  -- the relation of the twisted maps
  obtain ⟨V₅, hV₅o, hs₅, hV₅, HR⟩ := p1hw_ncRel Hd₃
    ((HS₃.src.a_smooth 0).continuousOn_base) (HS.flat s₀ hs₀).pos hA'.pos
  have hV₅d := p1nsi_isScDomain hV₅o
  have h54 : V₅ ⊆ V₃ := hV₅.trans (hV₄.trans h33)
  refine ⟨V₅, P, A₁, ξ, hV₅o, hs₅, h54.trans (h31.trans hU₁), Hd₁.P_smooth.of_subset hV₅d h54,
    hA₁s.of_subset hV₅d h54, hξ.of_subset hV₅d hV₅, Hd₁.P_zero, hA₁0, ?_, fun s hs => ?_⟩
  · obtain ⟨r1, r2⟩ := (Hξ s₀ hs₄).2.zero HS.src.a_zero
    rw [← hA₁0]
    exact ⟨fun y => (r1 y).trans (hx₀V y).symm, fun y => (r2 y).trans (hx₀u y).symm⟩
  have hs4 := hV₅ hs
  have hL := hΛt (hV₄ hs4).2.2
  have ht := p1hw_thin_L hσ' hL
  obtain ⟨k2, k3⟩ := Hξ s hs4
  refine ⟨hL, ?_⟩
  exact HR s hs (Pa := (ℂ × P1ncW) × (Q × ℂ)) (κ := κf s) (cs := fun q y => cs q.2.1 y)
    (ds := fun q y => ds q.2.1 y) (ct := fun q y => p1hfC (p1hhT1 A') q.2.2 y)
    (dt := fun _ y => p1hhCmp A' 2 y) (DA := fun q => p1ncCA q.1)
    (DC := fun q => p1hwCC q.1) (T' := p1hwT10 hA' (A₁ s)) (HS₃.flat s hs4)
    (by rw [p1hwT10_eq hA' ht]; exact p1hh_flat10 hA' ht (p1hw_c_le hρ1 ht))
    (HS₃.main s hs4) (HS₃.ghost s hs4)
    (fun y => by rw [p1hwT10_eq hA' ht, p1nc1Sc_a]; rfl)
    (fun y => by rw [p1hwT10_eq hA' ht]; rfl) rfl rfl k2 k3

/-- **A lift with values in a twisted chart on the chain** near a point with `a₁ ≠ 0`, `a₂ = 0`. -/
structure P1hwLiftC (r' σ' : ℝ) {S : ScBanach} (U : Set (S 0)) (s₀ : S 0)
    (Ts : S 0 → P1hdTw twoSpheres) (W : S 0 → twoSpheres.S → S2) (a : S 0 → ℂ) (f : p1Conf3)
    (q₀' : (parDom (ℂ × ℂ) (ntEuSc C)) 0) (Y : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0)
    (DB DC : S 0 → p1Conf3) : Prop where
  isOpen : IsOpen U
  mem : s₀ ∈ U
  smooth : IsScSmooth (F := parDom (ℂ × ℂ) (ntEuSc C)) U Y
  base : Y s₀ = q₀'
  mem_O : ∀ s ∈ U, Y s ∈ p1cuO C isCutoff_stdCutoff r' ∩ {q | ‖q.1‖ < σ'}
  fst_ne : ∀ s ∈ U, (Y s).1.1 ≠ 0
  rel : ∀ s ∈ U, P1hwRel (Ts s) (p1hwT10 hA' (Y s).1.1) (W s)
    (P1ncPair (p1nc1V (Y s).1.1 (Y s).2) (p1nc1U (Y s).2) (nodeSa_c (Y s).1.1)) (a s) (Y s).1.2 f
    (DB s) (DC s)

set_option maxHeartbeats 1600000 in
-- the lift is combined with the projection
include hG hs1 h1 hσ hL hW hρ1 hσ' in
/-- **The lift to a twisted chart on the chain**, near a point with `a₁ ≠ 0`, `a₂ = 0`. -/
theorem p1hw_liftC {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
    {cs ds : Q → S2 → p1Conf3} {Λs : Set Q} {b : S 0 → Q} {Ts : S 0 → P1hdTw twoSpheres} {ρ : ℝ}
    (HS : P1hwSrc U s₀ V θ a c x cs ds Λs b Ts ρ) {e f : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2) (hf2 : p1Mob f (pt 2) = pt 2)
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {r' : ℝ} {q₀' : (parDom (ℂ × ℂ) (ntEuSc C)) 0}
    (hq₀' : q₀' ∈ p1cuO C isCutoff_stdCutoff r' ∩ {q | ‖q.1‖ < σ'})
    (h₁ : q₀'.1.1 ≠ 0) (h₂ : q₀'.1.2 = 0)
    (hcc : p1Mob e (nodeU_chart.symm (nodeSa_c q₀'.1.1)) = nodeU_chart.symm (c s₀))
    (hbV : ∀ y, p1Mob (p1hfC (p1hhT1 A') q₀'.1.1 y) (p1nc1V q₀'.1.1 q₀'.2 y) =
      p1Mob (cs (b s₀) (p1Mob e y)) (V s₀ (p1Mob e y)))
    (hbu : ∀ y, p1Mob (p1hhCmp A' 2 y) (p1nc1U q₀'.2 y) =
      p1Mob (ds (b s₀) (p1Mob f y)) ((φp).symm (θ s₀ (p1Mob f y))))
    (hn : ∀ i : Fin 3, i ≠ 2 → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1hhCmp A' 0)
        (p1ccOA hσ 0 q₀'.2)) (pt i)))
    {N₂ : Set ((p1ccE2 C) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt2 C x) ζ)
    (hx₀' : p1ccPB h1 q₀'.2 ∈ N₂) :
    ∃ (V₁ : Set (S 0)) (Y : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0) (DB DC : S 0 → p1Conf3),
      V₁ ⊆ U ∧ P1hwLiftC hA' r' σ' V₁ s₀ Ts
        (fun s => P1ncPair (V s) (fun y => (φp).symm (θ s y)) (c s)) a f q₀' Y DB DC := by
  obtain ⟨m1, m2, m3, m4⟩ := (p1cuO_mem_iff C isCutoff_stdCutoff).1 hq₀'.1
  have hbA : ‖q₀'.1.1‖ < ntSpA1 C := lt_of_le_of_lt (norm_fst_le q₀'.1) m1
  obtain ⟨V₄, P, A₁, ξ, hV₄o, hs₄, hV₄, hP4, hA₁s, hξ, hP0, hA₁0, ⟨hb1, hb2⟩, Hξ⟩ :=
    p1hw_liftC_core hA hG hs1 h1 hσ hD hW hA' hρ1 hσ' HS he2 hf2 hf h₁ hbA
      ((norm_fst_le q₀'.1).trans_lt hq₀'.2) hcc hbV hbu hn hN₂o hadm₂ hx₀'
  have hV₄d := p1nsi_isScDomain hV₄o
  -- the projection
  have hqs : IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) V₄
      fun s => ((A₁ s, ((P s).1, ((0 : ℂ), (0 : ℂ)))) : ℂ × p1ccPar) := by
    have e1 := p1cc_sm_comp (f := fun v : ℂ => ((v, ((0 : ℂ), ((0 : ℂ), (0 : ℂ)))) : ℂ × p1ccPar))
      (by fun_prop) hV₄o hA₁s
    have e2 := p1cc_sm_comp (f := fun v : ℂ × P1tcW =>
      (((0 : ℂ), (v.1, ((0 : ℂ), (0 : ℂ)))) : ℂ × p1ccPar)) (by fun_prop) hV₄o hP4
    refine IsScSmooth.congr hV₄d (fun s _ => ?_) (e1.add hV₄d e2)
    change ((A₁ s + 0, (0 + (P s).1, ((0 : ℂ) + 0, (0 : ℂ) + 0))) : ℂ × p1ccPar) = _
    simp
  have hqc : ContinuousOn (fun s => ‖(A₁ s, (P s).1)‖) V₄ :=
    ((hA₁s 0).continuousOn_base.prodMk (hP4 0).continuousOn_base.fst).norm
  set V₅ : Set (S 0) := V₄ ∩ (fun s => ‖(A₁ s, (P s).1)‖) ⁻¹' Iio (ntSpA1 C) with hV₅
  have hV₅o : IsOpen V₅ := hqc.isOpen_inter_preimage hV₄o isOpen_Iio
  have hV₅d := p1nsi_isScDomain hV₅o
  have hq1 : (A₁ s₀, (P s₀).1) = q₀'.1 := Prod.ext hA₁0 (hP0.trans h₂.symm)
  have hs₅ : s₀ ∈ V₅ := ⟨hs₄, by change ‖_‖ < _; rw [hq1]; exact m1⟩
  set Y : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0 := fun s =>
    p1ccPrj C isCutoff_stdCutoff (A₁ s, ((P s).1, ((0 : ℂ), (0 : ℂ)))) (ξ s) with hY
  have hYs : IsScSmooth (F := parDom (ℂ × ℂ) (ntEuSc C)) V₅ Y :=
    p1ccPrj_smooth C isCutoff_stdCutoff hV₅o (hqs.of_subset hV₅d inter_subset_left)
      (hξ.of_subset hV₅d inter_subset_left) fun s hs => hs.2
  have hY0 : Y s₀ = q₀' := by
    refine Prod.ext hq1 ?_
    have hξ0 : P1ncPair (p1nc1V q₀'.1.1 (ξ s₀)) (p1nc1U (ξ s₀)) (nodeSa_c q₀'.1.1) =
        P1ncPair (p1nc1V q₀'.1.1 q₀'.2) (p1nc1U q₀'.2) (nodeSa_c q₀'.1.1) := by
      rw [funext hb1, funext hb2]
    rw [p1nc1_pair_eq, p1nc1_pair_eq] at hξ0
    have hQ2 : (Y s₀).2 = ntProj C isCutoff_stdCutoff (p1ccrPar q₀'.1) (ξ s₀) := by
      change ntProj C isCutoff_stdCutoff (p1ccrPar (A₁ s₀, (P s₀).1)) (ξ s₀) = _
      rw [hq1]
    rw [hQ2]
    refine p1ci_inj10 C h1 hL isCutoff_stdCutoff p1Std (a := q₀'.1) m1
      (congrArg (fun L => L (ξ s₀)) (ntProj_idem C isCutoff_stdCutoff (p1ci_norm_par C m1))) m2 h₁
      (funext fun t => ?_)
    change p1Mob p1Std (p1cgGl10 (ntExp ntCentre3 C.L _) _ _ t) =
      p1Mob p1Std (p1cgGl10 (ntExp ntCentre3 C.L _) _ _ t)
    rw [hL, p1ij_gl10_proj C h1 isCutoff_stdCutoff (a := q₀'.1) m1 h₁ (ξ s₀) h₂ t]
    exact congrArg (p1Mob p1Std) (congrFun hξ0 t)
  have hYc : ContinuousOn Y V₅ := (hYs 0).continuousOn_base
  set V₆ : Set (S 0) := V₅ ∩ Y ⁻¹' ({q | ‖q.2‖ < r' ∧ ‖q.1‖ < p1cuRho C} ∩ {q | ‖q.1‖ < σ'})
    with hV₆
  have hV₆o : IsOpen V₆ := hYc.isOpen_inter_preimage hV₅o
    (((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const)).inter
        (isOpen_lt continuous_fst.norm continuous_const))
  have hs₆ : s₀ ∈ V₆ := ⟨hs₅, by change (_ ∧ _) ∧ _; rw [hY0]; exact ⟨⟨m3, m4⟩, hq₀'.2⟩⟩
  have h64 : V₆ ⊆ V₄ := fun s hs => hs.1.1
  refine ⟨V₆, Y, fun s => p1ttCf p1tcK1 p1tcK2 p1tcDp (P s),
    fun s => p1ttCg p1tcK1 p1tcK2 p1tcDm (P s), h64.trans hV₄, ?_⟩
  exact
    { isOpen := hV₆o
      mem := hs₆
      smooth := hYs.of_subset (p1nsi_isScDomain hV₆o) inter_subset_left
      base := hY0
      mem_O := fun s hs => ⟨(p1cuO_mem_iff C isCutoff_stdCutoff).2 ⟨hs.1.2,
        congrArg (fun L => L (ξ s)) (ntProj_idem C isCutoff_stdCutoff (p1ci_norm_par C hs.1.2)),
        hs.2.1⟩, hs.2.2⟩
      fst_ne := fun s hs => (Hξ s (h64 hs)).1.1.1
      rel := fun s hs => by
        have hne := (Hξ s (h64 hs)).1.1.1
        refine (Hξ s (h64 hs)).2.congr (fun h => ?_) fun h y => ?_
        · change P1ncPair (p1nc1V (A₁ s) (Y s).2) (p1nc1U (Y s).2) (nodeSa_c (A₁ s)) = _
          rw [p1nc1_pair_eq, p1nc1_pair_eq]
          exact funext fun t => p1ij_gl10_proj C h1 isCutoff_stdCutoff (a := (A₁ s, (P s).1))
            hs.1.2 hne (ξ s) h t
        · change p1NGl _ _ (P1ncPair (p1nc1V (A₁ s) (Y s).2) (p1nc1U (Y s).2)
            (nodeSa_c (A₁ s))) y = _
          rw [p1nc1_pair_eq, p1nc1_pair_eq]
          exact p1ij_gl11_proj C h1 isCutoff_stdCutoff (a := (A₁ s, (P s).1)) hs.1.2
            hne (ξ s) h y }

end LiftC

end GWMemoir
