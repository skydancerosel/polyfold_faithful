import GWMemoir.P1GlGl57
import GWMemoir.P1Hu7
import GWMemoir.P1Hh6

/-!
# The charts on the chain at glued points, without twist

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), for genus `0`, three marked points and `Q = S²`.

* `p1hv6_inv`: the local inverse of `GWMemoir.P1GlGl57` for one chart `C` on the chain
  `A – B – C`, any labels, any centre `κ` and any radius `r`;
* **`p1hv6_mc0`**: the chart without twist near a point with `a₁, a₂ ≠ 0`, read in the maps
  (`P1huMC`), on the set of parameters of a twisted chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Inv

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)
  (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos
set_option quotPrecheck false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

set_option maxHeartbeats 4000000 in
-- the proof assembles many families with large implicit arguments
include hAs h1 hL in
/-- **The local inverse of a chart on the chain into the model at a smooth centre.** -/
theorem p1hv6_inv (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (hat : P1g26Atlas uC As) {r : ℝ} {x₀ : DC 0} (hx₀ : x₀ ∈ p1cuO C isCutoff_stdCutoff r)
    (ha : x₀.1 ∈ t4kΛ ×ˢ t4kΛ)
    (hR0 : P1g52Rad C (pt 0) r) (hR1 : P1g52Rad C (pt 1) r)
    (hh₀ : ∀ y, p1g49Tx C τ κ x₀ y ∈ ncM_hemi (uC y)) {v₀ : (CC).W 0}
    (hc₀ : IsContSection (X := sphere3) uC (p1g6Eta uC (p1g49Tx C τ κ x₀)))
    (hr₀ : IsRep (p1g6Eta uC (p1g49Tx C τ κ x₀)) v₀.1) :
    ∃ (O' : Set ((CC).W 0)) (F : (CC).W 0 → DC 0),
      IsOpen O' ∧ v₀ ∈ O' ∧ IsScSmooth (E := (CC).W) (F := DC) O' F ∧ F v₀ = x₀ ∧
      ∃ _ : ∀ v ∈ O', F v ∈ p1cuO C isCutoff_stdCutoff r,
        ∀ v ∈ O', (F v).1 ∈ t4kΛ ×ˢ t4kΛ ∧ ∀ y,
          p1g49Tx C τ κ (F v) y = ncM_localAddition.ex ⟨uC y, p1g20Sec CC v y⟩ := by
  have hβ : IsCutoff stdCutoff := isCutoff_stdCutoff
  obtain ⟨e, he⟩ := id hσ
  have hΛ₁ : x₀.1.1 ∈ t4kΛ := ha.1
  have hΛ₂ : x₀.1.2 ∈ t4kΛ := ha.2
  have hmem₀ := (p1cuO_mem_iff C hβ).1 hx₀
  have ha₀n : ‖x₀.1‖ < ntSpA1 C := hmem₀.1
  have ha₁n : ‖x₀.1.1‖ < glSmall (2 * ntSpSig C + 6) :=
    lt_of_le_of_lt (norm_fst_le x₀.1) ha₀n
  have ha₂n : ‖x₀.1.2‖ < glSmall (2 * ntSpSig C + 6) :=
    lt_of_le_of_lt (norm_snd_le x₀.1) ha₀n
  -- the section at `v₀`
  have hsec₀ : p1g20Sec CC v₀ = p1g6Eta uC (p1g49Tx C τ κ x₀) := p1g20Sec_eq hc₀ hr₀
  have hex₀ : ∀ y, ncM_localAddition.ex ⟨uC y, p1g20Sec CC v₀ y⟩ = p1g49Tx C τ κ x₀ y :=
    fun y => by rw [hsec₀]; exact p1g6_ex_eta hh₀ y
  -- the two discs and base points
  set y₀ := p1csThi τ x₀.1.1 x₀.1.2 (pt 0) with hy₀
  set y₁ := p1csThi τ x₀.1.1 x₀.1.2 (pt 1) with hy₁
  obtain ⟨i₀, hys0, hcore0, hsrcU0, hpos0⟩ := p1g44_disc δs h0s hmonos hu hDu hat y₀
  obtain ⟨i₁, hys1, hcore1, hsrcU1, hpos1⟩ := p1g44_disc δs h0s hmonos hu hDu hat y₁
  obtain ⟨hok0, hinj0, hτ0⟩ := p1g53_base C τ κ hL he (x := x₀) ha 0 hR0 hmem₀.2.2.1
    (Cs := CC) i₀ hh₀ hc₀ hr₀ hys0 hcore0 (hsrcU0 _ hcore0) hpos0
  obtain ⟨hok1, hinj1, hτ1⟩ := p1g53_base C τ κ hL he (x := x₀) ha 1 hR1 hmem₀.2.2.1
    (Cs := CC) i₁ hh₀ hc₀ hr₀ hys1 hcore1 (hsrcU1 _ hcore1) hpos1
  have hMsrc : ∀ (i : Fin (CC).A.nd) (l : Fin 2),
      p1csThi τ x₀.1.1 x₀.1.2 (pt l.castSucc) ∈
        (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).source →
      p1g24Ok i v₀ (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)
        (p1csThi τ x₀.1.1 x₀.1.2 (pt l.castSucc))) →
      p1Mob κ (pt l.castSucc) ∈ (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source := by
    intro i l hys hok
    have h2 := (p1g26_P_mem_iff (C := CC) i hh₀ hc₀ hr₀ hok.2.1).1 hok.2.2
    rwa [(extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).left_inv hys,
      p1g53_Tx_Ys C τ κ hL he ha l] at h2
  have hM0 : p1Mob κ (pt 0) ∈ (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i₀))).source :=
    hMsrc i₀ 0 hys0 hok0
  have hM1 : p1Mob κ (pt 1) ∈ (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i₁))).source :=
    hMsrc i₁ 1 hys1 hok1
  -- the parameters
  obtain ⟨O, α, hO, hv₀O, hαv₀, hsolα, hsm⟩ :=
    p1g54_exists_aOf (Cs := CC) i₀ i₁ τ hΛ₁ hΛ₂ hys0 hys1 hok0 hinj0 hτ0 hok1 hinj1 hτ1
  have hαv₀' : α v₀ = x₀.1 := hαv₀
  -- the families
  obtain ⟨B₁, hB₁o, ha₁B, hB₁p, Γ₁, hΓ₁f, hΓ₁r⟩ := p1cg_exists_neckFam1
    (p1csA1_isStdNeck C) (p1ciA1_s0 h1) (p1csA1_glueCharts C) C.δ C.h0
    C.hmono C.hδ0 (Bs := p1nsCst E2 As) δs h0s hmonos (ntSpSig_one C)
    (p1cfb_far1 C) (p1cfb_far_le C) (contMDiff_p1nsCut _ _) p1nfi_th0 p1nfi_th1 hΛ₁ ha₁n
  have hΓ₁ : P1nfiNeckRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As B₁ Γ₁ := hΓ₁r
  have h1₂ : ∀ j, (p1csA2 C).s0 j = 1 := fun j => by
    fin_cases j
    · exact h1 _
    · exact h1 _
  obtain ⟨B₂, hB₂o, ha₂B, hB₂p, Γ₂, hΓ₂f, hΓ₂r⟩ := p1cg_exists_neckFam2
    (p1csA2_isStdNeck C) h1₂ (p1csA2_glueCharts C) C.δ C.h0 C.hmono C.hδ0
    (Bs := p1nsCst E2 As) δs h0s hmonos (ntSpSig_one C) (p1cfb_far2 C)
    (p1cfb_far_le C) hΛ₂ ha₂n
  have hΓ₂ : P1ciNeckRep2 C As B₂ Γ₂ := hΓ₂r
  obtain ⟨BS, hBSo, ha₁S, -, Sw, hSwf, hSwr⟩ :=
    p1cs_exists_sFam (p1nsCst E2 As) δs h0s hmonos hΛ₁
  have hSr : P1cfiSRep δs h0s hmonos Sw BS := hSwr
  obtain ⟨Bu, hBuo, ha₀Bu, -, U, hUf, hUr⟩ := p1g55_exists_xiFam hu As hDu δs h0s hmonos τ hΛ₁ hΛ₂
  have hUr' : P1g56XiRep δs h0s hmonos hDu τ U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- `α` near `v₀`
  have hαc : ContinuousOn α O := (hsm 0).continuousOn_base
  have hαat : ContinuousAt α v₀ := hαc.continuousAt (hO.mem_nhds hv₀O)
  have hαΛ : ∀ᶠ v in 𝓝 v₀, α v ∈ p1cvΛ :=
    Filter.mem_of_superset (hO.mem_nhds hv₀O) fun v hv => ⟨(hsolα v hv).1, (hsolα v hv).2.1⟩
  -- the margin
  have hTG : ∀ y, p1g55Tg τ κ uC x₀.1.1 x₀.1.2 (p1g20Sec CC v₀) y =
      p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C x₀.2)) stdCutoff x₀.1.1 x₀.1.2
        ((p1tsS x₀.1.1).symm y) := by
    intro y
    rw [p1g55Tg]
    refine (congrArg (p1MobInv κ) (hex₀ (p1csThi τ x₀.1.1 x₀.1.2 y))).trans ?_
    rw [p1g51_Tx_eq C τ κ hL ha, p1g53_Th_thi]
    change p1MobInv κ (p1Mob κ _) = _
    rw [p1MobInv_p1Mob]
  have hpos : ∀ y, 0 < p1g56Mg δs h0s hmonos hu hDu τ κ α v₀ y := fun y => by
    unfold p1g56Mg
    rw [hαv₀', hTG y, hL]
    exact p1cg11_margin_pos isCutoff_stdCutoff hΛ₁ hΛ₂ _ y
  obtain ⟨m, hm, N, hNo, hv₀N, hNm⟩ := p1g56_margin δs h0s hmonos hu hDu τ κ hαat hαΛ hpos
  -- the two points `Θ_C⁻¹ eⱼ` near `v₀`
  have hg0 := p1g57_continuousAt_thi τ hαat hαΛ (pt 0)
  have hg1 := p1g57_continuousAt_thi τ hαat hαΛ (pt 1)
  have hgv0 : p1csThi τ (α v₀).1 (α v₀).2 (pt 0) = y₀ := by rw [hαv₀']
  have hgv1 : p1csThi τ (α v₀).1 (α v₀).2 (pt 1) = y₁ := by rw [hαv₀']
  have hexs0 : ncM_localAddition.ex ⟨uC (p1csThi τ (α v₀).1 (α v₀).2 (pt 0)),
      p1g20Sec CC v₀ (p1csThi τ (α v₀).1 (α v₀).2 (pt 0))⟩ ∈
        (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i₀))).source := by
    have e := (hex₀ y₀).trans (p1g53_Tx_Ys C τ κ hL he ha 0)
    rw [hgv0]
    exact (congrArg (fun w : S2 => w ∈
      (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i₀))).source) e).mpr hM0
  have hexs1 : ncM_localAddition.ex ⟨uC (p1csThi τ (α v₀).1 (α v₀).2 (pt 1)),
      p1g20Sec CC v₀ (p1csThi τ (α v₀).1 (α v₀).2 (pt 1))⟩ ∈
        (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i₁))).source := by
    have e := (hex₀ y₁).trans (p1g53_Tx_Ys C τ κ hL he ha 1)
    rw [hgv1]
    exact (congrArg (fun w : S2 => w ∈
      (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i₁))).source) e).mpr hM1
  have hev0 := p1g44_ev δs h0s hmonos hu hDu (i := i₀) hg0 (by rw [hgv0]; exact hys0)
    (by rw [hgv0]; exact hcore0) hexs0
  have hev1 := p1g44_ev δs h0s hmonos hu hDu (i := i₁) hg1 (by rw [hgv1]; exact hys1)
    (by rw [hgv1]; exact hcore1) hexs1
  obtain ⟨N₂, hN₂s, hN₂o, hv₀N₂⟩ := _root_.mem_nhds_iff.1 (hev0.and hev1)
  have hT0of : ∀ v ∈ O, v ∈ N₂ → ncM_localAddition.ex ⟨uC (p1csThi τ (α v).1 (α v).2 (pt 0)),
      p1g20Sec CC v (p1csThi τ (α v).1 (α v).2 (pt 0))⟩ = p1Mob κ (pt 0) := by
    intro v hv hv2
    obtain ⟨⟨h1v, h2v⟩, -⟩ := hN₂s hv2
    obtain ⟨-, -, hysv, hWv, -, -⟩ := hsolα v hv
    exact p1g44_ex_of_W δs h0s hmonos hu hDu hsrcU0 hysv h1v h2v hM0 hWv
  have hT1of : ∀ v ∈ O, v ∈ N₂ → ncM_localAddition.ex ⟨uC (p1csThi τ (α v).1 (α v).2 (pt 1)),
      p1g20Sec CC v (p1csThi τ (α v).1 (α v).2 (pt 1))⟩ = p1Mob κ (pt 1) := by
    intro v hv hv2
    obtain ⟨-, ⟨h1v, h2v⟩⟩ := hN₂s hv2
    obtain ⟨-, -, -, -, hysv, hWv⟩ := hsolα v hv
    exact p1g44_ex_of_W δs h0s hmonos hu hDu hsrcU1 hysv h1v h2v hM1 hWv
  -- the bump
  set u₀ : (ℂ × ℂ) × (E2 × E2 × E2) := (x₀.1, 0) with hu₀
  have hu₀L : u₀ ∈ p1g55LamU := ⟨hΛ₁, hΛ₂⟩
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 isOpen_p1g55LamU u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) ⊆ p1g55LamU := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  -- the open set `O₁`
  set P : Set (ℂ × ℂ) := ((B₁ ∩ BS) ×ˢ B₂ ∩ Bu) ∩ Metric.ball 0 (p1cuRho C) with hP
  have hPo : IsOpen P :=
    (((hB₁o.inter hBSo).prod hB₂o).inter hBuo).inter Metric.isOpen_ball
  set O₁ : Set ((CC).W 0) :=
    ((O ∩ (fun v => ((α v, 0) : (ℂ × ℂ) × (E2 × E2 × E2))) ⁻¹'
      (P ×ˢ univ ∩ Metric.ball u₀ (ε / 4))) ∩ N) ∩ N₂ with hO₁
  have hpc : ContinuousOn (fun v : (CC).W 0 => ((α v, 0) : (ℂ × ℂ) × (E2 × E2 × E2))) O :=
    hαc.prodMk continuousOn_const
  have hO₁o : IsOpen O₁ :=
    ((hpc.isOpen_inter_preimage hO ((hPo.prod isOpen_univ).inter Metric.isOpen_ball)).inter
      hNo).inter hN₂o
  have hO₁O : O₁ ⊆ O := fun v hv => hv.1.1.1
  have hαP : ∀ v ∈ O₁, α v ∈ P := fun v hv => hv.1.1.2.1.1
  have hαB₁ : MapsTo (fun v => (α v).1) O₁ B₁ := fun v hv => (hαP v hv).1.1.1.1
  have hαBS : MapsTo (fun v => (α v).1) O₁ BS := fun v hv => (hαP v hv).1.1.1.2
  have hαB₂ : MapsTo (fun v => (α v).2) O₁ B₂ := fun v hv => (hαP v hv).1.1.2
  have hαBu : MapsTo α O₁ Bu := fun v hv => (hαP v hv).1.2
  have hρ1 : ∀ v ∈ O₁, (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) (α v, 0) = 1 := fun v hv =>
    φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hv.1.1.2.2)
  have hαsm : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O₁ α :=
    hsm.of_subset (p1nfi_isScDomain hO₁o) hO₁O
  have hαn : ∀ v ∈ O₁, ‖α v‖ < ntSpA1 C := fun v hv => by
    rw [Prod.norm_def]
    exact max_lt (hB₁p _ (hαB₁ hv)).2 (hB₂p _ (hαB₂ hv)).2
  set gF := p1g55Coef τ κ hu As hρb hρs hm (p1g55Fv τ κ uC) fun _ => p1g55Fv_smooth hu
  set gZ := p1g55Coef τ κ hu As hρb hρs hm (p1g55Zv τ κ uC) fun _ => p1g55Zv_smooth hu
  set gW := p1g55Coef τ κ hu As hρb hρs hm (p1g55Wv τ κ uC) fun _ => p1g55Wv_smooth hu
  set F := p1g56Fm C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW U Γ₁ Γ₂ Sw α with hFdef
  have hFsm : IsScSmooth O₁ F :=
    isScSmooth_p1g56Fm C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW U Γ₁ Γ₂ Sw hO₁o hαsm
      hBuo hαBu (fun n => (hUf n).mono subset_rfl) hB₁o hαB₁ hΓ₁ hΓ₁f hB₂o hαB₂ hΓ₂ hΓ₂f hBSo
      hαBS hSwf
  -- the facts at a point of `O₁`
  have hpt : ∀ v ∈ O₁, _ := fun v hv =>
    p1g56_pt C hσ h1 hAs δs h0s hmonos GB hu hDu τ κ hρb hρs hm U Γ₁ Γ₂ Sw hΓ₁ hΓ₂ hSr hUr'
      (α := α) (v := v) rfl ⟨(hsolα v (hO₁O hv)).1, (hsolα v (hO₁O hv)).2.1⟩ (hαB₁ hv)
      (hαB₂ hv) (hαBS hv) (hαBu hv) (hρ1 v hv) (hNm v hv.1.2) (hT0of v (hO₁O hv) hv.2)
      (hT1of v (hO₁O hv) hv.2)
  have hproj : ∀ v ∈ O₁, ntProj C hβ (p1ccrPar (α v)) (F v).2 = (F v).2 := by
    intro v hv
    obtain ⟨v₁, v₂, hcoe, hK₁, hK₂, -⟩ := hpt v hv
    refine p1ci_proj (hsolα v (hO₁O hv)).1 (hsolα v (hO₁O hv)).2.1 ?_ _ hcoe hK₁ hK₂
    rw [LinearIsometryEquiv.norm_map]
    exact hαn v hv
  have hgl : ∀ v ∈ O₁, ∀ y, p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (F v).2)) stdCutoff
      (α v).1 (α v).2 y =
        p1g55Tg τ κ uC (α v).1 (α v).2 (p1g20Sec CC v) (p1tsS (α v).1 y) := by
    intro v hv y
    obtain ⟨-, -, -, -, -, hG⟩ := hpt v hv
    rw [hL]
    exact hG y
  -- `v(v₀)` is the point of `q₀`
  have hv₀O₁ : v₀ ∈ O₁ := by
    refine ⟨⟨⟨hv₀O, ⟨?_, mem_univ _⟩, ?_⟩, hv₀N⟩, hv₀N₂⟩
    · change α v₀ ∈ P
      rw [hαv₀']
      refine ⟨⟨⟨⟨ha₁B, ha₁S⟩, ha₂B⟩, ha₀Bu⟩, ?_⟩
      rw [mem_ball_zero_iff]
      exact hmem₀.2.2.2
    · change dist ((α v₀, 0) : (ℂ × ℂ) × (E2 × E2 × E2)) u₀ < ε / 4
      rw [hαv₀', dist_self]; positivity
  have hv₀ : (F v₀).2 = x₀.2 := by
    have hπ := hproj v₀ hv₀O₁
    rw [hαv₀'] at hπ
    refine p1ci_inj11 C h1 hL hβ κ ha₀n hπ hmem₀.2.1 ha.1.1 ha.2.1 (funext fun y => ?_)
    have e := hgl v₀ hv₀O₁ y
    rw [hαv₀'] at e
    unfold p1CMapE11 p1CMap11
    rw [e]
    have e2 := hTG (p1tsS x₀.1.1 y)
    rw [Diffeomorph.symm_apply_apply] at e2
    exact congrArg (p1Mob κ) e2
  -- the open set `O'`
  set O' := O₁ ∩ F ⁻¹' {p | ‖p.2‖ < r} with hO'
  have hO'o : IsOpen O' :=
    (hFsm 0).continuousOn_base.isOpen_inter_preimage hO₁o
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hv₀O' : v₀ ∈ O' := ⟨hv₀O₁, by
    change ‖(F v₀).2‖ < r
    rw [hv₀]; exact hmem₀.2.2.1⟩
  have hFO : ∀ v ∈ O', F v ∈ p1cuO C hβ (r) := fun v hv =>
    (p1cuO_mem_iff C hβ).2 ⟨hαn v hv.1, hproj v hv.1, hv.2, by
      have := (hαP v hv.1).2
      rwa [mem_ball_zero_iff] at this⟩
  refine ⟨O', F, hO'o, hv₀O', hFsm.of_subset (p1nfi_isScDomain hO'o) inter_subset_left,
    Prod.ext hαv₀' hv₀, hFO,
    fun v hv => ?_⟩
  -- the glued point at `F v`
  have hv1 := hv.1
  have haΛ : (F v).1 ∈ t4kΛ ×ˢ t4kΛ :=
    ⟨(hsolα v (hO₁O hv1)).1, (hsolα v (hO₁O hv1)).2.1⟩
  refine ⟨haΛ, fun y => ?_⟩
  rw [p1g51_Tx_eq C τ κ hL haΛ y]
  change p1Mob κ (p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (F v).2)) stdCutoff
    (α v).1 (α v).2 (p1csTh τ (α v).2 y)) = _
  rw [hgl v hv1]
  have e := p1g55Tg_Th τ κ uC (α v).1 (α v).2 (p1g20Sec CC v) y
  change p1Mob κ (p1g55Tg τ κ uC (α v).1 (α v).2 (p1g20Sec CC v)
    (p1csThm τ (α v).1 (α v).2 y)) = _
  rw [e, p1Mob_p1MobInv]

end Inv

section Mc

variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

/-- The parameters of a point with `a₁, a₂ ≠ 0`. -/
lemma p1hv6_mem {D : P1hhDat} {x : (parDom (ℂ × ℂ) (ntEuSc C)) 0}
    (hx : x ∈ p1hhO C isCutoff_stdCutoff D) (h₁ : x.1.1 ≠ 0) (h₂ : x.1.2 ≠ 0) :
    x.1 ∈ t4kΛ ×ˢ t4kΛ :=
  ⟨⟨h₁, p1hh_half₁ ⟨x, hx⟩⟩, ⟨h₂, p1hh_half₂ ⟨x, hx⟩⟩⟩

include h1 hL hσ in
/-- **The chart without twist near a point with `a₁, a₂ ≠ 0`, read in the maps.** -/
theorem p1hv6_mc0 {D : P1hhDat} (hR0 : P1g52Rad C (pt 0) D.r) (hR1 : P1g52Rad C (pt 1) D.r)
    {x₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (hx₀ : x₀ ∈ p1hhO C isCutoff_stdCutoff D)
    (h₁ : x₀.1.1 ≠ 0) (h₂ : x₀.1.2 ≠ 0) (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)
    {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
    (hDu : DiscsInChartsAt u As) (hat : P1g26Atlas u As) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
    (hmonos : StrictMono δs) (hh₀ : ∀ y, p1g49Tx C τ κ x₀ y ∈ ncM_hemi (u y)) :
    ∃ v₀, P1huMC (p1hhO C isCutoff_stdCutoff D) (p1g49Tx C τ κ)
      (p1g14C hu As hDu δs h0s hmonos) x₀ v₀ := by
  have ha := p1hv6_mem hx₀ h₁ h₂
  obtain ⟨B, F, U, hBo, hBΛ, hFs, hUo, hx₀U, hUB, hU⟩ :=
    p1g50_fwd_raw C τ κ hu hDu δs h0s hmonos ha hh₀
  obtain ⟨-, hc₀, hr₀⟩ := hU _ hx₀U
  obtain ⟨O, G, hOo, hv₀, hGs, hG₀, hGO, hG⟩ :=
    p1hv6_inv C h1 hL hAs δs h0s hmonos hu hDu τ κ hσ hat hx₀.1 ha hR0 hR1 hh₀ hc₀ hr₀
  have hO' : IsOpen (O ∩ G ⁻¹' {x | ‖x.1‖ < D.s}) :=
    (hGs 0).continuousOn_base.isOpen_inter_preimage hOo
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
  refine ⟨F x₀, ⟨U, F, hUo, hx₀U, hFs.of_subset (p1nsi_isScDomain hUo) hUB, rfl, fun z hz => ?_⟩,
    _, G, hO', ⟨hv₀, ?_⟩, hGs.of_subset (p1nsi_isScDomain hO') inter_subset_left, hG₀,
    fun v hv => ⟨⟨hGO v hv.1, hv.2⟩, funext (hG v hv.1).2⟩⟩
  · obtain ⟨hh, hc, hrr⟩ := hU z hz
    exact p1hk8E_eq (C := p1g14C hu As hDu δs h0s hmonos) (F z) hh hc hrr
  · change ‖(G (F x₀)).1‖ < D.s
    rw [hG₀]; exact hx₀.2

end Mc

end GWMemoir
