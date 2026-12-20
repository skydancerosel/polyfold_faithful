import GWMemoir.P1CSmInv18

/-!
# The inverse of the corner chart map into the smooth chart: the local inverse at every point
of the overlap

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), with
Theorem 2.55 (p. 56), for the inverse of the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`
(`β = stdCutoff`), for a corner chart with the constraints at `σ = (A e₀, A e₁)`.

At `q₀ = ((a₁⁰, a₂⁰), x⁰)` in the overlap, with `z₀ = τ_C(q₀) = (p₀, ξ₀)` and chart point
`x₀ = (ψ_{p₀}(p₀), ξ₀)`:

* the parameters `α` near `x₀` (`p1cst_exists_aOf`); the two neck families with the cut
  `σ = ntSpSig C` (`p1cg_exists_neckFam1`, `p1cg_exists_neckFam2`, far bound `ntSpFar C` of
  `GWMemoir.P1CSmInv18`; the smallness is `ntSpA1 C`, that of the corner chart); the families
  `η ↦ η ∘ S_a` (`p1cs_exists_sFam`) and `U` (`p1csi_exists_xiFam`);
* the target map at `x₀` is the glued map of `q₀` read through `S_{a₁⁰}` (**`p1cfi_tg_x₀`**), so
  the margin is positive at `x₀` (`p1cg11_margin_pos`) and at least `2m` near `x₀`
  (`p1cfi_margin`); a bump `ρ` with `ρ = 1` near `((a₁⁰, a₂⁰), ψ_{p₀}(p₀))`;
* at a chart point near `x₀` the vector `v(x)` is invariant under the splicing projection
  (`p1cfi_pt`, `p1ci_proj`) and glues to the target map; at `x₀` the glued maps of `v(x₀)` and
  `x⁰` agree, so `v(x₀) = x⁰` (`p1ci_inj11`), and `|v(x)| < r` near `x₀`;
* **`p1cfi_amb`**: the ambient data `P1cfiAmb` at `q₀` (the inverse property from
  `p1cst_tau_iff_gl`), and **`p1cst_invLoc`**: `P1CSmInvLoc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Inv

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {hβ : IsCutoff stdCutoff} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)
set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)

/-- **At `x₀` the target map read through `S_{a₁⁰}` is the glued map of `q₀`.** -/
theorem p1cfi_tg_x₀ {q₀ : (ΦC).O} (hq₀ : q₀ ∈ p1nstV ΦC Φs) (y : S2) :
    p1cvTg τ κ (p1nstTau ΦC Φs q₀).1 (p1cstA q₀).1 (p1cstA q₀).2
        (p1nstX hr' hrR' h₂ (p1nstTau ΦC Φs q₀).1 (p1nstTau ΦC Φs q₀)).1
        (p1H0Sec hAs δs h0s hmonos
          (p1nstX hr' hrR' h₂ (p1nstTau ΦC Φs q₀).1 (p1nstTau ΦC Φs q₀)).2.1)
        (p1tsS (p1cstA q₀).1 y) =
      p1cstGl q₀ y := by
  set z₀ := p1nstTau ΦC Φs q₀
  obtain ⟨ha₁, ha₂⟩ := p1cst_V_ne_zero hr' hrR' h₂ hq₀
  have hgl := (p1cst_tau_iff_gl hr' hrR' h₂ q₀ ha₁ ha₂ z₀).1 ⟨hq₀, rfl⟩
  have hW : p1cstWq τ (p1cstQ q₀) ha₁ ha₂ = p1csW τ (p1cstA q₀).2 := p1cstW_eq_csW τ _ _ _ _
  have hcf : p1nsiCf z₀.1 (extChartAt p1I3 z₀.1 z₀.1) = z₀.1 :=
    (extChartAt p1I3 z₀.1).left_inv (mem_extChartAt_source z₀.1)
  set W := p1csW τ (p1cstA q₀).2
  have e1 := p1cvTg_Th τ κ z₀.1 (p1cstA q₀).1 (p1cstA q₀).2 (extChartAt p1I3 z₀.1 z₀.1)
    (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z₀).1) (p1MobInv W y)
  have hth : p1csThm τ (p1cstA q₀).1 (p1cstA q₀).2 (p1MobInv W y) = p1tsS (p1cstA q₀).1 y := by
    rw [p1csThm, p1csTh, p1Mob_p1MobInv]
  rw [hcf, hth] at e1
  have e2 := hgl (p1MobInv W y)
  rw [hW, p1Mob_p1MobInv] at e2
  change p1cvTg τ κ z₀.1 (p1cstA q₀).1 (p1cstA q₀).2 (extChartAt p1I3 z₀.1 z₀.1)
    (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z₀).1) (p1tsS (p1cstA q₀).1 y) = _
  rw [e1]
  exact e2.symm

/-- **The ambient data of the inverse at every point of the overlap**, for a corner chart with
the constraints at `σ = (A e₀, A e₁)`, a radius `r'` within the range of the parameters
(`p1nsiRad`) and an atlas of `sphere3` with open cores. -/
theorem p1cfi_amb (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As)
    {q₀ : (ΦC).O} (hq₀ : q₀ ∈ p1nstV ΦC Φs) :
    P1cfiAmb hr' hrR' h₂ q₀ := by
  set z₀ := p1nstTau ΦC Φs q₀ with hz₀
  set p₀ := z₀.1 with hp₀
  set x₀ := p1nstX hr' hrR' h₂ p₀ z₀ with hx₀
  set a₀ := p1cstA q₀ with ha₀
  obtain ⟨O, α, hO, hx₀O, hαx₀, hsolα, hsm⟩ :=
    p1cst_exists_aOf hr' hrR' h₂ hσ hrad hcov hq₀
  obtain ⟨ha₁0, ha₂0⟩ := p1cst_V_ne_zero hr' hrR' h₂ hq₀
  have hΛ₁ : a₀.1 ∈ t4kΛ := p1cst_mem_t4kΛ₁ q₀ ha₁0
  have hΛ₂ : a₀.2 ∈ t4kΛ := p1cst_mem_t4kΛ₂ q₀ ha₂0
  have hmem₀ := (p1cuO_mem_iff C hβ).1 q₀.down.2
  have ha₀n : ‖a₀‖ < ntSpA1 C := hmem₀.1
  have ha₁n : ‖a₀.1‖ < glSmall (2 * ntSpSig C + 6) := lt_of_le_of_lt (norm_fst_le a₀) ha₀n
  have ha₂n : ‖a₀.2‖ < glSmall (2 * ntSpSig C + 6) := lt_of_le_of_lt (norm_snd_le a₀) ha₀n
  -- the families
  obtain ⟨B₁, hB₁o, ha₁B, hB₁p, Γ₁, hΓ₁f, hΓ₁r⟩ := p1cg_exists_neckFam1 (p1csA1_isStdNeck C)
    (p1ciA1_s0 h1) (p1csA1_glueCharts C) C.δ C.h0 C.hmono C.hδ0 (Bs := p1nsCst E2 As) δs h0s
    hmonos (ntSpSig_one C) (p1cfb_far1 C) (p1cfb_far_le C) (contMDiff_p1nsCut _ _) p1nfi_th0
    p1nfi_th1 hΛ₁ ha₁n
  have hΓ₁ : P1nfiNeckRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As B₁ Γ₁ := hΓ₁r
  have h1₂ : ∀ j, (p1csA2 C).s0 j = 1 := fun j => by
    fin_cases j
    · exact h1 _
    · exact h1 _
  obtain ⟨B₂, hB₂o, ha₂B, hB₂p, Γ₂, hΓ₂f, hΓ₂r⟩ := p1cg_exists_neckFam2 (p1csA2_isStdNeck C)
    h1₂ (p1csA2_glueCharts C) C.δ C.h0 C.hmono C.hδ0 (Bs := p1nsCst E2 As) δs h0s hmonos
    (ntSpSig_one C) (p1cfb_far2 C) (p1cfb_far_le C) hΛ₂ ha₂n
  have hΓ₂ : P1ciNeckRep2 C As B₂ Γ₂ := hΓ₂r
  obtain ⟨BS, hBSo, ha₁S, -, Sw, hSwf, hSwr⟩ :=
    p1cs_exists_sFam (p1nsCst E2 As) δs h0s hmonos hΛ₁
  have hSr : P1cfiSRep δs h0s hmonos Sw BS := hSwr
  obtain ⟨Bu, hBuo, ha₀Bu, -, U, hUf, hUr⟩ := p1csi_exists_xiFam As δs h0s hmonos τ hΛ₁ hΛ₂
  have hUr' : P1cfiXiRep δs h0s hmonos τ U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- `α` near `x₀`
  have hαc : ContinuousOn α O := (hsm 0).continuousOn_base
  have hαat : ContinuousAt α x₀ := hαc.continuousAt (hO.mem_nhds hx₀O)
  have hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ p1cvΛ :=
    Filter.mem_of_superset (hO.mem_nhds hx₀O) fun x hx => ⟨(hsolα x hx).1, (hsolα x hx).2.1⟩
  have hw₀ : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  -- the margin
  have hTG : ∀ y, p1cvTg τ κ p₀ (α x₀).1 (α x₀).2 x₀.1 (p1H0Sec hAs δs h0s hmonos x₀.2.1) y =
      p1cstGl q₀ ((p1tsS a₀.1).symm y) := by
    intro y
    rw [hαx₀]
    have e := p1cfi_tg_x₀ hr' hrR' h₂ hq₀ ((p1tsS a₀.1).symm y)
    rwa [Diffeomorph.apply_symm_apply] at e
  have hpos : ∀ y, 0 < p1cfiMg hAs δs h0s hmonos τ κ p₀ α x₀ y := fun y => by
    unfold p1cfiMg
    rw [hTG y]
    change 0 < 1 + inner ℝ (p1lCen (y : E3))
      ((p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (p1cstQ q₀).1.2)) stdCutoff a₀.1 a₀.2
        ((p1tsS a₀.1).symm y) : S2) : E3)
    rw [hL]
    exact p1cg11_margin_pos isCutoff_stdCutoff hΛ₁ hΛ₂ _ y
  obtain ⟨m, hm, N, hNo, hx₀N, hNm⟩ :=
    p1cfi_margin hAs δs h0s hmonos τ κ p₀ hαat hαΛ hw₀ hpos
  -- the bump
  set u₀ : (ℂ × ℂ) × (E2 × E2 × E2) := (a₀, x₀.1) with hu₀
  have hu₀L : u₀ ∈ p1cvLamU p₀ := ⟨⟨hΛ₁, hΛ₂⟩, hw₀⟩
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 (isOpen_p1cvLamU p₀) u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) ⊆ p1cvLamU p₀ := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  -- the open set `O₁`
  set P : Set (ℂ × ℂ) := ((B₁ ∩ BS) ×ˢ B₂ ∩ Bu) ∩ Metric.ball 0 (p1cuRho C) with hP
  have hPo : IsOpen P :=
    (((hB₁o.inter hBSo).prod hB₂o).inter hBuo).inter Metric.isOpen_ball
  set O₁ : Set (EX 0) :=
    (O ∩ (fun x => ((α x, x.1) : (ℂ × ℂ) × (E2 × E2 × E2))) ⁻¹'
      (P ×ˢ univ ∩ Metric.ball u₀ (ε / 4))) ∩ N with hO₁
  have hpc : ContinuousOn (fun x : EX 0 => ((α x, x.1) : (ℂ × ℂ) × (E2 × E2 × E2))) O :=
    hαc.prodMk continuous_fst.continuousOn
  have hO₁o : IsOpen O₁ :=
    (hpc.isOpen_inter_preimage hO ((hPo.prod isOpen_univ).inter Metric.isOpen_ball)).inter hNo
  have hO₁O : O₁ ⊆ O := fun x hx => hx.1.1
  have hαP : ∀ x ∈ O₁, α x ∈ P := fun x hx => hx.1.2.1.1
  have hαB₁ : MapsTo (fun x => (α x).1) O₁ B₁ := fun x hx => (hαP x hx).1.1.1.1
  have hαBS : MapsTo (fun x => (α x).1) O₁ BS := fun x hx => (hαP x hx).1.1.1.2
  have hαB₂ : MapsTo (fun x => (α x).2) O₁ B₂ := fun x hx => (hαP x hx).1.1.2
  have hαBu : MapsTo α O₁ Bu := fun x hx => (hαP x hx).1.2
  have hρ1 : ∀ x ∈ O₁, (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) (α x, x.1) = 1 := fun x hx =>
    φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.1.2.2)
  have hαsm : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O₁ α :=
    hsm.of_subset (p1nfi_isScDomain hO₁o) hO₁O
  have hαn : ∀ x ∈ O₁, ‖α x‖ < ntSpA1 C := fun x hx => by
    rw [Prod.norm_def]
    exact max_lt (hB₁p _ (hαB₁ hx)).2 (hB₂p _ (hαB₂ hx)).2
  set gF := p1cvCoef τ κ p₀ As hρ hρs hm (p1cvFv τ κ p₀) fun _ => p1cvFv_smooth
  set gZ := p1cvCoef τ κ p₀ As hρ hρs hm (p1cvZv τ κ p₀) fun _ => p1cvZv_smooth
  set gW := p1cvCoef τ κ p₀ As hρ hρs hm (p1cvWv τ κ p₀) fun _ => p1cvWv_smooth
  set F := p1cfiFm C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw α with hFdef
  have hFsm : IsScSmooth O₁ F :=
    isScSmooth_p1cfiFm C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw hO₁o hαsm hBuo hαBu
      (fun n => (hUf n).mono subset_rfl) hB₁o hαB₁ hΓ₁ hΓ₁f hB₂o hαB₂ hΓ₂ hΓ₂f hBSo hαBS hSwf
  -- the facts at a point of `O₁`
  have hpt : ∀ x ∈ O₁, _ := fun x hx =>
    p1cfi_pt C hσ h1 hAs δs h0s hmonos GB τ κ p₀ hρ hρs hm U Γ₁ Γ₂ Sw hΓ₁ hΓ₂ hSr hUr'
      (α := α) (x := x) rfl ⟨(hsolα x (hO₁O hx)).1, (hsolα x (hO₁O hx)).2.1⟩ (hαB₁ hx)
      (hαB₂ hx) (hαBS hx) (hαBu hx) (hρ1 x hx) (hNm x hx.2) ((hsolα x (hO₁O hx)).2.2 0)
      ((hsolα x (hO₁O hx)).2.2 1)
  have hproj : ∀ x ∈ O₁, ntProj C hβ (p1ccrPar (α x)) (F x).2 = (F x).2 := by
    intro x hx
    obtain ⟨v₁, v₂, hcoe, hK₁, hK₂, -, -⟩ := hpt x hx
    refine p1ci_proj (hsolα x (hO₁O hx)).1 (hsolα x (hO₁O hx)).2.1 ?_ _ hcoe hK₁ hK₂
    rw [LinearIsometryEquiv.norm_map]
    exact hαn x hx
  have hgl : ∀ x ∈ O₁, ∀ y, p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (F x).2)) stdCutoff
      (α x).1 (α x).2 y =
        p1cvTg τ κ p₀ (α x).1 (α x).2 x.1 (p1H0Sec hAs δs h0s hmonos x.2.1)
          (p1tsS (α x).1 y) := by
    intro x hx y
    obtain ⟨-, -, -, -, -, -, hG⟩ := hpt x hx
    rw [hL]
    exact hG y
  -- `v(x₀)` is the point of `q₀`
  have hx₀O₁ : x₀ ∈ O₁ := by
    refine ⟨⟨hx₀O, ⟨?_, mem_univ _⟩, ?_⟩, hx₀N⟩
    · change α x₀ ∈ P
      rw [hαx₀]
      refine ⟨⟨⟨⟨ha₁B, ha₁S⟩, ha₂B⟩, ha₀Bu⟩, ?_⟩
      rw [mem_ball_zero_iff]
      exact hmem₀.2.2.2
    · change dist ((α x₀, x₀.1) : (ℂ × ℂ) × (E2 × E2 × E2)) u₀ < ε / 4
      rw [hαx₀, dist_self]; positivity
  have hv₀ : (F x₀).2 = q₀.down.1.2 := by
    have hπ := hproj x₀ hx₀O₁
    rw [hαx₀] at hπ
    refine p1ci_inj11 C h1 hL hβ κ ha₀n hπ hmem₀.2.1 ha₁0 ha₂0 (funext fun y => ?_)
    have e := hgl x₀ hx₀O₁ y
    rw [hαx₀] at e
    unfold p1CMapE11 p1CMap11
    rw [e]
    have e2 := p1cfi_tg_x₀ hr' hrR' h₂ hq₀ y
    exact congrArg (p1Mob κ) e2
  -- the open set `O'`
  set O' := O₁ ∩ F ⁻¹' {p | ‖p.2‖ < r} with hO'
  have hO'o : IsOpen O' :=
    (hFsm 0).continuousOn_base.isOpen_inter_preimage hO₁o
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hx₀O' : x₀ ∈ O' := ⟨hx₀O₁, by
    change ‖(F x₀).2‖ < r
    rw [hv₀]; exact hmem₀.2.2.1⟩
  have hFO : ∀ x ∈ O', F x ∈ p1cuO C hβ r := fun x hx =>
    (p1cuO_mem_iff C hβ).2 ⟨hαn x hx.1, hproj x hx.1, hx.2, by
      have := (hαP x hx.1).2
      rwa [mem_ball_zero_iff] at this⟩
  refine ⟨O', F, hO'o, hx₀O', hFsm.of_subset (p1nfi_isScDomain hO'o) inter_subset_left, hFO,
    fun z hz hzO => ?_⟩
  -- the inverse property
  set x := p1nstX hr' hrR' h₂ p₀ z with hxdef
  have hx : x ∈ O₁ := hzO.1
  set q : (ΦC).O := ULift.up ⟨F x, hFO x hzO⟩ with hq
  have hqa : (p1cstQ q).1.1 = α x := rfl
  have ha₁ : (p1cstQ q).1.1.1 ≠ 0 := (hsolα x (hO₁O hx)).1.1
  have ha₂ : (p1cstQ q).1.1.2 ≠ 0 := (hsolα x (hO₁O hx)).2.1.1
  have hW : p1cstWq τ (p1cstQ q) ha₁ ha₂ = p1csW τ (α x).2 := p1cstW_eq_csW τ _ _ _ _
  have hcf : p1nsiCf p₀ x.1 = z.1 :=
    (extChartAt p1I3 p₀).left_inv (by rw [extChartAt_source]; exact hz)
  refine (p1cst_tau_iff_gl hr' hrR' h₂ q ha₁ ha₂ z).2 fun y => ?_
  rw [hW]
  change p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (F x).2)) stdCutoff (α x).1 (α x).2
    (p1csTh τ (α x).2 y) = _
  rw [hgl x hx]
  have e := p1cvTg_Th τ κ p₀ (α x).1 (α x).2 x.1 (p1H0Sec hAs δs h0s hmonos x.2.1) y
  rw [hcf] at e
  exact e

/-- **`P1CSmInvLoc`**: the transition `C → Ψ_sm` has an sc-smooth local inverse near every point
of the overlap (`β = stdCutoff`, constraints at `σ = (A e₀, A e₁)`, `r' ≤ p1nsiRad`, open cores
of the atlas of `sphere3`). -/
theorem p1cst_invLoc (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As) :
    P1CSmInvLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut) :=
  p1cst_invLoc_of_amb hr' hrR' h₂ fun _ hq₀ => p1cfi_amb hr' hrR' h₂ hσ hrad hcov hq₀

end Inv

end GWMemoir
