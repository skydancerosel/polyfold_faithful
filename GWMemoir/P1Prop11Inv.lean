import GWMemoir.P1Prop11Lim

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the limit theorem at a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the field `smAt` of `P1G2Proper` at the corner charts.

**`p1prop11_mem_of_lim`**: if `p_n` lie in the overlap of a corner chart with the smooth chart,
`τ(p_n) → z₀`, `(a₁, a₂)(p_n) → a₀` with `a₀₁, a₀₂ ≠ 0`, `|a₀| < ntSpA1`, `|a₀| < p1cuRho` and
`‖v_n‖ ≤ r'' < r`, then `z₀ = τ(q)` for a point `q` of the overlap.  This is the construction of
`p1cfi_amb` at `z₀`:

* the marked point conditions at `x(z₀)` hold for `a₀` as limits of those of `p_n`
  (`p1cst_sharp`), so `p1prop11_exists_aOf` gives `α` near `x(z₀)` with `α(x(τ p_n)) = a(p_n)`
  for large `n`;
* the target map at `x(τ p_n)` read through `S_{a₁}` is the glued map of `p_n`
  (`p1prop11_tg_eq`), so the margins at `x(τ p_n)` are bounded below (`p1prop11_margin_lb`, with
  the bounds `p1prop11_corner_pt`, `p1prop11_ghost`) and the margin at `x(z₀)` is positive;
* the vector `v(x(τ p_n))` of the construction is `v_n` (`p1ci_inj11`), hence
  `‖v(x(z₀))‖ ≤ r'' < r`, and the inverse property holds at `z₀` (`p1cst_tau_iff_gl`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Lim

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

set_option maxHeartbeats 20000000 in
/-- **Limits of the image of the overlap at a corner chart**: if `p_n ∈ V`, `τ(p_n) → z₀`,
`(a₁, a₂)(p_n) → a₀` with `a₀₁, a₀₂ ≠ 0` and `|a₀|` below the bounds of the cut set, and
`‖v_n‖ ≤ r'' < r`, then `z₀ = τ(q)` for a point `q` of the overlap (the construction of
`p1cfi_amb` at `z₀`). -/
theorem p1prop11_mem_of_lim (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As)
    {z₀ : (Φs).O} {ps : ℕ → (ΦC).O} (hpV : ∀ n, ps n ∈ p1nstV ΦC Φs)
    (hτ : Tendsto (fun n => p1nstTau ΦC Φs (ps n)) atTop (𝓝 z₀))
    {a₀ : ℂ × ℂ} (ha : Tendsto (fun n => p1cstA (ps n)) atTop (𝓝 a₀))
    (ha₀₁ : a₀.1 ≠ 0) (ha₀₂ : a₀.2 ≠ 0) (haS : ‖a₀‖ < ntSpA1 C) (haρ : ‖a₀‖ < p1cuRho C)
    {r'' : ℝ} (hr'' : r'' < r) (hpr : ∀ n, ‖(ps n).down.1.2‖ ≤ r'') :
    ∃ q ∈ p1nstV ΦC Φs, p1nstTau ΦC Φs q = z₀ := by
  set τC := p1nstTau ΦC Φs with hτdef
  set p₀ := z₀.1 with hp₀
  set x₀ := p1nstX hr' hrR' h₂ p₀ z₀ with hx₀
  set zs := fun n => τC (ps n) with hzs
  set xs := fun n => p1nstX hr' hrR' h₂ p₀ (zs n) with hxs
  have hρh : p1cuRho C ≤ 1 / 2 := min_le_left _ _
  have hΛ₁ : a₀.1 ∈ t4kΛ := ⟨ha₀₁, (norm_fst_le a₀).trans_lt (haρ.trans_le hρh)⟩
  have hΛ₂ : a₀.2 ∈ t4kΛ := ⟨ha₀₂, (norm_snd_le a₀).trans_lt (haρ.trans_le hρh)⟩
  have hsh : ∀ n, _ := fun n => p1cst_sharp hr' hrR' h₂ hσ (hpV n)
  have hmem : ∀ n, _ := fun n => (p1cuO_mem_iff C hβ).1 (ps n).down.2
  have hsrc : ∀ᶠ n in atTop, (zs n).1 ∈ (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).source :=
    ((continuous_fst.tendsto z₀).comp hτ).eventually
      ((chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).open_source.mem_nhds (mem_chart_source _ _))
  have hxt : Tendsto xs atTop (𝓝 x₀) :=
    (p1prop8_continuousAt_X hr' hrR' h₂ p₀ (mem_chart_source _ p₀)).tendsto.comp hτ
  have hcf₀ : p1nsiCf p₀ x₀.1 = z₀.1 :=
    (extChartAt p1I3 p₀).left_inv (mem_extChartAt_source p₀)
  -- the two marked point conditions at `z₀`
  have hmk : P1prop11Mk hAs δs h0s hmonos τ κ p₀ x₀ a₀ := by
    intro l
    rw [hcf₀]
    have T1 : Tendsto (fun n => (zs n).1) atTop (𝓝 z₀.1) := (continuous_fst.tendsto _).comp hτ
    have T2 : Tendsto (fun n => (xs n).2.1) atTop (𝓝 x₀.2.1) :=
      ((continuous_subtype_val.comp continuous_snd).tendsto _).comp hxt
    have T3' := (p1prop11_continuousAt_thi τ hΛ₁ hΛ₂ (pt (Fin.castSucc l))).tendsto.comp ha
    have T3 : Tendsto (fun n => p1csThi τ (p1cstA (ps n)).1 (p1cstA (ps n)).2
        (pt (Fin.castSucc l))) atTop (𝓝 (p1csThi τ a₀.1 a₀.2 (pt (Fin.castSucc l)))) := T3'
    have T4 : Tendsto (fun n => p1SmEx (p1H0Sec hAs δs h0s hmonos (xs n).2.1)
        (p1csThi τ (p1cstA (ps n)).1 (p1cstA (ps n)).2 (pt (Fin.castSucc l)))) atTop
        (𝓝 (p1SmEx (p1H0Sec hAs δs h0s hmonos x₀.2.1)
          (p1csThi τ a₀.1 a₀.2 (pt (Fin.castSucc l))))) :=
      ((p1nfi_continuous_ex hAs δs h0s hmonos).tendsto _).comp (T2.prodMk_nhds T3)
    have T5 : Tendsto (fun n => p1Mob (zs n).1 (p1SmEx (p1H0Sec hAs δs h0s hmonos (xs n).2.1)
        (p1csThi τ (p1cstA (ps n)).1 (p1cstA (ps n)).2 (pt (Fin.castSucc l))))) atTop
        (𝓝 (p1Mob z₀.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos x₀.2.1)
          (p1csThi τ a₀.1 a₀.2 (pt (Fin.castSucc l)))))) :=
      ((contMDiff_p1Mob.continuous.tendsto _).comp (T1.prodMk_nhds T4) :)
    exact tendsto_nhds_unique T5 (tendsto_const_nhds.congr fun n => ((hsh n).2.2 l).symm)
  have hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  have hx₀r : ‖x₀.2‖ < p1nsiRad hAs δs h0s hmonos := (p1ss_xi_lt z₀).trans_le hrad
  obtain ⟨O, α, hO, hx₀O, hαx₀, hsolα, huniq, hsm⟩ :=
    p1prop11_exists_aOf hAs δs h0s hmonos τ κ p₀ hcov hΛ₁ hΛ₂ hx₀t hx₀r hmk
  have hαn : ∀ᶠ n in atTop, xs n ∈ O ∧ α (xs n) = p1cstA (ps n) ∧
      (zs n).1 ∈ (extChartAt p1I3 p₀).source := by
    filter_upwards [hxt.eventually (hO.mem_nhds hx₀O), ha.eventually huniq, hsrc]
      with n hxn hun hsn
    have hsn' : (zs n).1 ∈ (extChartAt p1I3 p₀).source := by rw [extChartAt_source]; exact hsn
    have hcf : p1nsiCf p₀ (xs n).1 = (zs n).1 := (extChartAt p1I3 p₀).left_inv hsn'
    refine ⟨hxn, hun _ hxn fun l => ?_, hsn'⟩
    change p1Mob (p1nsiCf p₀ (xs n).1) _ = _
    rw [hcf]; exact (hsh n).2.2 l
  have hTGn : ∀ᶠ n in atTop, ∀ y, p1cvTg τ κ p₀ (α (xs n)).1 (α (xs n)).2 (xs n).1
      (p1H0Sec hAs δs h0s hmonos (xs n).2.1) (p1tsS (p1cstA (ps n)).1 y) = p1cstGl (ps n) y := by
    filter_upwards [hαn] with n hn y
    rw [hn.2.1]
    exact p1prop11_tg_eq hr' hrR' h₂ (hpV n) p₀ hn.2.2 y
  -- `α` near `x₀` and the margin
  have hαc : ContinuousOn α O := (hsm 0).continuousOn_base
  have hαat : ContinuousAt α x₀ := hαc.continuousAt (hO.mem_nhds hx₀O)
  have hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ p1cvΛ :=
    Filter.mem_of_superset (hO.mem_nhds hx₀O) fun x hx => ⟨(hsolα x hx).1, (hsolα x hx).2.1⟩
  have hw₀ : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  obtain ⟨Kg, hKg, hKgb⟩ := p1prop11_ghost C
  have hpos : ∀ y, 0 < p1cfiMg hAs δs h0s hmonos τ κ p₀ α x₀ y := by
    intro y
    obtain ⟨Ky, hKy, hKyb⟩ := p1prop11_corner_pt C (NTSph.comp chain3.k 0 y)
    obtain ⟨m, hm, hmb⟩ := p1prop11_margin_lb isCutoff_stdCutoff y (Ky * r'') (Kg * r'')
    have hlim := (p1cfi_continuousAt_mg hAs δs h0s hmonos τ κ p₀ hαat hαΛ hw₀ y).tendsto.comp
        (hxt.prodMk_nhds (tendsto_const_nhds (x := y)))
    have hge : ∀ᶠ n in atTop, m ≤ ((fun p : EX 0 × S2 =>
        p1cfiMg hAs δs h0s hmonos τ κ p₀ α p.1 p.2) ∘ fun n => (xs n, y)) n := by
      filter_upwards [hTGn, hαn] with n hn hn'
      change m ≤ p1cfiMg hAs δs h0s hmonos τ κ p₀ α (xs n) y
      unfold p1cfiMg
      have e := hn ((p1tsS (p1cstA (ps n)).1).symm y)
      rw [Diffeomorph.apply_symm_apply] at e
      rw [e]
      change m ≤ 1 + inner ℝ (p1lCen (y : E3)) ((p1cgGl11 (ntExp ntCentre3 C.L
        (ntocEta C (p1cstQ (ps n)).1.2)) stdCutoff (p1cstA (ps n)).1 (p1cstA (ps n)).2
          ((p1tsS (p1cstA (ps n)).1).symm y) : S2) : E3)
      rw [hL]
      have hv : ‖(p1cstQ (ps n)).1.2‖ ≤ r'' := hpr n
      refine hmb _ ((hKyb _).trans (mul_le_mul_of_nonneg_left hv hKy))
        (fun v hv0 z => (hKgb _ v hv0 z).trans (mul_le_mul_of_nonneg_left hv hKg))
        _ _ (hsh n).1 (hsh n).2.1
    exact hm.trans_le (ge_of_tendsto hlim hge)
  obtain ⟨m, hm, N, hNo, hx₀N, hNm⟩ :=
    p1cfi_margin hAs δs h0s hmonos τ κ p₀ hαat hαΛ hw₀ hpos
  have ha₁n : ‖a₀.1‖ < glSmall (2 * ntSpSig C + 6) := lt_of_le_of_lt (norm_fst_le a₀) haS
  have ha₂n : ‖a₀.2‖ < glSmall (2 * ntSpSig C + 6) := lt_of_le_of_lt (norm_snd_le a₀) haS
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
  have hαn' : ∀ x ∈ O₁, ‖α x‖ < ntSpA1 C := fun x hx => by
    rw [Prod.norm_def]
    exact max_lt (hB₁p _ (hαB₁ hx)).2 (hB₂p _ (hαB₂ hx)).2
  set gF := p1cvCoef τ κ p₀ As hρ hρs hm (p1cvFv τ κ p₀) fun _ => p1cvFv_smooth
  set gZ := p1cvCoef τ κ p₀ As hρ hρs hm (p1cvZv τ κ p₀) fun _ => p1cvZv_smooth
  set gW := p1cvCoef τ κ p₀ As hρ hρs hm (p1cvWv τ κ p₀) fun _ => p1cvWv_smooth
  set F := p1cfiFm C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw α with hFdef
  have hFsm : IsScSmooth O₁ F :=
    isScSmooth_p1cfiFm C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw hO₁o hαsm hBuo hαBu
      (fun n => (hUf n).mono subset_rfl) hB₁o hαB₁ hΓ₁ hΓ₁f hB₂o hαB₂ hΓ₂ hΓ₂f hBSo hαBS hSwf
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
    exact hαn' x hx
  have hgl : ∀ x ∈ O₁, ∀ y, p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (F x).2)) stdCutoff
      (α x).1 (α x).2 y =
        p1cvTg τ κ p₀ (α x).1 (α x).2 x.1 (p1H0Sec hAs δs h0s hmonos x.2.1)
          (p1tsS (α x).1 y) := by
    intro x hx y
    obtain ⟨-, -, -, -, -, -, hG⟩ := hpt x hx
    rw [hL]
    exact hG y
  have hx₀O₁ : x₀ ∈ O₁ := by
    refine ⟨⟨hx₀O, ⟨?_, mem_univ _⟩, ?_⟩, hx₀N⟩
    · change α x₀ ∈ P
      rw [hαx₀]
      refine ⟨⟨⟨⟨ha₁B, ha₁S⟩, ha₂B⟩, ha₀Bu⟩, ?_⟩
      rw [mem_ball_zero_iff]
      exact haρ
    · change dist ((α x₀, x₀.1) : (ℂ × ℂ) × (E2 × E2 × E2)) u₀ < ε / 4
      rw [hαx₀, dist_self]; positivity
  -- `v(x(τ p_n)) = v_n` along the sequence
  have hvn : ∀ᶠ n in atTop, (F (xs n)).2 = (ps n).down.1.2 := by
    filter_upwards [hxt.eventually (hO₁o.mem_nhds hx₀O₁), hαn, hTGn] with n hxn hn hTn
    have hπ := hproj (xs n) hxn
    rw [hn.2.1] at hπ
    obtain ⟨ha₁0, ha₂0⟩ := p1cst_V_ne_zero hr' hrR' h₂ (hpV n)
    refine p1ci_inj11 C h1 hL hβ κ (hmem n).1 hπ (hmem n).2.1 ha₁0 ha₂0 (funext fun y => ?_)
    have e := hgl (xs n) hxn y
    rw [hn.2.1] at e
    change p1Mob κ (p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (F (xs n)).2)) stdCutoff
      (p1cstA (ps n)).1 (p1cstA (ps n)).2 y) = p1Mob κ (p1cstGl (ps n) y)
    have e' := hTn y
    rw [hn.2.1] at e'
    rw [e, e']
  have hFc : ContinuousAt F x₀ := (hFsm 0).continuousOn_base.continuousAt (hO₁o.mem_nhds hx₀O₁)
  have hFr : ‖(F x₀).2‖ ≤ r'' := by
    have hl : Tendsto (fun n => ‖(F (xs n)).2‖) atTop (𝓝 ‖(F x₀).2‖) :=
      (continuous_norm.tendsto _).comp ((continuous_snd.tendsto _).comp (hFc.tendsto.comp hxt))
    refine le_of_tendsto hl ?_
    filter_upwards [hvn] with n hn
    change ‖(F (xs n)).2‖ ≤ r''
    rw [hn]
    exact hpr n
  have hFO : F x₀ ∈ p1cuO C hβ r :=
    (p1cuO_mem_iff C hβ).2 ⟨hαn' x₀ hx₀O₁, hproj x₀ hx₀O₁, hFr.trans_lt hr'', by
      have := (hαP x₀ hx₀O₁).2
      rwa [mem_ball_zero_iff] at this⟩
  -- the inverse property at `z₀`
  set q : (ΦC).O := ULift.up ⟨F x₀, hFO⟩ with hq
  have ha₁ : (p1cstQ q).1.1.1 ≠ 0 := (hsolα x₀ (hO₁O hx₀O₁)).1.1
  have ha₂ : (p1cstQ q).1.1.2 ≠ 0 := (hsolα x₀ (hO₁O hx₀O₁)).2.1.1
  have hW : p1cstWq τ (p1cstQ q) ha₁ ha₂ = p1csW τ (α x₀).2 := p1cstW_eq_csW τ _ _ _ _
  obtain ⟨hqV, hqτ⟩ := (p1cst_tau_iff_gl hr' hrR' h₂ q ha₁ ha₂ z₀).2 fun y => by
    rw [hW]
    change p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (F x₀).2)) stdCutoff (α x₀).1 (α x₀).2
      (p1csTh τ (α x₀).2 y) = _
    rw [hgl x₀ hx₀O₁]
    have e := p1cvTg_Th τ κ p₀ (α x₀).1 (α x₀).2 x₀.1 (p1H0Sec hAs δs h0s hmonos x₀.2.1) y
    rw [hcf₀] at e
    exact e
  exact ⟨q, hqV, hqτ⟩

end Lim

end GWMemoir
