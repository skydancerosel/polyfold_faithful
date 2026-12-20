import GWMemoir.P1GlGl32

/-!
# The one-node chart into the model at a smooth centre: the local inverse

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 and
Theorem 3.13 (pp. 69–75), for genus `0`, three marked points and `Q = S²`; continued from
`GWMemoir.P1GlGl32`.

Let `x₀ = (a₀, η₀)` be a point of `O = p1NO r` of `N_s` with `a₀ ≠ 0`, at a centre `c` with the
radius condition `P1g18Rad` at `r`, and let `u` be a smooth centre with an atlas `As` as in
`p1g27_exists_centre` (`P1g26Atlas`) such that the glued map `T_{x₀}` of `x₀` lies in the
hemispheres of `u`.  Let `v₀` be the point of the model at `u` representing `ex_u⁻¹ ∘ T_{x₀}`.

**`p1g33_inv`**: there are an open `O' ∋ v₀` of the model and a map `F`, sc-smooth on `O'` with
values in `O`, with `F(v) = (a, η)`, `a ≠ 0` and `T_{F(v)}(y) = ex(u(y), ξ_v(y))` for all `y`
and `v ∈ O'`.  The construction:

* the disc `i` with `y*(a₀)` in its open core, and the base point of `y♯` there
  (`p1g26_base`); the gluing parameter `α(v)` (`p1g27_exists_aOf`), with
  `ex(u(y*(α v)), ξ_v(y*(α v))) = M_c(e₁)`;
* the neck family `Γ` (`p1nse_exists_neckFam`), the family `U` of `p1g29_exists_xiFam`, glue
  data, the margin (`p1g32_margin`, positive at `v₀` since `T'_{v₀}` is the glued map of `x₀`), a
  bump `ρ` at `(a₀, 0)`;
* `F = p1g31Fm`, sc-smooth (`isScSmooth_p1g31Fm`); at every point `F(v)` lies in `E_{u₀}`, is
  fixed by the projection, and has the glued map `T'_v` (`p1g32_pt`, `p1ne_gl_vec`);
  `F(v₀) = x₀` (`p1nfi_eu_eq`), so `‖F(v)‖ < r` near `v₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Inv

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)

/-- Continuity of `v ↦ y*(α v)` at a point where `α` is continuous with value in `Λ`. -/
theorem p1g33_continuousAt_Ys {X : Type*} [TopologicalSpace X] (s : Fin 3) {α : X → ℂ} {x : X}
    (hα : ContinuousAt α x) (h : α x ∈ t4kΛ) : ContinuousAt (fun v => p1nsiYs s (α v)) x := by
  have h2 : ContinuousAt (p1nsW s) (α x) := (contMDiffAt_p1nsW s h).continuousAt
  have h3 : Continuous (fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) :=
    contMDiff_p1MobInv.continuous
  exact h3.continuousAt.comp (f := fun v => (p1nsW s (α v), -pt 2))
    ((h2.comp hα).prodMk continuousAt_const)

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos

include hδ0 hAs in
/-- **The local inverse of the chart of `N_s` into the model at a smooth centre.** -/
theorem p1g33_inv (hat : P1g26Atlas uC As) (s : Fin 3) (h1 : ∀ j, A.s0 j = 1)
    (hR : P1g18Rad hA δ h0 hmono hD r)
    (x₀ : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x₀.1.1 ≠ 0)
    (hh₀ : ∀ y, p1g14Tx c hA δ h0 hmono hD s x₀.1 y ∈ ncM_hemi (uC y))
    {v₀ : (p1g14C hu As hDu δs h0s hmonos).W 0}
    (hc₀ : IsContSection (X := sphere3) uC (p1g6Eta uC (p1g14Tx c hA δ h0 hmono hD s x₀.1)))
    (hr₀ : IsRep (p1g6Eta uC (p1g14Tx c hA δ h0 hmono hD s x₀.1)) v₀.1) :
    ∃ (O' : Set ((p1g14C hu As hDu δs h0s hmonos).W 0))
      (F : (p1g14C hu As hDu δs h0s hmonos).W 0 →
        ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0),
      IsOpen O' ∧ v₀ ∈ O' ∧
      IsScSmooth (E := (p1g14C hu As hDu δs h0s hmonos).W)
        (F := (ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) O' F ∧
      ∃ hFO : ∀ v ∈ O', F v ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r,
        ∀ v ∈ O', (F v).1 ≠ 0 ∧ ∀ y, p1g14Tx c hA δ h0 hmono hD s (F v) y =
          ncM_localAddition.ex ⟨uC y, p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v y⟩ := by
  have ha₀Λ : x₀.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ x₀ ha0
  have hmem₀ := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x₀.2
  have hsec₀ : p1g20Sec CC v₀ = p1g6Eta uC (p1g14Tx c hA δ h0 hmono hD s x₀.1) :=
    p1g20Sec_eq hc₀ hr₀
  have hex₀ : ∀ y, ncM_localAddition.ex ⟨uC y, p1g20Sec CC v₀ y⟩ =
      p1g14Tx c hA δ h0 hmono hD s x₀.1 y := fun y => by
    rw [hsec₀]; exact p1g6_ex_eta hh₀ y
  -- the disc
  obtain ⟨i, hys', hball'⟩ := hat.1 (p1nsiYs s x₀.1.1)
  have hys : p1nsiYs s x₀.1.1 ∈ (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).source := hys'
  have hball : extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (p1nsiYs s x₀.1.1) ∈
      ball (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) ((CC).A.center i)) ((CC).A.ε i / 4) := hball'
  have hpos' : ∀ w ∈ ball (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) ((CC).A.center i)) ((CC).A.ε i / 4),
      0 < inner ℝ (((CC).u ((extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).symm w) : S2) : E3)
        (((CC).u ((CC).A.center i) : S2) : E3) := fun w hw =>
    hat.2 i w (ball_subset_ball (by change As.ε i / 4 ≤ As.ε i; linarith [As.ε_pos i]) hw)
  have hsrcU : ∀ w ∈ ball (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) ((CC).A.center i)) ((CC).A.ε i / 4),
      w ∈ S2DegLin.s2UDom (CC).u ((CC).A.center i) := fun w hw => by
    change (CC).u ((extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).symm w) ∈ (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source
    rw [p1g26_mem_source_iff]
    intro he
    have h2 := hpos' w hw
    rw [he, show ((-(CC).u ((CC).A.center i) : S2) : E3) = -(((CC).u ((CC).A.center i) : S2) : E3) from rfl, inner_neg_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ((CC).u ((CC).A.center i))] at h2
    norm_num at h2
  have hcore₀ : extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (p1nsiYs s x₀.1.1) ∈ p1g23O CC i :=
    (p1g30_mem_core_iff (C := CC) i _).2 hball
  have hq₀ : (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).symm (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (p1nsiYs s x₀.1.1)) =
      p1nsiYs s x₀.1.1 := (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).left_inv hys
  have hUd₀ : extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (p1nsiYs s x₀.1.1) ∈ S2DegLin.s2UDom (CC).u ((CC).A.center i) :=
    hsrcU _ hball
  have hpos₀ : 0 ≤ inner ℝ (((CC).u (p1nsiYs s x₀.1.1) : S2) : E3) (((CC).u ((CC).A.center i) : S2) : E3) := by
    have h2 := hpos' _ hball
    rw [hq₀] at h2
    exact h2.le
  obtain ⟨hok, hinj, hτ⟩ := p1g26_base (C := CC) s hR x₀ ha0 i hh₀ hc₀ hr₀ hys hcore₀ hUd₀ hpos₀
  have hMsrc : p1Mob c (pt 1) ∈ (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source := by
    have h2 := (p1g26_P_mem_iff (C := CC) i hh₀ hc₀ hr₀ hUd₀).1 hok.2.2
    rwa [hq₀, p1g26_Tx_Ys s x₀ ha0] at h2
  obtain ⟨O, S, e, α, hO, hv₀O, -, -, hSΛ, -, hαv₀, hsolα, -, hsm⟩ :=
    p1g27_exists_aOf (C := CC) i s ha₀Λ hys hok hinj hτ
  -- the two families and the glue data
  obtain ⟨B, hBo, ha₀B, hBp, Γ, hΓf, hΓr⟩ := p1nse_exists_neckFam hA h1 hG δ h0 hmono hδ0
    (Bs := p1nsCst E2 As) δs h0s hmonos (contMDiff_p1nsCut _ _) p1nfi_th0 p1nfi_th1 ha₀Λ
    hmem₀.1
  have hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ := hΓr
  obtain ⟨Bu, hBuo, ha₀Bu, -, U, hUf, hUr⟩ := p1g29_exists_xiFam hu As hDu δs h0s hmonos s ha₀Λ
  have hUr' : P1g32XiRep δs h0s hmonos hDu s U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- `α` near `v₀`
  have hαc : ContinuousOn α O := (hsm 0).continuousOn_base
  have hαat : ContinuousAt α v₀ := hαc.continuousAt (hO.mem_nhds hv₀O)
  have hαΛ : ∀ᶠ v in 𝓝 v₀, α v ∈ t4kΛ :=
    Filter.mem_of_superset (hO.mem_nhds hv₀O) fun v hv => hSΛ (hsolα v hv).1
  -- the margin
  have hTG : ∀ y, p1g28Tg s c uC x₀.1.1 (p1g20Sec CC v₀) y =
      p1NGl stdCutoff x₀.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x₀.1.2)) y := by
    intro y
    rw [p1g28Tg]
    refine (congrArg (p1MobInv c) (hex₀ (p1nseThi s x₀.1.1 y))).trans ?_
    rw [p1g30_Tx_gl s x₀ ha0, p1nsTh_p1nseThi, p1MobInv_p1Mob]
  have hpos : ∀ y, 0 < p1g32Mg δs h0s hmonos hu hDu s c α v₀ y := fun y => by
    unfold p1g32Mg
    rw [hαv₀, hTG y]
    exact p1nfi_margin_pos isCutoff_stdCutoff ha₀Λ _ y
  obtain ⟨m, hm, N, hNo, hv₀N, hNm⟩ := p1g32_margin δs h0s hmonos hu hDu s c hαat hαΛ hpos
  -- the solution `y*(α v)`
  have hYc : ContinuousAt (fun v => p1nsiYs s (α v)) v₀ :=
    p1g33_continuousAt_Ys s hαat (by rw [hαv₀]; exact ha₀Λ)
  have hev1 : ∀ᶠ v in 𝓝 v₀, extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (p1nsiYs s (α v)) ∈ p1g23O CC i := by
    have hchc : ContinuousAt (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)) (p1nsiYs s (α v₀)) := by
      rw [hαv₀]; exact continuousAt_extChartAt' hys
    have hm' : extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (p1nsiYs s (α v₀)) ∈ p1g23O CC i := by
      rw [hαv₀]; exact hcore₀
    exact (ContinuousAt.comp (f := fun v => p1nsiYs s (α v)) hchc hYc).preimage_mem_nhds ((isOpen_p1g23O CC i).mem_nhds hm')
  have hev2 : ∀ᶠ v in 𝓝 v₀, ncM_localAddition.ex ⟨uC (p1nsiYs s (α v)),
      p1g20Sec CC v (p1nsiYs s (α v))⟩ ∈ (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source := by
    have hc2 : ContinuousAt (fun v => (ncM_localAddition.ex ⟨uC (p1nsiYs s (α v)),
        p1g20Sec CC v (p1nsiYs s (α v))⟩ : S2)) v₀ :=
      ContinuousAt.comp (x := v₀)
        (g := fun q : (CC).W 0 × S2 => (ncM_localAddition.ex ⟨uC q.2, p1g20Sec CC q.1 q.2⟩ : S2))
        (f := fun v => (v, p1nsiYs s (α v))) (p1g30_continuous_ex₂ (C := CC)).continuousAt
        (continuousAt_id.prodMk hYc)
    have hm' : ncM_localAddition.ex ⟨uC (p1nsiYs s (α v₀)),
        p1g20Sec CC v₀ (p1nsiYs s (α v₀))⟩ ∈ (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source := by
      have e := (hex₀ (p1nsiYs s x₀.1.1)).trans (p1g26_Tx_Ys s x₀ ha0)
      rw [hαv₀]
      exact (congrArg (fun w : S2 => w ∈ (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source)
        e).mpr hMsrc
    exact hc2.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hm')
  obtain ⟨N₂, hN₂s, hN₂o, hv₀N₂⟩ := _root_.mem_nhds_iff.1 (hev1.and hev2)
  have hT1of : ∀ v ∈ O, v ∈ N₂ → ncM_localAddition.ex ⟨uC (p1nsiYs s (α v)),
      p1g20Sec CC v (p1nsiYs s (α v))⟩ = p1Mob c (pt 1) := by
    intro v hv hv2
    obtain ⟨h1v, h2v⟩ := hN₂s hv2
    obtain ⟨-, hysv, -, hWv⟩ := hsolα v hv
    have hb : extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (p1nsiYs s (α v)) ∈
        ball (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) ((CC).A.center i)) ((CC).A.ε i / 4) :=
      (p1g30_mem_core_iff (C := CC) i _).1 h1v
    have hU := hsrcU _ hb
    have hq : (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).symm (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (p1nsiYs s (α v))) =
        p1nsiYs s (α v) := (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).left_inv hysv
    have e1 : p1g24W i v (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (p1nsiYs s (α v))) =
        extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i)) (ncM_localAddition.ex ⟨(CC).u (p1nsiYs s (α v)),
          p1g20Sec CC v (p1nsiYs s (α v))⟩) := by
      change extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i)) (s2Ex ((CC).u ((CC).A.center i))
        (S2DegLin.s2U (CC).u ((CC).A.center i) _, S2DegLin.s2C (CC).u ((CC).A.center i) (p1g20Sec CC v) _)) = _
      rw [S2DegLin.s2Ex_s2C _ hU]
      exact congrArg (fun y => extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))
        (ncM_localAddition.ex ⟨(CC).u y, p1g20Sec CC v y⟩)) hq
    rw [hWv] at e1
    exact ((extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).injOn hMsrc h2v e1).symm
  -- the bump
  set u₀ : ℂ × (E2 × E2 × E2) := (x₀.1.1, 0) with hu₀
  have hu₀L : u₀ ∈ p1g28LamU := ha₀Λ
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 isOpen_p1g28LamU u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (φb : ℂ × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : ℂ × (E2 × E2 × E2) → ℝ) ⊆ p1g28LamU := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  -- the open set `O₁`
  set O₁ : Set ((CC).W 0) :=
    ((O ∩ (fun v => ((α v, 0) : ℂ × (E2 × E2 × E2))) ⁻¹'
      ((B ∩ Bu) ×ˢ univ ∩ Metric.ball u₀ (ε / 4))) ∩ N) ∩ N₂ with hO₁
  have hpc : ContinuousOn (fun v : (CC).W 0 => ((α v, 0) : ℂ × (E2 × E2 × E2))) O :=
    hαc.prodMk continuousOn_const
  have hO₁o : IsOpen O₁ :=
    ((hpc.isOpen_inter_preimage hO (((hBo.inter hBuo).prod isOpen_univ).inter
      Metric.isOpen_ball)).inter hNo).inter hN₂o
  have hO₁O : O₁ ⊆ O := fun v hv => hv.1.1.1
  have hαB : MapsTo α O₁ B := fun v hv => hv.1.1.2.1.1.1
  have hαBu : MapsTo α O₁ Bu := fun v hv => hv.1.1.2.1.1.2
  have hρ1 : ∀ v ∈ O₁, (φb : ℂ × (E2 × E2 × E2) → ℝ) (α v, 0) = 1 := fun v hv =>
    φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hv.1.1.2.2)
  have hαsm : IsScSmooth (F := ScBanach.const ℂ) O₁ α :=
    hsm.of_subset (p1nfi_isScDomain hO₁o) hO₁O
  set gF := p1g28Coef s c hu As hρ hρs hm (p1g28Fv s c uC) fun _ => p1g28Fv_smooth hu
  set gZ := p1g28Coef s c hu As hρ hρs hm (p1g28Zv s c uC) fun _ => p1g28Zv_smooth hu
  set F := p1g31Fm hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α with hFdef
  have hFsm : IsScSmooth O₁ F :=
    isScSmooth_p1g31Fm hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ hO₁o hαsm hBuo
      hαBu hUf hBo hαB hΓ hΓf
  -- the facts at a point of `O₁`
  have hpt : ∀ v ∈ O₁, _ := fun v hv =>
    p1g32_pt hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu s c hρ hρs hm U Γ hΓ hUr'
      (fun a ha => (hBp a ha).1) (hαB hv) (hαBu hv) (hρ1 v hv) (hNm v hv.1.2)
      (hT1of v (hO₁O hv) hv.2)
  have hproj : ∀ v ∈ O₁, p1NProj hA δ h0 hmono hD hG hσ hβ (α v) (F v).2 = (F v).2 := by
    intro v hv
    obtain ⟨hvv, hvx, hNk, -, -, -⟩ := hpt v hv
    change p1NProj hA δ h0 hmono hD hG hσ hβ (α v)
      (p1g31V hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α v) =
        p1g31V hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α v
    rw [hvx]
    exact p1ne_proj hG hσ (hBp _ (hαB hv)).1.1 (hBp _ (hαB hv)).2 hNk hvv
  have hgl : ∀ v ∈ O₁, ∀ y, p1NGl stdCutoff (α v) (p1NPre p1NLoc
      (p1NEta hA δ h0 hmono hD (F v).2)) y = p1g28Tg s c uC (α v) (p1g20Sec CC v) y := by
    intro v hv y
    obtain ⟨hvv, hvx, hNk, hvF, hT, himg⟩ := hpt v hv
    change p1NGl stdCutoff (α v) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD
      (p1g31V hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α v))) y = _
    rw [hvx]
    exact p1ne_gl_vec h1 (hBp _ (hαB hv)).1 hT himg hvF hNk hvv y
  -- `F(v₀) = x₀`
  have hv₀O₁ : v₀ ∈ O₁ := by
    refine ⟨⟨⟨hv₀O, ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩, hv₀N⟩, hv₀N₂⟩
    · change α v₀ ∈ B
      rw [hαv₀]; exact ha₀B
    · change α v₀ ∈ Bu
      rw [hαv₀]; exact ha₀Bu
    · change dist ((α v₀, 0) : ℂ × (E2 × E2 × E2)) u₀ < ε / 4
      rw [hαv₀, dist_self]; positivity
  have hv₀' : (F v₀).2 = x₀.1.2 := by
    have hπ := hproj v₀ hv₀O₁
    rw [hαv₀] at hπ
    refine p1nfi_eu_eq (hσ := hσ) (hβ := isCutoff_stdCutoff) h1 ha₀Λ.1 hmem₀.1 hπ hmem₀.2.1
      fun y => ?_
    have e := hgl v₀ hv₀O₁ y
    rw [hαv₀] at e
    rw [e]
    exact hTG y
  -- the open set `O'`
  set O' := O₁ ∩ F ⁻¹' {p | ‖p.2‖ < r} with hO'
  have hO'o : IsOpen O' :=
    (hFsm 0).continuousOn_base.isOpen_inter_preimage hO₁o
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hv₀O' : v₀ ∈ O' := ⟨hv₀O₁, by
    change ‖(F v₀).2‖ < r
    rw [hv₀']; exact hmem₀.2.2⟩
  have hFO : ∀ v ∈ O', F v ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r := fun v hv =>
    (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
      ⟨(hBp _ (hαB hv.1)).2, hproj v hv.1, hv.2⟩
  refine ⟨O', F, hO'o, hv₀O', hFsm.of_subset (p1nfi_isScDomain hO'o) inter_subset_left, hFO,
    fun v hv => ⟨(hBp _ (hαB hv.1)).1.1, fun y => ?_⟩⟩
  have ha0v : (⟨F v, hFO v hv⟩ : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r).1.1 ≠ 0 :=
    (hBp _ (hαB hv.1)).1.1
  rw [p1g30_Tx_gl s ⟨F v, hFO v hv⟩ ha0v y]
  change p1Mob c (p1NGl stdCutoff (α v) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (F v).2))
    (p1nsTh s (α v) y)) = _
  rw [hgl v hv.1, p1g28Tg_Th, p1Mob_p1MobInv]

end Inv

end GWMemoir
