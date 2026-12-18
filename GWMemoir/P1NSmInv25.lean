import GWMemoir.P1NSmInv24

/-!
# The inverse chart map `Ψ_sm → N_s`: the local inverse at every point of the overlap

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2` (`β = stdCutoff`).

At `q₀ ∈ V`, with `z₀ = τ(q₀) = (p₀, ξ₀)` and chart point `x₀ = (ψ_{p₀}(p₀), ξ₀)`:

* the gluing parameter `α` near `x₀` (`p1nst_exists_aOf`), the neck family `Γ`
  (`p1nse_exists_neckFam`, `θ = p1neTh`), the family `U` (`p1nse_exists_xiFam`);
* the target map at `x₀` is the glued map of `q₀` (`p1nfi_tg_x₀`), so the margin is positive
  there and at least `2m` on a neighbourhood (`p1nfi_margin`); a bump `ρ` with `ρ = 1` near
  `(a₀, ψ_{p₀}(p₀))`;
* `v(x₀) = η_{q₀}` (`p1nfi_eu_eq`), so `|v(x)| < r` near `x₀`;
* **`p1nfi_amb`**: the ambient data `P1nfiAmb` at `q₀`, and **`p1nst_invLoc`**: `P1nstInvLoc ΦN Φs`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Inv

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **At `x₀` the target map is the glued map of `q₀`.** -/
theorem p1nfi_tg_x₀ {q₀ : (ΦN).O} (hq₀ : q₀ ∈ p1nstV (ΦN) (Φs)) (ha₀ : q₀.down.1.1 ∈ t4kΛ)
    (y : S2) :
    p1neTg s c (p1nstTau (ΦN) (Φs) q₀).1 q₀.down.1.1
        (p1nstX hr' hrR' h₂ (p1nstTau (ΦN) (Φs) q₀).1 (p1nstTau (ΦN) (Φs) q₀)).1
        (p1H0Sec hAs δs h0s hmonos
          (p1nstX hr' hrR' h₂ (p1nstTau (ΦN) (Φs) q₀).1 (p1nstTau (ΦN) (Φs) q₀)).2.1) y =
      p1NGl stdCutoff q₀.down.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD q₀.down.1.2)) y := by
  set z₀ := p1nstTau (ΦN) (Φs) q₀
  have hgl := (p1nst_tau_iff_gl s h hS h1 hN hr' hrR' h₂ q₀ ha₀ z₀).1 ⟨hq₀, rfl⟩
  have hcf : p1nsiCf z₀.1 (extChartAt p1I3 z₀.1 z₀.1) = z₀.1 :=
    (extChartAt p1I3 z₀.1).left_inv (mem_extChartAt_source z₀.1)
  have e1 := p1neTg_Th s c z₀.1 q₀.down.1.1 (extChartAt p1I3 z₀.1 z₀.1)
    (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z₀).1) (p1nseThi s q₀.down.1.1 y)
  rw [p1nsTh_p1nseThi, hcf] at e1
  have e2 := hgl (p1nseThi s q₀.down.1.1 y)
  rw [p1nsTh_p1nseThi] at e2
  exact e1.trans e2.symm

/-- `θ = cut(3/5, 4/5)` vanishes at height `≤ -1/2`. -/
lemma p1nfi_th0 (y : S2) (hy : p1nsHt y ≤ -1 / 2) : p1neTh y = 0 :=
  p1nsCut_eq_zero (by norm_num) (by linarith)

/-- `θ = cut(3/5, 4/5)` is `1` at height `≥ 9/10`. -/
lemma p1nfi_th1 (y : S2) (hy : 9 / 10 ≤ p1nsHt y) : p1neTh y = 1 :=
  p1nsCut_eq_one (by norm_num) (by linarith)

include hδ0 in
/-- **The ambient data of the inverse at every point of the overlap**, for a radius `r'` within
the range of the gluing parameter (`p1nsiRad`) and an atlas of `sphere3` with open cores. -/
theorem p1nfi_amb (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As)
    {q₀ : (ΦN).O} (hq₀ : q₀ ∈ p1nstV (ΦN) (Φs)) :
    P1nfiAmb s h hS h1 hN hr' hrR' h₂ q₀ := by
  set z₀ := p1nstTau (ΦN) (Φs) q₀ with hz₀
  set p₀ := z₀.1 with hp₀
  set x₀ := p1nstX hr' hrR' h₂ p₀ z₀ with hx₀
  set a₀ := q₀.down.1.1 with ha₀
  obtain ⟨i, O, S, α, hO, hx₀O, -, ha₀S, hSΛ, hαx₀, hsolα, -, hsm⟩ :=
    p1nst_exists_aOf s h hS h1 hN hr' hrR' h₂ hrad hcov hq₀
  have ha₀Λ : a₀ ∈ t4kΛ := hSΛ ha₀S
  have hmem₀ := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 q₀.down.2
  -- the two families and the gluing data
  obtain ⟨B, hBo, ha₀B, hBp, Γ, hΓf, hΓr⟩ := p1nse_exists_neckFam hA h1 hG δ h0 hmono hδ0
    (Bs := p1nsCst E2 As) δs h0s hmonos (contMDiff_p1nsCut _ _) p1nfi_th0 p1nfi_th1 ha₀Λ
    hmem₀.1
  have hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ := hΓr
  obtain ⟨Bu, hBuo, ha₀Bu, -, U, hUf, hUr⟩ := p1nse_exists_xiFam As δs h0s hmonos s ha₀Λ
  have hUr' : P1nfiXiRep δs h0s hmonos s U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- `α` near `x₀`
  have hαc : ContinuousOn α O := (hsm 0).continuousOn_base
  have hαat : ContinuousAt α x₀ := hαc.continuousAt (hO.mem_nhds hx₀O)
  have hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ t4kΛ :=
    Filter.mem_of_superset (hO.mem_nhds hx₀O) fun x hx => hSΛ (hsolα x hx).1
  have hw₀ : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  -- the margin
  have hTG : ∀ y, p1neTg s c p₀ (α x₀) x₀.1 (p1H0Sec hAs δs h0s hmonos x₀.2.1) y =
      p1NGl stdCutoff a₀ (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD q₀.down.1.2)) y := by
    intro y
    rw [hαx₀]
    exact p1nfi_tg_x₀ s h hS h1 hN hr' hrR' h₂ hq₀ ha₀Λ y
  have hpos : ∀ y, 0 < p1nfiMg hAs δs h0s hmonos s c p₀ α x₀ y := fun y => by
    unfold p1nfiMg
    rw [hTG y]
    exact p1nfi_margin_pos isCutoff_stdCutoff ha₀Λ _ y
  obtain ⟨m, hm, N, hNo, hx₀N, hNm⟩ :=
    p1nfi_margin hAs δs h0s hmonos s c p₀ hαat hαΛ hw₀ hpos
  -- the bump
  set u₀ : ℂ × (E2 × E2 × E2) := (a₀, x₀.1) with hu₀
  have hu₀L : u₀ ∈ p1neLamU p₀ := ⟨ha₀Λ, hw₀⟩
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 (isOpen_p1neLamU p₀) u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (φb : ℂ × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : ℂ × (E2 × E2 × E2) → ℝ) ⊆ p1neLamU p₀ := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  -- the open set `O₁`
  set O₁ : Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)) 0) :=
    (O ∩ (fun x => ((α x, x.1) : ℂ × (E2 × E2 × E2))) ⁻¹'
      ((B ∩ Bu) ×ˢ univ ∩ Metric.ball u₀ (ε / 4))) ∩ N with hO₁
  have hpc : ContinuousOn (fun x : ((ScBanach.const (E2 × E2 × E2)).prod
      (p1H0 hAs δs h0s hmonos)) 0 => ((α x, x.1) : ℂ × (E2 × E2 × E2))) O :=
    hαc.prodMk continuous_fst.continuousOn
  have hO₁o : IsOpen O₁ :=
    (hpc.isOpen_inter_preimage hO (((hBo.inter hBuo).prod isOpen_univ).inter
      Metric.isOpen_ball)).inter hNo
  have hO₁O : O₁ ⊆ O := fun x hx => hx.1.1
  have hαB : MapsTo α O₁ B := fun x hx => hx.1.2.1.1.1
  have hαBu : MapsTo α O₁ Bu := fun x hx => hx.1.2.1.1.2
  have hρ1 : ∀ x ∈ O₁, (φb : ℂ × (E2 × E2 × E2) → ℝ) (α x, x.1) = 1 := fun x hx =>
    φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.1.2.2)
  have hαsm : IsScSmooth (F := ScBanach.const ℂ) O₁ α :=
    hsm.of_subset (p1nfi_isScDomain hO₁o) hO₁O
  set gF := p1neCoef s c p₀ As hρ hρs hm (p1neFv s c p₀) fun _ => p1neFv_smooth
  set gZ := p1neCoef s c p₀ As hρ hρs hm (p1neZv s c p₀) fun _ => p1neZv_smooth
  set F := p1nfiFm hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α with hFdef
  have hFsm : IsScSmooth O₁ F :=
    isScSmooth_p1nfiFm hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ hO₁o hαsm hBuo hαBu
      (fun n => (hUf n).mono subset_rfl) hBo hαB hΓ hΓf
  -- the facts at a point of `O₁`
  have hpt : ∀ x ∈ O₁, _ := fun x hx =>
    p1nfi_pt hA δ h0 hmono hD h1 hAs δs h0s hmonos GB s c p₀ hρ hρs hm U Γ hΓ hUr'
      (fun a ha => (hBp a ha).1) (hαB hx) (hαBu hx) (hρ1 x hx) (hNm x hx.2)
      (by
        obtain ⟨-, hys, -, hGv⟩ := hsolα x (hO₁O hx)
        rwa [p1nsiGv_chart hAs δs h0s hmonos i p₀ x hys] at hGv)
  have hproj : ∀ x ∈ O₁, p1NProj hA δ h0 hmono hD hG hσ hβ (α x) (F x).2 = (F x).2 := by
    intro x hx
    obtain ⟨hv, hvx, hNk, -, -, -⟩ := hpt x hx
    change p1NProj hA δ h0 hmono hD hG hσ hβ (α x)
      (p1nfiV hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α x) =
        p1nfiV hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α x
    rw [hvx]
    exact p1ne_proj hG hσ (hBp _ (hαB hx)).1.1 (hBp _ (hαB hx)).2 hNk hv
  have hgl : ∀ x ∈ O₁, ∀ y, p1NGl stdCutoff (α x) (p1NPre p1NLoc
      (p1NEta hA δ h0 hmono hD (F x).2)) y =
        p1neTg s c p₀ (α x) x.1 (p1H0Sec hAs δs h0s hmonos x.2.1) y := by
    intro x hx y
    obtain ⟨hv, hvx, hNk, hvF, hT, himg⟩ := hpt x hx
    change p1NGl stdCutoff (α x) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD
      (p1nfiV hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α x))) y = _
    rw [hvx]
    exact p1ne_gl_vec h1 (hBp _ (hαB hx)).1 hT himg hvF hNk hv y
  -- `v(x₀) = η_{q₀}`
  have hx₀O₁ : x₀ ∈ O₁ := by
    refine ⟨⟨hx₀O, ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩, hx₀N⟩
    · change α x₀ ∈ B
      rw [hαx₀]; exact ha₀B
    · change α x₀ ∈ Bu
      rw [hαx₀]; exact ha₀Bu
    · change dist ((α x₀, x₀.1) : ℂ × (E2 × E2 × E2)) u₀ < ε / 4
      rw [hαx₀, dist_self]; positivity
  have hv₀ : (F x₀).2 = q₀.down.1.2 := by
    have hπ := hproj x₀ hx₀O₁
    rw [hαx₀] at hπ
    refine p1nfi_eu_eq (hσ := hσ) (hβ := isCutoff_stdCutoff) h1 ha₀Λ.1 hmem₀.1 hπ hmem₀.2.1
      fun y => ?_
    have e := hgl x₀ hx₀O₁ y
    rw [hαx₀] at e
    rw [e, ← hαx₀, hTG y]
  -- the open set `O'`
  set O' := O₁ ∩ F ⁻¹' {p | ‖p.2‖ < r} with hO'
  have hO'o : IsOpen O' :=
    (hFsm 0).continuousOn_base.isOpen_inter_preimage hO₁o
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hx₀O' : x₀ ∈ O' := ⟨hx₀O₁, by
    change ‖(F x₀).2‖ < r
    rw [hv₀]; exact hmem₀.2.2⟩
  have hFO : ∀ x ∈ O', F x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r := fun x hx =>
    (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
      ⟨(hBp _ (hαB hx.1)).2, hproj x hx.1, hx.2⟩
  refine ⟨O', F, hO'o, hx₀O', hFsm.of_subset (p1nfi_isScDomain hO'o) inter_subset_left, hFO,
    fun z hz hzO => ?_⟩
  -- the inverse property
  set x := p1nstX hr' hrR' h₂ p₀ z
  have hx : x ∈ O₁ := hzO.1
  obtain ⟨hv, hvx, hNk, hvF, hT, himg⟩ := hpt x hx
  have hπ : p1NProj hA δ h0 hmono hD hG hσ hβ (α x) (p1neEu hD hv) = p1neEu hD hv := by
    rw [← hvx]; exact hproj x hx
  have hr : ‖p1neEu hD hv‖ < r := by rw [← hvx]; exact hzO.2
  have hcf : p1nsiCf p₀ x.1 = z.1 :=
    (extChartAt p1I3 p₀).left_inv (by rw [extChartAt_source]; exact hz)
  have hTz : ∀ y, p1neTg s c p₀ (α x) x.1 (p1H0Sec hAs δs h0s hmonos x.2.1)
      (p1nsTh s (α x) y) = p1MobInv c (p1Mob z.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos
        (p1ssXi hAs δs h0s hmonos z).1) y)) := fun y => by
    rw [p1neTg_Th, hcf]
    rfl
  have hV := p1ne_mem_V s h hS h1 hN hr' hrR' h₂ (hBp _ (hαB hx)).1 (hBp _ (hαB hx)).2 hT himg
    hvF hNk hv hπ hr z hTz
  have e : (ULift.up ⟨F x, hFO x hzO⟩ : (ΦN).O) =
      p1neQ s h hS h1 hN (haut := haut) (hBp _ (hαB hx)).2 hv hπ hr := by
    apply ULift.ext
    apply Subtype.ext
    exact Prod.ext rfl hvx
  rw [e]
  exact hV

include hδ0 in
/-- **`P1nstInvLoc ΦN Φs`**: the transition `N_s → Ψ_sm` has an sc-smooth local inverse near
every point of the overlap (`β = stdCutoff`, `r' ≤ p1nsiRad`, open cores of the atlas of
`sphere3`). -/
theorem p1nst_invLoc (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As) :
    P1nstInvLoc (ΦN) (Φs) :=
  p1nst_invLoc_of_amb s h hS h1 hN hr' hrR' h₂ fun _ hq₀ =>
    p1nfi_amb s h hS h1 hN hr' hrR' h₂ hrad hcov hq₀

end Inv

end GWMemoir
