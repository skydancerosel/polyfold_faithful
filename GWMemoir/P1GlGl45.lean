import GWMemoir.P1GlGl44

/-!
# The chart of `D₁₂₃` into the model at a smooth centre: the local inverse

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl44`.

**`p1g45_inv`**: let `q₀` be a point of `T_j` with `a₀ ≠ 0`, under the radius conditions
`P1g39Rad` at `e₀` and `e₁` for the radius of `T_j`, and let the glued point `T_{q₀}` be
represented at `v₀` in the model at a smooth centre `u` with an atlas as in
`p1g26_exists_atlas`.  There are an open `O' ∋ v₀` and an sc-smooth `F` from `O'` to the cut set
of `T_j` with `T_{F v} = ex(u, ξ_v)` for every `v ∈ O'`.  As `p1g33_inv` for the one-node charts,
with the two base points `Θ_T⁻¹(eⱼ)` (`p1g40_base`), the parameters `(a, κ)` of
`p1g41_exists_aOf`, and the ambient map of `GWMemoir.P1GlGl43` into `E_c`; the point of the cut
set as in `p1tfi_amb` for the identity centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Inv

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)

set_option quotPrecheck false in
local notation "CC" => p1g14C hu As hDu δs h0s hmonos
set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)

/-- **The glued point at a point of the cut set**: for `z` in the cut set of `T_j` with
`a ≠ 0` and the glued map of `η_z` equal to `T'`, `T_z(y) = M_c(T'(Θ_T y))`. -/
theorem p1g45_Tx_of (j : Fin nT) (z : ET 0)
    (hz : z ∈ p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j))
    (ha : z.1.2 p1nbJ ≠ 0) {T' : S2 → S2}
    (hgl : ∀ y, p1NGl stdCutoff (z.1.2 p1nbJ) (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck D.CT)
      D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) (p1nbIncl D.CT D.hle z.2))) y = T' y)
    (y : S2) :
    p1g36Tx D.CT D.hle (D.lT j) (D.κT j) (D.cT j) z y =
      p1Mob (D.cT j) (T' (p1tsTh (D.lT j) (z.1.2 p1nbJ) (D.κT j + z.1.1) y)) := by
  have h := p1g44_Tx_gl D j (ULift.up ⟨z, hz⟩) ha y
  exact h.trans (congrArg (p1Mob (D.cT j)) (hgl _))

set_option maxHeartbeats 4000000 in
-- the proof assembles many families with large implicit arguments
include hAs in
/-- **The local inverse of the chart `T_j` into the model at a smooth centre.** -/
theorem p1g45_inv (hat : P1g26Atlas uC As) (j : Fin nT) (q₀ : (p1g2Psi D (.T j)).O)
    (ha0 : p1g2A D j q₀ ≠ 0)
    (hR0 : P1g39Rad (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) (pt 0)
      (D.rT j))
    (hR1 : P1g39Rad (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) (pt 1)
      (D.rT j))
    (hh₀ : ∀ y, p1g38Tx D j q₀ y ∈ ncM_hemi (uC y)) {v₀ : (CC).W 0}
    (hc₀ : IsContSection (X := sphere3) uC (p1g6Eta uC (p1g38Tx D j q₀)))
    (hr₀ : IsRep (p1g6Eta uC (p1g38Tx D j q₀)) v₀.1) :
    ∃ (O' : Set ((CC).W 0)) (F : (CC).W 0 → ET 0),
      IsOpen O' ∧ v₀ ∈ O' ∧ IsScSmooth (E := (CC).W) (F := ET) O' F ∧
      ∃ _ : ∀ v ∈ O', F v ∈ p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j),
        ∀ v ∈ O', (F v).1.2 p1nbJ ≠ 0 ∧ ∀ y,
          p1g36Tx D.CT D.hle (D.lT j) (D.κT j) (D.cT j) (F v) y =
            ncM_localAddition.ex ⟨uC y, p1g20Sec CC v y⟩ := by
  set Cn := D.CT with hCn
  have hβ : IsCutoff stdCutoff := isCutoff_stdCutoff
  set l := D.lT j with hl
  set c := D.cT j with hc
  set κ₀ := D.κT j with hκ₀
  set a₀ := p1g2A D j q₀ with ha₀
  set κ₁ := p1g40K D j q₀ with hκ₁
  set X₀ := p1g38X D j q₀ with hX₀
  have ha₀Λ : a₀ ∈ t4kΛ := p1g38_mem_t4kΛ D j q₀ ha0
  have hκ₁L : P1TripLam l κ₁ := p1g38_lam D j q₀
  have hmem₀ := (mem_p1NO _ _ _ _ _ _ _ _ hβ).1 X₀.2
  -- the point `q₀` in the cut set
  obtain ⟨hq₀u, hq₀ρ⟩ := q₀.down.2
  obtain ⟨hq₀κ, hq₀O, -⟩ := (p1tuO_mem_iff Cn hβ).1 hq₀u
  obtain ⟨hq₀A, -, hq₀r⟩ := (ntO_mem_iff Cn hβ).1 hq₀O
  have ha₀le : ‖a₀‖ ≤ ‖q₀.down.1.1.2‖ := norm_le_pi_norm q₀.down.1.1.2 p1nbJ
  -- the section at `v₀`
  have hsec₀ : p1g20Sec CC v₀ = p1g6Eta uC (p1g38Tx D j q₀) := p1g20Sec_eq hc₀ hr₀
  have hex₀ : ∀ y, ncM_localAddition.ex ⟨uC y, p1g20Sec CC v₀ y⟩ = p1g38Tx D j q₀ y :=
    fun y => by rw [hsec₀]; exact p1g6_ex_eta hh₀ y
  -- the two discs and base points
  set y₀ := p1tsThi l a₀ κ₁ (pt 0) with hy₀
  set y₁ := p1tsThi l a₀ κ₁ (pt 1) with hy₁
  obtain ⟨i₀, hys0, hcore0, hsrcU0, hpos0⟩ := p1g44_disc δs h0s hmonos hu hDu hat y₀
  obtain ⟨i₁, hys1, hcore1, hsrcU1, hpos1⟩ := p1g44_disc δs h0s hmonos hu hDu hat y₁
  obtain ⟨hok0, hinj0, hτ0⟩ := p1g40_base D j q₀ ha0 (Or.inl rfl) hR0 (C := CC) i₀ hh₀ hc₀ hr₀
    hys0 hcore0 (hsrcU0 _ hcore0) hpos0
  obtain ⟨hok1, hinj1, hτ1⟩ := p1g40_base D j q₀ ha0 (Or.inr rfl) hR1 (C := CC) i₁ hh₀ hc₀ hr₀
    hys1 hcore1 (hsrcU1 _ hcore1) hpos1
  have hMsrc : ∀ (i : Fin (CC).A.nd) (k : Fin 3), (k = 0 ∨ k = 1) →
      p1tsThi l a₀ κ₁ (pt k) ∈ (extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).source →
      p1g24Ok i v₀ (extChartAt 𝓘(ℝ, E2) ((CC).A.center i) (p1tsThi l a₀ κ₁ (pt k))) →
      p1Mob c (pt k) ∈ (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i))).source := by
    intro i k hk hys hok
    have h2 := (p1g26_P_mem_iff (C := CC) i hh₀ hc₀ hr₀ hok.2.1).1 hok.2.2
    rwa [(extChartAt 𝓘(ℝ, E2) ((CC).A.center i)).left_inv hys, p1g40_Tx_Ys D j q₀ ha0 hk] at h2
  have hM0 := hMsrc i₀ 0 (Or.inl rfl) hys0 hok0
  have hM1 := hMsrc i₁ 1 (Or.inr rfl) hys1 hok1
  -- the parameters
  obtain ⟨O, α, hO, hv₀O, hαv₀, hsolα, hsm⟩ :=
    p1g41_exists_aOf (C := CC) i₀ i₁ ha₀Λ hκ₁L hys0 hys1 hok0 hinj0 hτ0 hok1 hinj1 hτ1
  -- the two families and the glue data
  obtain ⟨B, hBo, ha₀B, hBp, Γ, hΓf, hΓr⟩ := p1nse_exists_neckFam (p1nb_isStdNeck Cn) D.hT1
    (p1nb_glueCharts Cn) Cn.δ Cn.h0 Cn.hmono Cn.hδ0 (Bs := p1nsCst E2 As) δs h0s hmonos
    (contMDiff_p1nsCut _ _) p1nfi_th0 p1nfi_th1 ha₀Λ hmem₀.1
  have hΓ : P1nfiNeckRep (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono As B Γ := hΓr
  obtain ⟨Bu, hBuo, ha₀Bu, -, U, hUf, hUr⟩ :=
    p1g42_exists_xiFam hu As hDu δs h0s hmonos l ha₀Λ hκ₁L
  have hUr' : P1g43XiRep δs h0s hmonos hDu l U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- `α` near `v₀`
  have hαc : ContinuousOn α O := (hsm 0).continuousOn_base
  have hαat : ContinuousAt α v₀ := hαc.continuousAt (hO.mem_nhds hv₀O)
  have hαΛ : ∀ᶠ v in 𝓝 v₀, α v ∈ p1tvΛ l :=
    Filter.mem_of_superset (hO.mem_nhds hv₀O) fun v hv => ⟨(hsolα v hv).1, (hsolα v hv).2.1⟩
  have hαv₀Λ : α v₀ ∈ p1tvΛ l := hαΛ.self_of_nhds
  -- the margin
  have hTG : ∀ y, p1g42Tg l c uC (α v₀).1 (α v₀).2 (p1g20Sec CC v₀) y =
      p1NGl stdCutoff a₀ (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono
        (p1nb_dense Cn) X₀.1.2)) y := by
    intro y
    rw [hαv₀, p1g42Tg]
    refine (congrArg (p1MobInv c) (hex₀ (p1tsThi l a₀ κ₁ y))).trans ?_
    rw [p1g44_Tx_gl D j q₀ ha0, p1g40Th_thi, p1MobInv_p1Mob]
  have hpos : ∀ y, 0 < p1g43Mg δs h0s hmonos hu hDu l c α v₀ y := fun y => by
    unfold p1g43Mg
    rw [hTG y]
    exact p1nfi_margin_pos isCutoff_stdCutoff ha₀Λ _ y
  obtain ⟨m, hm, N, hNo, hv₀N, hNm⟩ := p1g43_margin δs h0s hmonos hu hDu l c hαat hαΛ hpos
  -- the two points `Θ_T⁻¹ eⱼ` near `v₀`
  have hg0 := p1g44_continuousAt_thi l hαat hαv₀Λ (pt 0)
  have hg1 := p1g44_continuousAt_thi l hαat hαv₀Λ (pt 1)
  have hgv0 : p1tsThi l (α v₀).1 (α v₀).2 (pt 0) = y₀ := by rw [hαv₀]
  have hgv1 : p1tsThi l (α v₀).1 (α v₀).2 (pt 1) = y₁ := by rw [hαv₀]
  have hexs0 : ncM_localAddition.ex ⟨uC (p1tsThi l (α v₀).1 (α v₀).2 (pt 0)),
      p1g20Sec CC v₀ (p1tsThi l (α v₀).1 (α v₀).2 (pt 0))⟩ ∈
        (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i₀))).source := by
    have e := (hex₀ y₀).trans (p1g40_Tx_Ys D j q₀ ha0 (Or.inl rfl))
    rw [hgv0]
    exact (congrArg (fun w : S2 => w ∈
      (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i₀))).source) e).mpr hM0
  have hexs1 : ncM_localAddition.ex ⟨uC (p1tsThi l (α v₀).1 (α v₀).2 (pt 1)),
      p1g20Sec CC v₀ (p1tsThi l (α v₀).1 (α v₀).2 (pt 1))⟩ ∈
        (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i₁))).source := by
    have e := (hex₀ y₁).trans (p1g40_Tx_Ys D j q₀ ha0 (Or.inr rfl))
    rw [hgv1]
    exact (congrArg (fun w : S2 => w ∈
      (extChartAt 𝓘(ℝ, E2) ((CC).u ((CC).A.center i₁))).source) e).mpr hM1
  have hev0 := p1g44_ev δs h0s hmonos hu hDu (i := i₀) hg0 (by rw [hgv0]; exact hys0)
    (by rw [hgv0]; exact hcore0) hexs0
  have hev1 := p1g44_ev δs h0s hmonos hu hDu (i := i₁) hg1 (by rw [hgv1]; exact hys1)
    (by rw [hgv1]; exact hcore1) hexs1
  obtain ⟨N₂, hN₂s, hN₂o, hv₀N₂⟩ := _root_.mem_nhds_iff.1 (hev0.and hev1)
  have hT0of : ∀ v ∈ O, v ∈ N₂ → ncM_localAddition.ex ⟨uC (p1tsThi l (α v).1 (α v).2 (pt 0)),
      p1g20Sec CC v (p1tsThi l (α v).1 (α v).2 (pt 0))⟩ = p1Mob c (pt 0) := by
    intro v hv hv2
    obtain ⟨⟨h1v, h2v⟩, -⟩ := hN₂s hv2
    obtain ⟨-, -, hysv, hWv, -, -⟩ := hsolα v hv
    exact p1g44_ex_of_W δs h0s hmonos hu hDu hsrcU0 hysv h1v h2v hM0 hWv
  have hT1of : ∀ v ∈ O, v ∈ N₂ → ncM_localAddition.ex ⟨uC (p1tsThi l (α v).1 (α v).2 (pt 1)),
      p1g20Sec CC v (p1tsThi l (α v).1 (α v).2 (pt 1))⟩ = p1Mob c (pt 1) := by
    intro v hv hv2
    obtain ⟨-, ⟨h1v, h2v⟩⟩ := hN₂s hv2
    obtain ⟨-, -, -, -, hysv, hWv⟩ := hsolα v hv
    exact p1g44_ex_of_W δs h0s hmonos hu hDu hsrcU1 hysv h1v h2v hM1 hWv
  -- the bump
  set u₀ : (ℂ × ℂ) × (E2 × E2 × E2) := ((a₀, κ₁), 0) with hu₀
  have hu₀L : u₀ ∈ p1g42LamU l := ⟨ha₀Λ, hκ₁L⟩
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 (isOpen_p1g42LamU l) u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) ⊆ p1g42LamU l := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  -- the open set `O₁`
  set W : Set ((ℂ × ℂ) × (E2 × E2 × E2)) :=
    {u | u.1.1 ∈ B ∧ u.1 ∈ Bu ∧ ‖u.1.1‖ < ntSpA1 Cn ∧ ‖u.1.1‖ < D.ρT j ∧ u.1.2 ∈ D.ΛT j} ∩
      Metric.ball u₀ (ε / 4) with hW
  have hWo : IsOpen W := by
    refine IsOpen.inter ?_ Metric.isOpen_ball
    have c11 : Continuous fun u : (ℂ × ℂ) × (E2 × E2 × E2) => u.1.1 :=
      continuous_fst.comp continuous_fst
    have c12 : Continuous fun u : (ℂ × ℂ) × (E2 × E2 × E2) => u.1.2 :=
      continuous_snd.comp continuous_fst
    exact (hBo.preimage c11).inter ((hBuo.preimage continuous_fst).inter
      ((isOpen_lt c11.norm continuous_const).inter ((isOpen_lt c11.norm continuous_const).inter
        ((D.hΛo j).preimage c12))))
  set O₁ : Set ((CC).W 0) :=
    ((O ∩ (fun v => ((α v, 0) : (ℂ × ℂ) × (E2 × E2 × E2))) ⁻¹' W) ∩ N) ∩ N₂ with hO₁
  have hpc : ContinuousOn (fun v : (CC).W 0 => ((α v, 0) : (ℂ × ℂ) × (E2 × E2 × E2))) O :=
    hαc.prodMk continuousOn_const
  have hO₁o : IsOpen O₁ := ((hpc.isOpen_inter_preimage hO hWo).inter hNo).inter hN₂o
  have hO₁O : O₁ ⊆ O := fun v hv => hv.1.1.1
  have hαB : MapsTo (fun v => (α v).1) O₁ B := fun v hv => hv.1.1.2.1.1
  have hαBu : MapsTo α O₁ Bu := fun v hv => hv.1.1.2.1.2.1
  have hρ1 : ∀ v ∈ O₁, (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) (α v, 0) = 1 := fun v hv =>
    φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hv.1.1.2.2)
  have hαsm : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O₁ α :=
    hsm.of_subset (p1nfi_isScDomain hO₁o) hO₁O
  set gF := p1g42Coef l c hu As hρb hρs hm (p1g42Fv l c uC) fun _ => p1g42Fv_smooth hu
  set gZ := p1g42Coef l c hu As hρb hρs hm (p1g42Zv l c uC) fun _ => p1g42Zv_smooth hu
  set F := p1g43Fm Cn D.hEc D.hT1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ κ₀ α with hFdef
  have hFsm : IsScSmooth O₁ F :=
    isScSmooth_p1g43Fm Cn D.hEc D.hT1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ κ₀ hO₁o hαsm hBuo
      hαBu (fun n => (hUf n).mono subset_rfl) hBo hαB hΓ hΓf
  -- the facts at a point of `O₁`
  have hpt : ∀ v ∈ O₁, _ := fun v hv =>
    p1g43_pt Cn D.hEc D.hT1 hAs δs h0s hmonos GB hu hDu l c hρb hρs hm U Γ hΓ hUr' rfl
      ⟨(hsolα v (hO₁O hv)).1, (hsolα v (hO₁O hv)).2.1⟩ (hαB hv) (hαBu hv) (hρ1 v hv)
      (hNm v hv.1.2) (hT0of v (hO₁O hv) hv.2) (hT1of v (hO₁O hv) hv.2)
  have hproj : ∀ v ∈ O₁, ∀ hv : p1neVec (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1g43Xm δs h0s hmonos hu hDu U α v))
        (Γ (α v).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α v))) ∈
        p1NEu (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono,
      p1NProj (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono (p1nb_dense Cn) (p1nb_glueCharts Cn)
        (p1nb_sigDisc Cn) hβ (α v).1 (p1neEu (p1nb_dense Cn) hv) =
          p1neEu (p1nb_dense Cn) hv := by
    intro v hv hvv
    obtain ⟨-, -, hNk, -, -, -⟩ := hpt v hv
    exact p1ne_proj (hD := p1nb_dense Cn) (p1nb_glueCharts Cn) (p1nb_sigDisc Cn)
      (hBp _ (hαB hv)).1.1 (hBp _ (hαB hv)).2 hNk hvv
  -- `v(v₀) = η_{q₀}`
  have hv₀O₁ : v₀ ∈ O₁ := by
    refine ⟨⟨⟨hv₀O, ?_, ?_⟩, hv₀N⟩, hv₀N₂⟩
    · change (α v₀).1 ∈ B ∧ α v₀ ∈ Bu ∧ ‖(α v₀).1‖ < ntSpA1 Cn ∧ ‖(α v₀).1‖ < D.ρT j ∧
        (α v₀).2 ∈ D.ΛT j
      rw [hαv₀]
      exact ⟨ha₀B, ha₀Bu, ha₀le.trans_lt hq₀A, ha₀le.trans_lt hq₀ρ, hq₀κ⟩
    · change dist ((α v₀, 0) : (ℂ × ℂ) × (E2 × E2 × E2)) u₀ < ε / 4
      rw [hαv₀, dist_self]; positivity
  have hv₀' : (F v₀).2.1 = q₀.down.1.2.1 := by
    obtain ⟨hv, hvx, hNk, hvF, hT, himg⟩ := hpt v₀ hv₀O₁
    have hπ := hproj v₀ hv₀O₁ hv
    have hgl := fun y =>
      p1ne_gl_vec (hD := p1nb_dense Cn) D.hT1 (hBp _ (hαB hv₀O₁)).1 hT himg hvF hNk hv y
    have ha : (α v₀).1 = a₀ := by rw [hαv₀]
    change (p1g43V Cn D.hEc D.hT1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α v₀).1 = _
    rw [hvx]
    change (p1neEu (p1nb_dense Cn) hv).1 = _
    generalize p1neEu (p1nb_dense Cn) hv = V at hπ hgl ⊢
    rw [ha] at hπ
    have hgl' : ∀ y, p1NGl stdCutoff a₀ (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck Cn) Cn.δ Cn.h0
        Cn.hmono (p1nb_dense Cn) V)) y = p1NGl stdCutoff a₀ (p1NPre p1NLoc
          (p1NEta (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono (p1nb_dense Cn) X₀.1.2)) y := by
      intro y
      have e := hgl y
      rw [hTG y] at e
      beta_reduce at e
      rw [ha] at e
      exact e
    have e := p1nfi_eu_eq (hσ := p1nb_sigDisc Cn) (hβ := isCutoff_stdCutoff) D.hT1 ha₀Λ.1
      hmem₀.1 hπ hmem₀.2.1 hgl'
    have e2 : X₀.1.2.1 = q₀.down.1.2.1 := by
      rw [show X₀.1.2 = p1nbIncl Cn D.hle (p1tuPt (p1t1In q₀.down)).1.2 from rfl, p1nbIncl_val]
      rfl
    exact (congrArg Subtype.val e).trans e2
  -- the open set `O'`
  set O' := O₁ ∩ F ⁻¹' {p | ‖p.2‖ < D.rT j} with hO'
  have hO'o : IsOpen O' :=
    (hFsm 0).continuousOn_base.isOpen_inter_preimage hO₁o
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hv₀O' : v₀ ∈ O' := ⟨hv₀O₁, by
    change ‖(F v₀).2‖ < D.rT j
    rw [p1nb_norm_sub, hv₀', ← p1nb_norm_sub]
    exact hq₀r⟩
  -- the point of the cut set
  have hFpt : ∀ v ∈ O', ∃ hv : p1neVec (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1g43Xm δs h0s hmonos hu hDu U α v))
        (Γ (α v).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α v))) ∈
        p1NEu (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono,
      ∃ hE : p1neVec (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1g43Xm δs h0s hmonos hu hDu U α v))
        (Γ (α v).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α v))) ∈
          ntEu Cn,
      F v = (((α v).2 - κ₀, fun _ => (α v).1), ⟨_, hE⟩) ∧
      (((α v).1, p1neEu (p1nb_dense Cn) hv) :
        ((ScBanach.const ℂ).prod (p1NEuSc (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono
          (p1nb_dense Cn))) 0)
        ∈ p1NO (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono (p1nb_dense Cn) (p1nb_glueCharts Cn)
          (p1nb_sigDisc Cn) Cn.hδ0 hβ (D.rT j) := by
    intro v hv
    obtain ⟨hvv, hvx, -, -, -, -⟩ := hpt v hv.1
    have hE : p1neVec (p1nb_isStdNeck Cn) Cn.δ Cn.h0 Cn.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1g43Xm δs h0s hmonos hu hDu U α v))
        (Γ (α v).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α v))) ∈
        ntEu Cn := hvx ▸ (p1g43V Cn D.hEc D.hT1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α v).2
    refine ⟨hvv, hE, Prod.ext rfl (Subtype.ext hvx), ?_⟩
    refine (mem_p1NO _ _ _ _ _ _ _ _ hβ).2 ⟨(hBp _ (hαB hv.1)).2, hproj v hv.1 hvv, ?_⟩
    have h2 : ‖(F v).2‖ < D.rT j := hv.2
    rw [p1nb_norm_sub] at h2
    change ‖(p1g43V Cn D.hEc D.hT1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α v).1‖ < D.rT j at h2
    rw [hvx] at h2
    rw [p1nb_norm_sub]
    exact h2
  have hFO : ∀ v ∈ O', F v ∈ p1t1O Cn hβ (D.ΛT j) κ₀ (D.rT j) (D.ρT j) := by
    intro v hv
    obtain ⟨hvv, hE, hFx, hy⟩ := hFpt v hv
    have hW' := hv.1.1.1.2.1
    rw [hFx]
    exact p1tv_mem_O Cn hβ hW'.2.2.2.2 hy hW'.2.2.1 hW'.2.2.2.1 hE
  refine ⟨O', F, hO'o, hv₀O', hFsm.of_subset (p1nfi_isScDomain hO'o) inter_subset_left, hFO,
    fun v hv => ?_⟩
  -- the glued point at `F v`
  obtain ⟨hvv, hvx, hNk, hvF, hTc, himg⟩ := hpt v hv.1
  obtain ⟨hvv', hE, hFx, -⟩ := hFpt v hv
  have haΛ : (α v).1 ∈ t4kΛ := (hBp _ (hαB hv.1)).1
  have hza : (F v).1.2 p1nbJ = (α v).1 := by rw [hFx]
  have hzk : D.κT j + (F v).1.1 = (α v).2 := by
    rw [hFx]
    exact add_sub_cancel κ₀ _
  have hzx : p1nbIncl Cn D.hle (F v).2 = p1neEu (p1nb_dense Cn) hvv := by
    apply Subtype.ext
    rw [p1nbIncl_val, hFx]
    rfl
  have ha0v : (F v).1.2 p1nbJ ≠ 0 := by rw [hza]; exact haΛ.1
  have hgl : ∀ y, p1NGl stdCutoff ((F v).1.2 p1nbJ) (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck Cn)
      Cn.δ Cn.h0 Cn.hmono (p1nb_dense Cn) (p1nbIncl Cn D.hle (F v).2))) y =
        p1g42Tg l c uC (α v).1 (α v).2 (p1g20Sec CC v) y := fun y => by
    rw [hza, hzx]
    exact p1ne_gl_vec (hD := p1nb_dense Cn) D.hT1 haΛ hTc himg hvF hNk hvv y
  refine ⟨ha0v, fun y => ?_⟩
  rw [p1g45_Tx_of D j (F v) (hFO v hv) ha0v hgl y, hza, hzk, p1g42Tg_Th, p1Mob_p1MobInv]

end Inv

end GWMemoir
