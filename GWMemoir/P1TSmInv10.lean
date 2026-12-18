import GWMemoir.P1TSmInv9

/-!
# The inverse chart map `Ψ_sm → T`: the local inverse at every point of the overlap

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1` (`β = stdCutoff`).

At `q₀ ∈ V`, with `z₀ = τ(q₀) = (p₀, ξ₀)` and chart point `x₀ = (ψ_{p₀}(p₀), ξ₀)`:

* the parameters `α = (a, κ)` near `x₀` (`p1tst_exists_aOf`), the neck family `Γ`
  (`p1nse_exists_neckFam`), the family `U` (`p1tse_exists_xiFam`);
* the target map at `x₀` is the glued map of `q₀` (`p1tfi_tg_x₀`), so the margin is positive
  there and at least `2m` near `x₀` (`p1tfi_margin`); a bump `ρ` with `ρ = 1` near
  `((a₀, κ₀ + λ₀), ψ_{p₀}(p₀))`;
* `v(x₀) = η_{q₀}` (`p1nfi_eu_eq`), so the ambient map `F` of `GWMemoir.P1TSmInv9` sends `x₀`
  to `q₀` (`p1tfi_F_x₀`) and takes values in the cut set near `x₀`;
* **`p1tfi_amb`**: the ambient data `P1tfiAmb` at `q₀`, and **`p1tst_invLoc`**:
  `P1TSmInvLoc`, for `E_c` the sections of `E_{u₀}` vanishing at `inl e₀` (`P1TripEc`),
  `r' ≤ p1nsiRad` and an atlas of `sphere3` with open cores.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Inv

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hβ : IsCutoff stdCutoff}
  {l : ℂ} {Λ₀ : Set ℂ} {hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}} {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  {hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r}
  {hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r}
  {hE : P1TripObjE0 C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {hΛo : IsOpen Λ₀} {hκ : κ₀ ∈ Λ₀}
  {hρ : 0 < ρ}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **At `x₀` the target map is the glued map of `q₀`.** -/
theorem p1tfi_tg_x₀ {q₀ : (ΦT).O} (hq₀ : q₀ ∈ p1nstV (ΦT) (Φs)) (y : S2) :
    p1tvTg l c (p1nstTau (ΦT) (Φs) q₀).1 (p1tstX q₀).1.1 (p1tstK q₀)
        (p1nstX hr' hrR' h₂ (p1nstTau (ΦT) (Φs) q₀).1 (p1nstTau (ΦT) (Φs) q₀)).1
        (p1H0Sec hAs δs h0s hmonos
          (p1nstX hr' hrR' h₂ (p1nstTau (ΦT) (Φs) q₀).1 (p1nstTau (ΦT) (Φs) q₀)).2.1) y =
      p1tstGl q₀ y := by
  set z₀ := p1nstTau (ΦT) (Φs) q₀
  have ha0 := p1tst_V_ne_zero hr' hrR' h₂ hq₀
  have hgl := (p1tst_tau_iff_gl hr' hrR' h₂ q₀ ha0 z₀).1 ⟨hq₀, rfl⟩
  have hcf : p1nsiCf z₀.1 (extChartAt p1I3 z₀.1 z₀.1) = z₀.1 :=
    (extChartAt p1I3 z₀.1).left_inv (mem_extChartAt_source z₀.1)
  have e1 := p1tvTg_Th l c z₀.1 (p1tstX q₀).1.1 (p1tstK q₀) (extChartAt p1I3 z₀.1 z₀.1)
    (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z₀).1)
    (p1tsThi l (p1tstX q₀).1.1 (p1tstK q₀) y)
  rw [p1tsTh_p1tsThi, hcf] at e1
  have e2 := hgl (p1tsThi l (p1tstX q₀).1.1 (p1tstK q₀) y)
  rw [p1tst_theta_eq ha0 (p1to_half _) (p1tstK_lam q₀), p1tsTh_p1tsThi] at e2
  exact e1.trans e2.symm

/-- **The ambient data of the inverse at every point of the overlap**, for `E_c` the sections
vanishing at `inl e₀`, a radius `r'` within the range of the parameters (`p1nsiRad`) and an atlas
of `sphere3` with open cores. -/
theorem p1tfi_amb (hEc : P1TripEc C) (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos)
    (hcov : P1OpenCores As) {q₀ : (ΦT).O} (hq₀ : q₀ ∈ p1nstV (ΦT) (Φs)) :
    P1tfiAmb hr' hrR' h₂ q₀ := by
  set z₀ := p1nstTau (ΦT) (Φs) q₀ with hz₀
  set p₀ := z₀.1 with hp₀
  set x₀ := p1nstX hr' hrR' h₂ p₀ z₀ with hx₀
  set a₀ := (p1tstX q₀).1.1 with ha₀
  set κ₁ := p1tstK q₀ with hκ₁
  obtain ⟨O, α, hO, hx₀O, hαx₀, hsolα, hsm⟩ :=
    p1tst_exists_aOf hr' hrR' h₂ hrad hcov hq₀
  have ha₀Λ : a₀ ∈ t4kΛ := (p1tst_sharp hr' hrR' h₂ hq₀).1
  have hκ₁L : P1TripLam l κ₁ := p1tstK_lam q₀
  have hmem₀ := (mem_p1NO _ _ _ _ _ _ _ _ hβ).1 (p1tstX q₀).2
  -- the point `q₀` in the cut set
  obtain ⟨hq₀u, hq₀ρ⟩ := q₀.down.2
  obtain ⟨hq₀κ, hq₀O, -⟩ := (p1tuO_mem_iff C hβ).1 hq₀u
  obtain ⟨hq₀A, -, hq₀r⟩ := (ntO_mem_iff C hβ).1 hq₀O
  have ha₀le : ‖a₀‖ ≤ ‖q₀.down.1.1.2‖ := norm_le_pi_norm q₀.down.1.1.2 p1nbJ
  -- the two families and the gluing data
  obtain ⟨B, hBo, ha₀B, hBp, Γ, hΓf, hΓr⟩ := p1nse_exists_neckFam (p1nb_isStdNeck C) h1
    (p1nb_glueCharts C) C.δ C.h0 C.hmono C.hδ0 (Bs := p1nsCst E2 As) δs h0s hmonos
    (contMDiff_p1nsCut _ _) p1nfi_th0 p1nfi_th1 ha₀Λ hmem₀.1
  have hΓ : P1nfiNeckRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As B Γ := hΓr
  obtain ⟨Bu, hBuo, ha₀Bu, -, U, hUf, hUr⟩ := p1tse_exists_xiFam As δs h0s hmonos l ha₀Λ hκ₁L
  have hUr' : P1tfiXiRep δs h0s hmonos l U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- `α` near `x₀`
  have hαc : ContinuousOn α O := (hsm 0).continuousOn_base
  have hαat : ContinuousAt α x₀ := hαc.continuousAt (hO.mem_nhds hx₀O)
  have hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ p1tvΛ l :=
    Filter.mem_of_superset (hO.mem_nhds hx₀O) fun x hx => ⟨(hsolα x hx).1, (hsolα x hx).2.1⟩
  have hw₀ : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  -- the margin
  have hTG : ∀ y, p1tvTg l c p₀ (α x₀).1 (α x₀).2 x₀.1 (p1H0Sec hAs δs h0s hmonos x₀.2.1) y =
      p1tstGl q₀ y := by
    intro y
    rw [hαx₀]
    exact p1tfi_tg_x₀ hr' hrR' h₂ hq₀ y
  have hpos : ∀ y, 0 < p1tfiMg hAs δs h0s hmonos l c p₀ α x₀ y := fun y => by
    unfold p1tfiMg
    rw [hTG y]
    exact p1nfi_margin_pos isCutoff_stdCutoff ha₀Λ _ y
  obtain ⟨m, hm, N, hNo, hx₀N, hNm⟩ :=
    p1tfi_margin hAs δs h0s hmonos l c p₀ hαat hαΛ hw₀ hpos
  -- the bump
  set u₀ : (ℂ × ℂ) × (E2 × E2 × E2) := ((a₀, κ₁), x₀.1) with hu₀
  have hu₀L : u₀ ∈ p1tvLamU l p₀ := ⟨⟨ha₀Λ, hκ₁L⟩, hw₀⟩
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 (isOpen_p1tvLamU l p₀) u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) ⊆ p1tvLamU l p₀ := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  -- the open set `O₁`
  set W : Set ((ℂ × ℂ) × (E2 × E2 × E2)) :=
    {u | u.1.1 ∈ B ∧ u.1 ∈ Bu ∧ ‖u.1.1‖ < ntSpA1 C ∧ ‖u.1.1‖ < ρ ∧ u.1.2 ∈ Λ₀} ∩
      Metric.ball u₀ (ε / 4) with hW
  have hWo : IsOpen W := by
    refine IsOpen.inter ?_ Metric.isOpen_ball
    have c11 : Continuous fun u : (ℂ × ℂ) × (E2 × E2 × E2) => u.1.1 :=
      continuous_fst.comp continuous_fst
    have c12 : Continuous fun u : (ℂ × ℂ) × (E2 × E2 × E2) => u.1.2 :=
      continuous_snd.comp continuous_fst
    exact (hBo.preimage c11).inter ((hBuo.preimage continuous_fst).inter
      ((isOpen_lt c11.norm continuous_const).inter ((isOpen_lt c11.norm continuous_const).inter
        (hΛo.preimage c12))))
  set O₁ : Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)) 0) :=
    (O ∩ (fun x => ((α x, x.1) : (ℂ × ℂ) × (E2 × E2 × E2))) ⁻¹' W) ∩ N with hO₁
  have hpc : ContinuousOn (fun x : ((ScBanach.const (E2 × E2 × E2)).prod
      (p1H0 hAs δs h0s hmonos)) 0 => ((α x, x.1) : (ℂ × ℂ) × (E2 × E2 × E2))) O :=
    hαc.prodMk continuous_fst.continuousOn
  have hO₁o : IsOpen O₁ := (hpc.isOpen_inter_preimage hO hWo).inter hNo
  have hO₁O : O₁ ⊆ O := fun x hx => hx.1.1
  have hαB : MapsTo (fun x => (α x).1) O₁ B := fun x hx => hx.1.2.1.1
  have hαBu : MapsTo α O₁ Bu := fun x hx => hx.1.2.1.2.1
  have hρ1 : ∀ x ∈ O₁, (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) (α x, x.1) = 1 := fun x hx =>
    φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.1.2.2)
  have hαsm : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O₁ α :=
    hsm.of_subset (p1nfi_isScDomain hO₁o) hO₁O
  set gF := p1tvCoef l c p₀ As hρb hρs hm (p1tvFv l c p₀) fun _ => p1tvFv_smooth
  set gZ := p1tvCoef l c p₀ As hρb hρs hm (p1tvZv l c p₀) fun _ => p1tvZv_smooth
  set F := p1tfiFm C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ κ₀ α with hFdef
  have hFsm : IsScSmooth O₁ F :=
    isScSmooth_p1tfiFm C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ κ₀ hO₁o hαsm hBuo hαBu
      (fun n => (hUf n).mono subset_rfl) hBo hαB hΓ hΓf
  -- the facts at a point of `O₁`
  have hpt : ∀ x ∈ O₁, _ := fun x hx =>
    p1tfi_pt C hEc h1 hAs δs h0s hmonos GB l c p₀ hρb hρs hm U Γ hΓ hUr' rfl
      ⟨(hsolα x (hO₁O hx)).1, (hsolα x (hO₁O hx)).2.1⟩ (hαB hx) (hαBu hx) (hρ1 x hx)
      (hNm x hx.2) (hsolα x (hO₁O hx)).2.2.1 (hsolα x (hO₁O hx)).2.2.2
  have hproj : ∀ x ∈ O₁, ∀ hv : p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1tfiXm hAs δs h0s hmonos U α x))
        (Γ (α x).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x))) ∈
        p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono,
      p1NProj (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
        (p1nb_sigDisc C) hβ (α x).1 (p1neEu (p1nb_dense C) hv) = p1neEu (p1nb_dense C) hv := by
    intro x hx hv
    obtain ⟨-, -, hNk, -, -, -⟩ := hpt x hx
    exact p1ne_proj (hD := p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C)
      (hBp _ (hαB hx)).1.1 (hBp _ (hαB hx)).2 hNk hv
  -- `v(x₀) = η_{q₀}`
  have hx₀O₁ : x₀ ∈ O₁ := by
    refine ⟨⟨hx₀O, ?_, ?_⟩, hx₀N⟩
    · change (α x₀).1 ∈ B ∧ α x₀ ∈ Bu ∧ ‖(α x₀).1‖ < ntSpA1 C ∧ ‖(α x₀).1‖ < ρ ∧
        (α x₀).2 ∈ Λ₀
      rw [hαx₀]
      exact ⟨ha₀B, ha₀Bu, ha₀le.trans_lt hq₀A, ha₀le.trans_lt hq₀ρ, hq₀κ⟩
    · change dist ((α x₀, x₀.1) : (ℂ × ℂ) × (E2 × E2 × E2)) u₀ < ε / 4
      rw [hαx₀, dist_self]; positivity
  have hv₀ : (F x₀).2.1 = q₀.down.1.2.1 := by
    obtain ⟨hv, hvx, hNk, hvF, hT, himg⟩ := hpt x₀ hx₀O₁
    have hπ := hproj x₀ hx₀O₁ hv
    have hgl := fun y =>
      p1ne_gl_vec (hD := p1nb_dense C) h1 (hBp _ (hαB hx₀O₁)).1 hT himg hvF hNk hv y
    have ha : (α x₀).1 = a₀ := by rw [hαx₀]
    change (p1tfiV C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ α x₀).1 = _
    rw [hvx]
    change (p1neEu (p1nb_dense C) hv).1 = _
    generalize p1neEu (p1nb_dense C) hv = V at hπ hgl ⊢
    rw [ha] at hπ
    have hgl' : ∀ y, p1NGl stdCutoff a₀ (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck C) C.δ C.h0
        C.hmono (p1nb_dense C) V)) y = p1tstGl q₀ y := by
      intro y
      have e := hgl y
      rw [hTG y] at e
      beta_reduce at e
      rw [ha] at e
      exact e
    have e := p1nfi_eu_eq (hσ := p1nb_sigDisc C) (hβ := isCutoff_stdCutoff) h1 ha₀Λ.1 hmem₀.1 hπ
      hmem₀.2.1 hgl'
    have e2 : (p1tstX q₀).1.2.1 = q₀.down.1.2.1 := by
      rw [show (p1tstX q₀).1.2 = p1nbIncl C hle (p1tuPt (p1t1In q₀.down)).1.2 from rfl,
        p1nbIncl_val]
      rfl
    exact (congrArg Subtype.val e).trans e2
  -- the open set `O'`
  set O' := O₁ ∩ F ⁻¹' {p | ‖p.2‖ < r} with hO'
  have hO'o : IsOpen O' :=
    (hFsm 0).continuousOn_base.isOpen_inter_preimage hO₁o
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hx₀O' : x₀ ∈ O' := ⟨hx₀O₁, by
    change ‖(F x₀).2‖ < r
    rw [p1nb_norm_sub, hv₀, ← p1nb_norm_sub]
    exact hq₀r⟩
  -- the point of the cut set
  have hFpt : ∀ x ∈ O', ∃ hv : p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1tfiXm hAs δs h0s hmonos U α x))
        (Γ (α x).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x))) ∈
        p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono,
      ∃ hE : p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1tfiXm hAs δs h0s hmonos U α x))
        (Γ (α x).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x))) ∈ ntEu C,
      F x = (((α x).2 - κ₀, fun _ => (α x).1), ⟨_, hE⟩) ∧
      (((α x).1, p1neEu (p1nb_dense C) hv) :
        ((ScBanach.const ℂ).prod (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))) 0)
        ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
          (p1nb_sigDisc C) C.hδ0 hβ r := by
    intro x hx
    obtain ⟨hv, hvx, -, -, -, -⟩ := hpt x hx.1
    have hE : p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1tfiXm hAs δs h0s hmonos U α x))
        (Γ (α x).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x))) ∈
        ntEu C := hvx ▸ (p1tfiV C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ α x).2
    refine ⟨hv, hE, Prod.ext rfl (Subtype.ext hvx), ?_⟩
    refine (mem_p1NO _ _ _ _ _ _ _ _ hβ).2 ⟨(hBp _ (hαB hx.1)).2, hproj x hx.1 hv, ?_⟩
    have h2 : ‖(F x).2‖ < r := hx.2
    rw [p1nb_norm_sub] at h2
    change ‖(p1tfiV C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ α x).1‖ < r at h2
    rw [hvx] at h2
    rw [p1nb_norm_sub]
    exact h2
  have hFO : ∀ x ∈ O', F x ∈ p1t1O C hβ Λ₀ κ₀ r ρ := by
    intro x hx
    obtain ⟨hv, hE, hFx, hy⟩ := hFpt x hx
    have hW' := hx.1.1.2.1
    rw [hFx]
    exact p1tv_mem_O C hβ hW'.2.2.2.2 hy hW'.2.2.1 hW'.2.2.2.1 hE
  refine ⟨O', F, hO'o, hx₀O', hFsm.of_subset (p1nfi_isScDomain hO'o) inter_subset_left, hFO,
    fun z hz hzO => ?_⟩
  -- the inverse property
  set x := p1nstX hr' hrR' h₂ p₀ z
  have hx : x ∈ O₁ := hzO.1
  obtain ⟨hv, hvx, hNk, hvF, hTc, himg⟩ := hpt x hx
  obtain ⟨hv', hEu, hFx, hy⟩ := hFpt x hzO
  have hcf : p1nsiCf p₀ x.1 = z.1 :=
    (extChartAt p1I3 p₀).left_inv (by rw [extChartAt_source]; exact hz)
  have hTz : ∀ y, p1tvTg l c p₀ (α x).1 (α x).2 x.1 (p1H0Sec hAs δs h0s hmonos x.2.1)
      (p1tsTh l (α x).1 (α x).2 y) = p1MobInv c (p1Mob z.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos
        (p1ssXi hAs δs h0s hmonos z).1) y)) := fun y => by
    rw [p1tvTg_Th, hcf]
    rfl
  have hW' := hx.1.2.1
  have hz' := p1tv_mem_O C hβ (κ₀ := κ₀) hW'.2.2.2.2 hy hW'.2.2.1 hW'.2.2.2.1 hEu
  have hV := p1tv_mem_V hr' hrR' h₂ (hΛ := hΛ) (hR := hR) (hS := hS) (hE := hE)
    (h1 := h1) (hΛo := hΛo) (hκ := hκ) (hρ := hρ) (hT := hT)
    (hBp _ (hαB hx)).1 hTc himg hvF hNk hv hEu hz' z hTz
  have e : (ULift.up ⟨F x, hFO x hzO⟩ : (ΦT).O) = ULift.up ⟨_, hz'⟩ := by
    apply ULift.ext
    apply Subtype.ext
    exact hFx
  rw [e]
  exact hV

/-- **`P1TSmInvLoc`**: the transition `T → Ψ_sm` has an sc-smooth local inverse near every point
of the overlap (`β = stdCutoff`, `E_c` the sections vanishing at `inl e₀`, `r' ≤ p1nsiRad`,
open cores of the atlas of `sphere3`). -/
theorem p1tst_invLoc (hEc : P1TripEc C) (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos)
    (hcov : P1OpenCores As) :
    P1TSmInvLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut) :=
  p1tst_invLoc_of_amb hr' hrR' h₂ fun _ hq₀ =>
    p1tfi_amb hr' hrR' h₂ hEc hrad hcov hq₀

end Inv

end GWMemoir
