import GWMemoir.P1CSmInv11
import GWMemoir.P1CSmTo14
import GWMemoir.P1TSmInv6

/-!
# The inverse of the corner chart map into the smooth chart: the two parameters on the smooth
chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

## The stabilization points on the overlap

At a point `q = ((a₁, a₂), x)` of the overlap, `τ_C(q) = (p, ξ)` satisfies
`G(M_{W(a₂)} y) = M_κ⁻¹ M_p ex_id(ξ)(y)` (`p1cst_tau_iff_gl`), `G = p1cgGl11 (exp(η_x)) β a₁ a₂`.
Away from the second neck `G = ⊕_{a₁}(u_A, u_B) ∘ S_{a₁}`, and `η_x` vanishes at the two
constrained points `σ = (A e₀, A e₁)` of the corner chart, so `G(S_{a₁}⁻¹ eⱼ) = eⱼ`
(**`p1cg11_pt`**) and (**`p1cst_sharp`**)

  `M_p(ex_id(ξ)(Θ_C(a₁, a₂)⁻¹ eⱼ)) = M_κ(eⱼ)`, `j = 0, 1`.

## The parameters near a point of the overlap

**`p1cst_exists_aOf`**: for `r' ≤ p1nsiRad` and an atlas of the smooth chart with open cores, for
every point `q₀` of the overlap there are an open set `O` around the chart point `x(τ_C(q₀))` and
`α : O → ℂ²`, sc-smooth, with `α(x(τ_C(q₀))) = (a₁, a₂)(q₀)`, such that for every `x ∈ O`,
`α(x) ∈ t4kΛ²` and the two points `Θ_C(α x)⁻¹ eⱼ` solve the equations at `x` (two applications of
`p1nsi_exists_sharp1` and the reading of `GWMemoir.P1CSmInv10`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The glued map at `S_{a₁}⁻¹ eⱼ` -/

/-- `S_{a}⁻¹ eⱼ = χ⁻¹(χ(eⱼ)/c(a))`. -/
lemma p1cs_S_symm_pt {a : ℂ} (ha : a ∈ t4kΛ) (j : Fin 3) :
    (p1tsS a).symm (pt j) = nodeU_chart.symm (nodeU_chart (pt j) / nodeSa_c a) := by
  have e : p1tsS a (nodeU_chart.symm (nodeU_chart (pt j) / nodeSa_c a)) = pt j := by
    rw [p1tsS_chi ha, mul_div_cancel₀ _ (nodeSa_c_ne_zero a), nodeSa_chi_symm_chi (pt_ne_neg j)]
  conv_lhs => rw [← e]
  exact Diffeomorph.symm_apply_apply _ _

/-- **The glued map of type `11` at `S_{a₁}⁻¹ eⱼ`**, `j = 0, 1`, for a section vanishing at
`A eⱼ`. -/
theorem p1cg11_pt {L : LocalAddition E2 S2} {η : Section E2 chain3.X} {β : ℝ → ℝ}
    (hβ : IsCutoff β) {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) (l : Fin 2)
    (hη : η (NTSph.comp chain3.k 0 (pt (Fin.castSucc l))) = 0) :
    p1cgGl11 (ntExp ntCentre3 L η) β a₁ a₂ ((p1tsS a₁).symm (pt (Fin.castSucc l))) =
      pt (Fin.castSucc l) := by
  set j : Fin 3 := Fin.castSucc l
  have hnj : ‖nodeU_chart (pt j)‖ = 1 := by
    fin_cases l
    · exact p1ce_norm_chi_pt0
    · exact p1ce_norm_chi_pt1
  have hc := nodeSa_norm_c_lt ha₁.1 ha₁.2
  have hc0 := nodeSa_c_ne_zero a₁
  have hfar : (p1tsS a₁).symm (pt j) = -pt 2 ∨
      Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart ((p1tsS a₁).symm (pt j))‖ := by
    refine Or.inr ((p1ci_exp_le_one ha₂).trans ?_)
    rw [p1cs_S_symm_pt ha₁, nodeSa_chi_chi_symm, norm_div, hnj]
    rw [le_div_iff₀ (norm_pos_iff.2 hc0), one_mul]
    linarith
  rw [p1cg11_eq_10 _ hβ hfar, p1cgGl10_inl, p1cgSc_eq_S ha₁, Diffeomorph.apply_symm_apply,
    p1ns_gl_far hβ ha₁ _ (by fin_cases l <;> simp [j, p1nsHt_pt0, p1nsHt_pt1] <;> norm_num)]
  change L.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 0 (pt j)),
    η (NTSph.comp chain3.k 0 (pt j))⟩ = pt j
  rw [hη, p1cs_fold_A]
  exact L.ex_zero _

/-! ## 2. The stabilization points on the overlap -/

section Pair

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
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

/-- The two gluing parameters of a point of the corner chart. -/
abbrev p1cstA (q : (ΦC).O) : ℂ × ℂ := (p1cstQ q).1.1

/-- **On the overlap the two stabilization points are read at `Θ_C⁻¹(eⱼ)`**: for `q` in the
overlap with `τ_C(q) = (p, ξ)`, `(a₁, a₂) ∈ t4kΛ²` and
`M_p(ex_id(ξ)(Θ_C(a₁, a₂)⁻¹ eⱼ)) = M_κ(eⱼ)`, `j = 0, 1`, for a corner chart with the constraints
at `σ = (A e₀, A e₁)`. -/
theorem p1cst_sharp (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {q : (ΦC).O}
    (hq : q ∈ p1nstV ΦC Φs) :
    (p1cstA q).1 ∈ t4kΛ ∧ (p1cstA q).2 ∈ t4kΛ ∧
      ∀ l : Fin 2, p1Mob (p1nstTau ΦC Φs q).1
        (p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q)).1)
          (p1csThi τ (p1cstA q).1 (p1cstA q).2 (pt (Fin.castSucc l)))) =
            p1Mob κ (pt (Fin.castSucc l)) := by
  obtain ⟨ha₁, ha₂⟩ := p1cst_V_ne_zero hr' hrR' h₂ hq
  have hΛ₁ := p1cst_mem_t4kΛ₁ q ha₁
  have hΛ₂ := p1cst_mem_t4kΛ₂ q ha₂
  have hgl := (p1cst_tau_iff_gl hr' hrR' h₂ q ha₁ ha₂ (p1nstTau ΦC Φs q)).1 ⟨hq, rfl⟩
  refine ⟨hΛ₁, hΛ₂, fun l => ?_⟩
  obtain ⟨e, he⟩ := hσ
  have hη : ntocEta C (p1cstQ q).1.2 (NTSph.comp chain3.k 0 (pt (Fin.castSucc l))) = 0 := by
    have := (ntocEta_spec C (p1cstQ q).1.2).2.2.2 (Fin.cast e.symm l)
    rwa [he] at this
  have e1 := hgl (p1csThi τ (p1cstA q).1 (p1cstA q).2 (pt (Fin.castSucc l)))
  have hth : p1Mob (p1cstWq τ (p1cstQ q) ha₁ ha₂)
      (p1csThi τ (p1cstA q).1 (p1cstA q).2 (pt (Fin.castSucc l))) =
        (p1tsS (p1cstA q).1).symm (pt (Fin.castSucc l)) := by
    have hW : p1cstWq τ (p1cstQ q) ha₁ ha₂ = p1csW τ (p1cstA q).2 := p1cstW_eq_csW τ _ _ _ _
    rw [hW, p1csThi]
    exact p1Mob_p1MobInv _ _
  rw [hth] at e1
  have e2 : p1cstGl q ((p1tsS (p1cstA q).1).symm (pt (Fin.castSucc l))) =
      pt (Fin.castSucc l) := p1cg11_pt hβ hΛ₁ hΛ₂ l hη
  rw [e2] at e1
  have e3 := congrArg (p1Mob κ) e1
  rw [p1Mob_p1MobInv] at e3
  exact e3.symm

/-- **On the overlap the points `Θ_C⁻¹(eⱼ)` solve the equations in chart coordinates.** -/
theorem p1cst_Gv (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {q : (ΦC).O}
    (hq : q ∈ p1nstV ΦC Φs) (i : Fin As.nd) (p₀ : p1Conf3)
    (hp : (p1nstTau ΦC Φs q).1 ∈ (extChartAt p1I3 p₀).source) (l : Fin 2)
    (hy : p1csThi τ (p1cstA q).1 (p1cstA q).2 (pt (Fin.castSucc l)) ∈
      (extChartAt 𝓘(ℝ, E2) (ncMU (As.center i))).source) :
    p1nsiGv hAs δs h0s hmonos i (p1nsiQ i) 0 p₀
      (p1nstX hr' hrR' h₂ p₀ (p1nstTau ΦC Φs q),
        extChartAt 𝓘(ℝ, E2) (ncMU (As.center i))
          (p1csThi τ (p1cstA q).1 (p1cstA q).2 (pt (Fin.castSucc l)))) =
      p1Mob κ (pt (Fin.castSucc l)) := by
  rw [p1nsiGv_chart hAs δs h0s hmonos i p₀ _ hy]
  have e : p1nsiCf p₀ (extChartAt p1I3 p₀ (p1nstTau ΦC Φs q).1) = (p1nstTau ΦC Φs q).1 :=
    (extChartAt p1I3 p₀).left_inv hp
  change p1Mob (p1nsiCf p₀ (extChartAt p1I3 p₀ (p1nstTau ΦC Φs q).1)) _ = _
  rw [e]
  exact (p1cst_sharp hr' hrR' h₂ hσ hq).2.2 l

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)

/-- **The parameters `(a₁, a₂)` of the inverse of `τ_C` near a point of the overlap**, for
`r' ≤ p1nsiRad`, an atlas of the smooth chart with open cores and a corner chart with the
constraints at `σ = (A e₀, A e₁)`. -/
theorem p1cst_exists_aOf (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As)
    {q₀ : (ΦC).O} (hq₀ : q₀ ∈ p1nstV ΦC Φs) :
    ∃ (O : Set (EX 0)) (α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0),
      IsOpen O ∧ p1nstX hr' hrR' h₂ (p1nstTau ΦC Φs q₀).1 (p1nstTau ΦC Φs q₀) ∈ O ∧
      α (p1nstX hr' hrR' h₂ (p1nstTau ΦC Φs q₀).1 (p1nstTau ΦC Φs q₀)) = p1cstA q₀ ∧
      (∀ x ∈ O, (α x).1 ∈ t4kΛ ∧ (α x).2 ∈ t4kΛ ∧ ∀ l : Fin 2,
        p1Mob (p1nsiCf (p1nstTau ΦC Φs q₀).1 x.1)
          (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
            (p1csThi τ (α x).1 (α x).2 (pt (Fin.castSucc l)))) = p1Mob κ (pt (Fin.castSucc l))) ∧
      IsScSmooth (E := EX) (F := ScBanach.const (ℂ × ℂ)) O α := by
  set p₀ := (p1nstTau ΦC Φs q₀).1
  set a₁ := (p1cstA q₀).1
  set a₂ := (p1cstA q₀).2
  obtain ⟨ha₁, ha₂, -⟩ := p1cst_sharp hr' hrR' h₂ hσ hq₀
  obtain ⟨S₁, T₁, μ₁, hSo₁, hTo₁, ha₁S, hSΛ₁, hST₁, hμT₁, hμl₁, hμr₁, hμs₁⟩ :=
    t4n_lam_localInv ha₁.1 ha₁.2
  obtain ⟨S₂, T₂, μ₂, hSo₂, hTo₂, ha₂S, hSΛ₂, hST₂, hμT₂, hμl₂, hμr₂, hμs₂⟩ :=
    t4n_lam_localInv ha₂.1 ha₂.2
  have hSΛ₁' : S₁ ⊆ t4kΛ := fun a ha => hSΛ₁ a ha
  have hSΛ₂' : S₂ ⊆ t4kΛ := fun a ha => hSΛ₂ a ha
  set y₀ := p1crYs τ a₁ a₂
  obtain ⟨i₀, hys0, hyb0⟩ := hcov y₀.1
  obtain ⟨i₁, hys1, hyb1⟩ := hcov y₀.2
  set z₀ := ncMU (As.center i₀)
  set z₁ := ncMU (As.center i₁)
  set ψ₀ := extChartAt 𝓘(ℝ, E2) z₀
  set ψ₁ := extChartAt 𝓘(ℝ, E2) z₁
  set x₀ := p1nstX hr' hrR' h₂ p₀ (p1nstTau ΦC Φs q₀)
  have hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  have hx₀r : ‖x₀.2‖ < p1nsiRad hAs δs h0s hmonos :=
    (p1ss_xi_lt (p1nstTau ΦC Φs q₀)).trans_le hrad
  have hsol0 := p1cst_Gv hr' hrR' h₂ hσ hq₀ i₀ p₀ (mem_extChartAt_source p₀) 0 hys0
  have hsol1 := p1cst_Gv hr' hrR' h₂ hσ hq₀ i₁ p₀ (mem_extChartAt_source p₀) 1 hys1
  obtain ⟨O₀, g₀, hO₀, hx₀O₀, hg₀x₀, hg₀sol, -, hg₀s⟩ :=
    p1nsi_exists_sharp1 hAs δs h0s hmonos i₀ (p1Mob κ (pt 0)) p₀ hx₀t hx₀r hyb0
      (p1nsiL1_self i₀ hyb0) hsol0
  obtain ⟨O₁, g₁, hO₁, hx₀O₁, hg₁x₀, hg₁sol, -, hg₁s⟩ :=
    p1nsi_exists_sharp1 hAs δs h0s hmonos i₁ (p1Mob κ (pt 1)) p₀ hx₀t hx₀r hyb1
      (p1nsiL1_self i₁ hyb1) hsol1
  set Λ' := p1crLam τ z₀ z₁ T₁ T₂
  have hΛ'o : IsOpen Λ' := isOpen_p1crLam z₀ z₁ hTo₁ hTo₂
  set G : EX 0 → (ScBanach.const (E2 × E2)) 0 := fun x => (g₀ x, g₁ x) with hG
  have hGc : ContinuousOn G (O₀ ∩ O₁) :=
    ((hg₀s 0).continuousOn_base.mono inter_subset_left).prodMk
      ((hg₁s 0).continuousOn_base.mono inter_subset_right)
  set O := (O₀ ∩ O₁) ∩ G ⁻¹' Λ' with hOdef
  have hO : IsOpen O := hGc.isOpen_inter_preimage (hO₀.inter hO₁) hΛ'o
  set α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0 := fun x => p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x))
    with hαdef
  -- the base point
  have hGx₀ : G x₀ = (ψ₀ y₀.1, ψ₁ y₀.2) := Prod.ext hg₀x₀ hg₁x₀
  have hCh₀ : p1tvCh z₀ z₁ (G x₀) = y₀ := by
    rw [hGx₀]
    exact Prod.ext (ψ₀.left_inv hys0) (ψ₁.left_inv hys1)
  have hT₁ : t4γLam a₁ ∈ T₁ := hST₁ ha₁S
  have hT₂ : t4γLam a₂ ∈ T₂ := hST₂ ha₂S
  have hgood₀ : y₀ ∈ p1crGood τ T₁ T₂ := (p1crYs_good ha₁ ha₂ hT₁ hT₂).1
  have hx₀O : x₀ ∈ O := by
    refine ⟨⟨hx₀O₀, hx₀O₁⟩, ?_, ?_, ?_⟩
    · change (G x₀).1 ∈ ψ₀.target
      rw [hGx₀]; exact ψ₀.map_source hys0
    · change (G x₀).2 ∈ ψ₁.target
      rw [hGx₀]; exact ψ₁.map_source hys1
    · change p1tvCh z₀ z₁ (G x₀) ∈ _
      rw [hCh₀]; exact hgood₀
  have hαx₀ : α x₀ = p1cstA q₀ := by
    change p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x₀)) = _
    rw [hCh₀]
    exact p1crAK_Ys ha₁ ha₂ hT₁ hT₂ (hμl₁ a₁ ha₁S) (hμl₂ a₂ ha₂S)
  -- the solution property
  have hsolα : ∀ x ∈ O, (α x).1 ∈ t4kΛ ∧ (α x).2 ∈ t4kΛ ∧ ∀ l : Fin 2,
      p1Mob (p1nsiCf p₀ x.1)
        (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
          (p1csThi τ (α x).1 (α x).2 (pt (Fin.castSucc l)))) =
            p1Mob κ (pt (Fin.castSucc l)) := by
    intro x hx
    obtain ⟨⟨hx0, hx1⟩, ht0, ht1, hgood⟩ := hx
    obtain ⟨haS₁, haS₂, e0, e1⟩ := p1crAK_spec hSΛ₁' hSΛ₂' hμT₁ hμT₂ hμr₁ hμr₂ hgood
    refine ⟨hSΛ₁' haS₁, hSΛ₂' haS₂, fun l => ?_⟩
    fin_cases l
    · change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
        (p1csThi τ (p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x))).1
          (p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x))).2 (pt 0))) = p1Mob κ (pt 0)
      rw [e0]
      have ht0 : g₀ x ∈ ψ₀.target := ht0
      have hgv := (hg₀sol x hx0).2
      have hsrc : ψ₀.symm (g₀ x) ∈ ψ₀.source := ψ₀.map_target ht0
      rw [← ψ₀.right_inv ht0, p1nsiGv_chart hAs δs h0s hmonos i₀ p₀ x hsrc] at hgv
      exact hgv
    · change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
        (p1csThi τ (p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x))).1
          (p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x))).2 (pt 1))) = p1Mob κ (pt 1)
      rw [e1]
      have ht1 : g₁ x ∈ ψ₁.target := ht1
      have hgv := (hg₁sol x hx1).2
      have hsrc : ψ₁.symm (g₁ x) ∈ ψ₁.source := ψ₁.map_target ht1
      rw [← ψ₁.right_inv ht1, p1nsiGv_chart hAs δs h0s hmonos i₁ p₀ x hsrc] at hgv
      exact hgv
  -- sc-smoothness
  have hOd : IsScDomain EX O := p1nfi_isScDomain hO
  have hAE := isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const (ℂ × ℂ))
    (p1nfi_isScDomain hΛ'o) (contDiffOn_p1crAE (τ := τ) z₀ z₁ hTo₁ hTo₂ hμs₁ hμs₂)
  have hg₀' : IsScSmooth (F := ScBanach.const E2) O g₀ :=
    IsScSmooth.of_subset hOd (fun x hx => hx.1.1) hg₀s
  have hg₁' : IsScSmooth (F := ScBanach.const E2) O g₁ :=
    IsScSmooth.of_subset hOd (fun x hx => hx.1.2) hg₁s
  have hpair := hg₀'.scPair hOd hg₁'
  have hGs : IsScSmooth (E := EX) (F := ScBanach.const (E2 × E2)) O
      (p1tvPairOp 0 ∘ scPair g₀ g₁) :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      (p1tvPairOp.isScSmooth (isScDomain_univ _)) hpair
      (mapsTo_univ _ _)
  have hGs' : IsScSmooth (E := EX) (F := ScBanach.const (E2 × E2)) O G :=
    hGs.congr hOd fun _ _ => rfl
  have hsm : IsScSmooth (E := EX) (F := ScBanach.const (ℂ × ℂ)) O α :=
    IsScSmooth.comp hOd (p1nfi_isScDomain hΛ'o) hAE hGs' fun x hx => hx.2
  exact ⟨O, α, hO, hx₀O, hαx₀, hsolα, hsm⟩

end Pair

end GWMemoir
