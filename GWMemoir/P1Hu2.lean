import GWMemoir.P1Hu1
import GWMemoir.P1Hk3
import GWMemoir.P1TTa9
import GWMemoir.P1Hf6

/-!
# The lift between two charts at twisted triple points near `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58),
Lemma 3.15 and Proposition 3.39 (pp. 73, 94), for two charts with the three marked points on the
ghost sphere, with the twists `T`, `T'` and the coordinates `l`, `l'` of the first marked point.

* `p1hu_gl_far`: away from the node the glued map is the map of the main sphere;
* `P1huRel0`: the relation of the maps over `a = 0`, by a Möbius map `M_e` of the main sphere with
  `M_e(e₂) = e₂` and `z ↦ lz/l'` on the ghost sphere;
* **`P1huLift`**: the lift near `(0, x₀)` with its data; the parameters `v(x) = (σ, τ)`, the
  parameter map `P(a, x) = (a', v x)` and the domain maps `D` (`p1ttD`), `C` (`p1ttC`) are those of
  the charts without twist;
* **`p1hu2_lift`**: the lift exists, if `dU_{x₀'}` is injective at `e₀` and `e₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength)

noncomputable section

namespace GWMemoir

/-- **Away from the node the glued map is the map of the main sphere.** -/
theorem p1hu_gl_far {T : P1hdTw twoSpheres} {ρ : ℝ} (hT : P1hfFlat T ρ) {β : ℝ → ℝ}
    (hβ : IsCutoff β) {a : ℂ} (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (W : twoSpheres.S → S2) {y : S2} (hy : P1hfFar ρ y) :
    p1hfGl T β a W y = p1Mob (T.c (Sum.inl y)) (W (Sum.inl y)) := by
  have hpos := Real.exp_pos (-Real.pi * glLength a)
  change p1Mob (p1hfC T a y) _ = _
  rw [p1hfC_main hT hρ (hy.imp id fun h' => (p1hf_c_div_lt hρ).le.trans h')]
  have e1 : p1NGl β a W y = W (Sum.inl y) := by
    by_cases h' : y = -pt 2
    · exact if_pos (Or.inl h')
    · have h2 := hρ.trans (hy.resolve_left h')
      exact p1NGl_of_one W (nodeSec_b_eq_one hβ (norm_pos_iff.1 (hpos.trans_le h2)) h2)
  rw [e1]

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hs1 : ∀ j, A.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The relation over `a = 0`** of the maps of two charts at twisted triple points. -/
def P1huRel0 (l l' : ℂ) (T T' : P1hdTw twoSpheres) (x x' : EU 0) (e : p1Conf3) : Prop :=
  p1Mob e (pt 2) = pt 2 ∧
    (∀ y, p1hfMap0 T' (ηe x') (Sum.inl y) = p1hfMap0 T (ηe x) (Sum.inl (p1Mob e y))) ∧
    ∀ z, p1hfMap0 T' (ηe x') (Sum.inr (nodeU_chart.symm z)) =
      p1hfMap0 T (ηe x) (Sum.inr (nodeU_chart.symm (l / l' * z)))

/-- **A lift near `(0, x₀)` with its data.**  `V ∋ (0, x₀)` is open, `F(a, x) = (a', η')` is
sc-smooth on `V`; `P(a, x) = (a', v x)`. -/
structure P1huLift (β : ℝ → ℝ) (hβ : IsCutoff β) (l l' : ℂ) (T T' : P1hdTw twoSpheres)
    (N₂ : Set (EU 0)) (x₀ x₀' : EU 0) (v : EU 0 → ℂ × ℂ)
    (V : Set (((ScBanach.const ℂ).prod EU) 0))
    (F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0) : Prop where
  isOpen : IsOpen V
  mem : ((0 : ℂ), x₀) ∈ V
  smooth : IsScSmooth V F
  base : F ((0 : ℂ), x₀) = ((0 : ℂ), x₀')
  par_smooth : IsScSmooth (F := ScBanach.const (ℂ × ℂ × ℂ)) V (p1ttPar (p1ttA l l') v)
  fst : ∀ q ∈ V, (F q).1 = (p1ttPar (p1ttA l l') v q).1
  fst_lt : ∀ q ∈ V, ‖(F q).1‖ < saA1 hG
  snd_mem : ∀ q ∈ V, (F q).2 ∈ N₂
  proj : ∀ q ∈ V, p1NProj hA δ h0 hmono hD hG hσ hβ (F q).1 (F q).2 = (F q).2
  small : ∀ q ∈ V, ‖(v q.2).2 * sdnl_cZ (p1ttPar (p1ttA l l') v q).1 / l'‖ ≤ 1 / 2
  zero_iff : ∀ q ∈ V, q.1 = 0 ↔ (F q).1 = 0
  /-- The sections vanish at `inl e₀`. -/
  eta_zero : ∀ q ∈ V, ηe (F q).2 (Sum.inl (pt 0)) = 0
  /-- The relation on the main sphere over `a = 0`. -/
  rel_zero_main : ∀ q ∈ V, q.1 = 0 → ∀ y, p1hfMap0 T' (ηe (F q).2) (Sum.inl y) =
    p1hfMap0 T (ηe q.2) (Sum.inl (p1ttD (p1ttPar (p1ttA l l') v q) y))
  /-- The relation on the ghost sphere over `a = 0`. -/
  rel_zero_ghost : ∀ q ∈ V, q.1 = 0 → ∀ y, p1hfMap0 T' (ηe (F q).2) (Sum.inr y) =
    p1hfMap0 T (ηe q.2) (Sum.inr (p1ttC l l' (p1ttPar (p1ttA l l') v q) y))
  /-- The relation of the glued maps over `a ≠ 0`. -/
  rel_ne : ∀ q ∈ V, q.1 ≠ 0 → ∀ y, p1hfGl T' β (F q).1 (p1NPre p1NLoc (ηe (F q).2)) y =
    p1hfGl T β q.1 (p1NPre p1NLoc (ηe q.2)) (p1ttD (p1ttPar (p1ttA l l') v q) y)
  /-- The two domain maps correspond through the gluing identifications. -/
  conj : ∀ q ∈ V, q.1 ≠ 0 → ∀ y,
    p1ttD (p1ttPar (p1ttA l l') v q) (p1ng1Inv (nodeSa_c (F q).1) y) =
      p1ng1Inv (nodeSa_c q.1) (p1ttC l l' (p1ttPar (p1ttA l l') v q) y)

variable {hA hD hG hσ hβ}

/-- **The images of the marked points of the ghost sphere under the ghost map.** -/
theorem P1huLift.marks {l l' : ℂ} (hl : l ≠ 0) (hl' : l' ≠ 0) {T T' : P1hdTw twoSpheres}
    {N₂ : Set (EU 0)} {x₀ x₀' : EU 0} {v : EU 0 → ℂ × ℂ}
    {V : Set (((ScBanach.const ℂ).prod EU) 0)}
    {F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
    (L : P1huLift hA hD hG hσ β hβ l l' T T' N₂ x₀ x₀' v V F)
    {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ V) (κ : ℂ) :
    p1ttC l l' (p1ttPar (p1ttA l l') v q) (-pt 2) = -pt 2 ∧
    p1ttC l l' (p1ttPar (p1ttA l l') v q) (nodeU_chart.symm l') = nodeU_chart.symm l ∧
    p1ttC l l' (p1ttPar (p1ttA l l') v q)
      (nodeU_chart.symm (l' * p1ttKp l' (p1ttPar (p1ttA l l') v q) κ)) =
        nodeU_chart.symm (l * κ) :=
  p1tt_cg_marks hl hl' (p := p1ttPar (p1ttA l l') v q) (L.small q hq) κ

/-- The relation with the parameters of a lift over `a = 0`. -/
theorem P1huLift.rel0 {l l' : ℂ} (hl : l ≠ 0) (hl' : l' ≠ 0) {T T' : P1hdTw twoSpheres}
    {N₂ : Set (EU 0)} {x₀ x₀' : EU 0} {v : EU 0 → ℂ × ℂ}
    {V : Set (((ScBanach.const ℂ).prod EU) 0)}
    {F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
    (L : P1huLift hA hD hG hσ β hβ l l' T T' N₂ x₀ x₀' v V F)
    {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ V) (ha : q.1 = 0) :
    P1huRel0 hA hD l l' T T' q.2 (F q).2
      (p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA l l') v q)) := by
  have hP : (p1ttPar (p1ttA l l') v q).1 = 0 := by
    rw [← L.fst q hq]; exact (L.zero_iff q hq).1 ha
  refine ⟨p1tt_cf_pt2 _, L.rel_zero_main q hq ha, fun z => ?_⟩
  rw [L.rel_zero_ghost q hq ha, p1ttC_zero hl hl' hP]

variable (hA hD hG hσ hβ)

/-- Coefficients of two charts at `D₁₂₃` as coefficients of the general lift. -/
lemma p1hu2_coef {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {w₀ : W}
    {bf k1 k2 dp dm PA : ℂ × W → ℂ} {M : ℝ} {Vw : Set W} {N : Set (ℂ × W)}
    (H : P1ttCoef w₀ bf k1 k2 dp dm PA M Vw N) : P1tc1Coef w₀ bf k1 k2 dp dm M Vw :=
  ⟨H.k1_smooth, H.k2_smooth, H.dp_smooth, H.dm_smooth, H.M_nonneg, H.cpt, H.mem, fun h₁ hh => by
    obtain ⟨ε, hε, h⟩ := H.hyp h₁ hh
    exact ⟨ε, hε, p1tc1Hyp.of_tt h⟩⟩

include hs1 hδ0 hδ hW in
/-- **The lift between two charts at twisted triple points near a point of `a = 0`.** -/
theorem p1hu2_lift {l l' : ℂ} (hl : l ≠ 0) (hl' : Real.exp (-2 * Real.pi) < ‖l'‖)
    (T T' : P1hdTw twoSpheres) {x₀ x₀' : EU 0} {e : p1Conf3}
    (hrel0 : P1huRel0 hA hD l l' T T' x₀ x₀' e) (hz : ηe x₀' (Sum.inl (pt 0)) = 0)
    (hn : ∀ q, P1hgSl q → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hA δ h0 hmono hD (fun y => T'.c (Sum.inl y)) x₀') q))
    {N₁ N₂ : Set (EU 0)} (hN₁o : IsOpen N₁) (hN₂o : IsOpen N₂)
    (hadm₁ : ∀ x ∈ N₁, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηe x) ζ)
    (hr₀ : x₀ ∈ N₁) (hr₀' : x₀' ∈ N₂) :
    ∃ (v : EU 0 → ℂ × ℂ) (V : Set (((ScBanach.const ℂ).prod EU) 0))
      (F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0),
      P1huLift hA hD hG hσ β hβ l l' T T' N₂ x₀ x₀' v V F := by
  have hl'0 : l' ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hl')
  obtain ⟨he2, hrel, hrelg⟩ := hrel0
  have hCT := p1hf_smooth_inl T
  have hCT' := p1hf_smooth_inl T'
  have h02 : (pt 0 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  have h12 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  -- the moved points
  have hx1 := (p1NEta_spec hA δ h0 hmono hD x₀').2.2.2
  have hin : ∀ q, q ≠ pt 2 → P1hgSl q → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hA δ h0 hmono hD (fun y => T.c (Sum.inl y)) x₀) (p1Mob e q)) := fun q hq2 hq =>
    p1hk3_inj_comp (e := e) (P := q) (Q := p1Mob e q)
      (U' := p1hk1U hA δ h0 hmono hD (fun y => T'.c (Sum.inl y)) x₀')
      rfl hrel (p1hk2_mdiff hA δ h0 hmono hD hG hs1 hCT' x₀' hq2) (hn q hq)
  obtain ⟨Ux, v, hUxo, hx₀U, hvs, hve, hvp⟩ := p1hu1_moved hA δ h0 hmono hD hG hs1 hCT he2
    ((hrel (pt 0)).symm.trans (p1hu1U_sigma hA δ h0 hmono hD (pt 0) (fun y => T'.c (Sum.inl y)) hz))
    ((hrel (pt 1)).symm.trans (p1hk1U_sigma hA δ h0 hmono hD (fun y => T'.c (Sum.inl y)) x₀'))
    (hin _ h02 (Or.inl rfl)) (hin _ h12 (Or.inr rfl))
  obtain ⟨M, Vw, N, HC, hNs⟩ := p1tt_coef hl hl' (v x₀)
  have hvc : ContinuousOn v Ux := (hvs 0).continuousOn_base
  -- the domain of the parameters
  set S : ScBanach := (ScBanach.const ℂ).prod EU with hS
  set U₁ : Set (S 0) := {q | q.2 ∈ Ux ∩ N₁} with hU₁
  have hU₁o : IsOpen U₁ := (hUxo.inter hN₁o).preimage continuous_snd
  have hU₁d := p1nsi_isScDomain (Y := S) hU₁o
  have hsnd : IsScSmooth (E := S) (F := EU) U₁ Prod.snd :=
    (ScBanach.sndOp (ScBanach.const ℂ) EU).isScSmooth hU₁d
  have hfst : IsScSmooth (E := S) (F := ScBanach.const ℂ) U₁ Prod.fst :=
    (ScBanach.fstOp (ScBanach.const ℂ) EU).isScSmooth hU₁d
  have hv₁ : IsScSmooth (E := S) (F := ScBanach.const (ℂ × ℂ)) U₁ fun q => v q.2 :=
    IsScSmooth.comp hU₁d (p1nsi_isScDomain hUxo) hvs hsnd fun q hq => hq.1
  have hpr : IsScSmooth (E := S) (F := (ScBanach.const ℂ).prod (ScBanach.const (ℂ × ℂ))) U₁
      fun q => (q.1, v q.2) := hfst.scPair hU₁d hv₁
  have hprc : ContinuousOn (fun q : S 0 => (q.1, v q.2)) U₁ := (hpr 0).continuousOn_base
  set Us : Set (S 0) := U₁ ∩ (fun q : S 0 => (q.1, v q.2)) ⁻¹' N with hUs
  have hUso : IsOpen Us := hprc.isOpen_inter_preimage hU₁o HC.N_open
  have hUsd := p1nsi_isScDomain (Y := S) hUso
  have hs₀ : (((0 : ℂ), x₀) : S 0) ∈ Us := ⟨⟨hx₀U, hr₀⟩, HC.N_mem⟩
  have hPs : IsScSmooth (E := S) (F := ScBanach.const (ℂ × ℂ × ℂ)) Us
      (p1ttPar (p1ttA l l') v) := by
    have h1 : IsScSmooth (E := (ScBanach.const ℂ).prod (ScBanach.const (ℂ × ℂ)))
        (F := ScBanach.const (ℂ × ℂ × ℂ)) N (fun p : ℂ × ℂ × ℂ => (p1ttA l l' p, p.2)) :=
      IsScSmooth.of_contDiffOn_finiteDimensional (p1nsi_isScDomain HC.N_open)
        (HC.par_smooth.prodMk contDiff_snd.contDiffOn)
    exact IsScSmooth.comp hUsd (p1nsi_isScDomain HC.N_open) h1 (hpr.of_subset hUsd inter_subset_left)
      fun q hq => hq.2
  have hP₀ : p1ttPar (p1ttA l l') v (((0 : ℂ), x₀) : S 0) = ((0 : ℂ), v x₀) :=
    Prod.ext (HC.par_zero _ HC.N_mem rfl) rfl
  have hgh : ∀ y, p1hfMap0 T' (ηe x₀') (Sum.inr y) =
      p1hfMap0 T (ηe x₀) (Sum.inr (p1ttC l l' ((0 : ℂ), v x₀) y)) := by
    have hc : ∀ (T : P1hdTw twoSpheres) (x : EU 0),
        Continuous fun y : S2 => p1hfMap0 T (ηe x) (Sum.inr y) := fun T x => by
      have h1 := (p1hf_smooth_inr T).continuous
      have h2 := (p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x).1).comp continuous_inr
      have h3 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘ fun y : S2 =>
          (T.c (Sum.inr y), p1NPre p1NLoc (ηe x) (Sum.inr y))) :=
        contMDiff_p1Mob.continuous.comp (h1.prodMk h2)
      exact h3
    refine p1ng1_eq_of_chi (hc T' x₀') ((hc T x₀).comp (contMDiff_p1Mob_left _).continuous)
      (F := ∅) finite_empty fun z _ => ?_
    change p1hfMap0 T' (ηe x₀') (Sum.inr (nodeU_chart.symm z)) =
      p1hfMap0 T (ηe x₀) (Sum.inr (p1ttC l l' ((0 : ℂ), v x₀) (nodeU_chart.symm z)))
    rw [p1ttC_zero hl hl'0 rfl]
    exact hrelg z
  -- the lift
  obtain ⟨V₃, hV₃o, hs₃, hV₃, X, hX, hX0, -, HX⟩ := p1he_lift_hf hA hD hG hs1 hA hD hG hσ hs1
    hδ0 hδ hW hβ T T' (p1hu2_coef HC) hUso (a := fun q : S 0 => q.1)
    (hfst.of_subset hUsd inter_subset_left) (x := fun q : S 0 => q.2)
    (hsnd.of_subset hUsd inter_subset_left) hPs
    (fun q hq => HC.par_b _ hq.2)
    (fun q hq => ⟨fun h => HC.par_zero _ hq.2 h, fun h => by
      by_contra h'; exact HC.par_ne _ hq.2 h' h⟩) hs₀ hP₀
    (fun q hq => (hvp q.2 hq.1.1 _).2)
    (fun q hq => hadm₁ q.2 hq.1.2) hN₂o hadm₂ hr₀'
    (fun y => (hrel y).trans (congrArg (fun z => p1hfMap0 T (ηe x₀) (Sum.inl z)) (hve 0 y).symm))
    hgh (saA1_pos hG)
  have hV₃d := p1nsi_isScDomain (Y := S) hV₃o
  -- the projection
  set P : S 0 → ℂ × ℂ × ℂ := p1ttPar (p1ttA l l') v with hP
  have hP1 : IsScSmooth (E := S) (F := ScBanach.const ℂ) V₃ fun s => (P s).1 :=
    p1cc_sm_comp (f := fun v : ℂ × ℂ × ℂ => v.1) contDiff_fst hV₃o (hPs.of_subset hV₃d hV₃)
  set X' : S 0 → EU 0 := fun s => p1NProj hA δ h0 hmono hD hG hσ hβ (P s).1 (X s) with hX'
  have hlt : ∀ s ∈ V₃, ‖(P s).1‖ < saA1 hG := fun s hs => (HX s hs).2.1
  have hX's : IsScSmooth V₃ X' := p1ng1_proj_comp hA hD hG hσ hδ0 hβ hV₃d hP1 hX hlt
  have hX'z : ∀ s, (P s).1 = 0 → X' s = X s := fun s h => by
    rw [hX']; simp only [h]; exact p1NProj_zero hA δ h0 hmono hD hG hσ hβ _
  have hPz : (P (((0 : ℂ), x₀) : S 0)).1 = 0 := by rw [hP₀]
  have hX'0 : X' (((0 : ℂ), x₀) : S 0) = x₀' := (hX'z _ hPz).trans hX0
  have hX'c : ContinuousOn X' V₃ := (hX's 0).continuousOn_base
  -- the point `D(e₀)`
  set d₀ : EU 0 → S2 := fun x => p1ttU (Complex.exp (2 * Real.pi * (v x).1) * (1 + (v x).2))
    with hd₀
  have hd₀c : ContinuousOn d₀ Ux := by
    have h1 : Continuous fun w : ℂ × ℂ => p1ttU (Complex.exp (2 * Real.pi * w.1) * (1 + w.2)) :=
      contMDiff_p1ttU.continuous.comp ((Complex.continuous_exp.comp
        (continuous_const.mul continuous_fst)).mul (continuous_const.add continuous_snd))
    exact h1.comp_continuousOn hvc
  obtain ⟨ρT, hT⟩ := p1hf_exists_flat T
  obtain ⟨ρT', hT'⟩ := p1hf_exists_flat T'
  obtain ⟨b, hb, hbn⟩ := p1hf_far_nhds (p1ttU_ne
    (Complex.exp (2 * Real.pi * (v x₀).1) * (1 + (v x₀).2)))
  obtain ⟨b', hb', hbn'⟩ := p1hf_far_nhds h02
  obtain ⟨O, hOb, hOo, hOm⟩ := _root_.mem_nhds_iff.1 hbn
  have hT1 : P1hfFlat T (min ρT b) := hT.mono (lt_min hT.pos hb) (min_le_left _ _)
  have hT1' : P1hfFlat T' (min ρT' b') := hT'.mono (lt_min hT'.pos hb') (min_le_left _ _)
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin hT1.pos
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin hT1'.pos
  -- the smaller domain
  set Va : Set (S 0) := (V₃ ∩ X' ⁻¹' N₂) ∩ (V₃ ∩ (fun s => ‖(P s).1‖) ⁻¹' Iio e₂) with hVa
  have hVao : IsOpen Va := (hX'c.isOpen_inter_preimage hV₃o hN₂o).inter
    ((hP1 0).continuousOn_base.norm.isOpen_inter_preimage hV₃o isOpen_Iio)
  have hsndc : ContinuousOn (fun q : S 0 => d₀ q.2) V₃ :=
    hd₀c.comp continuous_snd.continuousOn fun q hq => (hV₃ hq).1.1
  set V₅ : Set (S 0) := (Va ∩ (V₃ ∩ (fun q : S 0 => d₀ q.2) ⁻¹' O)) ∩ {q : S 0 | ‖q.1‖ < e₁}
    with hV₅
  have hV₅o : IsOpen V₅ := (hVao.inter (hsndc.isOpen_inter_preimage hV₃o hOo)).inter
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
  have hs₅ : (((0 : ℂ), x₀) : S 0) ∈ V₅ := by
    refine ⟨⟨⟨⟨hs₃, (congrArg (· ∈ N₂) hX'0).mpr hr₀'⟩, hs₃, ?_⟩, hs₃, hOm⟩, ?_⟩
    · change ‖(P _).1‖ < e₂; rw [hPz, norm_zero]; exact he₂
    · change ‖(0 : ℂ)‖ < e₁; rw [norm_zero]; exact he₁
  have hsub : V₅ ⊆ V₃ := fun q hq => hq.1.2.1
  have hV₅d := p1nsi_isScDomain (Y := S) hV₅o
  have hzi : ∀ q ∈ V₅, q.1 = 0 ↔ (P q).1 = 0 := fun q hq =>
    ⟨fun h => HC.par_zero _ (hV₃ (hsub hq)).2 h, fun h => by
      by_contra h'; exact HC.par_ne _ (hV₃ (hsub hq)).2 h' h⟩
  -- the relations
  have R0 : ∀ q ∈ V₅, q.1 = 0 → ∀ y,
      p1hfMap0 T' (ηe (X' q)) (Sum.inl y) = p1hfMap0 T (ηe q.2) (Sum.inl (p1ttD (P q) y)) ∧
      p1hfMap0 T' (ηe (X' q)) (Sum.inr y) = p1hfMap0 T (ηe q.2) (Sum.inr (p1ttC l l' (P q) y)) :=
    fun q hq h y => by
      obtain ⟨-, -, -, -, r, -⟩ := HX q (hsub hq)
      rw [hX'z q ((hzi q hq).1 h)]
      exact r h y
  have R1 : ∀ q ∈ V₅, q.1 ≠ 0 → ∀ y,
      p1hfGl T' β (P q).1 (p1NPre p1NLoc (ηe (X' q))) y =
        p1hfGl T β q.1 (p1NPre p1NLoc (ηe q.2)) (p1ttD (P q) y) := fun q hq h y => by
    obtain ⟨m1, -, -, -, -, r⟩ := HX q (hsub hq)
    have ha' : (P q).1 ≠ 0 := fun h' => h ((hzi q hq).2 h')
    obtain ⟨ζ, hζ⟩ := hadm₂ _ m1
    obtain ⟨ζ', hζ'⟩ := hadm₂ _ hq.1.1.1.2
    refine Eq.trans ?_ ((r h).1 y)
    exact congrArg (p1Mob (p1hfC T' (P q).1 y)) (p1inw_gl_proj hA δ h0 hmono hD hG hσ hβ hs1
      ha' (hlt q (hsub hq)) (X q) hζ hζ' y)
  refine ⟨v, V₅, fun q => ((P q).1, X' q), ?_⟩
  exact
    { isOpen := hV₅o
      mem := hs₅
      smooth := (hP1.of_subset hV₅d hsub).scPair hV₅d (hX's.of_subset hV₅d hsub)
      base := Prod.ext hPz hX'0
      par_smooth := hPs.of_subset hV₅d (hsub.trans hV₃)
      fst := fun q hq => rfl
      fst_lt := fun q hq => hlt q (hsub hq)
      snd_mem := fun q hq => hq.1.1.1.2
      proj := fun q hq => congrArg (fun L => L (X q))
        (p1NProj_idem hA δ h0 hmono hD hG hσ hβ (hlt q (hsub hq)))
      small := fun q hq => hNs _ (hV₃ (hsub hq)).2
      zero_iff := hzi
      eta_zero := fun q hq => by
        have hD0 : p1ttD (P q) (pt 0) = d₀ q.2 := p1ttD_pt0 _
        have hval : p1hfMap0 T (ηe q.2) (Sum.inl (p1ttD (P q) (pt 0))) =
            p1Mob (T'.c (Sum.inl (pt 0))) (pt 0) := (hvp q.2 (hV₃ (hsub hq)).1.1 _).1
        have key : p1hfMap0 T' (ηe (X' q)) (Sum.inl (pt 0)) =
            p1Mob (T'.c (Sum.inl (pt 0))) (pt 0) := by
          by_cases ha : q.1 = 0
          · exact ((R0 q hq ha (pt 0)).1).trans hval
          · have ha' : (P q).1 ≠ 0 := fun h => ha ((hzi q hq).2 h)
            have h := R1 q hq ha (pt 0)
            rw [p1hu_gl_far hT1 hβ (E₁ _ ha hq.2) _ (y := p1ttD (P q) (pt 0)) (by
                rw [hD0]; exact (hOb hq.1.2.2).mono (min_le_right _ _)),
              p1hu_gl_far hT1' hβ (E₂ _ ha' hq.1.1.2.2) _
                (hbn'.self_of_nhds.mono (min_le_right _ _))] at h
            exact h.trans hval
        exact p1tt_eta_zero_of (p1Mob_injective _ key)
      rel_zero_main := fun q hq h y => (R0 q hq h y).1
      rel_zero_ghost := fun q hq h y => (R0 q hq h y).2
      rel_ne := R1
      conj := fun q hq h y => ((HX q (hsub hq)).2.2.2.2.2 h).2 y }

end Lift

end GWMemoir
