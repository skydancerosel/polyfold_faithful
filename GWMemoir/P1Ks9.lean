import GWMemoir.P1Ks8

/-!
# The charts at the triple points through a diffeomorphism of the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Lemmas
3.14–3.17, for the maps `ψ ∘ u`, `ψ` a diffeomorphism of `S²`, near the maps with one node and two
marked points on the second sphere.

* `P1ksLiftT`, **`p1ks_liftT`**: the lift of `x ↦ ψ ∘ u_x` near `a = 0`;
* `p1ks_relT_zero`, `p1ks_relT_ne`: the relation of the maps gives `β ≅ ψ ∘ α`; `p1ks_relT_of`: the
  converse over `a = 0`;
* **`p1ks_isoLiftT`**: near an object with one node of a chart `T` there is an sc-smooth map `F`
  into the ambient space of a second chart `T'` with `obj'(F y) ≅ ψ ∘ obj(y)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-- The relation from an isomorphism of the domains in the other direction. -/
lemma P1ksRel.of_inv {ψ : S2 → S2} {d : ℝ} {α β : StableMap omS2 3 3 d} (f : β.dom.Iso α.dom)
    (h : ∀ y, β.u y = ψ (α.u (f.φ y))) : P1ksRel ψ α β := ⟨f.symm, fun y => by
  have h1 := h (f.symm.φ y)
  have h2 : f.φ (f.symm.φ y) = y := f.φ.apply_symm_apply y
  rwa [h2] at h1⟩

/-! ## 1. The lift -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hs1 : ∀ j, A.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The relation over `a = 0`** of `ψ` of the maps of a chart at a twisted triple point with the
maps of a second one. -/
def P1ksRelT0 (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (l l' : ℂ) (T T' : P1hdTw twoSpheres)
    (x x' : EU 0) (e : p1Conf3) : Prop :=
  p1Mob e (pt 2) = pt 2 ∧
    (∀ y, p1hfMap0 T' (ηe x') (Sum.inl y) = ψ (p1hfMap0 T (ηe x) (Sum.inl (p1Mob e y)))) ∧
    ∀ z, p1hfMap0 T' (ηe x') (Sum.inr (nodeU_chart.symm z)) =
      ψ (p1hfMap0 T (ηe x) (Sum.inr (nodeU_chart.symm (l / l' * z))))

/-- **A lift of `x ↦ ψ ∘ u_x` near `(0, x₀)` with its data.**  `V ∋ (0, x₀)` is open,
`F(a, x) = (a', η')` is sc-smooth on `V`; `P(a, x) = (a', v x)`. -/
structure P1ksLiftT (β : ℝ → ℝ) (hβ : IsCutoff β)
    (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (l l' : ℂ) (T T' : P1hdTw twoSpheres)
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
    ψ (p1hfMap0 T (ηe q.2) (Sum.inl (p1ttD (p1ttPar (p1ttA l l') v q) y)))
  /-- The relation on the ghost sphere over `a = 0`. -/
  rel_zero_ghost : ∀ q ∈ V, q.1 = 0 → ∀ y, p1hfMap0 T' (ηe (F q).2) (Sum.inr y) =
    ψ (p1hfMap0 T (ηe q.2) (Sum.inr (p1ttC l l' (p1ttPar (p1ttA l l') v q) y)))
  /-- The relation of the glued maps over `a ≠ 0`. -/
  rel_ne : ∀ q ∈ V, q.1 ≠ 0 → ∀ y, p1hfGl T' β (F q).1 (p1NPre p1NLoc (ηe (F q).2)) y =
    ψ (p1hfGl T β q.1 (p1NPre p1NLoc (ηe q.2)) (p1ttD (p1ttPar (p1ttA l l') v q) y))
  /-- The two domain maps correspond through the gluing identifications. -/
  conj : ∀ q ∈ V, q.1 ≠ 0 → ∀ y,
    p1ttD (p1ttPar (p1ttA l l') v q) (p1ng1Inv (nodeSa_c (F q).1) y) =
      p1ng1Inv (nodeSa_c q.1) (p1ttC l l' (p1ttPar (p1ttA l l') v q) y)

variable {hA hD hG hσ hβ} {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}

/-- **The images of the marked points of the ghost sphere under the ghost map.** -/
theorem P1ksLiftT.marks {l l' : ℂ} (hl : l ≠ 0) (hl' : l' ≠ 0) {T T' : P1hdTw twoSpheres}
    {N₂ : Set (EU 0)} {x₀ x₀' : EU 0} {v : EU 0 → ℂ × ℂ}
    {V : Set (((ScBanach.const ℂ).prod EU) 0)}
    {F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
    (L : P1ksLiftT hA hD hG hσ β hβ ψ l l' T T' N₂ x₀ x₀' v V F)
    {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ V) (κ : ℂ) :
    p1ttC l l' (p1ttPar (p1ttA l l') v q) (-pt 2) = -pt 2 ∧
    p1ttC l l' (p1ttPar (p1ttA l l') v q) (nodeU_chart.symm l') = nodeU_chart.symm l ∧
    p1ttC l l' (p1ttPar (p1ttA l l') v q)
      (nodeU_chart.symm (l' * p1ttKp l' (p1ttPar (p1ttA l l') v q) κ)) =
        nodeU_chart.symm (l * κ) :=
  p1tt_cg_marks hl hl' (p := p1ttPar (p1ttA l l') v q) (L.small q hq) κ

/-- The relation with the parameters of a lift over `a = 0`. -/
theorem P1ksLiftT.rel0 {l l' : ℂ} (hl : l ≠ 0) (hl' : l' ≠ 0) {T T' : P1hdTw twoSpheres}
    {N₂ : Set (EU 0)} {x₀ x₀' : EU 0} {v : EU 0 → ℂ × ℂ}
    {V : Set (((ScBanach.const ℂ).prod EU) 0)}
    {F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
    (L : P1ksLiftT hA hD hG hσ β hβ ψ l l' T T' N₂ x₀ x₀' v V F)
    {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ V) (ha : q.1 = 0) :
    P1ksRelT0 hA hD ψ l l' T T' q.2 (F q).2
      (p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA l l') v q)) := by
  have hP : (p1ttPar (p1ttA l l') v q).1 = 0 := by
    rw [← L.fst q hq]; exact (L.zero_iff q hq).1 ha
  refine ⟨p1tt_cf_pt2 _, L.rel_zero_main q hq ha, fun z => ?_⟩
  rw [L.rel_zero_ghost q hq ha, p1ttC_zero hl hl' hP]

variable (hA hD hG hσ hβ)

include hs1 hδ0 hδ hW in
/-- **The lift of `x ↦ ψ ∘ u_x` between two charts at twisted triple points** near a point of
`a = 0`. -/
theorem p1ks_liftT (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) {l l' : ℂ} (hl : l ≠ 0)
    (hl' : Real.exp (-2 * Real.pi) < ‖l'‖)
    (T T' : P1hdTw twoSpheres) {x₀ x₀' : EU 0} {e : p1Conf3}
    (hrel0 : P1ksRelT0 hA hD ψ l l' T T' x₀ x₀' e) (hz : ηe x₀' (Sum.inl (pt 0)) = 0)
    (hn : ∀ q, P1hgSl q → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hA δ h0 hmono hD (fun y => T'.c (Sum.inl y)) x₀') q))
    {N₁ N₂ : Set (EU 0)} (hN₁o : IsOpen N₁) (hN₂o : IsOpen N₂)
    (hadm₁ : ∀ x ∈ N₁, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηe x) ζ)
    (hr₀ : x₀ ∈ N₁) (hr₀' : x₀' ∈ N₂) :
    ∃ (v : EU 0 → ℂ × ℂ) (V : Set (((ScBanach.const ℂ).prod EU) 0))
      (F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0),
      P1ksLiftT hA hD hG hσ β hβ ψ l l' T T' N₂ x₀ x₀' v V F := by
  have hl'0 : l' ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hl')
  obtain ⟨he2, hrel, hrelg⟩ := hrel0
  have hCT := p1hf_smooth_inl T
  have hCT' := p1hf_smooth_inl T'
  have h02 : (pt 0 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  have h12 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  have hsy : ∀ a b : S2, ψ a = b → a = ψ.symm b := fun a b h =>
    (ψ.symm_apply_apply a).symm.trans (congrArg ψ.symm h)
  -- the moved points
  have hx1 := (p1NEta_spec hA δ h0 hmono hD x₀').2.2.2
  have hin : ∀ q, q ≠ pt 2 → P1hgSl q → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hA δ h0 hmono hD (fun y => T.c (Sum.inl y)) x₀) (p1Mob e q)) := fun q hq2 hq =>
    p1ks_inj_comp ψ (e := e) (P := q) (Q := p1Mob e q)
      (U' := p1hk1U hA δ h0 hmono hD (fun y => T'.c (Sum.inl y)) x₀')
      rfl hrel (p1hk2_mdiff hA δ h0 hmono hD hG hs1 hCT' x₀' hq2) (hn q hq)
  obtain ⟨Ux, v, hUxo, hx₀U, hvs, hve, hvp⟩ := p1hu1_moved hA δ h0 hmono hD hG hs1 hCT he2
    (hsy _ _ ((hrel (pt 0)).symm.trans
      (p1hu1U_sigma hA δ h0 hmono hD (pt 0) (fun y => T'.c (Sum.inl y)) hz)))
    (hsy _ _ ((hrel (pt 1)).symm.trans
      (p1hk1U_sigma hA δ h0 hmono hD (fun y => T'.c (Sum.inl y)) x₀')))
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
    exact IsScSmooth.comp hUsd (p1nsi_isScDomain HC.N_open) h1
      (hpr.of_subset hUsd inter_subset_left)
      fun q hq => hq.2
  have hP₀ : p1ttPar (p1ttA l l') v (((0 : ℂ), x₀) : S 0) = ((0 : ℂ), v x₀) :=
    Prod.ext (HC.par_zero _ HC.N_mem rfl) rfl
  have hgh : ∀ y, p1hfMap0 T' (ηe x₀') (Sum.inr y) =
      ψ (p1hfMap0 T (ηe x₀) (Sum.inr (p1ttC l l' ((0 : ℂ), v x₀) y))) := by
    have hc : ∀ (T : P1hdTw twoSpheres) (x : EU 0),
        Continuous fun y : S2 => p1hfMap0 T (ηe x) (Sum.inr y) := fun T x => by
      have h1 := (p1hf_smooth_inr T).continuous
      have h2 := (p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x).1).comp continuous_inr
      have h3 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘ fun y : S2 =>
          (T.c (Sum.inr y), p1NPre p1NLoc (ηe x) (Sum.inr y))) :=
        contMDiff_p1Mob.continuous.comp (h1.prodMk h2)
      exact h3
    refine p1ng1_eq_of_chi (hc T' x₀') (ψ.continuous.comp
      ((hc T x₀).comp (contMDiff_p1Mob_left _).continuous))
      (F := ∅) finite_empty fun z _ => ?_
    rw [p1ttC_zero hl hl'0 rfl]
    exact hrelg z
  -- the lift
  obtain ⟨V₃, hV₃o, hs₃, hV₃, X, hX, hX0, -, HX⟩ := p1ks_lift_hf hA hD hG hs1 hA hD hG hσ hs1
    hδ0 hδ hW hβ ψ T T' (p1hu2_coef HC) hUso (a := fun q : S 0 => q.1)
    (hfst.of_subset hUsd inter_subset_left) (x := fun q : S 0 => q.2)
    (hsnd.of_subset hUsd inter_subset_left) hPs
    (fun q hq => HC.par_b _ hq.2)
    (fun q hq => ⟨fun h => HC.par_zero _ hq.2 h, fun h => by
      by_contra h'; exact HC.par_ne _ hq.2 h' h⟩) hs₀ hP₀
    (fun q hq => (congrArg ψ (hvp q.2 hq.1.1 _).2).trans (ψ.apply_symm_apply _))
    (fun q hq => hadm₁ q.2 hq.1.2) hN₂o hadm₂ hr₀'
    (fun y => (hrel y).trans (congrArg (fun z => ψ (p1hfMap0 T (ηe x₀) (Sum.inl z)))
      (hve 0 y).symm))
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
      p1hfMap0 T' (ηe (X' q)) (Sum.inl y) = ψ (p1hfMap0 T (ηe q.2) (Sum.inl (p1ttD (P q) y))) ∧
      p1hfMap0 T' (ηe (X' q)) (Sum.inr y) = ψ (p1hfMap0 T (ηe q.2) (Sum.inr (p1ttC l l' (P q) y)))
        :=
    fun q hq h y => by
      obtain ⟨-, -, -, -, r, -⟩ := HX q (hsub hq)
      rw [hX'z q ((hzi q hq).1 h)]
      exact r h y
  have R1 : ∀ q ∈ V₅, q.1 ≠ 0 → ∀ y,
      p1hfGl T' β (P q).1 (p1NPre p1NLoc (ηe (X' q))) y =
        ψ (p1hfGl T β q.1 (p1NPre p1NLoc (ηe q.2)) (p1ttD (P q) y)) := fun q hq h y => by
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
        have hval : ψ (p1hfMap0 T (ηe q.2) (Sum.inl (p1ttD (P q) (pt 0)))) =
            p1Mob (T'.c (Sum.inl (pt 0))) (pt 0) :=
          (congrArg ψ (hvp q.2 (hV₃ (hsub hq)).1.1 _).1).trans (ψ.apply_symm_apply _)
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

/-! ## 2. The objects -/

section Obj

variable (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {D D' : P1hgDat} (h : P1hgOK hA δ h0 hmono hD D) (h' : P1hgOK hA δ h0 hmono hD D')
  (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D) (p' : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D')

local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **Over `a = a' = 0` the relation gives the relation `β ≅ ψ ∘ α` of the objects.** -/
theorem p1ks_relT_zero (ha : p.x.1.1 = 0) (ha' : p'.x.1.1 = 0) (hκ : p'.κ = p.κ) {e : p1Conf3}
    (hrel : P1ksRelT0 hA hD ψ D.l D'.l D.A D'.A p.x.1.2 p'.x.1.2 e) :
    P1ksRel ψ (p1hgObj h p) (p1hgObj h' p') := by
  obtain ⟨he, hin, hgh⟩ := hrel
  have hL := p1hgOK_lam h p
  have hL' := p1hgOK_lam h' p'
  have hl := p1tco_lam_ne_zero hL
  have hl' := p1tco_lam_ne_zero hL'
  have hμ : D.l / D'.l ≠ 0 := div_ne_zero hl hl'
  have hgh' : ∀ y, p1hfMap0 D'.A (ηe p'.x.1.2) (Sum.inr y) =
      ψ (p1hfMap0 D.A (ηe p.x.1.2) (Sum.inr (p1ttSc hμ y))) := by
    refine p1ng1_eq_of_chi (p1hu3_cont_ghost D'.A p'.x.1.2)
      (ψ.continuous.comp
        ((p1hu3_cont_ghost D.A p.x.1.2).comp (p1ttSc hμ).contMDiff.continuous))
      (F := ∅) finite_empty fun z _ => ?_
    rw [p1ttSc_chi]
    exact hgh z
  have hdom : ∀ (k k' : ℂ) (hk : P1TripLam D.l k) (hk' : P1TripLam D'.l k'), k' = k →
      ∃ f : (p1TripDom0F D'.l k' hk').Iso (p1TripDom0F D.l k hk),
        (∀ y : S2, f.φ (Sum.inl y : S22) = (Sum.inl (p1Mob e y) : S22)) ∧
        ∀ y : S2, f.φ (Sum.inr y : S22) = (Sum.inr (p1ttSc hμ y) : S22) := by
    rintro k _ hk hk' rfl
    exact ⟨p1ttIso0 hk hk' he hμ (div_mul_cancel₀ _ hl'), fun _ => rfl, fun _ => rfl⟩
  obtain ⟨f, f1, f2⟩ := hdom p.κ p'.κ hL hL' hκ
  have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObj0 h p → α' = p1hgObj0 h' p' →
      P1ksRel ψ α α' := by
    rintro _ _ rfl rfl
    refine P1ksRel.of_inv f ?_
    rintro (y | y)
    · exact (hin y).trans (congrArg ψ (congrArg (p1hfMap0 D.A (ηe p.x.1.2)) (f1 y)).symm)
    · exact (hgh' y).trans (congrArg ψ (congrArg (p1hfMap0 D.A (ηe p.x.1.2)) (f2 y)).symm)
  exact key _ _ (p1hgObj_of_zero h p ha) (p1hgObj_of_zero h' p' ha')

/-- **Over `a, a' ≠ 0` the relation of the glued maps gives the relation `β ≅ ψ ∘ α` of the
objects.** -/
theorem p1ks_relT_ne (ha : p.x.1.1 ≠ 0) (ha' : p'.x.1.1 ≠ 0) {dd : p1Conf3} {C : S2 → S2}
    (hrel : ∀ y, p1hfGl D'.A β p'.x.1.1 (p1NPre p1NLoc (ηe p'.x.1.2)) y =
      ψ (p1hfGl D.A β p.x.1.1 (p1NPre p1NLoc (ηe p.x.1.2)) (p1Mob dd y)))
    (hconj : ∀ y, p1Mob dd (p1ng1Inv (nodeSa_c p'.x.1.1) y) =
      p1ng1Inv (nodeSa_c p.x.1.1) (C y))
    (hC0 : C (nodeU_chart.symm D'.l) = nodeU_chart.symm D.l) (hC1 : C (-pt 2) = -pt 2)
    (hC2 : C (nodeU_chart.symm (D'.l * p'.κ)) = nodeU_chart.symm (D.l * p.κ)) :
    P1ksRel ψ (p1hgObj h p) (p1hgObj h' p') := by
  have hL := p1hgOK_lam h p
  have hL' := p1hgOK_lam h' p'
  have hs := p1hg_a_half p
  have hs' := p1hg_a_half p'
  have hdd : ∀ i, p1MAutDiffeo (p1MobAut dd) (p1ttQ p'.x.1.1 hL' i) = p1ttQ p.x.1.1 hL i := by
    obtain ⟨a0, a1, a2⟩ := p1ttQ_eq p.x.1.1 hL
    obtain ⟨b0, b1, b2⟩ := p1ttQ_eq p'.x.1.1 hL'
    intro i
    change p1Mob dd _ = _
    fin_cases i
    · change p1Mob dd (p1ttQ p'.x.1.1 hL' 0) = p1ttQ p.x.1.1 hL 0
      rw [a0, b0, hconj, hC0]
    · change p1Mob dd (p1ttQ p'.x.1.1 hL' 1) = p1ttQ p.x.1.1 hL 1
      rw [a1, b1, hconj, hC1]
    · change p1Mob dd (p1ttQ p'.x.1.1 hL' 2) = p1ttQ p.x.1.1 hL 2
      rw [a2, b2, hconj, hC2]
  set f : (p1TripDomSaF p'.x.1.1 D'.l p'.κ ha' hs' hL').Iso
      (p1TripDomSaF p.x.1.1 D.l p.κ ha hs hL) :=
    (p1ttNm ha' hs' hL').symm.trans ((p1tdSphIso (hu := p1ttQ_injective ha' hs' hL')
      (hv := p1ttQ_injective ha hs hL) (p1MAutDiffeo (p1MobAut dd))
      (p1tt_mob_holo dd) hdd).trans (p1ttNm ha hs hL)) with hf
  have hfv : ∀ w : S2, @Eq S2 (f.φ (nodeSa_mob (nodeSa_c p'.x.1.1) w))
      (nodeSa_mob (nodeSa_c p.x.1.1) (p1Mob dd w)) := fun w => by
    have e1 : (p1ttNm ha' hs' hL').φ w = nodeSa_mob (nodeSa_c p'.x.1.1) w :=
      nodeSaMfd_mobC_apply (nodeSa_c_ne_one ha' hs') (nodeSa_c_ne_I ha' hs') w
    have e2 : (p1ttNm ha' hs' hL').symm.φ (nodeSa_mob (nodeSa_c p'.x.1.1) w) = w := by
      rw [← e1]; exact NodalSurface.Iso.symm_apply_apply _ _
    change nodeSaMfd_mobC (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs)
      (p1Mob dd ((p1ttNm ha' hs' hL').symm.φ (nodeSa_mob (nodeSa_c p'.x.1.1) w))) = _
    rw [e2, nodeSaMfd_mobC_apply]
  have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObjSa h p ha → α' = p1hgObjSa h' p' ha' →
      P1ksRel ψ α α' := by
    rintro _ _ rfl rfl
    refine P1ksRel.of_inv f fun y => ?_
    obtain ⟨w, rfl⟩ : ∃ w : S2, nodeSa_mob (nodeSa_c p'.x.1.1) w = y :=
      (nodeSa_mob_bijective (nodeSa_c_ne_one ha' hs') (nodeSa_c_ne_I ha' hs')).2 y
    refine Eq.trans ?_ (congrArg ψ (congrArg (p1hfMapSa D.A β p.x.1.1 (ηe p.x.1.2)) (hfv w)).symm)
    change p1hfGl D'.A β p'.x.1.1 (p1NPre p1NLoc (ηe p'.x.1.2)) (nodeSa_mobInv (nodeSa_c p'.x.1.1)
        (nodeSa_mob (nodeSa_c p'.x.1.1) w)) =
      ψ (p1hfGl D.A β p.x.1.1 (p1NPre p1NLoc (ηe p.x.1.2)) (nodeSa_mobInv (nodeSa_c p.x.1.1)
        (nodeSa_mob (nodeSa_c p.x.1.1) (p1Mob dd w))))
    rw [nodeSa_mobInv_mob (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs),
      nodeSa_mobInv_mob (nodeSa_c_ne_one ha' hs') (nodeSa_c_ne_I ha' hs')]
    exact hrel w
  exact key _ _ (p1hgObj_of_ne h p ha) (p1hgObj_of_ne h' p' ha')

/-- A nodal object of one chart is not in relation with a glued object of the other. -/
theorem p1ks_typeT (f : P1ksRel ψ (p1hgObj h p) (p1hgObj h' p')) : p.x.1.1 = 0 ↔ p'.x.1.1 = 0 := by
  have key : ∀ (D D' : P1hgDat) (h : P1hgOK hA δ h0 hmono hD D) (h' : P1hgOK hA δ h0 hmono hD D')
      (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D)
      (p' : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D'),
      (p1hgObj h p).dom.Iso (p1hgObj h' p').dom → p.x.1.1 = 0 → p'.x.1.1 = 0 :=
    fun D D' h h' p p' f ha => by
      by_contra ha'
      have hn := p1cd_nodes_ncard f
      rw [(p1hgObj_zero_dom_u h p ha).1, (p1hgObj_ne_dom_u h' p' ha').1] at hn
      have h1 : (p1TripDom0F D.l p.κ (p1hgOK_lam h p)).nodes.ncard = 1 := Set.ncard_singleton _
      have h2 : (p1TripDomSaF p'.x.1.1 D'.l p'.κ ha' (p1hg_a_half p')
        (p1hgOK_lam h' p')).nodes.ncard = 0 := Set.ncard_empty _
      rw [h1, h2] at hn
      exact absurd hn one_ne_zero
  obtain ⟨f, -⟩ := f
  exact ⟨key _ _ h h' p p' f, key _ _ h' h p' p f.symm⟩

/-- **The relation `β ≅ ψ ∘ α` over `a = 0`** gives the relation of the maps. -/
theorem p1ks_relT_of (ha : p.x.1.1 = 0) (f : P1ksRel ψ (p1hgObj h p) (p1hgObj h' p')) :
    p'.x.1.1 = 0 ∧ p.κ = p'.κ ∧ ∃ e, P1ksRelT0 hA hD ψ D.l D'.l D.A D'.A p.x.1.2 p'.x.1.2 e := by
  have ha' := (p1ks_typeT ψ h h' p p' f).1 ha
  have hL := p1hgOK_lam h p
  have hL' := p1hgOK_lam h' p'
  have hl := p1tco_lam_ne_zero hL
  have hl' := p1tco_lam_ne_zero hL'
  refine ⟨ha', ?_⟩
  have key : ∀ α α' : StableMap omS2 3 3 (δ 0), α = p1hgObj0 h p → α' = p1hgObj0 h' p' →
      P1ksRel ψ α α' → p.κ = p'.κ ∧
        ∃ e, P1ksRelT0 hA hD ψ D.l D'.l D.A D'.A p.x.1.2 p'.x.1.2 e := by
    rintro _ _ rfl rfl ⟨g, hg⟩
    let gφ : (p1TripDom0F D.l p.κ hL).Iso (p1TripDom0F D'.l p'.κ hL') := g
    have hcomm : ∀ z, p1hfMap0 D'.A (ηe p'.x.1.2) (gφ.φ z) = ψ (p1hfMap0 D.A (ηe p.x.1.2) z) := hg
    obtain ⟨hκ, hgh⟩ := p1off2_T0_ghost hL hL' gφ
    obtain ⟨μ, hol, hμ2, hmain⟩ := p1off2_T0_main hL hL' gφ
    obtain ⟨h01, h02, h12, hmob⟩ := p1off2_symm_eq_mob μ hol hμ2
    have keyL : ∀ w, p1hfMap0 D'.A (ηe p'.x.1.2) (Sum.inl (μ w)) =
        ψ (p1hfMap0 D.A (ηe p.x.1.2) (Sum.inl w)) :=
      fun w => (congrArg (p1hfMap0 D'.A (ηe p'.x.1.2)) (hmain w)).symm.trans (hcomm _)
    have keyR : ∀ w, p1hfMap0 D'.A (ηe p'.x.1.2)
        (Sum.inr ((p1off2ScIso (p1off2_ratio_ne hL hL')).φ w)) =
          ψ (p1hfMap0 D.A (ηe p.x.1.2) (Sum.inr w)) :=
      fun w => (congrArg (p1hfMap0 D'.A (ηe p'.x.1.2)) (hgh w)).symm.trans (hcomm _)
    refine ⟨hκ, ⟨(μ.symm (pt 0), μ.symm (pt 1), pt 2), h01, h02, h12⟩, p1Mob_eval _ 2,
      fun y => ?_, fun z => ?_⟩
    · have := keyL (μ.symm y); rw [μ.apply_symm_apply] at this; rw [← hmob y]; exact this
    · have h3 := keyR (nodeU_chart.symm (D.l / D'.l * z))
      rw [p1off2Sc_chi] at h3
      have h4 : D'.l / D.l * (D.l / D'.l * z) = z := by field_simp
      rw [h4] at h3
      exact h3
  exact key _ _ (p1hgObj_of_zero h p ha) (p1hgObj_of_zero h' p' ha') f

end Obj

/-! ## 3. The comparison at the nodal points -/

section Pair

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hE : P1TripObjE0 C}
  (hEc : P1TripEc C) {h1 : ∀ j, (ntA2 C).s0 j = 1} {β : ℝ → ℝ} {hβ : IsCutoff β} {D D' : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D')

set_option hygiene false in
local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "EN" => (ScBanach.const ℂ).prod EU2
set_option hygiene false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

variable {x₀ x₀' : EU2 0} {v : EU2 0 → ℂ × ℂ} {V : Set (EN 0)} {F : EN 0 → EN 0}
  {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
  (L : P1ksLiftT (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) β hβ ψ D.l
    D'.l
    D.A D'.A {x | ‖x‖ < D'.r} x₀ x₀' v V F)

include hEc L in
/-- The values of a lift lie in the space of the sections with `η(e₀) = 0`. -/
theorem p1ks_mem_ntEu {q : EN 0} (hq : q ∈ V) : (F q).2.1 ∈ ntEu C := by
  obtain ⟨k1, -, k2, -⟩ := p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (F q).2
  exact hEc _ (F q).2.2 ⟨_, k1, k2, L.eta_zero q hq⟩

include hEc L in
/-- **The domain is open and the ambient map is sc-smooth there.** -/
theorem p1ks_domU_smooth :
    IsOpen (p1hu4U hle D D' v V F) ∧
      IsScSmooth (E := ET) (F := ET) (p1hu4U hle D D' v V F) (p1hu4F hle D D' v F) := by
  obtain ⟨hUo, hUs⟩ := isScSmooth_p1ttFm (hle := hle) (l' := D'.l) (κ₀ := D.κ₀) (κ₁ := D'.κ₀)
    L.isOpen L.par_smooth L.smooth fun q hq => p1ks_mem_ntEu hEc L hq
  have hWo : IsOpen {w : ET 0 | D'.κ₀ + w.1.1 ∈ ball D'.κ₀ D'.t ∧
      ‖w.1.2 p1nbJ‖ < min D'.s (ntSpA1 C)} :=
    (isOpen_ball.preimage (continuous_const.add (continuous_fst.comp continuous_fst))).inter
      (isOpen_lt ((continuous_apply p1nbJ).comp (continuous_snd.comp continuous_fst)).norm
        continuous_const)
  have h := (hUs 0).continuousOn_base.isOpen_inter_preimage hUo hWo
  exact ⟨h, hUs.of_subset (p1nsi_isScDomain h) inter_subset_left⟩

include hEc L in
/-- **The ambient map takes values in the set of the second chart.** -/
theorem p1ks_mem_OT {z : ET 0} (hz : z ∈ p1hu4U hle D D' v V F) :
    p1hu4F hle D D' v F z ∈ p1hgO C hβ D' := by
  obtain ⟨hzV, hk, ha⟩ := hz
  have hE' := p1ks_mem_ntEu hEc L hzV
  have hy : F (p1ttJ C hle z) ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 hβ D'.r :=
    (mem_p1NO _ _ _ _ _ _ _ _ hβ).2 ⟨L.fst_lt _ hzV, L.proj _ hzV, L.snd_mem _ hzV⟩
  have hk' : p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle z)) (D.κ₀ + z.1.1) ∈
      ball D'.κ₀ D'.t := by
    have h := hk
    rwa [p1ttFm_par, add_sub_cancel] at h
  have h := p1hu4_mem_pt hβ hk' hy
    (lt_of_lt_of_le ha (min_le_right _ _)) (lt_of_lt_of_le ha (min_le_left _ _)) hE'
  have e : p1hu4F hle D D' v F z = ((p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle z))
      (D.κ₀ + z.1.1) - D'.κ₀, fun _ => (F (p1ttJ C hle z)).1), ⟨(F (p1ttJ C hle z)).2.1, hE'⟩) :=
    Prod.ext p1ttFm_par (Subtype.ext (p1ttFm_val hE'))
  rw [e]
  exact h

include hEc L in
/-- **The ambient map of a lift gives the relation `β ≅ ψ ∘ α` of the objects.** -/
theorem p1ks_relT_of_lift {q : p1hgO C hβ D} {q' : p1hgO C hβ D'}
    (hq : q.1 ∈ p1hu4U hle D D' v V F) (hq' : q'.1 = p1hu4F hle D D' v F q.1) :
    P1ksRel ψ (p1hgObj h (p1hgParC hle hE q)) (p1hgObj h' (p1hgParC hle hE q')) := by
  set p := p1hgParC hle hE q with hp
  set p' := p1hgParC hle hE q' with hp'
  have hl := p1tco_lam_ne_zero (p1hgOK_lam h p)
  have hl' := p1tco_lam_ne_zero (p1hgOK_lam h' p')
  have hV : p1ttJ C hle q.1 ∈ V := hq.1
  have hE' := p1ks_mem_ntEu hEc L hV
  have hX : p.x.1 = p1ttJ C hle q.1 := rfl
  have hX' : p'.x.1 = F (p1ttJ C hle q.1) := by
    have e : p'.x.1 = p1ttJ C hle q'.1 := rfl
    rw [e, hq']
    exact p1ttJ_Fm hE'
  have hk : p'.κ = p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle q.1)) p.κ := by
    change D'.κ₀ + q'.1.1.1 = _
    rw [hq', p1ttFm_par]
    exact add_sub_cancel _ _
  rw [← hX] at hV hX' hk
  by_cases ha : p.x.1.1 = 0
  · have ha' : p'.x.1.1 = 0 := by rw [hX']; exact (L.zero_iff _ hV).1 ha
    refine p1ks_relT_zero ψ h h' p p' ha ha' ?_
      (e := p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v p.x.1)) ?_
    · rw [hk, p1ttKp, ← L.fst _ hV, ← hX', ha', sdnl_cZ_zero, mul_zero, zero_div, mul_zero,
        add_zero]
    · rw [hX']
      exact L.rel0 hl hl' hV ha
  · have ha' : p'.x.1.1 ≠ 0 := by
      rw [hX']; exact fun h => ha ((L.zero_iff _ hV).2 h)
    obtain ⟨m1, m2, m3⟩ := L.marks hl hl' hV p.κ
    refine p1ks_relT_ne ψ h h' p p' ha ha'
      (dd := p1ttCf p1ttK1 p1ttK2 p1ttDp (p1ttPar (p1ttA D.l D'.l) v p.x.1))
      (C := p1ttC D.l D'.l (p1ttPar (p1ttA D.l D'.l) v p.x.1)) ?_ ?_ m2 m1 ?_
    · rw [hX']; exact L.rel_ne _ hV ha
    · rw [hX']; exact L.conj _ hV ha
    · rw [hk]; exact m3

variable {hδ : ∀ m, C.δ m < 2 * Real.pi} {κw Dw : ℝ} {hW : P1ndtWt C.δ κw Dw}

include hEc h1 hδ hW in
/-- **The lift of the relation `β ≅ ψ ∘ α` near a nodal point.** -/
theorem p1ks_isoLiftT
    (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    (hN' : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D'.r)
    (q : p1hgO C hβ D) (q' : p1hgO C hβ D') (hq : q.1.1.2 = 0)
    (hi : P1ksRel ψ (p1hgObj h (p1hgParC hle hE q)) (p1hgObj h' (p1hgParC hle hE q'))) :
    q'.1.1.2 = 0 ∧ ∃ (U : Set (ET 0)) (G : ET 0 → ET 0), IsOpen U ∧ q.1 ∈ U ∧
      IsScSmooth (E := ET) (F := ET) U G ∧ G q.1 = q'.1 ∧
      (∀ y ∈ U, y ∈ p1hgO C hβ D → G y ∈ p1hgO C hβ D') ∧
      ∀ (y : p1hgO C hβ D) (y' : p1hgO C hβ D'), y.1 ∈ U → y'.1 = G y.1 →
        P1ksRel ψ (p1hgObj h (p1hgParC hle hE y)) (p1hgObj h' (p1hgParC hle hE y')) := by
  set p := p1hgParC hle hE q with hp
  set p' := p1hgParC hle hE q' with hp'
  have ha : p.x.1.1 = 0 := congrFun hq p1nbJ
  obtain ⟨ha', hk, e, hrel⟩ := p1ks_relT_of ψ h h' p p' ha hi
  have hl := p1tco_lam_ne_zero (p1hgOK_lam h p)
  obtain ⟨v, V, F, L⟩ := p1ks_liftT (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C)
    (p1nb_sigDisc C) h1 C.hδ0 hδ hW hβ ψ hl (p1hgOK_lam h' p').2.2.1 D.A D'.A hrel p'.zero
    (fun s hs => h'.nondeg (p1nb_glueCharts C) h1 (p1hg_norm_lt p') p'.zero hs)
    (N₁ := {x | ‖x‖ < D.r}) (N₂ := {x | ‖x‖ < D'.r})
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_norm continuous_const)
    (fun x hx => hN x hx) (fun x hx => (hN' x hx).imp fun _ k => k.1) (p1hg_norm_lt p)
    (p1hg_norm_lt p')
  obtain ⟨hUo, hUs⟩ := p1ks_domU_smooth (hle := hle) hEc L
  have hJ : p1ttJ C hle q.1 = ((0 : ℂ), p.x.1.2) := Prod.ext ha rfl
  have hV : p1ttJ C hle q.1 ∈ V := by rw [hJ]; exact L.mem
  have hF : F (p1ttJ C hle q.1) = ((0 : ℂ), p'.x.1.2) := by rw [hJ, L.base]
  have hF1 : (F (p1ttJ C hle q.1)).1 = 0 := by rw [hF]
  have hkp : p1ttKp D'.l (p1ttPar (p1ttA D.l D'.l) v (p1ttJ C hle q.1)) (D.κ₀ + q.1.1.1) =
      D'.κ₀ + q'.1.1.1 := by
    rw [p1ttKp, ← L.fst _ hV, hF1, sdnl_cZ_zero, mul_zero, zero_div, mul_zero, add_zero]
    exact hk
  have hqU : q.1 ∈ p1hu4U hle D D' v V F := by
    refine ⟨hV, ?_, ?_⟩
    · rw [p1ttFm_par, add_sub_cancel, hkp]
      exact p'.mem
    · rw [p1ttFm_par]
      change ‖(F (p1ttJ C hle q.1)).1‖ < _
      rw [hF1, norm_zero]
      exact lt_min D'.spos (ntSpA1_pos C)
  have ha2 : q'.1.1.2 = 0 := funext fun j => by rw [p1nb_fin_eq j]; exact ha'
  refine ⟨ha2, _, _, hUo, hqU, hUs, ?_, fun y hy _ => p1ks_mem_OT hEc L hy,
    fun y y' hy hy' => p1ks_relT_of_lift hEc h h' L hy hy'⟩
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [p1ttFm_par, hkp, add_sub_cancel_left, hF1]
    exact Prod.ext rfl ha2.symm
  · rw [p1ttFm_val (p1ks_mem_ntEu hEc L hV)]
    change (F (p1ttJ C hle q.1)).2.1 = _
    rw [hF]
    exact p1nbIncl_val C hle q'.1.2

end Pair

end GWMemoir
