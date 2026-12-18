import GWMemoir.P1TSmTo9

/-!
# The charts at `D₁₂₃` and the smooth chart: the chart map is sc-smooth near the overlap

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`, with the cut-off
`β = stdCutoff` of the gluing.

Near every point `q₀` of the overlap `V` there is an open set `U ∋ q₀` and a map
`F : O_T → O_sm`, sc-smooth on `U`, equal to `τ` on `U ∩ V` (**`p1tst_fwd_local`**):

* the `Conf₃` component is `q ↦ p(w(q))`, `w(q) = (η_q(zᵢ(κ)))ᵢ` the values at the three marked
  points of the ghost (`p1tstMk`, sc-smooth although the third point moves with `κ`) and `p(w)`
  the triple of values as a point of `Conf₃`, made `C^∞` on all of `(ℝ²)³` by a
  reparametrization equal to the identity near `w(q₀)` (`p1tsShr`, `p1tsConfX`,
  `contMDiff_p1tsConfX`), and sc-smooth by `p1tst_retract_comp`;
* the `H₀` component is `q ↦ P(p1nsF g X(q))`, `X` the inputs of `GWMemoir.P1TSmTo7`, `g` the
  coefficients of `GWMemoir.P1TSmTo8` with a bump `ρ` at `λ(q₀)`, and `P` the projection onto
  `H₀` (`GWMemoir.P1NSmTo11`); it is sc-smooth by `saC_isScSmoothOn_retract`, and equal to
  `τ(q).2` on the overlap by `p1ts_F_eq_xi` (`GWMemoir.P1TSmTo9`).

Consequently **`p1tst_fwdLoc`**: the forward local form `P1TSmFwdLoc` of `GWMemoir.P1TSmTo3`
holds, and (**`p1tst_fwd_of_isOpen`**) `τ` is sc-smooth on `V` as soon as `V` is open.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The `Conf₃` component on all of `(ℝ²)³` -/

section ConfX

variable (c : p1Conf3)

/-- **A reparametrization of `(ℝ²)³` into a ball around `w₀`**, the identity near `w₀`:
`w ↦ w₀ + b(w - w₀)(w - w₀)`, `b` a bump at `0`. -/
def p1tsShr (b : ContDiffBump (0 : E2 × E2 × E2)) (w₀ w : E2 × E2 × E2) : E2 × E2 × E2 :=
  w₀ + b (w - w₀) • (w - w₀)

lemma contDiff_p1tsShr (b : ContDiffBump (0 : E2 × E2 × E2)) (w₀ : E2 × E2 × E2) :
    ContDiff ℝ ∞ (p1tsShr b w₀) :=
  contDiff_const.add (((b.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)).smul
    (contDiff_id.sub contDiff_const))

lemma p1tsShr_mem (b : ContDiffBump (0 : E2 × E2 × E2)) (w₀ w : E2 × E2 × E2) :
    p1tsShr b w₀ w ∈ Metric.ball w₀ b.rOut := by
  rw [Metric.mem_ball, dist_eq_norm, p1tsShr, add_sub_cancel_left, norm_smul]
  by_cases h : b (w - w₀) = 0
  · rw [h, norm_zero, zero_mul]; exact b.rOut_pos
  · have hs : w - w₀ ∈ Function.support b := h
    rw [b.support_eq, Metric.mem_ball, dist_zero_right] at hs
    have h1 : ‖b (w - w₀)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]; exact b.le_one
    calc ‖b (w - w₀)‖ * ‖w - w₀‖ ≤ 1 * ‖w - w₀‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < b.rOut := by rw [one_mul]; exact hs

lemma p1tsShr_eq (b : ContDiffBump (0 : E2 × E2 × E2)) {w₀ w : E2 × E2 × E2}
    (h : dist w w₀ ≤ b.rIn) : p1tsShr b w₀ w = w := by
  have h1 : b (w - w₀) = 1 :=
    b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact h)
  rw [p1tsShr, h1, one_smul, add_sub_cancel]

/-- **The `Conf₃` component, extended**: `w ↦ p(w₀ + b(w - w₀)(w - w₀))`. -/
def p1tsConfX (b : ContDiffBump (0 : E2 × E2 × E2)) (w₀ w : E2 × E2 × E2) : p1Conf3 :=
  p1tsConf c (p1tsShr b w₀ w)

/-- **The extended `Conf₃` component is `C^∞`** when the ball of radius `rOut` around `w₀` lies
where the triple of values is in `Conf₃`. -/
theorem contMDiff_p1tsConfX (b : ContDiffBump (0 : E2 × E2 × E2)) {w₀ : E2 × E2 × E2}
    (hb : Metric.ball w₀ b.rOut ⊆ {w | p1tsTri c w ∈ p1Conf3}) :
    ContMDiff 𝓘(ℝ, E2 × E2 × E2) p1I3 ∞ (p1tsConfX c b w₀) := fun w =>
  ContMDiffAt.comp (g := p1tsConf c) (f := p1tsShr b w₀) w
    (contMDiffAt_p1tsConf c (hb (p1tsShr_mem b w₀ w)))
    (contDiff_p1tsShr b w₀).contMDiff.contMDiffAt

end ConfX

/-! ## 2. The chart map near a point of the overlap -/

section Fwd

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

/-- **The chart map is sc-smooth near every point of the overlap** (`β = stdCutoff`): for
`q₀ ∈ V` there are an open `U ∋ q₀` and a map `F`, sc-smooth on `U`, with `F = τ` on `U ∩ V`. -/
theorem p1tst_fwd_local {q₀ : (ΦT).O} (hq₀ : q₀ ∈ p1nstV ΦT Φs) :
    ∃ U : Set (ΦT).O, IsOpen U ∧ q₀ ∈ U ∧ ∃ F : (ΦT).O → (Φs).O,
      (ΦT).P.IsScSmoothOn (Φs).P F U ∧ ∀ q ∈ U ∩ p1nstV ΦT Φs, F q = p1nstTau ΦT Φs q := by
  have hpara := p1SmO_paracompact hAs δs h0s hmonos hr'
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨hΛ₀', -⟩ := p1ts_Yz_tau hr' hrR' h₂ (c := c) hq₀
  have hκ₁ : P1TripLam l (κ₀ + q₀.down.1.1.1) := p1tstK_lam q₀
  set U₀ := ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) ρ {x | ‖x‖ < r} with hU₀def
  have hU₀ : IsOpen U₀ := isOpen_ppDom (isOpen_lt continuous_norm continuous_const)
  obtain ⟨B, hBo, h₀B, -, X, hXs, hXp⟩ :=
    p1ts_exists_inputs C hle h1 As δs h0s hmonos l hΛo hΛ κ₀ hU₀ hΛ₀' hκ₁
  set z₀ := q₀.down.1 with hz₀def
  set l₀ := p1tsLam C l κ₀ z₀ with hl₀def
  set w₀ := p1tstMk C l κ₀ z₀ with hw₀def
  have hτ₀ : p1Pt (p1nstTau ΦT Φs q₀).1 = p1tstG c w₀ :=
    (p1tst_tau_fst hr' hrR' h₂ hq₀).trans (p1tst_ev_eq C hle l κ₀ c z₀)
  have hw₀ : p1tsTri c w₀ ∈ p1Conf3 := p1tsTri_mem c hτ₀
  have hl₀ : l₀ ∈ p1tsLamU l κ₀ c := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hl₀def, p1tsEnc_symm_lam]; exact hΛ₀'
    · rw [hl₀def, p1tsEnc_symm_lam]; exact hκ₁
    · rw [hl₀def, p1tsEnc_symm_lam]; exact hw₀
  -- the bumps
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1tsLamU l κ₀ c) l₀ hl₀
  obtain ⟨R₂, hR₂, hR₂s⟩ := Metric.isOpen_iff.1 (isOpen_p1tsTri c) w₀ hw₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  let φb : ContDiffBump (0 : E2 × E2 × E2) := ⟨R₂ / 4, R₂ / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (ρb : (Fin 10 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 10 → ℝ) → ℝ) ⊆ p1tsLamU l κ₀ c := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hφs : Metric.ball w₀ φb.rOut ⊆ {w | p1tsTri c w ∈ p1Conf3} :=
    (Metric.ball_subset_ball (by change R₂ / 2 ≤ R₂; linarith)).trans hR₂s
  set g := p1tsCoefG l κ₀ c As hρb hρs (p1nsMg_pos As hr')
  -- the `H₀` component on the base level
  set DX := p1tsXDom C Λ₀ κ₀ U₀ B with hDXdef
  set Ft : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 → (p1H0 hAs δs h0s hmonos) 0 :=
    fun x => p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X x)) with hFtdef
  have hd := isScDomain_p1tsXDom C hΛo κ₀ hU₀ hBo
  have hDXo : IsOpen DX := isOpen_p1tsXDom C hΛo κ₀ hU₀ hBo
  have hFt : IsScSmooth DX Ft :=
    ((p1H0Proj hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)).comp hd (isScDomain_univ _)
      ((p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hFtc : ContinuousOn Ft DX := (hFt 0).continuousOn_base
  -- the identity on the overlap
  have hid : ∀ q : (ΦT).O, q ∈ p1nstV ΦT Φs → q.down.1 ∈ DX →
      dist (p1tsLam C l κ₀ q.down.1) l₀ < R₁ / 4 →
      Ft q.down.1 = p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q) := by
    intro q hq hqD hql
    obtain ⟨hXl, hX1, hX2, -⟩ := hXp q.down.1 hqD
    have hρ1 : (ρb : (Fin 10 → ℝ) → ℝ) (p1tsLam C l κ₀ q.down.1) = 1 :=
      ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 hql.le)
    change p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X q.down.1)) = _
    rw [p1ts_F_eq_xi hr' hrR' h₂ GB hρb hρs (p1nsMg_pos As hr') le_rfl hq hXl hX1 hX2 hρ1]
    exact p1H0Proj_of_mem hAs δs h0s hmonos _
  -- the open set
  have hDXsub : DX ⊆ p1trcDom Λ₀ κ₀ U₀ := inter_subset_left
  have hlc := (continuousOn_p1tsLam C l hΛo hΛ κ₀ hU₀).mono hDXsub
  have hmc := (continuousOn_p1tstMk C l hΛo hΛ κ₀ hU₀).mono hDXsub
  set U : Set (ΦT).O := {q | q.down.1 ∈ DX ∧ ‖Ft q.down.1‖ < r' ∧
    dist (p1tsLam C l κ₀ q.down.1) l₀ < R₁ / 4 ∧
    dist (p1tstMk C l κ₀ q.down.1) w₀ < R₂ / 4} with hUdef
  have hπ : Continuous fun q : (ΦT).O =>
      (q.down.1 : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUo : IsOpen U := by
    have h1o : IsOpen (DX ∩ Ft ⁻¹' Metric.ball 0 r') :=
      hFtc.isOpen_inter_preimage hDXo Metric.isOpen_ball
    have h2o : IsOpen ((DX ∩ Ft ⁻¹' Metric.ball 0 r') ∩
        p1tsLam C l κ₀ ⁻¹' Metric.ball l₀ (R₁ / 4)) :=
      (hlc.mono inter_subset_left).isOpen_inter_preimage h1o Metric.isOpen_ball
    have h3o : IsOpen (((DX ∩ Ft ⁻¹' Metric.ball 0 r') ∩
        p1tsLam C l κ₀ ⁻¹' Metric.ball l₀ (R₁ / 4)) ∩
          p1tstMk C l κ₀ ⁻¹' Metric.ball w₀ (R₂ / 4)) :=
      (hmc.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage h2o
        Metric.isOpen_ball
    have e : U = (fun q : (ΦT).O => q.down.1) ⁻¹' (((DX ∩ Ft ⁻¹' Metric.ball 0 r') ∩
        p1tsLam C l κ₀ ⁻¹' Metric.ball l₀ (R₁ / 4)) ∩
          p1tstMk C l κ₀ ⁻¹' Metric.ball w₀ (R₂ / 4)) := by
      ext q
      simp only [hUdef, mem_ofPred_eq, mem_preimage, mem_inter_iff, Metric.mem_ball,
        dist_zero_right, and_assoc]
    rw [e]
    exact h3o.preimage hπ
  have hz₀D : z₀ ∈ DX := ⟨p1t1O_sub_cr C hβ le_rfl le_rfl q₀.down.2, h₀B⟩
  have hq₀U : q₀ ∈ U := by
    refine ⟨hz₀D, ?_, by rw [dist_self]; positivity, by rw [dist_self]; positivity⟩
    rw [hid q₀ hq₀ hz₀D (by rw [dist_self]; positivity)]
    exact p1ss_xi_lt _
  -- the map
  set F₂ : (ΦT).O → ULift.{1} (p1SmB hAs δs h0s hmonos r') := fun q =>
    if hq : ‖Ft q.down.1‖ < r' then ULift.up ⟨Ft q.down.1, mem_ball_zero_iff.2 hq⟩
    else ULift.up ⟨0, Metric.mem_ball_self hr'⟩ with hF₂def
  set F : (ΦT).O → (Φs).O := fun q =>
    (p1tsConfX c φb w₀ (p1tstMk C l κ₀ q.down.1), F₂ q) with hFdef
  refine ⟨U, hUo, hq₀U, F, ?_, ?_⟩
  · have hfst : (ΦT).P.IsScSmoothMap p1ConfPoly
        (fun q : (ΦT).O => p1tsConfX c φb w₀ (p1tstMk C l κ₀ q.down.1)) :=
      p1tst_retract_comp (p1t1_isScRetract C hβ hΛo κ₀ r ρ) (p1t1O0 C hβ hκ hR.pos hρ)
        (Homeomorph.refl _) (p1trcDom_isScDomain hU₀ hΛo) (p1t1O_sub_cr C hβ le_rfl le_rfl)
        (p1tst_mk_isScSmooth C l hΛo hΛ κ₀ hU₀) (G := p1tsConfX c φb w₀)
        (contMDiff_p1tsConfX c φb hφs)
    have hsnd : (ΦT).P.IsScSmoothOn
        (saUPolyR (p1sm_isScRetract_ball hAs δs h0s hmonos r') ⟨0, Metric.mem_ball_self hr'⟩)
        F₂ U :=
      saC_isScSmoothOn_retract _ _ _ _ hUo hd hFt (fun x hx => hx.1) fun x hx => by
        simp only [hF₂def, dif_pos hx.2.1]
    exact (hfst.mono hUo (subset_univ _)).prodMk hsnd
  · rintro q ⟨hqU, hqV⟩
    refine Prod.ext ?_ (ULift.ext _ _ (Subtype.ext ?_))
    · change p1tsConf c (p1tsShr φb w₀ (p1tstMk C l κ₀ q.down.1)) = _
      rw [p1tsShr_eq φb hqU.2.2.2.le]
      exact p1ts_conf_tau hr' hrR' h₂ hqV
    · change (F₂ q).down.1 = p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q)
      simp only [hF₂def, dif_pos hqU.2.1]
      exact hid q hqV hqU.1 hqU.2.2.1

/-- **The forward local form of `τ : T → Ψ_sm` holds** (`β = stdCutoff`). -/
theorem p1tst_fwdLoc :
    P1TSmFwdLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut) :=
  fun _ hq₀ => p1tst_fwd_local hr' hrR' h₂ hq₀

/-- **The forward half of the transition on an open overlap** (`β = stdCutoff`): if the
overlap `V` is open, `τ` is sc-smooth on `V`. -/
theorem p1tst_fwd_of_isOpen (hV : IsOpen (p1nstV ΦT Φs)) :
    (ΦT).P.IsScSmoothOn (Φs).P (p1nstTau ΦT Φs) (p1nstV ΦT Φs) := by
  refine MPolyfold.IsScSmoothOn.of_locally hV fun q₀ hq₀ => ?_
  obtain ⟨U, hUo, hq₀U, F, hF, hFτ⟩ := p1tst_fwd_local hr' hrR' h₂ hq₀
  exact ⟨U ∩ p1nstV ΦT Φs, hUo.inter hV, ⟨hq₀U, hq₀⟩, inter_subset_right,
    (hF.mono (hUo.inter hV) inter_subset_left).congr fun q hq => hFτ q hq⟩

end Fwd

end GWMemoir
