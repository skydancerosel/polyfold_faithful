import GWMemoir.P1NSmTo12

/-!
# The ghost-bubble chart and the smooth chart: the chart map is sc-smooth near the overlap

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`, with the cut-off
`β = stdCutoff` of the gluing.

Near every point `q₀` of the overlap `V` there is an open set `U ∋ q₀` and a map
`F : O_N → O_sm`, sc-smooth on `U`, equal to `τ` on `U ∩ V` (**`p1nst_fwd_local`**):

* the `Conf₃` component is `q ↦ p(λ(q))`, the triple of values at the marked points as a point
  of `Conf₃`, made `C^∞` on all of `(ℝ²)³` by a reparametrization equal to the identity near
  `η_{q₀}(zᵢ)` (`p1nsShr`, `p1nsConfX`, `contMDiff_p1nsConfX`), and sc-smooth by
  `p1cev_retract_comp`;
* the `H₀` component is `q ↦ P(p1nsF g X(q))`, `X` the inputs of `GWMemoir.P1NSmTo9`, `g` the
  coefficients of `GWMemoir.P1NSmTo10` with a bump `ρ` at `λ(q₀)`, and `P` the projection onto
  `H₀` (`GWMemoir.P1NSmTo11`); it is sc-smooth by `saC_isScSmoothOn_retract`, and equal to
  `τ(q).2` on the overlap by `p1ns_F_eq_xi` (`GWMemoir.P1NSmTo12`).

Consequently (**`p1nst_fwd_of_isOpen`**) `τ` is sc-smooth on `V` as soon as `V` is open.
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

variable (s : Fin 3) (c : p1Conf3)

lemma p1nsTri_mem {w : Fin 3 → E2} {p : p1Conf3} (h : p1Pt p = p1nstEvG s c w) :
    p1nsTri s c w ∈ p1Conf3 := by
  have ht : p1nsTri s c w = (p : S2 × S2 × S2) := by
    rw [p1nsTri, ← h]; rfl
  rw [ht]
  exact p.2

/-- **A reparametrization of `(ℝ²)³` into a ball around `w₀`**, the identity near `w₀`:
`w ↦ w₀ + b(w - w₀)(w - w₀)`, `b` a bump at `0`. -/
def p1nsShr (b : ContDiffBump (0 : Fin 3 → E2)) (w₀ w : Fin 3 → E2) : Fin 3 → E2 :=
  w₀ + b (w - w₀) • (w - w₀)

lemma contDiff_p1nsShr (b : ContDiffBump (0 : Fin 3 → E2)) (w₀ : Fin 3 → E2) :
    ContDiff ℝ ∞ (p1nsShr b w₀) :=
  contDiff_const.add (((b.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)).smul
    (contDiff_id.sub contDiff_const))

lemma p1nsShr_mem (b : ContDiffBump (0 : Fin 3 → E2)) (w₀ w : Fin 3 → E2) :
    p1nsShr b w₀ w ∈ Metric.ball w₀ b.rOut := by
  rw [Metric.mem_ball, dist_eq_norm, p1nsShr, add_sub_cancel_left, norm_smul]
  by_cases h : b (w - w₀) = 0
  · rw [h, norm_zero, zero_mul]; exact b.rOut_pos
  · have hs : w - w₀ ∈ Function.support b := h
    rw [b.support_eq, Metric.mem_ball, dist_zero_right] at hs
    have h1 : ‖b (w - w₀)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]; exact b.le_one
    calc ‖b (w - w₀)‖ * ‖w - w₀‖ ≤ 1 * ‖w - w₀‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < b.rOut := by rw [one_mul]; exact hs

lemma p1nsShr_eq (b : ContDiffBump (0 : Fin 3 → E2)) {w₀ w : Fin 3 → E2}
    (h : dist w w₀ ≤ b.rIn) : p1nsShr b w₀ w = w := by
  have h1 : b (w - w₀) = 1 :=
    b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact h)
  rw [p1nsShr, h1, one_smul, add_sub_cancel]

/-- **The `Conf₃` component, extended**: `w ↦ p(w₀ + b(w - w₀)(w - w₀))`. -/
def p1nsConfX (b : ContDiffBump (0 : Fin 3 → E2)) (w₀ w : Fin 3 → E2) : p1Conf3 :=
  p1nsConf s c (p1nsShr b w₀ w)

/-- **The extended `Conf₃` component is `C^∞`** when the ball of radius `rOut` around `w₀` lies
where the triple of values is in `Conf₃`. -/
theorem contMDiff_p1nsConfX (b : ContDiffBump (0 : Fin 3 → E2)) {w₀ : Fin 3 → E2}
    (hb : Metric.ball w₀ b.rOut ⊆ {w | p1nsTri s c w ∈ p1Conf3}) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) p1I3 ∞ (p1nsConfX s c b w₀) := fun w =>
  ContMDiffAt.comp (g := p1nsConf s c) (f := p1nsShr b w₀) w
    (contMDiffAt_p1nsConf s c (hb (p1nsShr_mem b w₀ w)))
    (contDiff_p1nsShr b w₀).contMDiff.contMDiffAt

end ConfX

/-! ## 2. The chart map near a point of the overlap -/

section Fwd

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

/-- **The chart map is sc-smooth near every point of the overlap** (`β = stdCutoff`): for
`q₀ ∈ V` there are an open `U ∋ q₀` and a map `F`, sc-smooth on `U`, with `F = τ` on `U ∩ V`. -/
theorem p1nst_fwd_local {q₀ : (ΦN).O} (hq₀ : q₀ ∈ p1nstV (ΦN) (Φs)) :
    ∃ U : Set (ΦN).O, IsOpen U ∧ q₀ ∈ U ∧ ∃ F : (ΦN).O → (Φs).O,
      (ΦN).P.IsScSmoothOn (Φs).P F U ∧ ∀ q ∈ U ∩ p1nstV (ΦN) (Φs), F q = p1nstTau (ΦN) (Φs) q := by
  have hpara := p1SmO_paracompact hAs δs h0s hmonos hr'
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  have ha0 := p1nst_V_ne_zero s h hS h1 hN hr' hrR' h₂ hq₀
  have ha₀ : q₀.down.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ q₀.down ha0
  obtain ⟨B, hBo, ha₀B, -, X, hXs, hXp⟩ :=
    p1ns_exists_inputs hA δ h0 hmono hD hG h1 As δs h0s hmonos s ha₀
  set l₀ := p1nsLamL hA δ h0 hmono hD s q₀.down.1 with hl₀def
  set w₀ := p1nstEvLin hA δ h0 hmono hD s q₀.down.1 with hw₀def
  have hτ₀ : p1Pt (p1nstTau (ΦN) (Φs) q₀).1 = p1nstEvG s c w₀ :=
    (p1nst_tau_fst s h hS h1 hN hr' hrR' h₂ hq₀).trans (p1nfEv_eq_G s c q₀.down.1)
  have hw₀ : p1nsTri s c w₀ ∈ p1Conf3 := p1nsTri_mem s c hτ₀
  have hl₀ : l₀ ∈ p1nsLamU s c := by
    refine ⟨?_, ?_⟩
    · rw [hl₀def, p1nsEnc_symm_lam]; exact ha₀
    · rw [hl₀def, p1nsEnc_symm_lam]; exact hw₀
  -- the bumps
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1nsLamU s c) l₀ hl₀
  obtain ⟨R₂, hR₂, hR₂s⟩ := Metric.isOpen_iff.1 (isOpen_p1nsTri s c) w₀ hw₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  let φb : ContDiffBump (0 : Fin 3 → E2) := ⟨R₂ / 4, R₂ / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (ρb : (Fin 8 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 8 → ℝ) → ℝ) ⊆ p1nsLamU s c := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hφs : Metric.ball w₀ φb.rOut ⊆ {w | p1nsTri s c w ∈ p1Conf3} :=
    (Metric.ball_subset_ball (by change R₂ / 2 ≤ R₂; linarith)).trans hR₂s
  set g := p1nsCoefG s c As hρ hρs (p1nsMg_pos As hr')
  -- the `H₀` component on the base level
  set Ft : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →
      (p1H0 hAs δs h0s hmonos) 0 := fun x =>
    p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X x)) with hFtdef
  have hd := isScDomain_famDom (X := (p1NEuSc hA δ h0 hmono hD)) hBo
  have hFt : IsScSmooth (famDom (p1NEuSc hA δ h0 hmono hD) B) Ft :=
    ((p1H0Proj hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)).comp hd (isScDomain_univ _)
      ((p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hFtc : ContinuousOn Ft (famDom (p1NEuSc hA δ h0 hmono hD) B) := (hFt 0).continuousOn_base
  -- the identity on the overlap
  have hid : ∀ q : (ΦN).O, q ∈ p1nstV (ΦN) (Φs) → q.down.1.1 ∈ B →
      dist (p1nsLamL hA δ h0 hmono hD s q.down.1) l₀ < R₁ / 4 →
      Ft q.down.1 = p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q) := by
    intro q hq hqB hql
    obtain ⟨hXl, hX1, hX2, -⟩ := hXp q.down.1 hqB
    have hρ1 : (ρb : (Fin 8 → ℝ) → ℝ) (p1nsLamL hA δ h0 hmono hD s q.down.1) = 1 :=
      ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 hql.le)
    change p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X q.down.1)) = _
    rw [p1ns_F_eq_xi s h hS h1 hN hr' hrR' h₂ GB hρ hρs (p1nsMg_pos As hr') le_rfl hq hXl hX1 hX2
      hρ1]
    exact p1H0Proj_of_mem hAs δs h0s hmonos _
  -- the open set
  set U : Set (ΦN).O := {q | q.down.1 ∈ famDom (p1NEuSc hA δ h0 hmono hD) B ∧ ‖Ft q.down.1‖ < r' ∧
    dist (p1nsLamL hA δ h0 hmono hD s q.down.1) l₀ < R₁ / 4 ∧
    dist (p1nstEvLin hA δ h0 hmono hD s q.down.1) w₀ < R₂ / 4} with hUdef
  have hπ : Continuous fun q : (ΦN).O =>
      (q.down.1 : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUo : IsOpen U := by
    have h1o : IsOpen (famDom (p1NEuSc hA δ h0 hmono hD) B ∩ Ft ⁻¹' Metric.ball 0 r') :=
      hFtc.isOpen_inter_preimage (hBo.preimage continuous_fst) Metric.isOpen_ball
    have h2o : IsOpen {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 |
        dist (p1nsLamL hA δ h0 hmono hD s x) l₀ < R₁ / 4} :=
      isOpen_lt ((p1nsLamL hA δ h0 hmono hD s).continuous.dist continuous_const)
        continuous_const
    have h3o : IsOpen {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 |
        dist (p1nstEvLin hA δ h0 hmono hD s x) w₀ < R₂ / 4} :=
      isOpen_lt ((p1nstEvLin hA δ h0 hmono hD s).continuous.dist continuous_const)
        continuous_const
    have e : U = (fun q : (ΦN).O => q.down.1) ⁻¹'
        ((famDom (p1NEuSc hA δ h0 hmono hD) B ∩ Ft ⁻¹' Metric.ball 0 r') ∩
          {x | dist (p1nsLamL hA δ h0 hmono hD s x) l₀ < R₁ / 4} ∩
          {x | dist (p1nstEvLin hA δ h0 hmono hD s x) w₀ < R₂ / 4}) := by
      ext q
      simp only [hUdef, mem_ofPred_eq, mem_preimage, mem_inter_iff, Metric.mem_ball,
        dist_zero_right, and_assoc]
    rw [e]
    exact ((h1o.inter h2o).inter h3o).preimage hπ
  have hq₀U : q₀ ∈ U := by
    refine ⟨ha₀B, ?_, by rw [dist_self]; positivity, by rw [dist_self]; positivity⟩
    rw [hid q₀ hq₀ ha₀B (by rw [dist_self]; positivity)]
    exact p1ss_xi_lt _
  -- the map
  set F₂ : (ΦN).O → ULift.{1} (p1SmB hAs δs h0s hmonos r') := fun q =>
    if hq : ‖Ft q.down.1‖ < r' then ULift.up ⟨Ft q.down.1, mem_ball_zero_iff.2 hq⟩
    else ULift.up ⟨0, Metric.mem_ball_self hr'⟩ with hF₂def
  set F : (ΦN).O → (Φs).O := fun q =>
    (p1nsConfX s c φb w₀ (p1nstEvLin hA δ h0 hmono hD s q.down.1), F₂ q) with hFdef
  refine ⟨U, hUo, hq₀U, F, ?_, ?_⟩
  · have hfst : (ΦN).P.IsScSmoothMap p1ConfPoly
        (fun q : (ΦN).O => p1nsConfX s c φb w₀ (p1nstEvLin hA δ h0 hmono hD s q.down.1)) :=
      p1cev_retract_comp (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
        (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos) (Homeomorph.refl _)
        (p1nstEvLin hA δ h0 hmono hD s) (G := p1nsConfX s c φb w₀)
        (contMDiff_p1nsConfX s c φb hφs)
    have hsnd : (ΦN).P.IsScSmoothOn
        (saUPolyR (p1sm_isScRetract_ball hAs δs h0s hmonos r') ⟨0, Metric.mem_ball_self hr'⟩)
        F₂ U :=
      saC_isScSmoothOn_retract _ _ _ _ hUo hd hFt (fun x hx => hx.1) fun x hx => by
        simp only [hF₂def, dif_pos hx.2.1]
    exact (hfst.mono hUo (subset_univ _)).prodMk hsnd
  · rintro q ⟨hqU, hqV⟩
    refine Prod.ext ?_ (ULift.ext _ _ (Subtype.ext ?_))
    · change p1nsConf s c (p1nsShr φb w₀ (p1nstEvLin hA δ h0 hmono hD s q.down.1)) = _
      rw [p1nsShr_eq φb hqU.2.2.2.le]
      exact p1nsConf_eq s c ((p1nst_tau_fst s h hS h1 hN hr' hrR' h₂ hqV).trans
        (p1nfEv_eq_G s c q.down.1))
    · change (F₂ q).down.1 = p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q)
      simp only [hF₂def, dif_pos hqU.2.1]
      exact hid q hqV hqU.1 hqU.2.2.1

/-- **The forward half of the transition on an open overlap** (`β = stdCutoff`): if the
overlap `V` is open, `τ` is sc-smooth on `V`. -/
theorem p1nst_fwd_of_isOpen (hV : IsOpen (p1nstV (ΦN) (Φs))) :
    (ΦN).P.IsScSmoothOn (Φs).P (p1nstTau (ΦN) (Φs)) (p1nstV (ΦN) (Φs)) := by
  refine MPolyfold.IsScSmoothOn.of_locally hV fun q₀ hq₀ => ?_
  obtain ⟨U, hUo, hq₀U, F, hF, hFτ⟩ := p1nst_fwd_local s h hS h1 hN hr' hrR' h₂ hq₀
  exact ⟨U ∩ p1nstV (ΦN) (Φs), hUo.inter hV, ⟨hq₀U, hq₀⟩, inter_subset_right,
    (hF.mono (hUo.inter hV) inter_subset_left).congr fun q hq => hFτ q hq⟩

end Fwd

end GWMemoir
