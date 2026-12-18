import GWMemoir.P1CSmTo15

/-!
# The corner charts and the smooth chart: the chart map is sc-smooth near the overlap

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`, with the cut-off
`β = stdCutoff` of the gluing.

Near every point `q₀` of the overlap `V` there is an open set `U ∋ q₀` and a map
`F : O_C → O_sm`, sc-smooth on `U`, equal to `τ_C` on `U ∩ V` (**`p1cst_fwd_local`**):

* the `Conf₃` component is `q ↦ p(w(q))`, `w(q) = p1cevLin C τ q` the values of `η_x` at the
  marked points of `chain3` and `p(w)` the triple of values `p1cevG κ τ w` as a point of `Conf₃`,
  made `C^∞` on all of `(ℝ²)³` by a reparametrization equal to the identity near `w(q₀)`
  (`p1csShr`, `p1csConfX`, `contMDiff_p1csConfX`); it is sc-smooth by `p1cev_retract_comp`;
* the `H₀` component is `q ↦ P(p1nsF g X(q))`, `X` the inputs of `GWMemoir.P1CSmTo12`, `g` the
  coefficients of `GWMemoir.P1CSmTo13` with a bump `ρ` at `λ(q₀)`, and `P` the projection onto
  `H₀`; it is sc-smooth by `saC_isScSmoothOn_retract`, and equal to `τ_C(q).2` on the overlap by
  `p1cs_F_eq_xi` (`GWMemoir.P1CSmTo14`).

Consequently **`p1cst_fwdLoc`**: the forward local form `P1CSmFwdLoc` of `GWMemoir.P1CSmTo2`
holds, and (**`p1cst_fwd_of_isOpen`**) `τ_C` is sc-smooth on `V` as soon as `V` is open.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The `Conf₃` component on all of `(ℝ²)³` -/

section ConfX

variable (κ : p1Conf3) (τ : Equiv.Perm (Fin 3))

/-- **A reparametrization of `(ℝ²)³` into a ball around `w₀`**, the identity near `w₀`:
`w ↦ w₀ + b(w - w₀)(w - w₀)`, `b` a bump at `0`. -/
def p1csShr (b : ContDiffBump (0 : Fin 3 → E2)) (w₀ w : Fin 3 → E2) : Fin 3 → E2 :=
  w₀ + b (w - w₀) • (w - w₀)

lemma contDiff_p1csShr (b : ContDiffBump (0 : Fin 3 → E2)) (w₀ : Fin 3 → E2) :
    ContDiff ℝ ∞ (p1csShr b w₀) :=
  contDiff_const.add (((b.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)).smul
    (contDiff_id.sub contDiff_const))

lemma p1csShr_mem (b : ContDiffBump (0 : Fin 3 → E2)) (w₀ w : Fin 3 → E2) :
    p1csShr b w₀ w ∈ Metric.ball w₀ b.rOut := by
  rw [Metric.mem_ball, dist_eq_norm, p1csShr, add_sub_cancel_left, norm_smul]
  by_cases h : b (w - w₀) = 0
  · rw [h, norm_zero, zero_mul]; exact b.rOut_pos
  · have hs : w - w₀ ∈ Function.support b := h
    rw [b.support_eq, Metric.mem_ball, dist_zero_right] at hs
    have h1 : ‖b (w - w₀)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]; exact b.le_one
    calc ‖b (w - w₀)‖ * ‖w - w₀‖ ≤ 1 * ‖w - w₀‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < b.rOut := by rw [one_mul]; exact hs

lemma p1csShr_eq (b : ContDiffBump (0 : Fin 3 → E2)) {w₀ w : Fin 3 → E2}
    (h : dist w w₀ ≤ b.rIn) : p1csShr b w₀ w = w := by
  have h1 : b (w - w₀) = 1 :=
    b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact h)
  rw [p1csShr, h1, one_smul, add_sub_cancel]

/-- **The `Conf₃` component, extended**: `w ↦ p(w₀ + b(w - w₀)(w - w₀))`. -/
def p1csConfX (b : ContDiffBump (0 : Fin 3 → E2)) (w₀ w : Fin 3 → E2) : p1Conf3 :=
  p1csConf κ τ (p1csShr b w₀ w)

/-- **The extended `Conf₃` component is `C^∞`** when the ball of radius `rOut` around `w₀` lies
where the triple of values is in `Conf₃`. -/
theorem contMDiff_p1csConfX (b : ContDiffBump (0 : Fin 3 → E2)) {w₀ : Fin 3 → E2}
    (hb : Metric.ball w₀ b.rOut ⊆ {w | p1csTri κ τ w ∈ p1Conf3}) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) p1I3 ∞ (p1csConfX κ τ b w₀) := fun w =>
  ContMDiffAt.comp (g := p1csConf κ τ) (f := p1csShr b w₀) w
    (contMDiffAt_p1csConf κ τ (hb (p1csShr_mem b w₀ w)))
    (contDiff_p1csShr b w₀).contMDiff.contMDiffAt

end ConfX

/-! ## 2. The chart map near a point of the overlap -/

section Fwd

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

lemma p1cs_tri_tau {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) :
    p1csTri κ τ (p1cevLin C τ q.down.1) ∈ p1Conf3 :=
  p1csTri_mem κ τ (p1cst_tau_fst hr' hrR' h₂ hq)

lemma p1cs_lam_mem {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) :
    p1csLam C τ q.down.1 ∈ p1csLamU κ τ := by
  obtain ⟨hΛ, -⟩ := p1cs_Yz_tau hr' hrR' h₂ (κ := κ) hq
  refine ⟨?_, ?_, ?_⟩
  · rw [p1csEnc_symm_lam]; exact hΛ.1
  · rw [p1csEnc_symm_lam]; exact hΛ.2
  · rw [p1csEnc_symm_lam]; exact p1cs_tri_tau hr' hrR' h₂ hq

/-- **The chart map is sc-smooth near every point of the overlap** (`β = stdCutoff`): for
`q₀ ∈ V` there are an open `U ∋ q₀` and a map `F`, sc-smooth on `U`, with `F = τ_C` on
`U ∩ V`. -/
theorem p1cst_fwd_local {q₀ : (ΦC).O} (hq₀ : q₀ ∈ p1nstV ΦC Φs) :
    ∃ U : Set (ΦC).O, IsOpen U ∧ q₀ ∈ U ∧ ∃ F : (ΦC).O → (Φs).O,
      (ΦC).P.IsScSmoothOn (Φs).P F U ∧ ∀ q ∈ U ∩ p1nstV ΦC Φs, F q = p1nstTau ΦC Φs q := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨hΛ₀, -⟩ := p1cs_Yz_tau hr' hrR' h₂ (κ := κ) hq₀
  obtain ⟨B, hBo, h₀B, -, X, hXs, hXp⟩ :=
    p1cs_exists_inputs C τ As δs h0s hmonos hΛ₀.1 hΛ₀.2
  set z₀ := q₀.down.1 with hz₀def
  set l₀ := p1csLam C τ z₀ with hl₀def
  set w₀ := p1cevLin C τ z₀ with hw₀def
  have hw₀ : p1csTri κ τ w₀ ∈ p1Conf3 := p1cs_tri_tau hr' hrR' h₂ hq₀
  have hl₀ : l₀ ∈ p1csLamU κ τ := p1cs_lam_mem hr' hrR' h₂ hq₀
  -- the bumps
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1csLamU κ τ) l₀ hl₀
  obtain ⟨R₂, hR₂, hR₂s⟩ := Metric.isOpen_iff.1 (isOpen_p1csTri κ τ) w₀ hw₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  let φb : ContDiffBump (0 : Fin 3 → E2) := ⟨R₂ / 4, R₂ / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (ρb : (Fin 10 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 10 → ℝ) → ℝ) ⊆ p1csLamU κ τ := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hφs : Metric.ball w₀ φb.rOut ⊆ {w | p1csTri κ τ w ∈ p1Conf3} :=
    (Metric.ball_subset_ball (by change R₂ / 2 ≤ R₂; linarith)).trans hR₂s
  set g := p1csCoefG κ τ As hρb hρs (p1nsMg_pos As hr')
  -- the `H₀` component on the base level
  set DX := famDom (ntEuSc C) B with hDXdef
  set Ft : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (p1H0 hAs δs h0s hmonos) 0 :=
    fun x => p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X x)) with hFtdef
  have hd := isScDomain_famDom (X := ntEuSc C) hBo
  have hDXo : IsOpen DX := hBo.preimage continuous_fst
  have hFt : IsScSmooth DX Ft :=
    ((p1H0Proj hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)).comp hd (isScDomain_univ _)
      ((p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hFtc : ContinuousOn Ft DX := (hFt 0).continuousOn_base
  -- the identity on the overlap
  have hid : ∀ q : (ΦC).O, q ∈ p1nstV ΦC Φs → q.down.1 ∈ DX →
      dist (p1csLam C τ q.down.1) l₀ < R₁ / 4 →
      Ft q.down.1 = p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q) := by
    intro q hq hqD hql
    obtain ⟨hXl, hX1, hX2, hX3⟩ := hXp q.down.1 hqD
    have hρ1 : (ρb : (Fin 10 → ℝ) → ℝ) (p1csLam C τ q.down.1) = 1 :=
      ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 hql.le)
    change p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X q.down.1)) = _
    rw [p1cs_F_eq_xi hr' hrR' h₂ GB hρb hρs (p1nsMg_pos As hr') le_rfl hq hXl hX1 hX2 hX3 hρ1]
    exact p1H0Proj_of_mem hAs δs h0s hmonos _
  -- the open set
  have hlc : Continuous (p1csLam C τ) := (p1csLam C τ).continuous
  have hmc : Continuous (p1cevLin C τ) := (p1cevLin C τ).continuous
  set U : Set (ΦC).O := {q | q.down.1 ∈ DX ∧ ‖Ft q.down.1‖ < r' ∧
    dist (p1csLam C τ q.down.1) l₀ < R₁ / 4 ∧
    dist (p1cevLin C τ q.down.1) w₀ < R₂ / 4} with hUdef
  have hπ : Continuous fun q : (ΦC).O => (q.down.1 : (parDom (ℂ × ℂ) (ntEuSc C)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUo : IsOpen U := by
    have h1o : IsOpen (DX ∩ Ft ⁻¹' Metric.ball 0 r') :=
      hFtc.isOpen_inter_preimage hDXo Metric.isOpen_ball
    have h2o : IsOpen ((DX ∩ Ft ⁻¹' Metric.ball 0 r') ∩
        p1csLam C τ ⁻¹' Metric.ball l₀ (R₁ / 4)) :=
      h1o.inter (Metric.isOpen_ball.preimage hlc)
    have h3o : IsOpen (((DX ∩ Ft ⁻¹' Metric.ball 0 r') ∩
        p1csLam C τ ⁻¹' Metric.ball l₀ (R₁ / 4)) ∩
          p1cevLin C τ ⁻¹' Metric.ball w₀ (R₂ / 4)) :=
      h2o.inter (Metric.isOpen_ball.preimage hmc)
    have e : U = (fun q : (ΦC).O => q.down.1) ⁻¹' (((DX ∩ Ft ⁻¹' Metric.ball 0 r') ∩
        p1csLam C τ ⁻¹' Metric.ball l₀ (R₁ / 4)) ∩
          p1cevLin C τ ⁻¹' Metric.ball w₀ (R₂ / 4)) := by
      ext q
      simp only [hUdef, mem_ofPred_eq, mem_preimage, mem_inter_iff, Metric.mem_ball,
        dist_zero_right, and_assoc]
    rw [e]
    exact h3o.preimage hπ
  have hz₀D : z₀ ∈ DX := h₀B
  have hq₀U : q₀ ∈ U := by
    refine ⟨hz₀D, ?_, by rw [dist_self]; positivity, by rw [dist_self]; positivity⟩
    rw [hid q₀ hq₀ hz₀D (by rw [dist_self]; positivity)]
    exact p1ss_xi_lt _
  -- the map
  set F₂ : (ΦC).O → ULift.{1} (p1SmB hAs δs h0s hmonos r') := fun q =>
    if hq : ‖Ft q.down.1‖ < r' then ULift.up ⟨Ft q.down.1, mem_ball_zero_iff.2 hq⟩
    else ULift.up ⟨0, Metric.mem_ball_self hr'⟩ with hF₂def
  set F : (ΦC).O → (Φs).O := fun q =>
    (p1csConfX κ τ φb w₀ (p1cevLin C τ q.down.1), F₂ q) with hFdef
  refine ⟨U, hUo, hq₀U, F, ?_, ?_⟩
  · have hfst : (ΦC).P.IsScSmoothMap p1ConfPoly
        (fun q : (ΦC).O => p1csConfX κ τ φb w₀ (p1cevLin C τ q.down.1)) :=
      p1cev_retract_comp (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hR.pos) (Homeomorph.refl _)
        (p1cevLin C τ) (G := p1csConfX κ τ φb w₀) (contMDiff_p1csConfX κ τ φb hφs)
    have hsnd : (ΦC).P.IsScSmoothOn
        (saUPolyR (p1sm_isScRetract_ball hAs δs h0s hmonos r') ⟨0, Metric.mem_ball_self hr'⟩)
        F₂ U :=
      saC_isScSmoothOn_retract _ _ _ _ hUo hd hFt (fun x hx => hx.1) fun x hx => by
        simp only [hF₂def, dif_pos hx.2.1]
    exact (hfst.mono hUo (subset_univ _)).prodMk hsnd
  · rintro q ⟨hqU, hqV⟩
    refine Prod.ext ?_ (ULift.ext _ _ (Subtype.ext ?_))
    · change p1csConf κ τ (p1csShr φb w₀ (p1cevLin C τ q.down.1)) = _
      rw [p1csShr_eq φb hqU.2.2.2.le]
      exact p1cs_conf_tau hr' hrR' h₂ hqV
    · change (F₂ q).down.1 = p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q)
      simp only [hF₂def, dif_pos hqU.2.1]
      exact hid q hqV hqU.1 hqU.2.2.1

/-- **The forward local form of `τ_C : C → Ψ_sm` holds** (`β = stdCutoff`). -/
theorem p1cst_fwdLoc :
    P1CSmFwdLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut) :=
  fun _ hq₀ => p1cst_fwd_local hr' hrR' h₂ hq₀

/-- **The forward half of the transition on an open overlap** (`β = stdCutoff`): if the
overlap `V` is open, `τ_C` is sc-smooth on `V`. -/
theorem p1cst_fwd_of_isOpen (hV : IsOpen (p1nstV ΦC Φs)) :
    (ΦC).P.IsScSmoothOn (Φs).P (p1nstTau ΦC Φs) (p1nstV ΦC Φs) := by
  refine MPolyfold.IsScSmoothOn.of_locally hV fun q₀ hq₀ => ?_
  obtain ⟨U, hUo, hq₀U, F, hF, hFτ⟩ := p1cst_fwd_local hr' hrR' h₂ hq₀
  exact ⟨U ∩ p1nstV ΦC Φs, hUo.inter hV, ⟨hq₀U, hq₀⟩, inter_subset_right,
    (hF.mono (hUo.inter hV) inter_subset_left).congr fun q hq => hFτ q hq⟩

end Fwd

end GWMemoir
