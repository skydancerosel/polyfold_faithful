import GWMemoir.P1NSmInv5

/-!
# The point `y♯` of the smooth chart: local existence and sc-smoothness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map of a ghost-bubble chart into the smooth chart
`Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  The unknown `y♯` is read in the chart
`ψ_z` of `S²` at the centre `z` of a disc of the atlas of the sections: the strip coordinates
are `q = placeInv` (`p1nsiQ`), so that the chart coordinate of the moving point is the parameter
itself (`p1nsiX_Q`), on the ball `ball(ψ_z(z), ε/8)` (`p1nsiL0`).

* `p1nsiQ_hyp`: these strip coordinates satisfy all hypotheses of `p1nsi_sharp_of_sol`;
* `p1nsi_G_iff`: for `‖ξ‖ < p1nsiRad`, `M_{p(π)}(ex_id(ξ)(ψ_z⁻¹ λ)) = t` iff
  `W_ξ(λ) = ψ_z(M_{p(π)}⁻¹ t)`, `W_ξ` the map `ex_id(ξ)` read in the chart;
* `p1nsi_W_surjOn`: `W_ξ` maps `closedBall(λ₀, e)` onto a set containing
  `closedBall(W_ξ(λ₀), e/2)` (`ApproximatesLinearOn` with constant `1/2`);
* **`p1nsi_exists_sharp`**: if `M_{p(π₀)}(ex_id(ξ₀)(ψ_z⁻¹ λ₀)) = t` at a point `(π₀, ξ₀)` of
  `(ℝ²)³ ⊕ H₀` with `π₀` in the chart target and `‖ξ₀‖ < p1nsiRad`, then on an open
  neighbourhood `O` of `(π₀, ξ₀)` there is a solution `λ = g(π, ξ)`, unique in the ball, with
  `g(π₀, ξ₀) = λ₀`, and `g` is sc-smooth on `O`.

## Witness

`p1nsi_exists_sharp_witness`: at `p₀`, `ξ₀ = 0`, `λ₀ = ψ_z(z)` and `t = M_{p₀}(z)`, all
hypotheses of `p1nsi_exists_sharp` hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. Canonical strip coordinates -/

section Canon

variable {A : SectionAtlas (E := E2) sphere3 ncMU}

/-- **The canonical strip coordinates of the disc `i`**: `q = placeInv`. -/
def p1nsiQ (i : Fin A.nd) : E2 → ℝ × ℝ := placeInv (X := sphere3) (A.center i) (A.ε i)

/-- The parameter ball `ball(ψ_z(z), ε/8)` of the disc `i`. -/
abbrev p1nsiL0 (i : Fin A.nd) : Set E2 :=
  ball (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (ncMU (A.center i))) (A.ε i / 8)

/-- With the canonical strip coordinates the moving point has chart coordinate `λ`. -/
lemma p1nsiX_Q (i : Fin A.nd) (l : E2) : p1nsiX i (p1nsiQ (A := A) i) 0 l = l := by
  simp only [p1nsiX, p1nsiQ, zero_add]
  exact place_placeInv _ (A.ε_pos i).ne' l

lemma p1nsiL0_sub_ball (i : Fin A.nd) : p1nsiL0 (A := A) i ⊆ p1nsiBall i :=
  ball_subset_ball (by linarith [A.ε_pos i])

lemma p1nsi_mem_p1emV {i : Fin A.nd} {l : E2} (hl : l ∈ p1nsiL0 (A := A) i) :
    l ∈ (p1emV (p1nsiL0 (A := A) i) (0 : E2) : Set E2) := by
  change (0 : E2) + l ∈ p1nsiL0 (A := A) i
  rwa [zero_add]

/-- `r²` of the canonical coordinates of a point of the parameter ball is `< 1/64`. -/
lemma p1nsiQ_core (i : Fin A.nd) {w : E2} (hw : w ∈ p1nsiL0 (A := A) i) :
    Real.sqrt ((p1nsiQ (A := A) i w).1 ^ 2 + ((p1nsiQ (A := A) i w).2 - 1 / 2) ^ 2) < 1 / 8 := by
  have hε := A.ε_pos i
  have e : sphere3.place (ncMU (A.center i)) (A.ε i) (p1nsiQ (A := A) i w) = w :=
    place_placeInv (X := sphere3) (A.center i) hε.ne' w
  have key := p1nsi_norm_place (ncMU (A.center i)) hε (p1nsiQ (A := A) i w)
  rw [e] at key
  rw [mem_ball, dist_eq_norm, key] at hw
  nlinarith

/-- **The canonical strip coordinates satisfy the hypotheses of `p1nsi_sharp_of_sol`** on the
parameter ball, with `q₀ = (0, 1/2)` and `ρ = 1/8`. -/
theorem p1nsiQ_hyp (i : Fin A.nd) :
    IsOpen (p1nsiL0 (A := A) i) ∧ ContDiffOn ℝ ∞ (p1nsiQ (A := A) i) (p1nsiL0 i) ∧
      InjOn (p1nsiQ (A := A) i) (p1nsiL0 i) ∧
      (∀ κ ∈ p1nsiL0 (A := A) i, Injective (fderiv ℝ (p1nsiQ (A := A) i) κ)) ∧
      (∀ κ ∈ p1nsiL0 (A := A) i,
        (p1nsiQ (A := A) i κ).1 ^ 2 + ((p1nsiQ (A := A) i κ).2 - 1 / 2) ^ 2 < 1 / 16) ∧
      (∀ κ ∈ p1nsiL0 (A := A) i, dist (p1nsiQ (A := A) i κ) (0, 1 / 2) < 1 / 8) ∧
      ball ((0, 1 / 2) : ℝ × ℝ) (2 * (1 / 8)) ⊆ discD := by
  have hε := (A.ε_pos i).ne'
  have hQ : ContDiff ℝ ∞ (p1nsiQ (A := A) i) :=
    contDiff_placeInv (X := sphere3) (A.center i) (A.ε i)
  refine ⟨isOpen_ball, hQ.contDiffOn, fun a _ b _ e => ?_, fun κ _ => ?_, fun κ hκ => ?_,
    fun κ hκ => ?_, fun x hx => ?_⟩
  · have := congrArg (sphere3.place (A.center i) (A.ε i)) e
    simp only [p1nsiQ, place_placeInv _ hε] at this
    exact this
  · refine p1nsi_inj_of_leftInv (hQ.differentiable (by simp) κ)
      ((contDiff_place (X := sphere3) (A.center i) (A.ε i)).differentiable (by simp) _) ?_
    exact Eventually.of_forall fun w => place_placeInv _ hε w
  · have h := p1nsiQ_core i hκ
    have h2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 8)).1 h
    linarith
  · have h := p1nsiQ_core i hκ
    set a := (p1nsiQ (A := A) i κ).1
    set b := (p1nsiQ (A := A) i κ).2
    have ha : |a| ≤ Real.sqrt (a ^ 2 + (b - 1 / 2) ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (b - 1 / 2)])
    have hb : |b - 1 / 2| ≤ Real.sqrt (a ^ 2 + (b - 1 / 2) ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg a])
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨lt_of_le_of_lt ha h, lt_of_le_of_lt hb h⟩
  · rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hx
    obtain ⟨h1, h2⟩ := hx
    have h1' := abs_lt.1 h1
    have h2' := abs_lt.1 h2
    change x.1 ^ 2 + (x.2 - 1 / 2) ^ 2 < 1 / 8
    nlinarith

end Canon

/-! ## 2. The equation as `W_ξ(λ) = ψ_z(M_p⁻¹ t)` -/

section Eq

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The disc point of the parameter `λ` is `ψ_z⁻¹ λ`. -/
lemma p1nsi_pt_Q (i : Fin A.nd) (l : E2) :
    ncMU (p1nsiPt (A := A) i (p1nsiQ (A := A) i (0 + l))) =
      (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).symm l := by
  change (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).symm (p1nsiX i (p1nsiQ (A := A) i) 0 l) = _
  rw [p1nsiX_Q]

/-- **The equation in the chart**: for `‖ξ‖ < p1nsiRad`, `λ` in the ball of the disc and
`M_{p(π)}⁻¹ t` in the chart at `z`, `M_{p(π)}(ex_id(ξ)(ψ_z⁻¹ λ)) = t` iff
`W_ξ(λ) = ψ_z(M_{p(π)}⁻¹ t)`. -/
theorem p1nsi_G_iff (i : Fin A.nd) (t : S2) (p₀ : p1Conf3)
    {x : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0}
    (hξ : ‖x.2‖ < p1nsiRad hA δ h0 hmono) {l : E2} (hl : l ∈ p1nsiBall (A := A) i)
    (hs : p1MobInv (p1nsiCf p₀ x.1) t ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source) :
    p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, l) = t ↔
      s2W (ncMU (A.center i)) (p1H0Sec hA δ h0 hmono x.2.1) l =
        extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1MobInv (p1nsiCf p₀ x.1) t) := by
  have hsp := p1H0Sec_spec hA δ h0 hmono x.2.1
  have hv : ‖x.2.1.1‖ < p1nsiRad hA δ h0 hmono := hξ
  have hdom := (p1nsi_spec_ball hA δ h0 hmono hsp.1 hsp.2 hv i hl).1
  set ψ := extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))
  set η := p1H0Sec hA δ h0 hmono x.2.1
  set p := p1nsiCf p₀ x.1
  have hG : p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, l) =
      p1Mob p (ψ.symm (s2W (ncMU (A.center i)) η l)) := by
    change p1Mob p (p1SmEx η (ncMU (p1nsiPt (A := A) i (p1nsiQ (A := A) i (0 + l))))) = _
    rw [p1nsi_pt_Q, p1nsi_ex_eq_W (ncMU (A.center i)) η hdom]
  rw [hG]
  constructor
  · intro h
    have h1 : ψ.symm (s2W (ncMU (A.center i)) η l) = p1MobInv p t := by
      rw [← h, p1MobInv_p1Mob]
    rw [← h1, ψ.right_inv (s2_mem_target _ _)]
  · intro h
    rw [h, ψ.left_inv hs, p1Mob_p1MobInv]

/-- The identity of `ℝ²` as a nonlinear right inverse of itself. -/
def p1nsiIdInv : (ContinuousLinearMap.id ℝ E2).NonlinearRightInverse where
  toFun := id
  nnnorm := 1
  bound' y := by simp
  right_inv' _ := rfl

/-- **`W_ξ` is onto a ball**: for `‖ξ‖ < p1nsiRad` and `closedBall(λ₀, e)` inside the ball of the
disc, `W_ξ(closedBall(λ₀, e)) ⊇ closedBall(W_ξ(λ₀), e/2)`. -/
theorem p1nsi_W_surjOn {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0}
    (hc : IsContSection ncMU η) (hr : IsRep η v) (hv : ‖v‖ < p1nsiRad hA δ h0 hmono)
    (i : Fin A.nd) {l₀ : E2} {e : ℝ} (he : 0 ≤ e) (hsub : closedBall l₀ e ⊆ p1nsiBall (A := A) i) :
    SurjOn (s2W (ncMU (A.center i)) η) (closedBall l₀ e)
      (closedBall (s2W (ncMU (A.center i)) η l₀) (e / 2)) := by
  have happ : ApproximatesLinearOn (s2W (ncMU (A.center i)) η) (ContinuousLinearMap.id ℝ E2)
      (closedBall l₀ e) (1 / 2) := by
    intro a ha b hb
    have h := (convex_closedBall l₀ e).norm_image_sub_le_of_norm_fderiv_le'
      (f := s2W (ncMU (A.center i)) η) (φ := ContinuousLinearMap.id ℝ E2) (C := 1 / 2)
      (fun y hy => (p1nsi_spec_ball hA δ h0 hmono hc hr hv i (hsub hy)).2.2.1)
      (fun y hy => (p1nsi_spec_ball hA δ h0 hmono hc hr hv i (hsub hy)).2.2.2.le) hb ha
    simpa using h
  have h := happ.surjOn_closedBall_of_nonlinearRightInverse p1nsiIdInv he subset_rfl
  have e' : (((p1nsiIdInv.nnnorm : ℝ≥0) : ℝ)⁻¹ - ((1 / 2 : ℝ≥0) : ℝ)) * e = e / 2 := by
    simp [p1nsiIdInv]
    ring
  rwa [e'] at h

end Eq

/-! ## 3. Local existence -/

section Exist

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The section at a fixed parameter, `x ↦ Rd(l₀, x)`, is continuous where `Rd` is. -/
lemma p1nsi_continuous_fix {P Λ Ev : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [TopologicalSpace Ev] {S : ScBanach} {B : Set Λ}
    {Rd : ((ScBanach.const Λ).prod S) 0 → Ev} (hRd : ContinuousOn Rd (famDom S B)) {l₀ : Λ}
    (hl₀ : l₀ ∈ B) : Continuous fun x : ((ScBanach.const P).prod S) 0 => Rd (l₀, x.2) :=
  continuousOn_univ.1 (hRd.comp (continuous_const.prodMk continuous_snd).continuousOn
    fun _ _ => hl₀)

/-- An open set of `P`, with a ball of `S`, is open in `P ⊕ S`. -/
lemma p1nsi_isOpen_fst_norm {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {S : ScBanach} {T : Set P} (hT : IsOpen T) (r : ℝ) :
    IsOpen {x : ((ScBanach.const P).prod S) 0 | x.1 ∈ T ∧ ‖x.2‖ < r} :=
  (hT.preimage continuous_fst).inter (isOpen_lt (continuous_norm.comp continuous_snd)
    continuous_const)

/-- A map of the `P`-component, continuous on `T`, is continuous on `{x | x.1 ∈ T}`. -/
lemma p1nsi_continuousOn_fst {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [TopologicalSpace Y] {S : ScBanach} {T : Set P} {f : P → Y}
    (hf : ContinuousOn f T) (V : Set (((ScBanach.const P).prod S) 0))
    (hV : ∀ x ∈ V, x.1 ∈ T) : ContinuousOn (fun x : ((ScBanach.const P).prod S) 0 => f x.1) V :=
  hf.comp continuous_fst.continuousOn fun x hx => hV x hx

/-- `π ↦ M_{p(π)}⁻¹ t` is continuous on the chart target. -/
lemma p1nsi_m_continuousOn (t : S2) (p₀ : p1Conf3) :
    ContinuousOn (fun π => p1MobInv (p1nsiCf p₀ π) t) (extChartAt p1I3 p₀).target := by
  have h := contMDiff_p1MobInv.continuous.comp_continuousOn
    ((continuousOn_extChartAt_symm (I := p1I3) p₀).prodMk (continuousOn_const (c := t)))
  exact h

/-- The neighbourhood of local existence: `π` in the chart target with `M_{p(π)}⁻¹ t` in the
chart at `z`, `‖ξ‖ < p1nsiRad`, and `‖ψ_z(M_{p(π)}⁻¹ t) − W_ξ(λ₀)‖ < e/2`. -/
def p1nsiO (i : Fin A.nd) (t : S2) (p₀ : p1Conf3) (l₀ : E2) (e : ℝ) :
    Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0) :=
  {x | (x.1 ∈ (extChartAt p1I3 p₀).target ∧
      p1MobInv (p1nsiCf p₀ x.1) t ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source) ∧
    ‖x.2‖ < p1nsiRad hA δ h0 hmono} ∩
  {x | ‖extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1MobInv (p1nsiCf p₀ x.1) t) -
      s2E (ncMU (A.center i)) (l₀, p1nsiRdH hA δ h0 hmono i (p1nsiQ i) 0 (l₀, x.2))‖ < e / 2}

/-- `Rd(λ₀, ξ) = c̃_ξ(λ₀)` for the canonical coordinates. -/
lemma p1nsi_rdQ_eq (i : Fin A.nd) (l₀ : E2)
    (x : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0) :
    p1nsiRdH hA δ h0 hmono i (p1nsiQ i) 0 (l₀, x.2) =
      s2C (ncMU (A.center i)) (p1H0Sec hA δ h0 hmono x.2.1) l₀ := by
  rw [p1nsi_rdH_eq, p1nsiX_Q]

/-- **The neighbourhood of local existence is open.** -/
theorem p1nsiO_isOpen (i : Fin A.nd) (t : S2) (p₀ : p1Conf3) {l₀ : E2}
    (hl₀ : l₀ ∈ p1nsiBall (A := A) i) (hl₀' : l₀ ∈ p1nsiL0 (A := A) i) (e : ℝ) :
    IsOpen (p1nsiO hA δ h0 hmono i t p₀ l₀ e) := by
  obtain ⟨hL0o, hq, -, -, -, hqρ, hD⟩ := p1nsiQ_hyp (A := A) i
  have hRd := ((p1nsi_rdH_isScSmooth hA δ h0 hmono i hL0o 0 hq (by norm_num : (0 : ℝ) < 1 / 8)
    hqρ hD) 0).continuousOn_base
  set ψ := extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))
  have hm := p1nsi_m_continuousOn t p₀
  set T' := (extChartAt p1I3 p₀).target ∩
    (fun π => p1MobInv (p1nsiCf p₀ π) t) ⁻¹' ψ.source with hT'
  have hT'o : IsOpen T' :=
    hm.isOpen_inter_preimage (isOpen_extChartAt_target p₀) (isOpen_extChartAt_source _)
  have hO1 := p1nsi_isOpen_fst_norm (S := p1H0 hA δ h0 hmono) hT'o (p1nsiRad hA δ h0 hmono)
  have hψm : ContinuousOn (fun π => ψ (p1MobInv (p1nsiCf p₀ π) t)) T' :=
    (continuousOn_extChartAt _).comp (hm.mono inter_subset_left) fun π hπ => hπ.2
  have h1 := p1nsi_continuousOn_fst (S := p1H0 hA δ h0 hmono) hψm
    {x | x.1 ∈ T' ∧ ‖x.2‖ < p1nsiRad hA δ h0 hmono} fun x hx => hx.1
  have hfix := p1nsi_continuous_fix (P := E2 × E2 × E2) hRd (p1nsi_mem_p1emV hl₀')
  have h2 : ContinuousOn (fun x : ((ScBanach.const (E2 × E2 × E2)).prod
      (p1H0 hA δ h0 hmono)) 0 => s2E (ncMU (A.center i))
        (l₀, p1nsiRdH hA δ h0 hmono i (p1nsiQ i) 0 (l₀, x.2)))
      {x | x.1 ∈ T' ∧ ‖x.2‖ < p1nsiRad hA δ h0 hmono} := by
    refine (contDiffOn_s2E _).continuousOn.comp (continuous_const.prodMk hfix).continuousOn
      fun x hx => ?_
    have hsp := p1H0Sec_spec hA δ h0 hmono x.2.1
    change (l₀, p1nsiRdH hA δ h0 hmono i (p1nsiQ i) 0 (l₀, x.2)) ∈ s2Dom (ncMU (A.center i))
    rw [p1nsi_rdQ_eq]
    exact (p1nsi_spec_ball hA δ h0 hmono hsp.1 hsp.2 hx.2 i hl₀).1
  have h := (h1.sub h2).norm.isOpen_inter_preimage hO1 (isOpen_Iio (a := e / 2))
  convert h using 1
  ext x
  simp only [p1nsiO, hT', mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iio]
  rfl

/-- **Local existence and sc-smoothness of `y♯`**: let `i` be a disc of the atlas of the
sections, `t ∈ S²`, `p₀ ∈ Conf₃`, and `(π₀, ξ₀) ∈ (ℝ²)³ ⊕ H₀` with `π₀` in the chart target at
`p₀` and `‖ξ₀‖ < p1nsiRad`.  If `M_{p(π₀)}(ex_id(ξ₀)(ψ_z⁻¹ λ₀)) = t` for a `λ₀` of the parameter
ball, then there are an open neighbourhood `O` of `(π₀, ξ₀)` and `g` with `g(π₀, ξ₀) = λ₀`, such
that for `(π, ξ) ∈ O`, `λ = g(π, ξ)` is a solution in the parameter ball, the only one there, and
`g` is sc-smooth on `O`. -/
theorem p1nsi_exists_sharp (i : Fin A.nd) (t : S2) (p₀ : p1Conf3)
    {x₀ : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0}
    (hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target) (hx₀r : ‖x₀.2‖ < p1nsiRad hA δ h0 hmono)
    {l₀ : E2} (hl₀ : l₀ ∈ p1nsiL0 (A := A) i)
    (hsol : p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x₀, l₀) = t) :
    ∃ (O : Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0))
      (g : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 →
        (ScBanach.const E2) 0),
      IsOpen O ∧ x₀ ∈ O ∧ g x₀ = l₀ ∧
      (∀ x ∈ O, g x ∈ p1nsiL0 (A := A) i ∧ p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, g x) = t) ∧
      (∀ x ∈ O, ∀ l ∈ p1nsiL0 (A := A) i,
        p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, l) = t → l = g x) ∧
      IsScSmooth (F := ScBanach.const E2) O g := by
  classical
  obtain ⟨hL0o, hq, hqi, hqd, hqc, hqρ, hD⟩ := p1nsiQ_hyp (A := A) i
  set ψ := extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))
  -- a closed ball around `λ₀` in the parameter ball
  obtain ⟨e₁, he₁, hball⟩ := Metric.isOpen_iff.1 hL0o l₀ hl₀
  set e := e₁ / 2 with he_def
  have he : 0 < e := by positivity
  have hcb : closedBall l₀ e ⊆ p1nsiL0 (A := A) i :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hcbB : closedBall l₀ e ⊆ p1nsiBall (A := A) i := hcb.trans (p1nsiL0_sub_ball i)
  have hl₀B : l₀ ∈ p1nsiBall (A := A) i := hcbB (mem_closedBall_self he.le)
  set O := p1nsiO hA δ h0 hmono i t p₀ l₀ e with hO_def
  have hO : IsOpen O := p1nsiO_isOpen hA δ h0 hmono i t p₀ hl₀B hl₀ e
  -- the base point
  have hsp₀ := p1H0Sec_spec hA δ h0 hmono x₀.2.1
  have hdom₀ := (p1nsi_spec_ball hA δ h0 hmono hsp₀.1 hsp₀.2 hx₀r i hl₀B).1
  have hG₀ : p1Mob (p1nsiCf p₀ x₀.1)
      (ψ.symm (s2W (ncMU (A.center i)) (p1H0Sec hA δ h0 hmono x₀.2.1) l₀)) = t := by
    rw [← p1nsi_ex_eq_W (ncMU (A.center i)) _ hdom₀, ← p1nsi_pt_Q (A := A) i l₀]
    exact hsol
  have hM₀ : p1MobInv (p1nsiCf p₀ x₀.1) t =
      ψ.symm (s2W (ncMU (A.center i)) (p1H0Sec hA δ h0 hmono x₀.2.1) l₀) := by
    rw [← hG₀, p1MobInv_p1Mob]
  have hx₀O : x₀ ∈ O := by
    refine ⟨⟨⟨hx₀t, ?_⟩, hx₀r⟩, ?_⟩
    · change p1MobInv (p1nsiCf p₀ x₀.1) t ∈ ψ.source
      rw [hM₀]
      exact s2_symm_mem_source _ _
    · change ‖ψ (p1MobInv (p1nsiCf p₀ x₀.1) t) - s2E (ncMU (A.center i))
        (l₀, p1nsiRdH hA δ h0 hmono i (p1nsiQ i) 0 (l₀, x₀.2))‖ < e / 2
      rw [hM₀, ψ.right_inv (s2_mem_target _ _), p1nsi_rdQ_eq]
      change ‖s2W (ncMU (A.center i)) _ l₀ - s2W (ncMU (A.center i)) _ l₀‖ < e / 2
      rw [sub_self, norm_zero]
      positivity
  -- existence on `O`
  have hex : ∀ x ∈ O, ∃ l ∈ closedBall l₀ e,
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, l) = t := by
    intro x hx
    have hsp := p1H0Sec_spec hA δ h0 hmono x.2.1
    have hxr : ‖x.2.1.1‖ < p1nsiRad hA δ h0 hmono := hx.1.2
    have hS := p1nsi_W_surjOn hA δ h0 hmono hsp.1 hsp.2 hxr i he.le hcbB
    have hmem : ψ (p1MobInv (p1nsiCf p₀ x.1) t) ∈
        closedBall (s2W (ncMU (A.center i)) (p1H0Sec hA δ h0 hmono x.2.1) l₀) (e / 2) := by
      have h := hx.2
      change ‖ψ (p1MobInv (p1nsiCf p₀ x.1) t) - s2E (ncMU (A.center i))
        (l₀, p1nsiRdH hA δ h0 hmono i (p1nsiQ i) 0 (l₀, x.2))‖ < e / 2 at h
      rw [p1nsi_rdQ_eq] at h
      rw [mem_closedBall, dist_eq_norm]
      exact h.le
    obtain ⟨l, hl, hWl⟩ := hS hmem
    exact ⟨l, hl, (p1nsi_G_iff hA δ h0 hmono i t p₀ hx.1.2 (hcbB hl) hx.1.1.2).2 hWl⟩
  -- the solution
  set g : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 →
      (ScBanach.const E2) 0 := fun x =>
    if h : ∃ l ∈ closedBall l₀ e, p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, l) = t then
      h.choose else l₀ with hg_def
  have hg : ∀ x ∈ O, g x ∈ closedBall l₀ e ∧
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, g x) = t := by
    intro x hx
    have h := hex x hx
    simp only [hg_def, dif_pos h]
    exact h.choose_spec
  have huniq : ∀ x ∈ O, ∀ l ∈ p1nsiL0 (A := A) i,
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, l) = t → l = g x := by
    intro x hx l hl hGl
    refine p1nsi_unique hA δ h0 hmono i hqi hqc 0 (p1nsiCf p₀ x.1) hx.1.2
      (p1nsi_mem_p1emV hl) (p1nsi_mem_p1emV (hcb (hg x hx).1)) ?_
    exact hGl.trans (hg x hx).2.symm
  refine ⟨O, g, hO, hx₀O, (huniq x₀ hx₀O l₀ hl₀ hsol).symm, fun x hx =>
    ⟨hcb (hg x hx).1, (hg x hx).2⟩, huniq, ?_⟩
  exact p1nsi_sharp_of_sol hA δ h0 hmono i hL0o 0 hq hqi hqd hqc (by norm_num : (0 : ℝ) < 1 / 8)
    hqρ hD (isCompact_closedBall l₀ e) (fun l hl => p1nsi_mem_p1emV (hcb hl)) t p₀ hO
    (fun x hx => hx.1.1.1) (fun x hx => hx.1.2) (fun x hx => (hg x hx).1)
    fun x hx => (hg x hx).2

end Exist

/-! ## 4. Witness -/

section Witness

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma p1nsi_sec_zero : p1H0Sec hA δ h0 hmono (0 : (s2SecSc hA δ h0 hmono) 0) = 0 := by
  have h := p1H0Sec_smul hA δ h0 hmono 0 0
  rw [zero_smul, zero_smul] at h
  exact h

/-- **Witness for `p1nsi_exists_sharp`**: for every disc `i` and `p₀ ∈ Conf₃`, at
`(π₀, ξ₀) = (ψ(p₀), 0)`, `λ₀ = ψ_z(z)` and `t = M_{p₀}(z)`, all hypotheses hold; so there is a
neighbourhood on which `y♯` is an sc-smooth function of `(π, ξ)`. -/
theorem p1nsi_exists_sharp_witness (i : Fin A.nd) (p₀ : p1Conf3) :
    let x₀ : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 :=
      (extChartAt p1I3 p₀ p₀, 0)
    x₀.1 ∈ (extChartAt p1I3 p₀).target ∧ ‖x₀.2‖ < p1nsiRad hA δ h0 hmono ∧
      extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (ncMU (A.center i)) ∈ p1nsiL0 (A := A) i ∧
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀
        (x₀, extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (ncMU (A.center i))) =
          p1Mob p₀ (ncMU (A.center i)) := by
  intro x₀
  refine ⟨mem_extChartAt_target p₀, ?_, mem_ball_self (by linarith [A.ε_pos i]), ?_⟩
  · change ‖(0 : (p1H0 hA δ h0 hmono) 0)‖ < _
    rw [norm_zero]
    exact p1nsiRad_pos hA δ h0 hmono
  · change p1Mob (p1nsiCf p₀ (extChartAt p1I3 p₀ p₀))
      (p1SmEx (p1H0Sec hA δ h0 hmono (0 : (s2SecSc hA δ h0 hmono) 0))
        (ncMU (p1nsiPt (A := A) i (p1nsiQ (A := A) i
          (0 + extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (ncMU (A.center i))))))) = _
    rw [p1nsi_pt_Q, p1nsi_sec_zero, (extChartAt 𝓘(ℝ, E2) _).left_inv (mem_extChartAt_source _)]
    have e1 : p1nsiCf p₀ (extChartAt p1I3 p₀ p₀) = p₀ :=
      (extChartAt p1I3 p₀).left_inv (mem_extChartAt_source p₀)
    rw [e1]
    congr 1
    exact p1sm_ex_zero _

end Witness

end GWMemoir
