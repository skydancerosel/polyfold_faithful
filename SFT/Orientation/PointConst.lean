import SFT.Orientation.PointRead
import SFT.Orientation.PointConstraint

/-!
# The slopes and the constants at a point of a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4, §18.3 and §18.4.

The maps of the points of a chart have the same orbits and the same signs at the punctures as the centre. Hence, for all choices `d` at a point `p`:

* **`ChartData.PtChoice.slope_eq`**: the slopes at the punctures are those of the centre;
* **`ChartData.PtChoice.const_eq`**: if `w` are the variables of a vector `v` of the space of maps, then the constants of `w` are the constants of the parameters of `v`;
* **`CentreSetup.const_of_isDerPt`**: the constants of `Λ_p q` are those of `q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Limits at a puncture, without a coordinate -/

section Limits

variable {X : NodedSurface} {x : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ}

/-- A limit in polar coordinates is a limit at the point. -/
theorem _root_.SFT.NodedSurface.IsHolChart.tendsto_of_polar (hφ : X.IsHolChart φ x) {V : Type*} [TopologicalSpace V] {F : X.S → V} {l : V} (h : Tendsto (fun p => F (X.polar φ p)) (comap Prod.fst atTop) (𝓝 l)) : Tendsto F (𝓝[≠] x) (𝓝 l) := by
  intro U hU
  obtain ⟨t, ht, h1⟩ := mem_comap.1 (h hU)
  obtain ⟨s, hs⟩ := mem_atTop_sets.1 ht
  exact hφ.eventually_of_polar_ge (P := fun y => F y ∈ U) (s := s) fun p hp => h1 (hs p.1 hp)

/-- The points `σ(s, t)` tend to `x`, and they are different from `x`. -/
theorem _root_.SFT.NodedSurface.IsHolChart.tendsto_polar_ne (hφ : X.IsHolChart φ x) (t : ℝ) : Tendsto (fun s : ℝ => X.polar φ (s, t)) atTop (𝓝[≠] x) := by
  intro U hU
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem hU
  exact mem_atTop_sets.2 ⟨s, fun s' hs' => (hs (s', t) hs').2⟩

/-- `-log |φ| / 2π` and the coordinate `s` of `φ'` differ by a function with a limit. -/
theorem tendsto_log_sub (h1 : X.IsHolChart φ x) (h2 : X.IsHolChart φ' x) : ∃ r : ℝ, Tendsto (fun s : ℝ => -Real.log ‖φ (X.polar φ' (s, 0))‖ / (2 * Real.pi) - s) atTop (𝓝 r) := by
  obtain ⟨g1, g2, g3⟩ := h1.analytic_change h2
  set ψ : ℂ → ℂ := fun w => φ (φ'.symm w) with hψ
  have g4 : Tendsto (fun w => ‖w⁻¹ * ψ w‖) (𝓝[≠] 0) (𝓝 ‖deriv ψ 0‖) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 g1.differentiableAt.hasDerivAt).norm
    refine this.congr fun w => ?_
    rw [zero_add, show ψ 0 = 0 from g2, sub_zero, smul_eq_mul]
  have hpos : 0 < ‖deriv ψ 0‖ := norm_pos_iff.2 g3
  have t1 : Tendsto (fun s : ℝ => expPolar (s, 0)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_zero_iff_norm_tendsto_zero.2 ?_, Eventually.of_forall fun s h0 => ?_⟩
    · simp only [General.norm_expPolar']
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
    · have h3 := General.norm_expPolar' (s, 0)
      rw [show expPolar (s, 0) = 0 from h0, norm_zero] at h3
      exact (Real.exp_pos _).ne h3
  have g5 := (g4.comp t1)
  have g6 := (g5.log hpos.ne').neg.div_const (2 * Real.pi)
  refine ⟨_, g6.congr' ?_⟩
  filter_upwards [g5.eventually (lt_mem_nhds hpos)] with s hs
  have k1 : ‖(expPolar (s, 0))⁻¹‖ ≠ 0 := fun h0 => by
    rw [comp_apply, norm_mul, h0, zero_mul] at hs; exact lt_irrefl _ hs
  have k2 : ‖ψ (expPolar (s, 0))‖ ≠ 0 := fun h0 => by
    rw [comp_apply, norm_mul, h0, mul_zero] at hs; exact lt_irrefl _ hs
  rw [comp_apply, norm_mul, Real.log_mul k1 k2, norm_inv, Real.log_inv, General.norm_expPolar', Real.log_exp]
  change _ = -Real.log ‖ψ (expPolar (s, 0))‖ / (2 * Real.pi) - s
  field_simp
  ring

variable {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q}

/-- **The slope in another coordinate**, for a map with an end at `x` whose first component is asymptotic to `A' s + c'` along a ray. -/
theorem slope_of_tendsto {A A' c c' : ℝ} {q : ℝ → Q} (h1 : CylEndAt W J.Jtilde a u x φ A c q) (hφ' : X.IsHolChart φ' x) (h2 : Tendsto (fun s : ℝ => a (X.polar φ' (s, 0)) - (A' * s + c')) atTop (𝓝 0)) : A = A' := by
  let ℓ : X.S → ℝ := fun y => -Real.log ‖φ y‖ / (2 * Real.pi)
  have e1 : Tendsto (fun y => a y - (A * ℓ y + c)) (𝓝[≠] x) (𝓝 0) := by
    refine h1.hol.tendsto_of_polar ((tendsto_of_end le_rfl (W.w_pos 0 x) (h1.a_cls 2 0)).congr' ?_)
    obtain ⟨s, hs⟩ := h1.hol.exists_polar_nhds (univ_mem (f := 𝓝 x))
    refine mem_comap.2 ⟨Ici s, Ici_mem_atTop s, fun p hp => ?_⟩
    change _ = a (X.polar φ p) - (A * (-Real.log ‖φ (X.polar φ p)‖ / (2 * Real.pi)) + c)
    have e5 : φ (X.polar φ p) = expPolar p := φ.right_inv (hs p hp).1
    rw [e5, General.norm_expPolar', Real.log_exp]
    have e6 : -(-2 * Real.pi * p.1) / (2 * Real.pi) = p.1 := by field_simp
    rw [e6]
  obtain ⟨r, hr⟩ := tendsto_log_sub h1.hol hφ'
  have e2 := (e1.comp (hφ'.tendsto_polar_ne 0)).sub h2
  have e3 := (e2.add (hr.const_mul A))
  have e4 : Tendsto (fun s : ℝ => (A' - A) * s) atTop (𝓝 (0 - 0 + A * r + (c - c'))) := by
    refine (e3.add_const (c - c')).congr fun s => ?_
    simp only [comp_apply, ℓ]
    ring
  by_contra hne
  have h0 : A' - A ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have e5 := (e4.const_mul (A' - A)⁻¹).congr fun s => inv_mul_cancel_left₀ h0 s
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_id _ e5

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

/-- **The limit of the values at a puncture.** Near `x` the values of a pair (constants, section) are asymptotic to the field `b ∂_a + λ A R`, where `(b, λ)` are the constants at `x` and `A` is the slope. -/
theorem tendsto_fullEv (w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (x : W.Γ) :
    Tendsto (fun y => constSec H Φ u ((w.1 x).1, (w.1 x).2 * (D₀ x).A) y - fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w) (𝓝[≠] x.1) (𝓝 0) := by
  have h1 : Tendsto (fun y => constSec H Φ u ((w.1 x).1, (w.1 x).2 * (D₀ x).A) y - (D₀ x).field 𝒜 (w.1 x) y) (𝓝[≠] x.1) (𝓝 0) :=
    (D₀ x).end_.hol.tendsto_of_polar (tendsto_of_end le_rfl (W.w_pos m x) ((D₀ x).end_sub_constSec 𝒜 h (w.1 x) 2 m))
  have hm := EndSystem.mem_maps.1 ((mem_secs _).1 (sev_mem (isMatched_mapBundle 𝒜 h) w.2)).1
  have h2 : Tendsto (fun y => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y w.2) (𝓝[≠] x.1) (𝓝 0) := by
    have e2 := hm.1.tendsto x.1
    rw [show sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m x.1 w.2 = 0 from hm.2.1 x.1 x.2] at e2
    exact e2.mono_left nhdsWithin_le_nhds
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (D₀.fields_near 𝒜 h w.1 x)] with y hy
  rw [fullEv_apply, hy]
  abel

end Limits

/-! ## 2. The ends of the maps of a chart -/

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace ChartData

variable {X : ChartData δ}

/-- The limits of the map with the coordinates `v` at an end. -/
theorem mapOf_lim (v : (ZSp δ X.hB X.N) 0) (e : PEnd X.B) (t : ℝ) : Tendsto (fun s : ℝ => mapOf δ X.𝓕.𝔅 X.L X.hB v ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart e.pt) (s, t)) - ((e.sgn * perOf X.B e.pt * s + e.cst (ZSp.par v), 0) : ℝ × RN X.N))
    atTop (𝓝 (0, X.L.emb (X.L.γ e.pt (angE e (ZSp.par v, t))))) := by
  have hpol := (chart_hol (𝔅 := X.𝓕.𝔅) e.pt).tendsto_polar t
  have h0 : (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 e.pt (ZSp.rest v) = 0 := (EndSystem.ev_mem _).2.1 _ e.pt_mem
  have h2 := ((EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v))).1.tendsto e.pt).comp hpol
  rw [h0] at h2
  have h3 := h2.add_const ((0 : ℝ), X.L.emb (X.L.γ e.pt (angE e (ZSp.par v, t))))
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s h5
  rw [mapOf_eq, stdMap_polar X.hB _ e (zero_le_one.trans h5), Real.smoothTransition.one_of_one_le h5, one_smul, add_sub_assoc]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [stdVal, Prod.fst_sub]; ring
  · simp only [stdVal, Prod.snd_sub, sub_zero]; rfl

/-- **The slope at a puncture of the centre** is `ε T`. -/
theorem slope_centre (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) (x : (endSystem δ X.hB).Γ) : (D₀ x).A = (X.endAt x).sgn * perOf X.B (X.endAt x).pt := by
  have hx := X.endAt_pt x
  have h2 := ((continuous_fst.tendsto _).comp (centre_lim (X.endAt x) 0))
  rw [hx] at h2 ⊢
  exact slope_of_tendsto (D₀ x).end_ (chart_hol (𝔅 := X.𝓕.𝔅) x.1) h2

/-- The derivative of the maps in the direction `v'` has the constants of the parameters of `v'`. -/
theorem derMap_lim (v v' : (ZSp δ X.hB X.N) 0) (e : PEnd X.B) (t : ℝ) {L' : RN X.N} (hL : HasDerivAt (fun t => X.L.emb (X.L.γ e.pt (angE e (ZSp.par v, t)))) L' t) :
    Tendsto (fun s : ℝ => derMap X.𝓕.𝔅 X.L v ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart e.pt) (s, t)) v') atTop (𝓝 ((endConst (ZSp.par v') e).1, (endConst (ZSp.par v') e).2 • L')) := by
  have hpol := (chart_hol (𝔅 := X.𝓕.𝔅) e.pt).tendsto_polar t
  have h0 : (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 e.pt (ZSp.rest v') = 0 := (EndSystem.ev_mem _).2.1 _ e.pt_mem
  have h2 := ((EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v'))).1.tendsto e.pt).comp hpol
  rw [h0] at h2
  have h3 := h2.add_const ((endConst (ZSp.par v') e).1, (endConst (ZSp.par v') e).2 • L')
  rw [zero_add] at h3
  refine h3.congr' ?_
  obtain ⟨s₁, hs₁⟩ := (chart_hol (𝔅 := X.𝓕.𝔅) e.pt).exists_polar_mem (X.hB.eventually_punct e.pt)
  filter_upwards [eventually_ge_atTop (max s₁ 1)] with s h5
  have h6 : (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart e.pt) (s, t) ∉ X.B.punct := (hs₁ (s, t) ((le_max_left _ _).trans h5)).2.1
  have h1s : 1 ≤ s := (le_max_right _ _).trans h5
  refine congrArg (_ + ·) ?_
  -- the derivative of the standard map in the direction of the parameters
  have k1 := (((ParField.contDiff_stdMap (𝔅 := X.𝓕.𝔅) (L := X.L) h6 X.hB).differentiable (by simp)) (ZSp.par v)).hasFDerivAt
  have k2 : HasDerivAt (fun τ : ℝ => ZSp.par v + τ • ZSp.par v') (ZSp.par v') 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ZSp.par v')).const_add (ZSp.par v)
  have k3 := k1.comp_hasDerivAt_of_eq (0 : ℝ) k2 (by rw [zero_smul, add_zero])
  refine Eq.symm (k3.unique ?_)
  set c := (endConst (ZSp.par v') e).2 with hc
  have hk : e.sgn * covOf X.B e.pt * c = e.phase (ZSp.par v') := by
    have h1 : (covOf X.B e.pt : ℝ) ≠ 0 := covOf_ne_zero (B := X.B) _
    rw [hc, endConst]
    change _ * (e.sgn * e.phase _ / _) = _
    rw [mul_div_assoc', div_eq_iff h1]
    linear_combination (e.phase (ZSp.par v') * covOf X.B e.pt) * e.sgn_mul_self
  have k4 : (fun τ : ℝ => stdMap X.𝓕.𝔅 X.L (ZSp.par v + τ • ZSp.par v') ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart e.pt) (s, t))) =
      fun τ : ℝ => (e.sgn * perOf X.B e.pt * s + (e.cst (ZSp.par v) + τ * e.cst (ZSp.par v')), X.L.emb (X.L.γ e.pt (angE e (ZSp.par v, t + τ * c)))) := funext fun τ => by
    rw [stdMap_polar X.hB _ e (zero_le_one.trans h1s), Real.smoothTransition.one_of_one_le h1s, one_smul]
    refine Prod.ext ?_ ?_
    · simp only [stdVal, e.cst_add]
    · have h1 : angE e (ZSp.par v + τ • ZSp.par v', t) = angE e (ZSp.par v, t + τ * c) := by
        simp only [angE, e.phase_add]
        congr 1
        linear_combination (-τ) * hk
      exact congrArg (fun θ => X.L.emb (X.L.γ e.pt θ)) h1
  change HasDerivAt (fun τ : ℝ => stdMap X.𝓕.𝔅 X.L (ZSp.par v + τ • ZSp.par v') ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart e.pt) (s, t))) _ 0
  rw [k4]
  refine HasDerivAt.prodMk ?_ ?_
  · have h8 := (((hasDerivAt_id (0 : ℝ)).mul_const (e.cst (ZSp.par v'))).const_add (e.cst (ZSp.par v))).const_add (e.sgn * perOf X.B e.pt * s)
    rw [one_mul] at h8
    exact h8
  · have h7 : HasDerivAt (fun τ : ℝ => t + τ * c) c 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add t
    exact hL.scomp_of_eq (0 : ℝ) h7 (by rw [zero_mul, add_zero])

/-- **The velocity of the loops at an end**: `∂_t γ (ε k t + m) = ε T R`, in the coordinates of the embedding. -/
theorem hasDerivAt_loop_end (𝒜 : Ambient J (emC X.L)) (e : PEnd X.B) (m : NPar X.B) (t : ℝ) : HasDerivAt (fun t => emC X.L (X.L.γ e.pt (angE e (m, t))))
    ((e.sgn * perOf X.B e.pt) • tanMap E (emC X.L) (X.L.γ e.pt (angE e (m, t))) (H.reeb (X.L.γ e.pt (angE e (m, t))))) t := by
  obtain ⟨P, hP⟩ := X.hB.exists_orbit e.pt_mem
  obtain ⟨γ', hγ, e1⟩ := X.L.mem e.pt P hP
  have hT : perOf X.B e.pt = P.1.k * P.1.minPeriod := by rw [P.1.k_mul_minPeriod, perOf, hP]; rfl
  have hk : (covOf X.B e.pt : ℝ) = P.1.k := by rw [covOf, hP]; rfl
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => γ'.1 (r : S¹)) (e.sgn * covOf X.B e.pt * t + e.phase m) ((1 : ℝ →L[ℝ] ℝ).smulRight (P.1.minPeriod • H.reeb (γ'.1 ((e.sgn * covOf X.B e.pt * t + e.phase m : ℝ) : S¹)))) :=
    hasMFDerivWithinAt_univ.1 (P.2 γ' hγ _ (mem_univ _))
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin X.N → ℝ) (emC X.L) (γ'.1 ((e.sgn * covOf X.B e.pt * t + e.phase m : ℝ) : S¹)) (tanMap E (emC X.L) (γ'.1 ((e.sgn * covOf X.B e.pt * t + e.phase m : ℝ) : S¹))) :=
    ((𝒜.emb.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasFDerivAt (fun r : ℝ => emC X.L (γ'.1 (r : S¹))) ((tanMap E (emC X.L) (γ'.1 ((e.sgn * covOf X.B e.pt * t + e.phase m : ℝ) : S¹))).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (P.1.minPeriod • H.reeb (γ'.1 ((e.sgn * covOf X.B e.pt * t + e.phase m : ℝ) : S¹)))))
      (e.sgn * covOf X.B e.pt * t + e.phase m) := (HasMFDerivAt.comp (g := emC X.L) (f := fun r : ℝ => γ'.1 (r : S¹)) (e.sgn * covOf X.B e.pt * t + e.phase m : ℝ) h2 h1).hasFDerivAt
  have h4 : HasDerivAt (fun t : ℝ => e.sgn * covOf X.B e.pt * t + e.phase m) (e.sgn * covOf X.B e.pt) t := by simpa using ((hasDerivAt_id t).const_mul (e.sgn * (covOf X.B e.pt : ℝ))).add_const (e.phase m)
  have h5 := h3.comp_hasDerivAt t h4
  rw [e1, hT]
  refine (congrArg (fun z => HasDerivAt (fun t : ℝ => emC X.L (γ'.1 ((e.sgn * covOf X.B e.pt * t + e.phase m : ℝ) : S¹))) z t) ?_).mp h5
  change tanMap E (emC X.L) _ ((e.sgn * covOf X.B e.pt) • (P.1.minPeriod • H.reeb _)) = _
  rw [map_smul, map_smul, smul_smul]
  refine congrArg (· • tanMap E (emC X.L) _ (H.reeb _)) ?_
  rw [hk]
  ring

variable [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] {p : X.Sp 0} {hp : p ∈ X.O} {𝒜 : Ambient J (emC X.L)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {ray : X.Srf.S → E2} {l : List (endSystem δ X.hB).Γ}
  (d : PtChoice hp 𝒜 𝔉 ray l)

/-- The coordinate of the disc at a puncture, for the structure `j(v)`. -/
theorem exists_chart_at (hp : p ∈ X.O) (x : (endSystem δ X.hB).Γ) : ∃ φ' : OpenPartialHomeomorph X.Srf.S ℂ, (X.Srf.withJ (X.strJ p.2)).IsHolChart φ' x.1 ∧ (φ'.symm : ℂ → X.Srf.S) = (X.𝓕.𝔅.chart x.1).symm := by
  have hol := chart_hol (𝔅 := X.𝓕.𝔅) x.1
  have hκ : ∀ᶠ z in 𝓝 x.1, X.Srf.j.J z = (X.strJ p.2).J z := by
    have h1 : ∀ᶠ z in 𝓝 x.1, ‖X.𝓕.𝔅.chart x.1 z‖ < 1 := by
      have h2 := ((X.𝓕.𝔅.chart x.1).continuousAt hol.1).norm
      rw [ContinuousAt, hol.2.1, norm_zero] at h2
      exact h2.eventually (gt_mem_nhds one_pos)
    filter_upwards [h1, (X.𝓕.𝔅.chart x.1).open_source.mem_nhds hol.1] with z hz hs
    have h3 := X.strJ_free (z₀ := x.1) (Or.inl x.2) (by rw [X.nodalPts_eq_empty]; exact notMem_empty _) hp hz.le
    rw [(X.𝓕.𝔅.chart x.1).left_inv hs] at h3
    exact h3.symm
  obtain ⟨φ', h1, h2, -⟩ := exists_restr_holChart (X := X.Srf) (κ₁ := X.Srf.j) (κ₂ := X.strJ p.2) (φ' := X.𝓕.𝔅.chart x.1) (x := x.1) hol hκ
  exact ⟨φ', h1, h2⟩

/-- **The slope at a puncture of the building at `p`** is `ε T`. -/
theorem PtChoice.slope_at (x : (endSystem δ X.hB).Γ) : (d.D₀ x).A = (X.endAt x).sgn * perOf X.B (X.endAt x).pt := by
  have hx := X.endAt_pt x
  obtain ⟨φ', h1, h2⟩ := exists_chart_at hp x
  have h3 := ((continuous_fst.tendsto _).comp (mapOf_lim p.1.2.2 (X.endAt x) 0))
  refine slope_of_tendsto (c' := (X.endAt x).cst (ZSp.par p.1.2.2)) (d.D₀ x).end_ h1 (h3.congr' ?_)
  obtain ⟨s₁, hs₁⟩ := (chart_hol (𝔅 := X.𝓕.𝔅) x.1).exists_polar_mem (X.hB.eventually_punct x.1)
  filter_upwards [eventually_ge_atTop s₁] with s h5
  have h6 : (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x.1) (s, 0) ∉ X.B.punct := (hs₁ (s, 0) h5).2.1
  have h7 : (X.Srf.withJ (X.strJ p.2)).polar φ' (s, 0) = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x.1) (s, 0) := congrFun h2 _
  rw [h7, comp_apply, hx, mapOf_eq_at hp h6]
  rfl

/-- **The slopes at `p` are those of the centre.** -/
theorem PtChoice.slope_eq (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) (x : (endSystem δ X.hB).Γ) : (d.D₀ x).A = (D₀ x).A :=
  (d.slope_at x).trans (slope_centre D₀ x).symm

/-- **The constants of the variables of `v` are the constants of the parameters of `v`.** -/
theorem PtChoice.const_eq {v : X.Sp 0} {w : X.𝓕.DefPar × Dom ((X.ptEnds p.2).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 d.h) (le_refl 2)} (hv : d.IsVar v w) : w.2.1 = X.constEquiv (ZSp.par v.1.2.2) := by
  funext x
  have hx := X.endAt_pt x
  set e := X.endAt x with he
  change w.2.1 x = endConst (ZSp.par v.1.2.2) e
  obtain ⟨φ', h1, h2⟩ := exists_chart_at hp x
  let y : ℝ → X.Srf.S := fun s => (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x.1) (s, 0)
  have hy : ∀ s, (X.Srf.withJ (X.strJ p.2)).polar φ' (s, 0) = y s := fun s => congrFun h2 _
  have ty : Tendsto y atTop (𝓝[≠] x.1) := (h1.tendsto_polar_ne 0).congr hy
  -- the limit point and the direction of the Reeb field
  let q₀ : Q := X.L.γ e.pt (angE e (ZSp.par p.1.2.2, 0))
  let G : (Fin X.N → ℝ) → (Fin X.N → ℝ) := fun v => (𝒜.A v (1, 0)).2
  have hG : Continuous G := continuous_snd.comp ((𝒜.smooth_A.continuous).clm_apply continuous_const)
  have hG0 : G (emC X.L q₀) = tanMap E (emC X.L) q₀ (H.reeb q₀) := congrArg Prod.snd (𝒜.A_one q₀)
  have hne : G (emC X.L q₀) ≠ 0 := fun h0 => by
    rw [hG0] at h0
    exact reeb_ne_zero H q₀ (𝒜.injective_tan q₀ (h0.trans (map_zero _).symm))
  obtain ⟨s₁, hs₁⟩ := (chart_hol (𝔅 := X.𝓕.𝔅) x.1).exists_polar_mem (X.hB.eventually_punct x.1)
  have hyp : ∀ᶠ s in atTop, y s ∉ X.B.punct := by
    filter_upwards [eventually_ge_atTop s₁] with s h5 using (hs₁ (s, 0) h5).2.1
  have hyo : ∀ᶠ s in atTop, y s ∉ (endSystem δ X.hB).pts := ty.eventually (EndSystem.eventually_ne_notMem (W := endSystem δ X.hB) x.1)
  -- the values of the map
  have tu : Tendsto (fun s => emC X.L (uAt hp (y s))) atTop (𝓝 (emC X.L q₀)) := by
    have k1 := (((crdN X.N).continuous.comp continuous_snd).tendsto _).comp (mapOf_lim p.1.2.2 e 0)
    refine Tendsto.congr' ?_ k1
    filter_upwards [hyp] with s h6
    have k2 := mapOf_eq_at hp h6
    simp only [comp_apply, Prod.snd_sub, sub_zero, hx]
    exact congrArg (fun z : ℝ × RN X.N => crdN X.N z.2) k2
  -- the values of the derivative
  have hL : HasDerivAt (fun t => X.L.emb (X.L.γ e.pt (angE e (ZSp.par p.1.2.2, t)))) ((crdN X.N).symm ((e.sgn * perOf X.B e.pt) • G (emC X.L q₀))) 0 := by
    have k1 := ((crdN X.N).symm : (Fin X.N → ℝ) →L[ℝ] RN X.N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_loop_end 𝒜 e (ZSp.par p.1.2.2) 0)
    rw [hG0]
    exact k1.congr_of_eventuallyEq (Eventually.of_forall fun t => ((crdN X.N).symm_apply_apply _).symm)
  have k1 := derMap_lim p.1.2.2 v.1.2.2 e 0 hL
  have k2 := (((cvT X.N).symm.continuous).tendsto _).comp k1
  have k3 : (cvT X.N).symm ((endConst (ZSp.par v.1.2.2) e).1, (endConst (ZSp.par v.1.2.2) e).2 • (crdN X.N).symm ((e.sgn * perOf X.B e.pt) • G (emC X.L q₀))) =
      ((endConst (ZSp.par v.1.2.2) e).1, ((endConst (ZSp.par v.1.2.2) e).2 * (e.sgn * perOf X.B e.pt)) • G (emC X.L q₀)) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, cvT_apply]
    exact Prod.ext rfl (((crdN X.N).symm.map_smul _ _).symm.trans (congrArg (crdN X.N).symm (smul_smul _ _ _)))
  rw [k3] at k2
  have k4 : Tendsto (fun s => fullEv 0 (isMatched_mapBundle 𝒜 d.h) (d.D₀.fields 𝒜 d.h) (le_refl 2) (y s) w.2) atTop (𝓝 ((endConst (ZSp.par v.1.2.2) e).1, ((endConst (ZSp.par v.1.2.2) e).2 * (e.sgn * perOf X.B e.pt)) • G (emC X.L q₀))) := by
    refine k2.congr' ?_
    filter_upwards [hyo] with s h6
    rw [comp_apply, hx]
    exact (cvT X.N).symm_apply_eq.2 (hv.2 _ h6)
  -- the values of the variables
  have k5 := ((tendsto_fullEv 𝒜 d.h d.D₀ (le_refl 2) 0 w.2 x).comp ty).add k4
  rw [zero_add] at k5
  have k6 : Tendsto (fun s => (((w.2.1 x).1, ((w.2.1 x).2 * (d.D₀ x).A) • G (emC X.L (uAt hp (y s)))) : ℝ × (Fin X.N → ℝ))) atTop (𝓝 ((endConst (ZSp.par v.1.2.2) e).1, ((endConst (ZSp.par v.1.2.2) e).2 * (e.sgn * perOf X.B e.pt)) • G (emC X.L q₀))) := by
    refine k5.congr fun s => ?_
    exact (sub_add_cancel _ _).trans (constSec_eq 𝒜 ((w.2.1 x).1, (w.2.1 x).2 * (d.D₀ x).A) (y s))
  have k7 : Tendsto (fun s => (((w.2.1 x).1, ((w.2.1 x).2 * (d.D₀ x).A) • G (emC X.L (uAt hp (y s)))) : ℝ × (Fin X.N → ℝ))) atTop (𝓝 ((w.2.1 x).1, ((w.2.1 x).2 * (d.D₀ x).A) • G (emC X.L q₀))) :=
    tendsto_const_nhds.prodMk_nhds (((hG.tendsto _).comp tu).const_smul _)
  have k8 := tendsto_nhds_unique k7 k6
  have k9 := smul_left_injective ℝ hne (congrArg Prod.snd k8)
  have hA : e.sgn * perOf X.B e.pt ≠ 0 := mul_ne_zero (fun h0 => by have := e.sgn_mul_self; rw [h0, zero_mul] at this; exact zero_ne_one this) (perOf_pos _).ne'
  refine Prod.ext (Prod.ext_iff.1 k8).1 (mul_right_cancel₀ hA ?_)
  have k10 : (d.D₀ x).A = e.sgn * perOf X.B e.pt := d.slope_at x
  rw [← k10] at k9 ⊢
  exact k9

end ChartData

/-! ## 3. The constants of `Λ_p` -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet}

namespace CentreSetup

variable (S : CentreSetup a 𝔉 bp hx) {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O}

/-- The parameters of the map of the point `p` are those of `p`. -/
theorem par_pt (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : ZSp.par (S.pt p).1.2.2 = SecSp.par (kerIncl S.T.i.X S.𝒜 S.h 0 p.1.2.2) := by
  rw [pt, SecCoord.fwd_inclK]; exact S.C.M.par_fwd _

/-- The parameters of the derivative of the parametrization. -/
theorem par_dpt {z : S.Src 1} (hzW : S.Src.toBase 1 z ∈ S.M.W) (q : S.Src 0) : ZSp.par (S.dpt z q).1.2.2 = SecSp.par (kerIncl S.T.i.X S.𝒜 S.h 0 q.1.2.2) := by
  let R : S.T.i.X.Sp 0 →L[ℝ] (ZSp δ S.T.i.X.hB S.T.i.X.N) 0 := (ContinuousLinearMap.snd ℝ (FloorNode S.T.i.X.B → ℂ) ((ZSp δ S.T.i.X.hB S.T.i.X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin S.T.i.X.B.top → ℝ) ((FloorNode S.T.i.X.B → ℂ) × (ZSp δ S.T.i.X.hB S.T.i.X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ S.T.i.X.𝓕.DefPar)
  let P : S.T.i.X.Sp 0 →L[ℝ] NPar S.T.i.X.B := (parZ S.T.i.X.hB S.T.i.X.N) ∘L R
  let K : S.Src 0 →L[ℝ] NPar S.T.i.X.B := (SecSp.parL S.𝒜 S.h) ∘L (kerIncl S.T.i.X S.𝒜 S.h 0) ∘L (ContinuousLinearMap.snd ℝ _ _) ∘L (ContinuousLinearMap.snd ℝ _ _) ∘L (ContinuousLinearMap.fst ℝ _ _)
  have hd : Dense (range (S.Src.toBase 1)) := (S.Src.dense_smooth 0).mono fun q hq => by
    obtain ⟨q₁, h1⟩ := (S.Src.toScScale.mem_smooth_iff.1 hq) 1
    exact ⟨q₁, h1⟩
  have key : (fun q => P (S.dpt z q)) = fun q => K q := Continuous.ext_on hd (P.continuous.comp (S.dpt z).continuous) K.continuous fun q hq => by
    obtain ⟨q₁, rfl⟩ := hq
    have h1 := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (S.hasDerivAt_line hzW q₁)
    have h2 : HasDerivAt (fun t : ℝ => K (S.Src.toBase 1 z) + t • K (S.Src.toBase 1 q₁)) (K (S.Src.toBase 1 q₁)) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (K (S.Src.toBase 1 q₁))).const_add (K (S.Src.toBase 1 z))
    refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    exact (S.par_pt _).trans ((map_add K _ _).trans (congrArg (_ + ·) (map_smul K _ _)))
  exact congrFun key q

/-- **The constants of `Λ_p q`** are the constants of `q`, as at the centre. -/
theorem const_of_isDerPt {z : S.Src 1} (hz : S.Src.toBase 1 z = p) (hzW : p ∈ S.M.W) (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} (hΛ : IsDerPt d Λ) (q : S.Src 0) :
    (d.c.incl (Λ q : d.X₁)).2.1 = S.T.i.X.constEquiv (SecSp.par (kerIncl S.T.i.X S.𝒜 S.h 0 q.1.2.2)) :=
  (d.const_eq (S.isVar_of_isDerPt hz hzW d hΛ q)).trans (congrArg S.T.i.X.constEquiv (S.par_dpt (by rw [hz]; exact hzW) q))

end CentreSetup

end SFT
