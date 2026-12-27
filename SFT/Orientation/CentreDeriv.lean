import SFT.Orientation.CentreOr
import SFT.Orientation.FloorCoord
import SFT.Perturbation.ProductPositionCylVarField

/-!
# The derivative of the parametrization of a chart by sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Section 16.4.

`X` is a chart whose building has one floor and no nodes, `F (n, ξ, v)` the parametrization of `X` by the parameters `n` of the limits at the punctures, the sections `ξ` and the variations `v` of the domain. Here the derivative of `F` at the centre is computed: it is `(n, X_n + ξ, v)`,
`X_n` the field of the parameters. This field has at the punctures the constants of the operator of the floor. So the derivative of `F` and the isomorphism `Λ` of `CentreOp` have the same values up to a section `R (n)` which decays and depends only on `n`.

* `SecCoord.fwd_inclK`: the parametrization without pairs;
* **`ChartParam.Dg_centre`**: the derivative of the parametrization;
* `ParField.exists_dfld_sub`: `X_n` and the field of the constants differ by a section;
* `slope_eq`: the slope of `a` at a puncture does not depend on the coordinate;
* **`ChartParam.exists_paramSec`**, `CentreSetup.exists_paramSec`: the values of the derivative of the parametrization.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

local notation "β₀" => Real.smoothTransition

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 1. The parametrization without pairs -/

section Fwd

variable {X : ChartData δ} [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

theorem _root_.SFT.Filler.SecCoord.fwd_inclK [IsEmpty (Fin X.B.top)] (C : SecCoord X 𝒜 h) (p : (KSrc X 𝒜 h) 0) :
    C.fwd (inclK p) = ((p.1.1, p.1.2.1, C.M.fwd (kerIncl X 𝒜 h 0 p.1.2.2)), p.2) := by
  have h1 : p.1.1 = 0 := Subsingleton.elim _ _
  have h2 : p.1.2.1 = 0 := Subsingleton.elim _ _
  refine Prod.ext ?_ rfl
  change tau X.hβ X.𝓕.𝔅 X.L X.hB (p.1.1, p.1.2.1, C.M.fwd (C.T.coS X.hβ p.1.1 p.1.2.1 (kerIncl X 𝒜 h 0 p.1.2.2))) = (p.1.1, p.1.2.1, C.M.fwd (kerIncl X 𝒜 h 0 p.1.2.2))
  rw [h1, h2, C.T.coS_zero]
  exact tau_zero (fun _ => rfl) rfl

end Fwd

/-! ## 2. The slope at a puncture -/

section Slope

variable {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q}

/-- **The slope of `a` at a puncture does not depend on the coordinate.** -/
theorem slope_eq {x : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} {A A' c c' : ℝ} {q q' : ℝ → Q} (h1 : CylEndAt W J.Jtilde a u x φ A c q) (h2 : CylEndAt W J.Jtilde a u x φ' A' c' q') : A = A' := by
  -- `a + A / (2π) log |φ|` is bounded near `x`
  have near : ∀ {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}, CylEndAt W J.Jtilde a u x φ A c q → ∀ᶠ y in 𝓝[≠] x, |a y - (A * (-Real.log ‖φ y‖ / (2 * Real.pi)) + c)| < 1 := fun {φ A c q} h1 => by
    have e1 := tendsto_of_end le_rfl (W.w_pos 0 x) (h1.a_cls 2 0)
    obtain ⟨t, ht, e2⟩ := (e1.eventually (ball_mem_nhds (0 : ℝ) one_pos)).exists_mem
    obtain ⟨t', ht', e3⟩ := mem_comap.1 ht
    obtain ⟨s, hs⟩ := mem_atTop_sets.1 ht'
    obtain ⟨s', hs'⟩ := h1.hol.exists_polar_nhds (univ_mem (f := 𝓝 x))
    refine h1.hol.eventually_of_polar_ge (s := max s s') fun p hp => ?_
    have e4 := e2 p (e3 (hs p.1 ((le_max_left _ _).trans hp)))
    rw [dist_zero_right, Real.norm_eq_abs] at e4
    have e5 : φ (X.polar φ p) = expPolar p := φ.right_inv (hs' p ((le_max_right _ _).trans hp)).1
    rw [e5, General.norm_expPolar', Real.log_exp]
    have e6 : -(-2 * Real.pi * p.1) / (2 * Real.pi) = p.1 := by field_simp
    rwa [e6]
  -- the logarithms differ by a bounded function
  have hlog : ∃ K : ℝ, ∀ᶠ y in 𝓝[≠] x, |Real.log ‖φ y‖ - Real.log ‖φ' y‖| ≤ K := by
    obtain ⟨g1, g2, g3⟩ := h1.hol.analytic_change h2.hol
    set ψ : ℂ → ℂ := fun w => φ (φ'.symm w) with hψ
    have g4 : Tendsto (fun w => ‖w⁻¹ * ψ w‖) (𝓝[≠] 0) (𝓝 ‖deriv ψ 0‖) := by
      have := (hasDerivAt_iff_tendsto_slope_zero.1 g1.differentiableAt.hasDerivAt).norm
      refine this.congr fun w => ?_
      rw [zero_add, show ψ 0 = 0 from g2, sub_zero, smul_eq_mul]
    have g5 : Tendsto (fun w => Real.log ‖w⁻¹ * ψ w‖) (𝓝[≠] 0) (𝓝 (Real.log ‖deriv ψ 0‖)) := g4.log (norm_ne_zero_iff.2 g3)
    have t1 : Tendsto φ' (𝓝[≠] x) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (φ'.continuousAt h2.hol.1).tendsto
        rw [h2.hol.2.1] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ'.open_source.mem_nhds h2.hol.1)] with y hy hs h0
        exact hy (φ'.injOn hs h2.hol.1 (h0.trans h2.hol.2.1.symm))
    refine ⟨|Real.log ‖deriv ψ 0‖| + 1, ?_⟩
    have g6 := ((g5.comp t1).abs).eventually (gt_mem_nhds (lt_add_one |Real.log ‖deriv ψ 0‖|))
    filter_upwards [g6, t1.eventually self_mem_nhdsWithin, self_mem_nhdsWithin, nhdsWithin_le_nhds (φ'.open_source.mem_nhds h2.hol.1), nhdsWithin_le_nhds (φ.open_source.mem_nhds h1.hol.1)] with y k1 k2 k3 k4 k5
    have k6 : φ y ≠ 0 := fun h0 => k3 (φ.injOn k5 h1.hol.1 (h0.trans h1.hol.2.1.symm))
    have k7 : ψ (φ' y) = φ y := by rw [hψ]; change φ (φ'.symm (φ' y)) = _; rw [φ'.left_inv k4]
    rw [comp_apply, k7, norm_mul, norm_inv, Real.log_mul (inv_ne_zero (norm_ne_zero_iff.2 k2)) (norm_ne_zero_iff.2 k6), Real.log_inv] at k1
    rw [show Real.log ‖φ y‖ - Real.log ‖φ' y‖ = -Real.log ‖φ' y‖ + Real.log ‖φ y‖ by ring]
    exact k1.le
  obtain ⟨K, hK⟩ := hlog
  by_contra hne
  have hpos : 0 < |A - A'| := abs_pos.2 (sub_ne_zero.2 hne)
  -- but `log |φ|` is not bounded
  let R := (2 + |c| + |c'| + |A'| * (K / (2 * Real.pi))) / |A - A'|
  obtain ⟨s, hs⟩ := h1.hol.exists_polar_mem ((near h1).and ((near h2).and hK))
  obtain ⟨-, m1, m2, m3⟩ := hs (max s (R + 1), 0) (le_max_left _ _)
  have m4 : φ (X.polar φ (max s (R + 1), 0)) = expPolar (max s (R + 1), 0) := φ.right_inv (hs (max s (R + 1), 0) (le_max_left _ _)).1
  set y := X.polar φ (max s (R + 1), 0) with hy
  set T := max s (R + 1) with hT
  have m5 : -Real.log ‖φ y‖ / (2 * Real.pi) = T := by rw [m4, General.norm_expPolar', Real.log_exp]; field_simp
  rw [m5] at m1
  set T' := -Real.log ‖φ' y‖ / (2 * Real.pi) with hT'
  have m6 : |T - T'| ≤ K / (2 * Real.pi) := by
    rw [← m5, hT', ← sub_div, abs_div, abs_of_pos Real.two_pi_pos]
    refine div_le_div_of_nonneg_right ?_ Real.two_pi_pos.le
    rw [show -Real.log ‖φ y‖ - -Real.log ‖φ' y‖ = -(Real.log ‖φ y‖ - Real.log ‖φ' y‖) by ring, abs_neg]; exact m3
  have m7 : |(A - A') * T| ≤ 2 + |c| + |c'| + |A'| * (K / (2 * Real.pi)) := by
    have e : (A - A') * T = (a y - (A' * T' + c')) - (a y - (A * T + c)) + c' - c - A' * (T - T') := by ring
    have e1 := mul_le_mul_of_nonneg_left m6 (abs_nonneg A')
    rw [← abs_mul] at e1
    rw [e]
    have b1 := abs_sub ((a y - (A' * T' + c')) - (a y - (A * T + c)) + c' - c) (A' * (T - T'))
    have b2 := abs_sub ((a y - (A' * T' + c')) - (a y - (A * T + c)) + c') c
    have b3 := abs_add_le ((a y - (A' * T' + c')) - (a y - (A * T + c))) c'
    have b4 := abs_sub (a y - (A' * T' + c')) (a y - (A * T + c))
    linarith
  have m8 : R + 1 ≤ T := le_max_right _ _
  have m9 : |A - A'| * T ≤ |(A - A') * T| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self T) hpos.le
  have m10 : |A - A'| * R = 2 + |c| + |c'| + |A'| * (K / (2 * Real.pi)) := mul_div_cancel₀ _ hpos.ne'
  nlinarith [mul_le_mul_of_nonneg_left m8 hpos.le]

end Slope

/-! ## 3. The field of the parameters -/

section Field

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} [Fintype (FreePunct B)]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S} {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F}
  {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} (D : ParField 𝔅 S v₀) (𝒜 : Ambient J (emC L))

theorem _root_.SFT.Filler.ParField.contMDiffAt_fld (hs : ∀ y ∉ (endSystem δ hB).pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ B.u y) (m₀ : NPar B) {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) :
    ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × (Fin N → ℝ)) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => D.fld 𝒜 q.1 q.2) (m₀, y) := by
  have hyp : y ∉ B.punct := fun h1 => hy ((mem_pts_iff hB).2 (Or.inl h1))
  have h1 := contMDiffAt_stdMap (𝔅 := 𝔅) (L := L) hB (q := (m₀, y)) hyp
  have h2 : ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN N) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L (ZSp.par v₀) q.2) (m₀, y) :=
    ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2) (f := fun q : NPar B × (NodedSurface.sigma Y).S => (ZSp.par v₀, q.2)) (m₀, y)
      (contMDiffAt_stdMap (𝔅 := 𝔅) (L := L) hB (q := (ZSp.par v₀, y)) hyp) (contMDiffAt_const.prodMk contMDiffAt_snd)
  have h3 := D.std_D.smooth (m₀, y) hyp
  have h4 : ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, Fin N → ℝ) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => emC L (B.u q.2)) (m₀, y) :=
    ContMDiffAt.comp (g := fun y => emC L (B.u y)) (f := fun q : NPar B × (NodedSurface.sigma Y).S => q.2) (m₀, y) (smooth_emb 𝒜 (hs y hy)) contMDiffAt_snd
  have h5 : ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => (stdMap 𝔅 L q.1 q.2).1 - (stdMap 𝔅 L (ZSp.par v₀) q.2).1) (m₀, y) :=
    (contDiff_fst.contMDiff.contMDiffAt.comp (m₀, y) h1).sub (contDiff_fst.contMDiff.contMDiffAt.comp (m₀, y) h2)
  exact h5.prodMk_space ((D.contDiff_lam 𝒜).contMDiff.contMDiffAt.comp (m₀, y) (h4.prodMk_space h3))

/-- The field of the parameters is smooth. -/
theorem _root_.SFT.Filler.ParField.smooth_dfld (hs : ∀ y ∉ (endSystem δ hB).pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ B.u y) (m : NPar B) {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) ∞ (fun y => D.dfld 𝒜 y m) y :=
  contMDiffAt_fderiv_param (F := fun q : NPar B × (NodedSurface.sigma Y).S => D.fld 𝒜 q.1 q.2) (D.contMDiffAt_fld 𝒜 hs _ hy) m

/-- The charts are differentiable along the limit loops. -/
theorem _root_.SFT.Filler.ParField.hasMFDerivAt_chart (e : PEnd B) {q : Q} (hq : q ∈ D.K e) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) (κ e.pt) q (chartD (F := F) E (κ e.pt) q) := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (κ e.pt) q
  · exact hd.hasMFDerivAt
  · refine absurd ?_ hd
    have h0 : ∀ z : F, z = 0 := fun z => by
      obtain ⟨v, -, hv⟩ := D.link_K e q hq z
      rw [← hv, chartD, mfderiv_zero_of_not_mdifferentiableAt hd]; rfl
    rw [show (κ e.pt : Q → F) = fun _ => 0 from funext fun q => h0 _]
    exact mdifferentiableAt_const

/-- **The limit of the field at a puncture.** -/
theorem _root_.SFT.Filler.ParField.end_dfld (h₀ : IsCenter 𝔅 L v₀) (hu : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) {x : (NodedSurface.sigma Y).S} (e : PEnd B) (hx : x = e.pt) (Dx : PunctData (endSystem δ hB) J B.a B.u x) (hD : Dx.φ = 𝔅.chart x) (m : NPar B)
    (hxp : x ∈ (endSystem δ hB).Γ) (k i : ℕ) :
    P1WiEnd k ((endSystem δ hB).w i x) fun p => D.dfld 𝒜 ((NodedSurface.sigma Y).polar Dx.φ p) m - ((endConst m e).1, (endConst m e).2 • deriv (fun t => emC L (Dx.q t)) p.2) := by
  classical
  have h1 := Dx.end_
  -- the limit loop
  have hq : ∀ t, Dx.q t = L.γ e.pt (angE e (ZSp.par v₀, t)) := fun t => 𝒜.emb.injective (loop_eq h₀ 𝒜 e hx Dx hD t)
  have hK : ∀ t, Dx.q t ∈ D.K e := fun t => by rw [hq]; exact D.K_loop e _
  have hκ : ∀ t, HasDerivAt (fun t => κ e.pt (Dx.q t)) (chartD (F := F) E (κ e.pt) (Dx.q t) (velo E Dx.q t)) t := fun t => by
    have h2 := (D.hasMFDerivAt_chart e (hK t)).comp t ((h1.smooth t).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasFDerivAt (fun t => κ e.pt (Dx.q t)) ((chartD (F := F) E (κ e.pt) (Dx.q t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) Dx.q t : ℝ →L[ℝ] E)) t := h2.hasFDerivAt
    exact h3.hasDerivAt
  have hf : (fun t => κ e.pt (L.γ e.pt (angE e (ZSp.par v₀, t)))) = fun t => κ e.pt (Dx.q t) := funext fun t => by rw [hq]
  -- the variation of the loop in the chart
  let w : ℝ → F := fun t => (endConst m e).2 • deriv (fun t => κ e.pt (Dx.q t)) t
  have hw : ContDiff ℝ ∞ w := by
    have h2 : w = fun t => fderiv ℝ (loopDiff L κ (ZSp.par v₀) e) (ZSp.par v₀, t) (m, 0) := funext fun t => by
      have h3 := D.hasDerivAt_loopDiff e m t
      rw [hf] at h3
      refine h3.unique ?_
      have h4 : HasDerivAt (fun τ : ℝ => (ZSp.par v₀ + τ • m, t)) (m, 0) 0 := by
        have h5 : HasDerivAt (fun τ : ℝ => ZSp.par v₀ + τ • m) m 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const m).const_add (ZSp.par v₀)
        exact h5.prodMk (hasDerivAt_const _ _)
      exact (((D.contDiff_loopDiff e).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) h4 (by rw [zero_smul, add_zero])
    rw [h2]
    exact (((D.contDiff_loopDiff e).fderiv_right (m := ∞) (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hwp : ∀ t, w (t + 1) = w t := fun t => by
    change _ • _ = _ • _
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => (endConst m e).2 • deriv f t) (funext fun t => by rw [h1.per])
  have hl := h1.smooth_loop 𝒜
  have h2 := (h1.asy_emb 𝒜 (hu.eventually x).2).prodMk (Asy.refl (fun m => ((endSystem δ hB).w_pos m x).le) (bddEnd_loop hw hwp))
  have h3 := h2.comp_loop (w := fun t => (emC L (Dx.q t), w t)) (hl.prodMk hw) (fun t => by have := h1.per_loop (Φ := emC L) t; rw [this, hwp])
    (G := fun p : (Fin N → ℝ) × F => ((endConst m e).1, 𝒜.pr p.1 (D.link e p.1 p.2)))
    (contDiff_const.prodMk ((𝒜.smooth_pr.comp contDiff_fst).clm_apply (((D.smooth_link e).comp contDiff_fst).clm_apply contDiff_snd)))
  obtain ⟨s, hs⟩ := h1.hol.exists_polar_mem (hB.eventually_punct x)
  refine (h3.cls k i).congr (s₁ := max s 1) fun p hp => ?_
  have e1 := (hs p ((le_max_left _ _).trans hp)).2.1
  have p1 : 1 ≤ p.1 := (le_max_right _ _).trans hp
  subst hx
  rw [hD] at e1 ⊢
  rw [D.dfld_polar 𝒜 e (by linarith) m e1, hf, D.lam_single', show β₀ p.1 = 1 from Real.smoothTransition.one_of_one_le p1, one_smul]
  refine congrArg (_ - ·) (Prod.ext rfl ?_)
  change 𝒜.pr (emC L (Dx.q p.2)) (D.link e (emC L (Dx.q p.2)) ((endConst m e).2 • deriv (fun t => κ e.pt (Dx.q t)) p.2)) = (endConst m e).2 • deriv (fun t => emC L (Dx.q t)) p.2
  rw [(hκ p.2).deriv, map_smul, map_smul, D.link_chartD e _ (hK p.2), 𝒜.pr_tan, h1.deriv_loop 𝒜]

end Field

/-! ## 4. The field of the parameters and the constants of the floor -/

section Compare

variable {X : ChartData δ} [IsEmpty (FloorNode X.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma X.Y).S} {κ : (NodedSurface.sigma X.Y).S → OpenPartialHomeomorph Q F}
  {S : SectionChart E (endSystem δ X.hB) P (emC X.L) X.B.u κ} (D : ParField X.𝓕.𝔅 S X.v₀)

theorem endSystem_D_eq_empty : (endSystem δ X.hB).D = ∅ := eq_empty_iff_forall_notMem.2 fun p hp => isEmptyElim (⟨p, hp⟩ : FloorNode X.B)

/-- **The field of the parameters `n` and the field of the constants `c (n)` differ by a section `ν (n)`**, which is linear in `n`. -/
theorem _root_.SFT.Filler.ParField.exists_dfld_sub (hl : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) :
    ∃ ν : NPar X.B →L[ℝ] (SecX X 𝒜 h) 0, ∀ n, ∀ y ∉ (endSystem δ X.hB).pts, D.dfld 𝒜 y n = sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (ν n) + (D₀.fields 𝒜 h).X (X.constEquiv n) y := by
  have hN : (endSystem δ X.hB).D = ∅ := endSystem_D_eq_empty
  choose D₁ hD₁ using fun x : (endSystem δ X.hB).Γ => exists_punctData_chart (hB := X.hB) X.𝓕.𝔅 hl x.2
  have hlim : ∀ n, HasLimits 𝒜 D₁ (X.constEquiv n) fun y => D.dfld 𝒜 y n := fun n =>
    { smooth := fun y hy => D.smooth_dfld 𝒜 (fun y hy => (h.smooth y hy).2) n hy
      proj := fun y hy => by
        obtain ⟨v, hv⟩ := D.dfld_tan 𝒜 (fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))) n
        have e : D.dfld 𝒜 y n = ((D.dfld 𝒜 y n).1, tanMap E (emC X.L) (X.B.u y) v) := Prod.ext rfl hv
        rw [e]; exact 𝒜.aP_tv _ _
      punct := fun x k i => D.end_dfld 𝒜 X.h₀ h (X.endAt x) (X.endAt_pt x).symm (D₁ x) (hD₁ x) n x.2 k i
      node := fun x hx hΓ => hx.elim (fun h1 => absurd h1 hΓ) fun ⟨p, hp, _⟩ => by rw [hN] at hp; exact hp.elim
      pair := fun x y hxy => by rw [hN] at hxy; exact hxy.elim }
  have hc : ∀ c, coordC D₁ D₀ c = c := fun c => funext fun x => by
    rw [coordC_apply, slope_eq (D₁ x).end_ (D₀ x).end_, mul_inv_cancel₀ (slope_ne_zero_of_orbit ho D₀ x), one_mul]
  have key : ∀ n, ∃ q : Dom ((endSystem δ X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 h) (le_refl 2), q.1 = X.constEquiv n ∧ Reps 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) q fun y => D.dfld 𝒜 y n := fun n => by
    obtain ⟨q, h1, h2⟩ := exists_reps_map 𝒜 h D₁ (hlim n) (le_refl 2) 0
    refine ⟨coordE 𝒜 h ho D₁ D₀ (le_refl 2) 0 q, ?_, reps_coordE 𝒜 h ho D₁ D₀ (le_refl 2) 0 h2⟩
    change coordC D₁ D₀ q.1 = _
    rw [hc, h1]
  choose q hq1 hq2 using key
  have uni : ∀ {p p' : Dom ((endSystem δ X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 h) (le_refl 2)},
      (∀ y ∉ (endSystem δ X.hB).pts, fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y p = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y p') → p = p' := fun {p p'} e =>
    sub_eq_zero.1 (fullEv_injective (D₀ := D₀) ho fun y hy => by rw [map_sub, e y hy, sub_self])
  let ν₀ : NPar X.B →ₗ[ℝ] (SecX X 𝒜 h) 0 :=
    { toFun := fun n => (q n).2
      map_add' := fun n n' => congrArg Prod.snd (uni (p := q (n + n')) (p' := q n + q n') fun y hy => by
        rw [map_add, hq2 _ y hy, hq2 _ y hy, hq2 _ y hy]; exact map_add _ _ _)
      map_smul' := fun r n => congrArg Prod.snd (uni (p := q (r • n)) (p' := r • q n) fun y hy => by
        rw [map_smul, hq2 _ y hy, hq2 _ y hy]; exact map_smul _ _ _) }
  refine ⟨LinearMap.toContinuousLinearMap ν₀, fun n y hy => ?_⟩
  have h1 := hq2 n y hy
  rw [fullEv_apply, hq1] at h1
  exact h1.symm

end Compare

/-! ## 5. The derivative of the parametrization -/

section Dg

variable {X : ChartData δ} [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-- `(n, ξ, v) ↦ (T (n, ξ), v)`, `T` the derivative of the coordinates by sections. -/
def _root_.SFT.Filler.SecCoord.tanK (C : SecCoord X 𝒜 h) : (KSrc X 𝒜 h) 0 →L[ℝ] X.Sp 0 :=
  let k : (KSrc X 𝒜 h) 0 →L[ℝ] (kerSp X 𝒜 h) 0 := (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L (.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  let r : (KSrc X 𝒜 h) 0 →L[ℝ] (Fin X.B.top → ℝ) := (ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  let a : (KSrc X 𝒜 h) 0 →L[ℝ] (FloorNode X.B → ℂ) := (ContinuousLinearMap.fst ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L (.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  (r.prod (a.prod (C.M.tan ∘L kerIncl X 𝒜 h 0 ∘L k))).prod (ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar)

theorem _root_.SFT.Filler.SecCoord.tanK_apply (C : SecCoord X 𝒜 h) (p : (KSrc X 𝒜 h) 0) : C.tanK p = ((p.1.1, p.1.2.1, C.M.tan (kerIncl X 𝒜 h 0 p.1.2.2)), p.2) := rfl

/-- **The derivative of the parametrization at the centre**, on the level `1`. -/
theorem _root_.SFT.Filler.SecCoord.hasFDerivAt_fwd_inclK (C : SecCoord X 𝒜 h) {c : (KSrc X 𝒜 h) 1} (hc : (KSrc X 𝒜 h).toBase 1 c = kcen X 𝒜 h) :
    HasFDerivAt ((fun p => C.fwd (inclK p)) ∘ (KSrc X 𝒜 h).toBase 1) (C.tanK.comp ((KSrc X 𝒜 h).toBase 1)) c := by
  -- the centre on the level `1`
  have h1 : kerIncl X 𝒜 h 1 c.1.2.2 = SecSp.cen₁ 𝒜 h X.v₀ := by
    refine (SecSp 𝒜 h).toBase_injective 1 ?_
    rw [SecSp.toBase_cen₁, (kerIncl X 𝒜 h).toBase_comm]
    have h2 : (kerSp X 𝒜 h).toBase 1 c.1.2.2 = (kcen X 𝒜 h).1.2.2 := congrArg (fun q : (KSrc X 𝒜 h) 0 => q.1.2.2) hc
    rw [h2]
    exact congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kcen C)
  let k : (KSrc X 𝒜 h) 1 →L[ℝ] (kerSp X 𝒜 h) 1 := (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 1)) ∘L (.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 1)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  let r : (KSrc X 𝒜 h) 1 →L[ℝ] (Fin X.B.top → ℝ) := (ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 1)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  let a : (KSrc X 𝒜 h) 1 →L[ℝ] (FloorNode X.B → ℂ) := (ContinuousLinearMap.fst ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 1)) ∘L (.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 1)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  have h3 : HasFDerivAt (fun p => C.M.fwd ((SecSp 𝒜 h).toBase 1 (kerIncl X 𝒜 h 1 (k p)))) ((C.M.tan.comp ((SecSp 𝒜 h).toBase 1)).comp ((kerIncl X 𝒜 h 1).comp k)) c := by
    have h4 : HasFDerivAt (C.M.fwd ∘ (SecSp 𝒜 h).toBase 1) (C.M.tan.comp ((SecSp 𝒜 h).toBase 1)) ((kerIncl X 𝒜 h 1).comp k c) := by
      rw [show (kerIncl X 𝒜 h 1).comp k c = SecSp.cen₁ 𝒜 h X.v₀ from h1]; exact C.M.hasFDerivAt_fwd
    exact h4.comp c ((kerIncl X 𝒜 h 1).comp k).hasFDerivAt
  have h5 := (r.hasFDerivAt.prodMk (a.hasFDerivAt.prodMk h3)).prodMk ((ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar : (KSrc X 𝒜 h) 1 →L[ℝ] X.𝓕.DefPar).hasFDerivAt (x := c))
  have e1 : ((fun p => C.fwd (inclK p)) ∘ (KSrc X 𝒜 h).toBase 1) = fun p : (KSrc X 𝒜 h) 1 => (((r p, a p, C.M.fwd ((SecSp 𝒜 h).toBase 1 (kerIncl X 𝒜 h 1 (k p)))), p.2) : X.Sp 0) := funext fun p => by
    rw [comp_apply, C.fwd_inclK, (kerIncl X 𝒜 h).toBase_comm]; rfl
  rw [e1]
  refine h5.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  change ((r p, a p, C.M.tan ((SecSp 𝒜 h).toBase 1 (kerIncl X 𝒜 h 1 (k p)))), p.2) = C.tanK ((KSrc X 𝒜 h).toBase 1 p)
  rw [C.tanK_apply, (kerIncl X 𝒜 h).toBase_comm]; rfl

end Dg

section Chart

variable [HasProperEmbedding E Q] {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x y : a.S.A.Obj} {T : ChartTriv a x} [IsEmpty (Fin T.i.X.B.top)] [IsEmpty (FloorNode T.i.X.B)] [IsEmpty (IfacePair T.i.X.B)] {𝒜 : Ambient J (emC T.i.X.L)}
  {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {hy : y ∈ T.V} {hys : y ∈ a.S.A.X.PObj.smoothSet}
  (M : ChartParam (T.centrePt hy hys) (KSrc T.i.X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad T.i.X 𝒜 h)) (hg : M.g = fun p => C.fwd (inclK p)) (hc : (KSrc T.i.X 𝒜 h).toBase 1 M.cen = kcen T.i.X 𝒜 h)

include hg hc in
/-- **The derivative of the parametrization at the centre** is `(n, ξ, v) ↦ (T (n, ξ), v)`. -/
theorem ChartParam.Dg_centre : M.Dg = C.tanK := by
  have h1 := C.hasFDerivAt_fwd_inclK hc
  rw [← hg] at h1
  exact M.smooth_g.isSc1.scDeriv_eq_of_hasFDerivWithinAt M.cen_mem (M.relOpen.isScDomain.uniqueDiffWithinAt 1 _ M.cen_mem) h1.hasFDerivWithinAt

include hg hc in
/-- **The values of the derivative of the parametrization**: for `Λ (q) = (v, (c, ξ))` they are the values of `(c, ξ + ν (c))`, `ν` a linear map which does not depend on `q`. -/
theorem ChartParam.exists_paramSec [Fintype (endSystem δ T.i.X.hB).Γ] (hl : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (ho : HasOrbitEnds (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u) (D₀ : PunctChoice (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u) :
    ∃ ν : ((endSystem δ T.i.X.hB).Γ → ℝ × ℝ) →L[ℝ] (SecX T.i.X 𝒜 h) 0, ∀ q : (KSrc T.i.X 𝒜 h) 0, ∃ w : (ZSp δ T.i.X.hB T.i.X.N) 0, M.Dg q = ((q.1.1, q.1.2.1, w), (T.i.X.lamOp 𝒜 h q).1) ∧
      T.i.X.constEquiv (ZSp.par w) = (T.i.X.lamOp 𝒜 h q).2.1 ∧
      ∀ y ∉ (endSystem δ T.i.X.hB).pts, derMap T.i.X.𝓕.𝔅 T.i.X.L T.i.X.v₀ y w = cvT T.i.X.N (fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y ((T.i.X.lamOp 𝒜 h q).2.1, (T.i.X.lamOp 𝒜 h q).2.2 + ν (T.i.X.lamOp 𝒜 h q).2.1)) := by
  obtain ⟨ν, hν⟩ := C.D.exists_dfld_sub (𝒜 := 𝒜) (h := h) hl ho D₀
  refine ⟨ν ∘L T.i.X.constEquiv.symm.toLinearMap.toContinuousLinearMap, fun q => ⟨C.M.tan (kerIncl T.i.X 𝒜 h 0 q.1.2.2), ?_, ?_, fun y hy => ?_⟩⟩
  · rw [M.Dg_centre hg hc]; rfl
  · rw [(C.M.scDeriv_spec T.i.X.h₀ _).1, lamOp_apply]
  · rw [(C.M.scDeriv_spec T.i.X.h₀ _).2 y fun h1 => hy ((mem_pts_iff T.i.X.hB).2 (Or.inl h1)), hν _ y hy, lamOp_apply, fullEv_apply]
    have e : (ν ∘L T.i.X.constEquiv.symm.toLinearMap.toContinuousLinearMap) (T.i.X.constEquiv (SecSp.par (kerIncl T.i.X 𝒜 h 0 q.1.2.2))) = ν (SecSp.par (kerIncl T.i.X 𝒜 h 0 q.1.2.2)) := congrArg ν (T.i.X.constEquiv.symm_apply_apply _)
    simp only [e]
    rw [map_add (sev (isMatched_mapBundle 𝒜 h) _ 0 y), SecSp.val]
    refine congrArg (cvT T.i.X.N) ?_
    abel

end Chart

attribute [local instance] finEnds in
/-- The values of the derivative of the parametrization, for the data by which the orientation is defined. -/
theorem CentreSetup.exists_paramSec [HasProperEmbedding E Q] {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
    {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx) :
    ∃ ν : ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) →L[ℝ] (SecX S.T.i.X S.𝒜 S.h) 0, ∀ q : (KSrc S.T.i.X S.𝒜 S.h) 0, ∃ w : (ZSp δ S.T.i.X.hB S.T.i.X.N) 0, S.M.Dg q = ((q.1.1, q.1.2.1, w), (S.T.i.X.lamOp S.𝒜 S.h q).1) ∧
      S.T.i.X.constEquiv (ZSp.par w) = (S.T.i.X.lamOp S.𝒜 S.h q).2.1 ∧
      ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, derMap S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.v₀ y w =
        cvT S.T.i.X.N (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) y ((S.T.i.X.lamOp S.𝒜 S.h q).2.1, (S.T.i.X.lamOp S.𝒜 S.h q).2.2 + ν (S.T.i.X.lamOp S.𝒜 S.h q).2.1)) :=
  S.M.exists_paramSec S.M_g S.M_cen S.level S.𝒪.hasOrbitEnds S.D₀

end SFT
