import SFT.Examples.MappingTorusFrame

/-!
# The mapping torus: the kernel of the linearized operator

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7.

Let `u` be a holomorphic curve in `ℝ × Q`, `Q` the mapping torus of a hyperbolic matrix, with a connected domain, at least one puncture and no nodes, and suppose that `ω` does not vanish along `u`. Let `ξ = (a', t', U', S')` be a solution of the linearized equation for a fixed complex structure of the domain.

1. `a' + i t'` is holomorphic with limits at the punctures, so it is a constant `r + iθ`.
2. With `dS'' = dS' + 2μθ dS`, the form `d(U' dS'')` is not negative on complex lines. By Stokes' theorem its integral is `0`, so `dU' = 0` and `dS'' = 0`.
3. `d(S' dU) = 2μθ ω`, and Stokes' theorem gives `θ ∫ u^*ω = 0`, so `θ = 0`.
4. `e^{-μt} U'` and `e^{μt} S'` are functions on the domain which tend to `0` at the punctures, and their absolute values are those of holomorphic functions, locally. By the maximum principle they are `0`.

* **`EigenBasis.fldA_eq_zero`**: a solution with `∑ a' = 0` over the anchors is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open MulAction QuotientMfd E3 SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change SFT.Perturbation

variable {A : SL(2, ℤ)} (e : EigenBasis A)

namespace EigenBasis

/-! ## 1. The invariant forms -/

/-- The coordinate `t` as a linear map. -/
abbrev tL : E3 →L[ℝ] ℝ := coordL 1 none

/-- The first and the last component of `(z, (b, ζ))`. -/
abbrev pz : E3 × (ℝ × E3) →L[ℝ] E3 := ContinuousLinearMap.fst ℝ E3 (ℝ × E3)
abbrev pζ : E3 × (ℝ × E3) →L[ℝ] E3 := (ContinuousLinearMap.snd ℝ ℝ E3).comp (ContinuousLinearMap.snd ℝ E3 (ℝ × E3))
abbrev pb : E3 × (ℝ × E3) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E3).comp (ContinuousLinearMap.snd ℝ E3 (ℝ × E3))

theorem tanAct_apply (g : DeckGroup A) (w : E3 × (ℝ × E3)) : tanAct g w = (g • w.1, (w.2.1, mapL (A ^ g.k) w.2.2)) := by
  rw [tanAct, liftP, DeckGroup.fderiv_smul]

theorem fderiv_tanAct (g : DeckGroup A) (w a : E3 × (ℝ × E3)) : fderiv ℝ (tanAct g) w a = (mapL (A ^ g.k) a.1, (a.2.1, mapL (A ^ g.k) a.2.2)) := by
  have h1 : HasFDerivAt (tanAct g) (((mapL (A ^ g.k)).comp pz).prod (pb.prod ((mapL (A ^ g.k)).comp pζ))) w := by
    have h2 := ((DeckGroup.hasFDerivAt_smul g w.1).comp w pz.hasFDerivAt).prodMk (pb.hasFDerivAt.prodMk ((mapL (A ^ g.k)).comp pζ).hasFDerivAt (x := w))
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun w => tanAct_apply g w)
  rw [h1.fderiv]; rfl

/-- The form `U' (dS' + 2μ t' dS)`. -/
def bU (w : E3 × (ℝ × E3)) : E3 × (ℝ × E3) →L[ℝ] ℝ := e.U w.2.2 • e.S.comp pζ + (e.U w.2.2 * (2 * e.μ * t w.2.2)) • e.S.comp pz

/-- The form `θ S' dU`. -/
def bK (θ : ℝ) (w : E3 × (ℝ × E3)) : E3 × (ℝ × E3) →L[ℝ] ℝ := (θ * e.S w.2.2) • e.U.comp pz

theorem contDiff_bU : ContDiff ℝ ∞ e.bU :=
  ((e.U.comp pζ).contDiff.smul contDiff_const).add (((e.U.comp pζ).contDiff.mul (contDiff_const.mul (tL.comp pζ).contDiff)).smul contDiff_const)

theorem contDiff_bK (θ : ℝ) : ContDiff ℝ ∞ (e.bK θ) := (contDiff_const.mul (e.S.comp pζ).contDiff).smul contDiff_const

theorem exp_mul_exp_neg (r : ℝ) : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem isInvariantLam_bU : IsInvariantLam (DeckGroup A) e.bU := fun g w a => by
  rw [fderiv_tanAct, tanAct_apply]
  change e.U (mapL (A ^ g.k) w.2.2) * e.S (mapL (A ^ g.k) a.2.2) + e.U (mapL (A ^ g.k) w.2.2) * (2 * e.μ * t (mapL (A ^ g.k) w.2.2)) * e.S (mapL (A ^ g.k) a.1) = e.U w.2.2 * e.S a.2.2 + e.U w.2.2 * (2 * e.μ * t w.2.2) * e.S a.1
  have ht : t (mapL (A ^ g.k) w.2.2) = t w.2.2 := rfl
  rw [e.U_map, e.S_map, e.S_map, ht]
  linear_combination (e.U w.2.2 * e.S a.2.2 + e.U w.2.2 * (2 * e.μ * t w.2.2) * e.S a.1) * exp_mul_exp_neg (g.k * e.μ)

theorem isInvariantLam_bK (θ : ℝ) : IsInvariantLam (DeckGroup A) (e.bK θ) := fun g w a => by
  rw [fderiv_tanAct, tanAct_apply]
  change θ * e.S (mapL (A ^ g.k) w.2.2) * e.U (mapL (A ^ g.k) a.1) = θ * e.S w.2.2 * e.U a.1
  rw [e.U_map, e.S_map]
  linear_combination (θ * e.S w.2.2 * e.U a.1) * exp_mul_exp_neg (g.k * e.μ)

theorem fderiv_bU (w a b : E3 × (ℝ × E3)) : fderiv ℝ e.bU w a b = e.U a.2.2 * e.S b.2.2 + (e.U a.2.2 * (2 * e.μ * t w.2.2) + e.U w.2.2 * (2 * e.μ * t a.2.2)) * e.S b.1 := by
  have h1 : HasFDerivAt (fun w : E3 × (ℝ × E3) => e.U w.2.2) (e.U.comp pζ) w := (e.U.comp pζ).hasFDerivAt
  have h2 : HasFDerivAt (fun w : E3 × (ℝ × E3) => 2 * e.μ * t w.2.2) ((2 * e.μ) • tL.comp pζ) w := (tL.comp pζ).hasFDerivAt.const_mul _
  have h3 := (h1.smul_const (e.S.comp pζ)).add ((h1.mul h2).smul_const (e.S.comp pz))
  have h4 : fderiv ℝ e.bU w = _ := h3.fderiv
  rw [h4]
  change e.U a.2.2 * e.S b.2.2 + (e.U w.2.2 * ((2 * e.μ) * t a.2.2) + (2 * e.μ * t w.2.2) * e.U a.2.2) * e.S b.1 = _
  ring

theorem fderiv_bK (θ : ℝ) (w a b : E3 × (ℝ × E3)) : fderiv ℝ (e.bK θ) w a b = θ * e.S a.2.2 * e.U b.1 := by
  have h1 : HasFDerivAt (fun w : E3 × (ℝ × E3) => θ * e.S w.2.2) (θ • e.S.comp pζ) w := (e.S.comp pζ).hasFDerivAt.const_mul _
  have h4 : fderiv ℝ (e.bK θ) w = _ := (h1.smul_const (e.U.comp pz)).fderiv
  rw [h4]; rfl

section Fun

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ε : MappingTorus A → V}

/-- **Invariant functions** on `ℝ³ × (ℝ × ℝ³)` come from functions on `V × (ℝ × V)`. -/
theorem exists_liftFun (hε : IsProperEmbedding E3 ε) {f : E3 × (ℝ × E3) → ℝ} (hf : ContDiff ℝ ∞ f) (hi : ∀ (g : DeckGroup A) w, f (tanAct g w) = f w) : ∃ F : V × (ℝ × V) → ℝ, Continuous F ∧ ∀ w, F (liftP (liftE ε) w) = f w := by
  obtain ⟨B, h1, -⟩ := exists_liftPrim hε (β := fun w => f w • pb) (hf.smul contDiff_const) fun g w a => by
    change f (tanAct g w) • pb _ = f w • pb a
    rw [hi, fderiv_tanAct]; rfl
  refine ⟨fun y => B.lam y (0, (1, 0)), B.continuous_lam.clm_apply continuous_const, fun w => ?_⟩
  have h2 : HasFDerivAt (liftP (liftE ε)) _ w := ((contDiffAt_liftP (contDiff_comp_proj hε.contMDiff).contDiffAt).differentiableAt (by simp)).hasFDerivAt
  have h3 : fderiv ℝ (liftP (liftE ε)) w (0, (1, 0)) = (0, (1, 0)) := by
    have k1 : HasDerivAt (fun τ : ℝ => w + τ • ((0, (1, 0)) : E3 × (ℝ × E3))) (0, (1, 0)) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, (1, 0)) : E3 × (ℝ × E3))).const_add w
    have k2 := h2.comp_hasDerivAt_of_eq (0 : ℝ) k1 (by simp)
    have k3 : HasDerivAt (fun τ : ℝ => liftP (liftE ε) w + τ • ((0, (1, 0)) : V × (ℝ × V))) (0, (1, 0)) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, (1, 0)) : V × (ℝ × V))).const_add (liftP (liftE ε) w)
    refine k2.unique (k3.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
    simp [liftP]
  have h4 := h1 w (0, (1, 0))
  rw [h3] at h4
  exact h4.trans (mul_one _)

end Fun

/-- The component in `ℝ` of the derivative of `P`. -/
theorem fderiv_liftP_fst {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ψ : E3 → V} (h : ContDiff ℝ ∞ Ψ) (w a : E3 × (ℝ × E3)) : (fderiv ℝ (liftP Ψ) w a).2.1 = a.2.1 := by
  have h1 : HasFDerivAt (liftP Ψ) _ w := ((contDiffAt_liftP h.contDiffAt).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ V (ℝ × V))).hasFDerivAt.comp w h1
  exact congrArg (fun L : E3 × (ℝ × E3) →L[ℝ] ℝ => L a) (h2.unique pb.hasFDerivAt)

/-! ## 2. The limit loops -/

variable {δ : WeightSequence e.mappingTorusJ} {X : ChartData δ}

/-- **The limit loops in the coordinates of `ℝ³`**: the field `ζ` is a multiple of `∂_t`. -/
theorem exists_loopLift (𝒜 : Ambient e.mappingTorusJ (emC X.L)) {x : X.Srf.S} (D : PunctData (endSystem δ X.hB) e.mappingTorusJ X.B.a X.B.u x) (c : ℝ × ℝ) (t₀ : ℝ) :
    ∃ w a : E3 × (ℝ × E3), t w.2.2 = c.2 * D.A ∧ e.U w.2.2 = 0 ∧ e.S w.2.2 = 0 ∧ ChartData.endLoop (X := X) c (fun t => emC X.L (D.q t)) t₀ = liftP (liftE (emC X.L)) w ∧
      deriv (ChartData.endLoop (X := X) c fun t => emC X.L (D.q t)) t₀ = fderiv ℝ (liftP (liftE (emC X.L))) w a := by
  obtain ⟨z₀, hz₀⟩ := surjective_proj (Γ := DeckGroup A) (D.q t₀)
  obtain ⟨ρ, r1, r2, r3⟩ := exists_localLift 𝒜.emb z₀
  rw [hz₀] at r1 r3
  have hΨ := e.contDiff_liftE 𝒜
  have hq : ContinuousAt D.q t₀ := D.end_.smooth.continuous.continuousAt
  have hs : ContDiff ℝ ∞ fun t => emC X.L (D.q t) := contMDiff_iff_contDiff.1 (𝒜.emb.contMDiff.comp D.end_.smooth)
  let q' : ℝ → E3 := fun t => ρ (emC X.L (D.q t))
  have h1 : ContDiffAt ℝ ∞ q' t₀ := r1.self_of_nhds.comp t₀ hs.contDiffAt
  have h2 : ∀ᶠ s in 𝓝 t₀, proj (DeckGroup A) (q' s) = D.q s := hq.eventually r3
  have h3 : ∀ᶠ s in 𝓝 t₀, DifferentiableAt ℝ q' s := (hs.continuous.continuousAt.eventually r1).mono fun s h => (h.comp s hs.contDiffAt).differentiableAt (by simp)
  let w : ℝ → E3 × (ℝ × E3) := fun s => (q' s, (c.1, c.2 • deriv q' s))
  have h4 : ChartData.endLoop (X := X) c (fun t => emC X.L (D.q t)) =ᶠ[𝓝 t₀] fun s => liftP (liftE (emC X.L)) (w s) := by
    filter_upwards [h2.eventually_nhds, h3] with s b1 b2
    have b3 : (fun t => emC X.L (D.q t)) =ᶠ[𝓝 s] fun s => liftE (emC X.L) (q' s) := b1.mono fun s' h => congrArg (emC X.L) h.symm
    have b4 : deriv (fun t => emC X.L (D.q t)) s = fderiv ℝ (liftE (emC X.L)) (q' s) (deriv q' s) := by
      rw [b3.deriv_eq]; exact ((hΨ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s b2.hasDerivAt).deriv
    refine Prod.ext b3.self_of_nhds (Prod.ext rfl ?_)
    change c.2 • deriv (fun t => emC X.L (D.q t)) s = fderiv ℝ (liftE (emC X.L)) (q' s) (c.2 • deriv q' s)
    rw [b4, map_smul]
  have h0 : ContDiffAt ℝ ∞ (deriv q') t₀ := (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h5 : DifferentiableAt ℝ w t₀ := h3.self_of_nhds.prodMk ((differentiableAt_const _).prodMk ((h0.differentiableAt (by simp)).const_smul c.2))
  have h6 : deriv (ChartData.endLoop (X := X) c fun t => emC X.L (D.q t)) t₀ = fderiv ℝ (liftP (liftE (emC X.L))) (w t₀) (deriv w t₀) := by
    rw [h4.deriv_eq]
    exact ((((contDiffAt_liftP hΨ.contDiffAt).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀ h5.hasDerivAt)).deriv
  -- the equation of the loop
  obtain ⟨g, g1, g2⟩ := hasMFDerivAt_proj (Γ := DeckGroup A) (q' t₀)
  have h7 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) D.q t₀ : ℝ →L[ℝ] E3) 1 = fderiv ℝ (fun x : E3 => g • x) (q' t₀) (deriv q' t₀) := by
    have k1 := (HasMFDerivAt.comp (I' := 𝓘(ℝ, E3)) t₀ g2 h3.self_of_nhds.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq (h2.mono fun s h => h.symm)
    exact congrArg (fun L : ℝ →L[ℝ] E3 => L 1) k1.mfderiv
  have h8 := D.end_.eq t₀
  rw [h7, ← h2.self_of_nhds, e.Jtilde_proj g1 (0, deriv q' t₀)] at h8
  have h9 : D.A + -t (deriv q' t₀) = 0 := by
    have := congrArg (fun p : ℝ × E3 => p.1) h8
    rw [Ih_apply] at this; exact this
  have h10 : fderiv ℝ (fun x : E3 => g • x) (q' t₀) (e.Ih (q' t₀) (0, deriv q' t₀)).2 = 0 := (zero_add _).symm.trans (congrArg (fun p : ℝ × E3 => p.2) h8)
  have h11 : e.JE (q' t₀) (deriv q' t₀) = 0 := by
    have := injective_smul g (q' t₀) (h10.trans (map_zero _).symm)
    rw [Ih_apply] at this
    simpa using this
  have h12 := congrArg e.U h11
  have h13 := congrArg e.S h11
  rw [U_JE, map_zero, neg_eq_zero, mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at h12
  rw [S_JE, map_zero, mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at h13
  refine ⟨w t₀, deriv w t₀, ?_, ?_, ?_, h4.self_of_nhds, h6⟩
  · change c.2 * t (deriv q' t₀) = _
    rw [show t (deriv q' t₀) = D.A by linarith]
  · change e.U (c.2 • deriv q' t₀) = 0
    rw [map_smul, h13, smul_zero]
  · change e.S (c.2 • deriv q' t₀) = 0
    rw [map_smul, h12, smul_zero]

/-! ## 3. Stokes' theorem -/

/-- The vector `(dẑ(v), dη(v))`. -/
abbrev dw (û η : X.Srf.S → ℝ × E3) (z : X.Srf.S) (v : E2) : E3 × (ℝ × E3) := ((X.Srf.d û z v).2, X.Srf.d η z v)

/-- **Stokes' theorem and positivity**: if `β` vanishes along the limit loops and `dβ` is not negative on complex lines, then it vanishes there. -/
theorem dform_eq_zero (𝒜 : Ambient e.mappingTorusJ (emC X.L)) (hN : (NodedSurface.sigma X.Y).nodes = ∅) (hl : ∀ m, (bld X.hB).IsLevel δ m) [Nonempty X.Srf.S] {w : (ZSp δ X.hB X.N) 0}
    (hL : ∀ y ∉ (endSystem δ X.hB).pts, ∃ û η : X.Srf.S → ℝ × E3, ∀ᶠ z in 𝓝 y, e.IsLift X w û η z) {β : E3 × (ℝ × E3) → (E3 × (ℝ × E3)) →L[ℝ] ℝ} (hβ : ContDiff ℝ ∞ β) (hi : IsInvariantLam (DeckGroup A) β)
    (h0 : ∀ p a : E3 × (ℝ × E3), e.U p.2.2 = 0 → e.S p.2.2 = 0 → β p a = 0)
    (hpos : ∀ û η : X.Srf.S → ℝ × E3, ∀ z ∉ (endSystem δ X.hB).pts, e.IsLift X w û η z → ∀ v, 0 ≤ fderiv ℝ β ((û z).2, η z) (dw e û η z v) (dw e û η z (X.Srf.j.J z v)) - fderiv ℝ β ((û z).2, η z) (dw e û η z (X.Srf.j.J z v)) (dw e û η z v)) :
    ∀ û η : X.Srf.S → ℝ × E3, ∀ z ∉ (endSystem δ X.hB).pts, e.IsLift X w û η z → ∀ v, fderiv ℝ β ((û z).2, η z) (dw e û η z v) (dw e û η z (X.Srf.j.J z v)) - fderiv ℝ β ((û z).2, η z) (dw e û η z (X.Srf.j.J z v)) (dw e û η z v) = 0 := by
  have hsm := Building.isSmoothCylMap hl
  obtain ⟨B, B1, B2⟩ := exists_liftPrim 𝒜.emb hβ hi
  have hst := ChartData.stokes_fldPair 𝒜 hN hl w (A := B) fun en D t => by
    obtain ⟨p, a, -, p2, p3, p4, p5⟩ := e.exists_loopLift 𝒜 D (endConst (ZSp.par w) en) t
    rw [p4, p5]; exact (B1 p a).trans (h0 p a p2 p3)
  have hσ : ∀ û η : X.Srf.S → ℝ × E3, ∀ z, e.IsLift X w û η z → ∀ v v', X.Srf.conn.areaHPull B (X.fldPair w) z v v' = fderiv ℝ β ((û z).2, η z) (dw e û η z v) (dw e û η z v') - fderiv ℝ β ((û z).2, η z) (dw e û η z v') (dw e û η z v) := fun û η z h v v' => by
    change B.om (X.fldPair w z) (X.Srf.d (X.fldPair w) z v) (X.Srf.d (X.fldPair w) z v') = _
    rw [h.fld, h.d_fld, h.d_fld]; exact B2 _ _ _
  have hS : ∀ y ∉ (endSystem δ X.hB).pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ))) 1 (X.fldPair w) y := fun y hy =>
    (((𝒜.emb.contMDiff _).comp y (hsm.smooth y hy).2).of_le (by simp)).prodMk_space (ChartData.contMDiffAt_fldA w hy)
  intro û η z hz h v
  rw [← hσ û η z h]
  refine eq_zero_of_surfaceIntegral_eq_zero_off (X := X.Srf.conn) (N := (endSystem δ X.hB).pts) (fun x a => ?_) hst.1 (endSystem δ X.hB).finite_pts (fun i y hy hyP => continuousAt_areaDens_hpull hy (hS _ hyP)) (fun x hx v => ?_) hst.2 hz v
  · exact (B.d_lam (X.fldPair w x) _ _).symm.trans (sub_self _)
  · obtain ⟨û', η', h'⟩ := hL x hx
    have h1 := hσ û' η' x h'.self_of_nhds v (X.Srf.j.J x v)
    exact (hpos û' η' x hx h'.self_of_nhds v).trans_eq h1.symm

/-! ## 4. The holomorphic functions -/

/-- `g e^{i s f}` with `f = a + i t` and `dg = 0`. -/
def holF (s : ℝ) (g : X.Srf.S → ℝ) (û : X.Srf.S → ℝ × E3) (z : X.Srf.S) : CxE 1 := EuclideanSpace.single 0 ((g z : ℂ) * Complex.exp (Complex.I * s * ((û z).1 + Complex.I * t (û z).2)))

theorem holF_spec (s : ℝ) {g : X.Srf.S → ℝ} {w : (ZSp δ X.hB X.N) 0} {û η : X.Srf.S → ℝ × E3} {z : X.Srf.S} (h : e.IsLift X w û η z) (hg : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) g z (0 : E2 →L[ℝ] ℝ)) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE 1) (holF e s g û) z ∧ (∀ v, X.Srf.d (holF e s g û) z (X.Srf.j.J z v) = Complex.I • X.Srf.d (holF e s g û) z v) ∧ ‖holF e s g û z‖ = |g z| * Real.exp (-(s * t (û z).2)) := by
  let L₁ : ℝ × (ℝ × E3) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × E3))
  let L₂ : ℝ × (ℝ × E3) →L[ℝ] ℂ := (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ E3) + Complex.I • Complex.ofRealCLM.comp (tL.comp (ContinuousLinearMap.snd ℝ ℝ E3))).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E3))
  let Λ : ℂ →L[ℝ] CxE 1 := LinearMap.toContinuousLinearMap { toFun := fun c => EuclideanSpace.single (0 : Fin 1) c, map_add' := fun a b => by ext i; fin_cases i; simp, map_smul' := fun a b => by ext i; fin_cases i; simp }
  have h1 := (L₁.hasFDerivAt (x := (g z, û z))).mul ((L₂.hasFDerivAt (x := (g z, û z))).const_mul (Complex.I * s)).cexp
  have h2 := Λ.hasFDerivAt.comp (g z, û z) h1
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ℝ × E3)) (fun z => (g z, û z)) z ((0 : E2 →L[ℝ] ℝ).prod (X.Srf.d û z)) := ⟨hg.1.prodMk h.mu.hasMFDerivAt.1, hg.2.prodMk h.mu.hasMFDerivAt.2⟩
  have h4 := HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × (ℝ × E3))) z h2.hasMFDerivAt h3
  have h5 : ∀ v, X.Srf.d (holF e s g û) z v = Λ ((g z : ℂ) * (Complex.exp (Complex.I * s * ((û z).1 + Complex.I * t (û z).2)) * (Complex.I * s * ((X.Srf.d û z v).1 + Complex.I * t (X.Srf.d û z v).2)))) := fun v => by
    refine (congrArg (fun T : E2 →L[ℝ] CxE 1 => T v) h4.mfderiv).trans (congrArg Λ ?_)
    change (g z : ℂ) * (Complex.exp (Complex.I * s * ((û z).1 + Complex.I * t (û z).2)) * (Complex.I * s * ((X.Srf.d û z v).1 + Complex.I * t (X.Srf.d û z v).2))) + Complex.exp (Complex.I * s * ((û z).1 + Complex.I * t (û z).2)) * ((0 : ℝ) : ℂ) = _
    rw [Complex.ofReal_zero, mul_zero, add_zero]
  refine ⟨h4.mdifferentiableAt, fun v => ?_, ?_⟩
  · have h6 : ∀ c : ℂ, Complex.I • Λ c = Λ (Complex.I * c) := fun c => by
      change Complex.I • EuclideanSpace.single (0 : Fin 1) c = EuclideanSpace.single 0 (Complex.I * c)
      ext i; fin_cases i; simp
    have h7 : t (X.Srf.d û z (X.Srf.j.J z v)).2 = (X.Srf.d û z v).1 := (h.hol_a v).symm
    rw [h5, h5, h6, h.hol_t, h7]
    congr 1
    push_cast
    linear_combination ((g z : ℂ) * Complex.exp (Complex.I * s * ((û z).1 + Complex.I * t (û z).2)) * (Complex.I * s) * -(t (X.Srf.d û z v).2 : ℂ)) * Complex.I_mul_I
  · rw [holF, PiLp.norm_single, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp

/-! ## 5. The kernel -/

set_option maxHeartbeats 1000000 in
/-- **The kernel of the linearized operator is `0`** at a holomorphic curve in the mapping torus with a connected domain, without nodes, with a puncture and with positive area. -/
theorem fldA_eq_zero (𝒜 : Ambient e.mappingTorusJ (emC X.L)) (hN : (NodedSurface.sigma X.Y).nodes = ∅) (hl : ∀ m, (bld X.hB).IsLevel δ m) [ConnectedSpace X.Srf.S] (hne : X.B.punct.Nonempty)
    (harea : ∃ y ∉ (endSystem δ X.hB).pts, ∃ v, pullOm (mappingTorusSH A).om X.B.u y v (X.Srf.j.J y v) ≠ 0) {w : (ZSp δ X.hB X.N) 0} (hL : ∀ y ∉ (endSystem δ X.hB).pts, ∃ û η : X.Srf.S → ℝ × E3, ∀ᶠ z in 𝓝 y, e.IsLift X w û η z)
    {s : Finset X.Srf.S} (hs : s.Nonempty) (hs' : ∀ x ∈ s, x ∉ (endSystem δ X.hB).pts) (hsum : ∑ x ∈ s, (fldA X.𝓕.𝔅 X.L X.v₀ w x).1 = 0) : ∀ y ∉ (endSystem δ X.hB).pts, fldA X.𝓕.𝔅 X.L X.v₀ w y = 0 := by
  classical
  set P := (endSystem δ X.hB).pts with hPdef
  have hfin : P.Finite := (endSystem δ X.hB).finite_pts
  have hneP : P.Nonempty := hne.mono fun x hx => (mem_pts_iff X.hB).2 (Or.inl hx)
  have hpts : ∀ x ∈ P, x ∈ X.B.punct := fun x hx => ((mem_pts_iff X.hB).1 hx).elim id fun h => by
    obtain ⟨p, hp, -⟩ := h
    rw [hN] at hp; exact hp.elim
  have hev : ∀ y ∉ P, ∀ᶠ z in 𝓝 y, z ∉ P := fun y hy => EndSystem.eventually_notMem hy
  have hS : ∀ y ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ))) 1 (X.fldPair w) y := fun y hy =>
    (((𝒜.emb.contMDiff _).comp y ((Building.isSmoothCylMap hl).smooth y hy).2).of_le (by simp)).prodMk_space (ChartData.contMDiffAt_fldA w hy)
  -- the limits at the punctures
  have hlim : ∀ {F : (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ)) → ℝ}, Continuous F →
      ∀ x ∈ P, ∃ b τ : ℝ, ∀ c, (∀ p : E3 × (ℝ × E3), t p.2.2 = τ → p.2.1 = b → e.U p.2.2 = 0 → e.S p.2.2 = 0 → F (liftP (liftE (emC X.L)) p) = c) → Tendsto (fun y => F (X.fldPair w y)) (𝓝[≠] x) (𝓝 c) := fun {F} hF x hx => by
    obtain ⟨en, rfl⟩ := PEnd.exists_pt (hpts x hx)
    obtain ⟨D, hD⟩ := exists_punctData_chart (hB := X.hB) X.𝓕.𝔅 hl en.pt_mem
    refine ⟨(endConst (ZSp.par w) en).1, (endConst (ZSp.par w) en).2 * D.A, fun c hc => ChartData.tendsto_fldPair 𝒜 w en D hD hF fun t₀ => ?_⟩
    obtain ⟨p, a, p1, p2, p3, p4, -⟩ := e.exists_loopLift 𝒜 D (endConst (ZSp.par w) en) t₀
    rw [p4]
    exact hc p p1 (congrArg (fun y : (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ)) => y.2.1) p4).symm p2 p3
  -- step 1: `a' + i t'` is constant
  obtain ⟨FT, FT1, FT2⟩ := exists_liftFun 𝒜.emb (f := fun w => t w.2.2) (tL.comp pζ).contDiff fun g w => by rw [tanAct_apply]; rfl
  let L : ℝ × ℝ →L[ℝ] CxE 1 := LinearMap.toContinuousLinearMap
    { toFun := fun c => EuclideanSpace.single (0 : Fin 1) ((c.1 : ℂ) + Complex.I * c.2), map_add' := fun a b => by ext i; fin_cases i; simp; ring, map_smul' := fun a b => by ext i; fin_cases i; simp; ring }
  let f : X.Srf.S → CxE 1 := fun y => L ((X.fldPair w y).2.1, FT (X.fldPair w y))
  let M : ℝ × E3 →L[ℝ] CxE 1 := L.comp ((ContinuousLinearMap.fst ℝ ℝ E3).prod (tL.comp (ContinuousLinearMap.snd ℝ ℝ E3)))
  have hf : ∀ {û η : X.Srf.S → ℝ × E3} {z}, e.IsLift X w û η z → f z = M (η z) := fun {û η z} h => by
    change L _ = L _
    rw [h.fld, FT2]; rfl
  have g1 : ∀ y ∉ P, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE 1) f y := fun y hy => by
    obtain ⟨û, η, h⟩ := hL y hy
    have h1 : f =ᶠ[𝓝 y] fun z => M (η z) := h.mono fun z hz => hf hz
    exact (((M.hasFDerivAt.hasMFDerivAt).comp y h.self_of_nhds.mη.hasMFDerivAt).congr_of_eventuallyEq h1).mdifferentiableAt
  have g2 : ∀ y ∉ P, ∀ v, X.Srf.d f y (X.Srf.j.J y v) = Complex.I • X.Srf.d f y v := fun y hy v => by
    obtain ⟨û, η, h⟩ := hL y hy
    have h1 : f =ᶠ[𝓝 y] fun z => M (η z) := h.mono fun z hz => hf hz
    have h2 : ∀ v, X.Srf.d f y v = M (X.Srf.d η y v) := fun v =>
      congrArg (fun T : E2 →L[ℝ] CxE 1 => T v) (((M.hasFDerivAt.hasMFDerivAt).comp y h.self_of_nhds.mη.hasMFDerivAt).congr_of_eventuallyEq h1).mfderiv
    have h3 := h.self_of_nhds.lin_t v
    have h4 := h.self_of_nhds.lin_a v
    rw [h2, h2]
    change EuclideanSpace.single (0 : Fin 1) (((X.Srf.d η y (X.Srf.j.J y v)).1 : ℂ) + Complex.I * (t (X.Srf.d η y (X.Srf.j.J y v)).2 : ℂ)) = Complex.I • EuclideanSpace.single (0 : Fin 1) (((X.Srf.d η y v).1 : ℂ) + Complex.I * (t (X.Srf.d η y v).2 : ℂ))
    rw [h3, ← h4]
    ext i; fin_cases i
    simp only [Fin.zero_eta, PiLp.single_apply, if_true, PiLp.smul_apply, smul_eq_mul]
    push_cast
    linear_combination -(t (X.Srf.d η y v).2 : ℂ) * Complex.I_mul_I
  have g3 : ∀ x ∈ P, ∃ l, Tendsto f (𝓝[≠] x) (𝓝 l) := fun x hx => by
    obtain ⟨b₁, τ₁, k1⟩ := hlim (F := fun y => y.2.1) (continuous_fst.comp continuous_snd) x hx
    obtain ⟨b₂, τ₂, k2⟩ := hlim FT1 x hx
    exact ⟨_, (L.continuous.tendsto _).comp ((k1 b₁ fun p _ h2 _ _ => h2).prodMk_nhds (k2 τ₂ fun p h1 _ _ _ => (FT2 p).trans h1))⟩
  obtain ⟨c, hc⟩ := NodedSurface.eq_const_of_holo_off X.Srf hfin g1 g2 g3
  have hc1 : ∀ y ∉ P, (X.fldPair w y).2.1 = (c 0).re ∧ FT (X.fldPair w y) = (c 0).im := fun y hy => by
    have h1 := congrArg (fun x : CxE 1 => x 0) (hc y hy)
    change EuclideanSpace.single (0 : Fin 1) (((X.fldPair w y).2.1 : ℂ) + Complex.I * (FT (X.fldPair w y) : ℂ)) 0 = c 0 at h1
    rw [← h1]; simp
  set θ := (c 0).im with hθ
  have hr : (c 0).re = 0 := by
    have h1 : ∑ x ∈ s, (fldA X.𝓕.𝔅 X.L X.v₀ w x).1 = ∑ _x ∈ s, (c 0).re := Finset.sum_congr rfl fun x hx => (hc1 x (hs' x hx)).1
    rw [hsum, Finset.sum_const, nsmul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hs))
  have ht0 : ∀ {û η : X.Srf.S → ℝ × E3} {z}, z ∉ P → e.IsLift X w û η z → t (η z).2 = θ := fun {û η z} hz h => by
    have := (hc1 z hz).2; rw [h.fld, FT2] at this; exact this
  have hda : ∀ {û η : X.Srf.S → ℝ × E3} {z}, z ∉ P → e.IsLift X w û η z → ∀ v, (X.Srf.d η z v).1 = 0 := fun {û η z} hz h v => by
    have h1 : (fun y => (X.fldPair w y).2.1) =ᶠ[𝓝 z] fun _ => (c 0).re := (hev z hz).mono fun y hy => (hc1 y hy).1
    have h2 := HasMFDerivAt.comp (I' := 𝓘(ℝ, (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ)))) z
      ((ContinuousLinearMap.fst ℝ ℝ (Fin X.N → ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin X.N → ℝ) (ℝ × (Fin X.N → ℝ)))).hasFDerivAt.hasMFDerivAt ((hS z hz).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have h3 : (X.Srf.d (X.fldPair w) z v).2.1 = 0 := congrArg (fun T : E2 →L[ℝ] ℝ => T v) (h2.mfderiv.symm.trans (h1.mfderiv_eq.trans mfderiv_const))
    rwa [h.d_fld, fderiv_liftP_fst (e.contDiff_liftE 𝒜)] at h3
  have hdt : ∀ {û η : X.Srf.S → ℝ × E3} {z}, z ∉ P → e.IsLift X w û η z → ∀ v, t (X.Srf.d η z v).2 = 0 := fun {û η z} hz h v =>
    neg_eq_zero.1 ((h.lin_t v).symm.trans (hda hz h _))
  -- step 2: `dU' = 0` and `dS'' = 0`
  have q1 : ∀ û η : X.Srf.S → ℝ × E3, ∀ z ∉ P, e.IsLift X w û η z → ∀ v, fderiv ℝ e.bU ((û z).2, η z) (dw e û η z v) (dw e û η z (X.Srf.j.J z v)) - fderiv ℝ e.bU ((û z).2, η z) (dw e û η z (X.Srf.j.J z v)) (dw e û η z v) =
      Real.exp (2 * e.μ * t (û z).2) * (e.S (X.Srf.d η z (X.Srf.j.J z v)).2 + 2 * e.μ * t (η z).2 * e.S (X.Srf.d û z (X.Srf.j.J z v)).2) ^ 2 + Real.exp (-(2 * e.μ * t (û z).2)) * e.U (X.Srf.d η z (X.Srf.j.J z v)).2 ^ 2 := fun û η z hz h v => by
    rw [fderiv_bU, fderiv_bU]
    have h1 := h.lin_U v
    have h2 := h.lin_S v
    have h3 : t (dw e û η z v).2.2 = 0 := hdt hz h v
    have h4 : t (dw e û η z (X.Srf.j.J z v)).2.2 = 0 := hdt hz h _
    rw [h3, h4]
    linear_combination (e.S (X.Srf.d η z (X.Srf.j.J z v)).2 + 2 * e.μ * t (η z).2 * e.S (X.Srf.d û z (X.Srf.j.J z v)).2) * h1 - e.U (X.Srf.d η z (X.Srf.j.J z v)).2 * h2
  have q2 := e.dform_eq_zero 𝒜 hN hl hL e.contDiff_bU e.isInvariantLam_bU (fun p a h1 _ => by
    change e.U p.2.2 * _ + e.U p.2.2 * _ * _ = 0
    rw [h1]; ring) fun û η z hz h v => by rw [q1 û η z hz h]; positivity
  have q3 : ∀ {û η : X.Srf.S → ℝ × E3} {z}, z ∉ P → e.IsLift X w û η z → ∀ v, e.U (X.Srf.d η z v).2 = 0 ∧ e.S (X.Srf.d η z v).2 + 2 * e.μ * θ * e.S (X.Srf.d û z v).2 = 0 := fun {û η z} hz h v => by
    have h1 := (q1 û η z hz h v).symm.trans (q2 û η z hz h v)
    have h2 := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h1
    have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h2.1).resolve_left (Real.exp_pos _).ne')
    have h4 := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h2.2).resolve_left (Real.exp_pos _).ne')
    have h5 := h.lin_U v
    have h6 := h.lin_S v
    rw [h3, mul_zero] at h5
    rw [h4, mul_zero, neg_zero, ht0 hz h] at h6
    exact ⟨h5, h6⟩
  -- step 3: `θ = 0`
  have q4 : ∀ û η : X.Srf.S → ℝ × E3, ∀ z ∉ P, e.IsLift X w û η z → ∀ v, fderiv ℝ (e.bK θ) ((û z).2, η z) (dw e û η z v) (dw e û η z (X.Srf.j.J z v)) - fderiv ℝ (e.bK θ) ((û z).2, η z) (dw e û η z (X.Srf.j.J z v)) (dw e û η z v) =
      2 * e.μ * θ ^ 2 * (e.U (X.Srf.d û z v).2 * e.S (X.Srf.d û z (X.Srf.j.J z v)).2 - e.U (X.Srf.d û z (X.Srf.j.J z v)).2 * e.S (X.Srf.d û z v).2) := fun û η z hz h v => by
    rw [fderiv_bK, fderiv_bK]
    linear_combination θ * e.U (X.Srf.d û z (X.Srf.j.J z v)).2 * (q3 hz h v).2 - θ * e.U (X.Srf.d û z v).2 * (q3 hz h (X.Srf.j.J z v)).2
  have q5 : ∀ {û η : X.Srf.S → ℝ × E3} {z}, e.IsLift X w û η z → ∀ v, 0 ≤ e.U (X.Srf.d û z v).2 * e.S (X.Srf.d û z (X.Srf.j.J z v)).2 - e.U (X.Srf.d û z (X.Srf.j.J z v)).2 * e.S (X.Srf.d û z v).2 := fun {û η z} h v => by
    rw [h.hol_U v, h.hol_S v]
    have : 0 ≤ Real.exp (2 * e.μ * t (û z).2) * e.S (X.Srf.d û z (X.Srf.j.J z v)).2 ^ 2 + Real.exp (-(2 * e.μ * t (û z).2)) * e.U (X.Srf.d û z (X.Srf.j.J z v)).2 ^ 2 := by positivity
    linarith
  have q6 := e.dform_eq_zero 𝒜 hN hl hL (e.contDiff_bK θ) (e.isInvariantLam_bK θ) (fun p a _ h1 => by
    change θ * e.S p.2.2 * _ = 0
    rw [h1]; ring) fun û η z hz h v => by
      rw [q4 û η z hz h]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two e.pos.le) (sq_nonneg _)) (q5 h v)
  have hθ0 : θ = 0 := by
    by_contra hθ1
    obtain ⟨y, hy, v, hv⟩ := harea
    obtain ⟨û, η, h⟩ := hL y hy
    have h1 := (q4 û η y hy h.self_of_nhds v).symm.trans (q6 û η y hy h.self_of_nhds v)
    have h2 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero e.pos.ne') (pow_ne_zero 2 hθ1))
    refine hv ?_
    obtain ⟨g, -, g2⟩ := hasMFDerivAt_proj (Γ := DeckGroup A) (û y).2
    have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun z => (û z).2) y ((ContinuousLinearMap.snd ℝ ℝ E3).comp (X.Srf.d û y)) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × E3)) (g := Prod.snd) y (ContinuousLinearMap.snd ℝ ℝ E3).hasFDerivAt.hasMFDerivAt h.self_of_nhds.mu.hasMFDerivAt
    have a3 := (HasMFDerivAt.comp (I' := 𝓘(ℝ, E3)) y g2 a2).congr_of_eventuallyEq (h.mono fun z hz => hz.u_eq)
    have a4 : ∀ v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) X.B.u y : E2 →L[ℝ] E3) v = mapL (A ^ g.k) (X.Srf.d û y v).2 := fun v => by
      refine (congrArg (fun T : E2 →L[ℝ] E3 => T v) a3.mfderiv).trans ?_
      exact congrArg (fun T : E3 →L[ℝ] E3 => T (X.Srf.d û y v).2) (DeckGroup.fderiv_smul g (û y).2)
    refine (twoL_apply (stdOm 1) _ _).trans ?_
    refine (congrArg₂ (fun a b : E3 => stdOm 1 ![a, b]) (a4 v) (a4 _)).trans ?_
    rw [stdOm_mapL, e.stdOm_eq_US]
    exact h2
  -- step 4: the maximum principle
  have q7 : ∀ {û η : X.Srf.S → ℝ × E3} {z}, e.IsLift X w û η z → ∀ ℓ : ℝ × E3 →L[ℝ] ℝ, (∀ v, ℓ (X.Srf.d η z v) = 0) → HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun z => ℓ (η z)) z (0 : E2 →L[ℝ] ℝ) := fun {û η z} h ℓ h0 => by
    have h1 := HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × E3)) z ℓ.hasFDerivAt.hasMFDerivAt h.mη.hasMFDerivAt
    have h2 : ℓ.comp (X.Srf.d η z) = 0 := ContinuousLinearMap.ext h0
    rw [← h2]; exact h1
  have q8 : ∀ (σ : ℝ) (ℓ : E3 →L[ℝ] ℝ), (∀ (g : DeckGroup A) v, ℓ (mapL (A ^ g.k) v) = Real.exp (σ * g.k) * ℓ v) → (∀ p : E3 × (ℝ × E3), e.U p.2.2 = 0 → e.S p.2.2 = 0 → ℓ p.2.2 = 0) →
      (∀ {û η : X.Srf.S → ℝ × E3} {z}, z ∉ P → e.IsLift X w û η z → ∀ v, ℓ (X.Srf.d η z v).2 = 0) → ∀ {û η : X.Srf.S → ℝ × E3} {z}, z ∉ P → e.IsLift X w û η z → ℓ (η z).2 = 0 := fun σ ℓ i1 i2 i3 => by
    obtain ⟨F, F1, F2⟩ := exists_liftFun 𝒜.emb (f := fun w => Real.exp (-(σ * t w.1)) * ℓ w.2.2) ((Real.contDiff_exp.comp (contDiff_const.mul (tL.comp pz).contDiff).neg).mul (ℓ.comp pζ).contDiff) fun g w => by
      rw [tanAct_apply, i1, show t (g • w.1) = t w.1 + g.k from rfl, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have h1 := NodedSurface.eq_zero_of_norm X.Srf hfin hneP (p := fun y => F (X.fldPair w y)) (fun x hx => by
      obtain ⟨b, τ, k⟩ := hlim F1 x hx
      refine k 0 fun p _ _ h3 h4 => ?_
      rw [F2, i2 p h3 h4, mul_zero]) fun y hy => by
        obtain ⟨û, η, h⟩ := hL y hy
        refine ⟨holF e σ (fun z => ℓ (η z).2) û, ?_⟩
        filter_upwards [h, hev y hy] with z hz hz'
        obtain ⟨a1, a2, a3⟩ := e.holF_spec σ hz (q7 hz (ℓ.comp (ContinuousLinearMap.snd ℝ ℝ E3)) (i3 hz' hz))
        refine ⟨a1, a2, ?_⟩
        refine Eq.trans (b := |ℓ (η z).2| * Real.exp (-(σ * t (û z).2))) ?_ a3.symm
        rw [hz.fld, F2, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    intro û η z hz h
    have h2 := h1 z hz
    rw [h.fld, F2] at h2
    exact (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'
  intro y hy
  obtain ⟨û, η, h⟩ := hL y hy
  have h := h.self_of_nhds
  have hU := q8 e.μ e.U (fun g v => by rw [e.U_map, mul_comm (g.k : ℝ) e.μ]) (fun p h _ => h) (fun hz h v => (q3 hz h v).1) hy h
  have hS' := q8 (-e.μ) e.S (fun g v => by rw [e.S_map, show -((g.k : ℝ) * e.μ) = -e.μ * g.k by ring]) (fun p _ h => h) (fun hz h v => by have := (q3 hz h v).2; rw [hθ0] at this; linarith) hy h
  have ht := ht0 hy h
  rw [hθ0] at ht
  have h1 : (η y).2 = 0 := by rw [e.eq_of_t_eq_zero ht, hU, hS']; simp
  have h2 := congrArg Prod.snd h.fld
  change fldA X.𝓕.𝔅 X.L X.v₀ w y = ((η y).1, fderiv ℝ (liftE (emC X.L)) (û y).2 (η y).2) at h2
  have h3 : (η y).1 = 0 := by
    have h4 := (hc1 y hy).1
    rw [hr, h.fld] at h4; exact h4
  rw [h2, h1, h3, map_zero]; rfl

end EigenBasis

end SFT
