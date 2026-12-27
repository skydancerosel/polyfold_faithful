import SFT.Building.CylRegularRepFlat
import SFT.Building.PubArea
import SFT.Building.PiecesNearWalkCurve
import SFT.Fredholm.LinearizedMap
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Holomorphic maps without area, locally

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.3 and 7.1.

Let `(a, u)` be `J̃`-holomorphic near a point and `u^*ω = 0` there. Then `du = -(da ∘ j) ⊗ R(u)`, so that `a` is harmonic.

* `laplace_of_flow`: the equality of the mixed derivatives of `u` gives `Δ a = 0`.
* `IsVert`: `(a, u)` is `J̃`-holomorphic at a point and `u^*ω = 0` there; `IsVert.du`.
* **`eventually_eq_of_isVert`**: the maximum principle: if `± a` has a local maximum at `y`, then `a` is constant near `y`.
* `eventually_u_eq_of_isVert`: if `a` is constant near `y`, then so is `u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold Laplacian
open GWMemoir GWMemoir.General SFT.Orbit
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

/-! ## 1. The equation of a map tangent to a vector field -/

section Flow

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ → ℝ} {v : ℂ → V} {ρ : V → V} {z : ℂ}

/-- **`f` is harmonic** if `dv = -(df ∘ i) ⊗ ρ(v)` near `z`, `ρ(v(z)) ≠ 0`. -/
theorem laplace_of_flow (hf : ContDiffAt ℝ ∞ f z) (hv : ContDiffAt ℝ ∞ v z) (hρ : ContDiff ℝ ∞ ρ) (h : ∀ᶠ y in 𝓝 z, ∀ w, fderiv ℝ v y w = -(fderiv ℝ f y (Complex.I * w)) • ρ (v y)) (h0 : ρ (v z) ≠ 0) :
    fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I = 0 := by
  have d2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have v2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) z := ((hv.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dr : HasFDerivAt (fun y => ρ (v y)) ((fderiv ℝ ρ (v z)).comp (fderiv ℝ v z)) z := (hρ.differentiable (by simp) (v z)).hasFDerivAt.comp z (hv.differentiableAt (by simp)).hasFDerivAt
  have key : ∀ w x : ℂ, fderiv ℝ (fderiv ℝ v) z x w = -(fderiv ℝ f z (Complex.I * w)) • fderiv ℝ ρ (v z) (fderiv ℝ v z x) + -(fderiv ℝ (fderiv ℝ f) z x (Complex.I * w)) • ρ (v z) := fun w x => by
    have e1 : HasFDerivAt (fun y => fderiv ℝ v y w) ((fderiv ℝ (fderiv ℝ v) z).flip w) z := by simpa using v2.clm_apply (hasFDerivAt_const w z)
    have e2 : HasFDerivAt (fun y => fderiv ℝ f y (Complex.I * w)) ((fderiv ℝ (fderiv ℝ f) z).flip (Complex.I * w)) z := by simpa using d2.clm_apply (hasFDerivAt_const (Complex.I * w) z)
    have e3 := e1.unique ((e2.neg.smul dr).congr_of_eventuallyEq (h.mono fun y hy => hy w))
    have e4 := congrArg (fun L : ℂ →L[ℝ] V => L x) e3
    simpa using e4
  have hsym : fderiv ℝ (fderiv ℝ v) z Complex.I 1 = fderiv ℝ (fderiv ℝ v) z 1 Complex.I :=
    (hv.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)).eq _ _
  rw [key, key, h.self_of_nhds, h.self_of_nhds, mul_one, Complex.I_mul_I, map_smul, map_smul, map_neg, map_neg] at hsym
  have e5 : (fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I) • ρ (v z) = 0 := by
    have h3 := sub_eq_zero.2 hsym
    rw [← neg_eq_zero, ← h3]
    module
  exact (smul_eq_zero.1 e5).resolve_right h0

/-- `f` is harmonic near `z`. -/
theorem harmonicAt_of_flow (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) (hv : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ v y) (hρ : ContDiff ℝ ∞ ρ) (h : ∀ᶠ y in 𝓝 z, ∀ w, fderiv ℝ v y w = -(fderiv ℝ f y (Complex.I * w)) • ρ (v y))
    (h0 : ∀ᶠ y in 𝓝 z, ρ (v y) ≠ 0) : InnerProductSpace.HarmonicAt f z := by
  refine ⟨hf.self_of_nhds.of_le ENat.LEInfty.out, ?_⟩
  filter_upwards [hf, hv, eventually_eventually_nhds.2 h, h0] with y h1 h2 h3 h4
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  beta_reduce
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact laplace_of_flow h1 h2 hρ h3 h4

/-- **The maximum principle** for harmonic functions on an open set of `ℂ`. -/
theorem eventually_eq_of_harmonic (hf : ∀ᶠ y in 𝓝 z, InnerProductSpace.HarmonicAt f y) {ε : ℝ} (hε : ε ≠ 0) (hm : ∀ᶠ y in 𝓝 z, ε * f y ≤ ε * f z) : ∀ᶠ y in 𝓝 z, f y = f z := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hf
  obtain ⟨F, hF, hre⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := f) (z := z) (R := r) fun y hy => hb y hy
  have hn : ∀ᶠ y in 𝓝 z, y ∈ ball z r := ball_mem_nhds z hr
  have e : ∀ y ∈ ball z r, ‖Complex.exp ((ε : ℂ) * F y)‖ = Real.exp (ε * f y) := fun y hy => by
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
    exact congrArg (fun x => Real.exp (ε * x)) (hre hy)
  have h1 := Complex.eventually_eq_of_isLocalMax_norm (f := fun y => Complex.exp ((ε : ℂ) * F y)) (c := z)
    (hn.mono fun y hy => ((hF y hy).differentiableAt.const_mul _).cexp) (by
      filter_upwards [hn, hm] with y hy hy'
      simp only [comp_apply]
      rw [e y hy, e z (mem_ball_self hr)]
      exact Real.exp_le_exp.2 hy')
  filter_upwards [h1, hn] with y hy hy'
  have h2 := congrArg norm hy
  rw [e y hy', e z (mem_ball_self hr)] at h2
  exact mul_left_cancel₀ hε (Real.exp_injective h2)

end Flow

/-! ## 2. Holomorphic maps without area -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}

/-- `(a, u)` is `J̃`-holomorphic at `y`, and `u^*ω = 0` there. -/
structure IsVert (J : H.CompatibleJ) (X : NodedSurface) (a : X.S → ℝ) (u : X.S → Q) (y : X.S) : Prop where
  hol : CylHol J.Jtilde X.j a u y
  om : ∀ v, pullOm H.om u y v (X.j.J y v) = 0

variable {J : H.CompatibleJ} {X : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {y : X.S}

/-- **`du = -(da ∘ j) ⊗ R(u)`.** -/
theorem IsVert.du (h : IsVert J X a u y) (v : E2) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v = -(X.d a y (X.j.J y v)) • H.reeb (u y) := by
  have h3 : X.tmap a u y (X.j.J y v) = J.Jtilde (u y) (X.tmap a u y v) := h.hol.holo v
  rw [J.Jtilde_apply] at h3
  have h4 : X.d a y (X.j.J y v) = -H.lam (u y) ![(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v] := congrArg Prod.fst h3
  have h5 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) (X.j.J y v) = X.d a y v • H.reeb (u y) + J.J (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v) := congrArg Prod.snd h3
  have h7 : H.om (u y) ![(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) (X.j.J y v)] = 0 :=
    (twoL_apply _ _ _).symm.trans ((pullOm_apply _ _).symm.trans (h.om v))
  rw [h5] at h7
  rw [h4, neg_neg]
  exact eq_reeb_of_om_eq_zero J _ h7

section Emb

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- The extension of the Reeb vector field to the ambient space. -/
def Ambient.rho (𝒜 : Ambient J Φ) (x : ι → ℝ) : ι → ℝ := (𝒜.A x (1, 0)).2

theorem contDiff_rho : ContDiff ℝ ∞ (Ambient.rho 𝒜) := contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const)

theorem rho_emb (q : Q) : Ambient.rho 𝒜 (Φ q) = tanMap E Φ q (H.reeb q) := congrArg Prod.snd (𝒜.A_one q)

theorem rho_ne_zero (q : Q) : Ambient.rho 𝒜 (Φ q) ≠ 0 := by
  rw [rho_emb]
  intro h3
  have h4 := 𝒜.injective_tan _ (h3.trans (map_zero _).symm)
  have h5 := H.lam_reeb q
  rw [h4] at h5
  have h6 := H.lam_smul q 0 0
  rw [zero_smul, zero_mul] at h6
  rw [h6] at h5; exact zero_ne_one h5

theorem IsVert.dV (h : IsVert J X a u y) (v : E2) : X.d (fun y => Φ (u y)) y v = -(X.d a y (X.j.J y v)) • Ambient.rho 𝒜 (Φ (u y)) := by
  have h3 := (𝒜.hasMFDerivAt_emb (u y)).comp y (h.hol.smooth_u.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : X.d (fun y => Φ (u y)) y v = tanMap E Φ (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v) := congrArg (fun L : E2 →L[ℝ] ι → ℝ => L v) h3.mfderiv
  rw [h4, h.du, map_smul, rho_emb]

/-- **The equation in a holomorphic chart.** -/
theorem IsVert.read {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) {z : ℂ} (hz : z ∈ φ.target) (h : IsVert J X a u (φ.symm z)) :
    ContDiffAt ℝ ∞ (fun z => a (φ.symm z)) z ∧ ContDiffAt ℝ ∞ (fun z => Φ (u (φ.symm z))) z ∧
      ∀ w, fderiv ℝ (fun z => Φ (u (φ.symm z))) z w = -(fderiv ℝ (fun z => a (φ.symm z)) z (Complex.I * w)) • Ambient.rho 𝒜 (Φ (u (φ.symm z))) := by
  have hs : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X.S → V}, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ g (φ.symm z) → ContDiffAt ℝ ∞ (fun z => g (φ.symm z)) z :=
    fun {V _ _ g} hg => contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := g) z hg (hφ.smooth_symm _ hz))
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X.S → V}, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ g (φ.symm z) →
      fderiv ℝ (fun z => g (φ.symm z)) z = (X.d g (φ.symm z)).comp (X.vec φ (φ.symm z)) := fun {V _ _ g} hg => by
    have h1 := hφ.d_vec (φ.map_target hz) (hg.mdifferentiableAt (by simp))
    rw [φ.right_inv hz] at h1
    exact h1.fderiv
  have h1 := smooth_emb 𝒜 h.hol.smooth_u
  refine ⟨hs h.hol.smooth_a, hs (g := fun y => Φ (u y)) h1, fun w => ?_⟩
  rw [hd (g := fun y => Φ (u y)) h1, hd h.hol.smooth_a, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.dV 𝒜, hφ.J_vec (φ.map_target hz)]

end Emb

section Local

variable {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}

/-- A property near `y` holds near `φ(y)` in the coordinate. -/
theorem eventually_symm (φ : OpenPartialHomeomorph X.S ℂ) (hy : y ∈ φ.source) {p : X.S → Prop} (h : ∀ᶠ w in 𝓝 y, p w) : ∀ᶠ z in 𝓝 (φ y), z ∈ φ.target ∧ p (φ.symm z) := by
  have h1 := φ.continuousAt_symm (φ.map_source hy)
  rw [ContinuousAt, φ.left_inv hy] at h1
  exact Filter.Eventually.and (φ.open_target.mem_nhds (φ.map_source hy)) (h1.eventually h)

variable [CompactSpace Q]

/-- **The maximum principle for `a`**: if `ε a`, `ε ≠ 0`, has a local maximum at `y`, then `a` is constant near `y`. -/
theorem eventually_eq_of_isVert (h : ∀ᶠ w in 𝓝 y, IsVert J X a u w) {ε : ℝ} (hε : ε ≠ 0) (hm : ∀ᶠ w in 𝓝 y, ε * a w ≤ ε * a y) : ∀ᶠ w in 𝓝 y, a w = a y := by
  obtain ⟨N, Φ', hΦ'⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨Φ, ⟨𝒜⟩⟩ : ∃ Φ : Q → Fin N → ℝ, Nonempty (Ambient J Φ) := ⟨_, SFT.Fredholm.exists_ambient J (hΦ'.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))⟩
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  have hy := hφ.1
  have e0 : φ.symm (φ y) = y := φ.left_inv hy
  have h1 := eventually_symm φ hy h
  have hH : ∀ᶠ z in 𝓝 (φ y), InnerProductSpace.HarmonicAt (fun z => a (φ.symm z)) z := by
    filter_upwards [eventually_eventually_nhds.2 h1] with z hz
    have h2 : ∀ᶠ w in 𝓝 z, _ := hz.mono fun w hw => hw.2.read 𝒜 hφ hw.1
    exact harmonicAt_of_flow (h2.mono fun w hw => hw.1) (h2.mono fun w hw => hw.2.1) (contDiff_rho 𝒜) (h2.mono fun w hw => hw.2.2) (Eventually.of_forall fun w => rho_ne_zero 𝒜 _)
  have h2 := eventually_eq_of_harmonic hH hε (by simp only [e0]; exact (eventually_symm φ hy hm).mono fun z hz => hz.2)
  have h3 := (φ.continuousAt hy).eventually h2
  filter_upwards [h3, φ.open_source.mem_nhds hy] with w hw hw'
  rwa [φ.left_inv hw', e0] at hw

/-- If `a` is constant near `y`, then so is `u`. -/
theorem eventually_u_eq_of_isVert (h : ∀ᶠ w in 𝓝 y, IsVert J X a u w) (ha : ∀ᶠ w in 𝓝 y, a w = a y) : ∀ᶠ w in 𝓝 y, u w = u y := by
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  have hy := hφ.1
  have e0 : φ.symm (φ y) = y := φ.left_inv hy
  have h0 : ∀ᶠ w in 𝓝 y, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, RN N) (fun w => Φ (u w)) w (0 : E2 →L[ℝ] RN N) := by
    filter_upwards [h, eventually_eventually_nhds.2 ha] with w hw hw'
    have h1 : X.d a w = 0 := by
      have h2 : a =ᶠ[𝓝 w] fun _ => a y := hw'
      exact h2.mfderiv_eq.trans mfderiv_const
    have h2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u w : E2 →L[ℝ] E) = 0 := by
      refine ContinuousLinearMap.ext fun v => (hw.du v).trans ?_
      rw [h1]
      exact (congrArg (fun r : ℝ => r • H.reeb (u w)) neg_zero).trans (zero_smul ℝ _)
    have h3 := ((hΦ.contMDiff (u w)).mdifferentiableAt (by simp)).hasMFDerivAt.comp w (hw.hol.smooth_u.mdifferentiableAt (by simp)).hasMFDerivAt
    refine h3.congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    exact (congrArg (fun x : E => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) Φ (u w) : E →L[ℝ] RN N) x) (congrArg (fun L : E2 →L[ℝ] E => L v) h2)).trans (map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) Φ (u w) : E →L[ℝ] RN N))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_symm φ hy h0)
  have hc : ∀ z ∈ ball (φ y) r, Φ (u (φ.symm z)) = Φ (u (φ.symm (φ y))) := fun z hz => by
    refine (convex_ball (φ y) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun z => Φ (u (φ.symm z))) (fun w hw => ?_) (fun w hw => ?_) hz (mem_ball_self hr)
    all_goals
      obtain ⟨h1, h2⟩ := hb w hw
      have h3 : HasFDerivAt (fun z => Φ (u (φ.symm z))) (0 : ℂ →L[ℝ] RN N) w := by
        have h4 := h2.comp w ((hφ.smooth_symm _ h1).mdifferentiableAt (by simp)).hasMFDerivAt
        exact (h4.congr_mfderiv (ContinuousLinearMap.ext fun v => rfl)).hasFDerivAt
    · exact h3.differentiableAt.differentiableWithinAt
    · exact h3.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hw)
  have h3 := (φ.continuousAt hy).eventually (ball_mem_nhds (φ y) hr)
  filter_upwards [h3, φ.open_source.mem_nhds hy] with w hw hw'
  have h4 := hc _ hw
  rw [φ.left_inv hw', e0] at h4
  exact hΦ.injective h4

end Local

end SFT
