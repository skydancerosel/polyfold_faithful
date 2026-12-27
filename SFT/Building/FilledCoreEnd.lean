import SFT.Building.EndFirstOrder
import SFT.Building.FilledCoreDisc
import SFT.Building.FilledFredholmCentre
import SFT.Building.BundleTransitionPunctures

/-!
# The filled section near the free punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `e` be an end at a puncture which is not a nodal point. For large `s` nothing is glued there, the cut-off `χ` of the change of the fibres is `0`, and `j(v) = j`. The map is
`W = (T s + c(n) + v₁ + x₁, F(χ_e, ℓ₀(t) + v₂, λ(ℓ₀(t) + v₂)(κ(ℓ_n) - κ(ℓ₀)) + x₂))`, where `ℓ_n` are the loops, `v` is the decaying part of the map at the centre, and `x` is the section.

* `loopC`, **`hol_loop`**: the loops, and the equation for the cylinders over them.
* `endH`, **`endH_zero`**: the second component of `W`, and its value `ℓ_n(t)` at `v = x = 0`.
* `endCoef`: the coefficients of the value of the filled section on `∂_s`, for the operators of `EndFirstOrder`.
* **`IsReadSection.value_end`**: the value of the filled section near the puncture.
* **`IsReadSection.exists_end_map`** (from `exists_endAff`, `strict_affine`, `ev_eq_of_polar`): near the puncture the filled section on every level is that of a map `N` of `((n, v), x)` alone, which is strictly differentiable at `0`; **`IsReadSection.coreLocalAt_filM_end`**: the estimate, after a substitution of the variables.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap Contracts)
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-! ## 1. The loops -/

/-- **The loop `ℓ_n(t)`** of the end `e` in `ℝᴺ`. -/
def loopC (e : PEnd X.B) (q : NPar X.B × ℝ) : Fin X.N → ℝ := crdN X.N (punctLoop X.L e q)

lemma loopC_eq (e : PEnd X.B) (q : NPar X.B × ℝ) : loopC e q = emC X.L (X.L.γ e.pt (angE e q)) := rfl

lemma contDiff_loopC (e : PEnd X.B) : ContDiff ℝ ∞ (loopC e) := (crdN X.N).contDiff.comp (contDiff_punctLoop X.L X.hB e)

lemma loopC_per (e : PEnd X.B) (m : NPar X.B) (t : ℝ) : loopC e (m, t + 1) = loopC e (m, t) := congrArg (crdN X.N) (punctLoop_per X.L e m t)

/-- **The cylinders over the loops are solutions.** -/
theorem hol_loop (𝒜 : Ambient J (emC X.L)) (e : PEnd X.B) (m : NPar X.B) (t : ℝ) :
    ((e.sgn * perOf X.B e.pt, 0) : ℝ × (Fin X.N → ℝ)) + 𝒜.aK (loopC e (m, t)) (0, fderiv ℝ (loopC e) (m, t) (0, 1)) = 0 := by
  obtain ⟨𝒥, -, h2, h3⟩ := IsReebOrbit.exists_extension J 𝒜.emb
  set u : ℝ := e.sgn * covOf X.B e.pt * t + e.phase m with hu
  obtain ⟨P, hP⟩ := X.hB.exists_orbit e.pt_mem
  obtain ⟨γ, hγ, e1⟩ := X.L.mem e.pt P hP
  have h4 := h3 P.1 P.2 γ hγ u
  have k1 : perOf X.B e.pt = P.1.T := by rw [perOf, hP]; rfl
  have k2 : covOf X.B e.pt = P.1.k := by rw [covOf, hP]; rfl
  set w : Fin X.N → ℝ := deriv (fun u : ℝ => emC X.L (γ.1 (u : S1))) u with hw
  have hd : Differentiable ℝ fun u : ℝ => X.L.emb (X.L.γ e.pt u) := (X.L.contDiff X.hB e.pt_mem).differentiable (by simp)
  have h1 : fderiv ℝ (loopC e) (m, t) (0, 1) = (e.sgn * covOf X.B e.pt) • w := by
    have a1 : HasDerivAt (fun t : ℝ => ((m, t) : NPar X.B × ℝ)) (0, 1) t := (hasDerivAt_const t m).prodMk (hasDerivAt_id t)
    have a2 : HasDerivAt (fun t => loopC e (m, t)) (fderiv ℝ (loopC e) (m, t) (0, 1)) t := (((contDiff_loopC e).differentiable (by simp)) (m, t)).hasFDerivAt.comp_hasDerivAt t a1
    have a3 := a2.unique ((crdN X.N).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_punctLoop X.L e m t hd))
    have a4 : HasDerivAt (fun u : ℝ => emC X.L (γ.1 (u : S1))) (crdN X.N (deriv (fun u : ℝ => X.L.emb (X.L.γ e.pt u)) u)) u := by
      have := (crdN X.N).hasFDerivAt.comp_hasDerivAt u (hd u).hasDerivAt
      rw [e1] at this ⊢; exact this
    rw [a3, map_smul, hw, a4.deriv]; rfl
  -- the derivative of the loop is tangent
  obtain ⟨ξ, hξ⟩ : ∃ ξ : E, w = tanMap E (emC X.L) (γ.1 (u : S1)) ξ := by
    have a5 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u : ℝ => γ.1 (u : S1)) u := (γ.2.smooth u).mdifferentiableAt (by simp)
    have a6 := (𝒜.hasMFDerivAt_emb (γ.1 (u : S1))).comp u a5.hasMFDerivAt
    have a7 : HasFDerivAt (fun u : ℝ => emC X.L (γ.1 (u : S1))) ((tanMap E (emC X.L) (γ.1 (u : S1))).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u : ℝ => γ.1 (u : S1)) u : ℝ →L[ℝ] E)) u := a6.hasFDerivAt
    exact ⟨_, a7.hasDerivAt.deriv⟩
  have hq : loopC e (m, t) = emC X.L (γ.1 (u : S1)) := by rw [loopC_eq, e1]; rfl
  have b1 : ∀ c : ℝ, 𝒜.aK (emC X.L (γ.1 (u : S1))) (0, c • w) = c • 𝒥 (emC X.L (γ.1 (u : S1))) (0, w) := fun c => by
    have c1 : ((0 : ℝ), c • w) = c • Fredholm.Ambient.tv (emC X.L) (γ.1 (u : S1)) 0 ξ := by rw [Fredholm.Ambient.tv, ← hξ]; simp
    have c2 : 𝒥 (emC X.L (γ.1 (u : S1))) (0, w) = Fredholm.Ambient.tv (emC X.L) (γ.1 (u : S1)) (J.Jtilde (γ.1 (u : S1)) (0, ξ)).1 (J.Jtilde (γ.1 (u : S1)) (0, ξ)).2 := by rw [hξ]; exact h2 _ 0 ξ
    rw [c1, map_smul, 𝒜.aK_of (𝒜.aP_tv _ _), 𝒜.A_tv, c2]
  have b2 : ((P.1.T, 0) : ℝ × (Fin X.N → ℝ)) + (P.1.k : ℝ) • 𝒥 (emC X.L (γ.1 (u : S1))) (0, w) = 0 := by
    rw [← map_smul, Prod.smul_mk, smul_zero]; exact h4
  rw [h1, hq, b1, k1, k2, mul_smul, show ((e.sgn * P.1.T, 0) : ℝ × (Fin X.N → ℝ)) = e.sgn • (P.1.T, 0) by simp, ← smul_add, b2, smul_zero]

/-! ## 2. The second component of the map -/

variable (C : SecCoord X 𝒜 h)

/-- The values `(v, x)`: the decaying part of the map at the centre, and the section. -/
abbrev EndV (X : ChartData δ) : Type := (ℝ × (Fin X.N → ℝ)) × (ℝ × (Fin X.N → ℝ))

open Classical in
/-- **The second component of the map near the end `e`.** -/
def endH (e : PEnd X.B) (q : NPar X.B × ℝ × EndV X) : Fin X.N → ℝ :=
  C.S.F.e (C.S.χ e.pt, loopC e (ZSp.par X.v₀, q.2.1) + q.2.2.1.2, C.D.lam 𝒜 (loopC e (ZSp.par X.v₀, q.2.1) + q.2.2.1.2) (Pi.single e (loopDiff X.L C.κ (ZSp.par X.v₀) e (ZSp.par X.v₀ + q.1, q.2.1))) + q.2.2.2.2)

theorem contDiff_endH (e : PEnd X.B) : ContDiff ℝ ∞ (endH C e) := by
  classical
  have h1 : ContDiff ℝ ∞ fun q : NPar X.B × ℝ × EndV X => loopC e (ZSp.par X.v₀, q.2.1) + q.2.2.1.2 := ((contDiff_loopC e).comp (contDiff_const.prodMk contDiff_snd.fst)).add contDiff_snd.snd.fst.snd
  have h2 : ContDiff ℝ ∞ fun q : NPar X.B × ℝ × EndV X => loopDiff X.L C.κ (ZSp.par X.v₀) e (ZSp.par X.v₀ + q.1, q.2.1) := (C.D.contDiff_loopDiff e).comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd.fst)
  have h3 : ContDiff ℝ ∞ fun q : NPar X.B × ℝ × EndV X => (Pi.single e (loopDiff X.L C.κ (ZSp.par X.v₀) e (ZSp.par X.v₀ + q.1, q.2.1)) : PEnd X.B → Fin (finrank ℝ E) → ℝ) := by
    refine contDiff_pi.2 fun e' => ?_
    by_cases h' : e' = e
    · subst h'; exact (congrArg (ContDiff ℝ ∞) (funext fun q => (Pi.single_eq_same (M := fun _ : PEnd X.B => Fin (finrank ℝ E) → ℝ) e' _).symm)).mp h2
    · exact (congrArg (ContDiff ℝ ∞) (funext fun q => (Pi.single_eq_of_ne (M := fun _ : PEnd X.B => Fin (finrank ℝ E) → ℝ) h' _).symm)).mp contDiff_const
  exact C.S.F.smooth.comp (contDiff_const.prodMk (h1.prodMk (((C.D.contDiff_lam 𝒜).comp (h1.prodMk h3)).add contDiff_snd.snd.snd.snd)))

lemma endH_per (e : PEnd X.B) (m : NPar X.B) (t : ℝ) (v : EndV X) : endH C e (m, t + 1, v) = endH C e (m, t, v) := by
  simp only [endH, loopC_per, ParField.loopDiff_per]

/-- **At `v = x = 0` it is the loop `ℓ_n`**, for `n` near `n₀`. -/
theorem endH_zero (e : PEnd X.B) : ∀ᶠ m in 𝓝 (0 : NPar X.B), ∀ t, endH C e (m, t, 0) = loopC e (ZSp.par X.v₀ + m, t) := by
  have h1 : Tendsto (fun m : NPar X.B => ZSp.par X.v₀ + m) (𝓝 0) (𝓝 (ZSp.par X.v₀)) := by
    have h2 := (continuous_const.add continuous_id : Continuous fun m : NPar X.B => ZSp.par X.v₀ + m).tendsto 0
    have h3 : ZSp.par X.v₀ + (0 : NPar X.B) = ZSp.par X.v₀ := add_zero _
    exact (congrArg (fun a => Tendsto (fun m : NPar X.B => ZSp.par X.v₀ + m) (𝓝 0) (𝓝 a)) h3).mp h2
  filter_upwards [h1.eventually (C.D.loop_eq 𝒜 one_pos)] with m hm t
  obtain ⟨v, a1, -, a3⟩ := hm e t
  rw [endH, loopC_eq, loopC_eq]
  change C.S.F.e (_, _ + 0, C.D.lam 𝒜 (_ + 0) _ + 0) = _
  rw [add_zero, add_zero, a1]
  exact a3

/-! ## 3. The coefficients -/

/-- The derivative of `(v₁ + x₁, H)` in the direction of `(v, x)`. -/
def endL (e : PEnd X.B) (q : NPar X.B × ℝ × EndV X) : EndV X →L[ℝ] ℝ × (Fin X.N → ℝ) :=
  (ContinuousLinearMap.inl ℝ ℝ (Fin X.N → ℝ)).comp ((ContinuousLinearMap.fst ℝ ℝ (Fin X.N → ℝ)).comp (ContinuousLinearMap.fst ℝ _ _) + (ContinuousLinearMap.fst ℝ ℝ (Fin X.N → ℝ)).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (ContinuousLinearMap.inr ℝ ℝ (Fin X.N → ℝ)).comp ((fderiv ℝ (endH C e) q).comp ((ContinuousLinearMap.inr ℝ (NPar X.B) (ℝ × EndV X)).comp (ContinuousLinearMap.inr ℝ ℝ (EndV X))))

lemma endL_apply (e : PEnd X.B) (q : NPar X.B × ℝ × EndV X) (v : EndV X) : endL C e q v = (v.1.1 + v.2.1, fderiv ℝ (endH C e) q (0, 0, v)) :=
  Prod.ext (add_zero _) (zero_add _)

/-- The part of the value without derivatives of `(v, x)`. -/
def endG (T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)) (e : PEnd X.B) (q : NPar X.B × ℝ × EndV X) : ℝ × (Fin X.N → ℝ) :=
  T (endH C e q, loopC e (ZSp.par X.v₀, q.2.1) + q.2.2.1.2, 0) ((1 / 2 : ℝ) • ((e.sgn * perOf X.B e.pt, 0) + 𝒜.aK (endH C e q) (0, fderiv ℝ (endH C e) q (0, 1, 0))))

theorem contDiff_endL (e : PEnd X.B) : ContDiff ℝ ∞ (endL C e) :=
  contDiff_const.add (contDiff_const.clm_comp (((contDiff_endH C e).fderiv_right (m := ∞) le_rfl).clm_comp contDiff_const))

lemma contDiff_base (e : PEnd X.B) : ContDiff ℝ ∞ fun q : NPar X.B × ℝ × EndV X => ((endH C e q, loopC e (ZSp.par X.v₀, q.2.1) + q.2.2.1.2, 0) : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ)) :=
  (contDiff_endH C e).prodMk ((((contDiff_loopC e).comp (contDiff_const.prodMk contDiff_snd.fst)).add contDiff_snd.snd.fst.snd).prodMk contDiff_const)

theorem contDiff_endG {T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)} (hT : ContDiff ℝ ∞ T) (e : PEnd X.B) : ContDiff ℝ ∞ (endG C T e) :=
  (hT.comp (contDiff_base C e)).clm_apply (ContDiff.const_smul (1 / 2 : ℝ) (contDiff_const.add ((𝒜.contDiff_aK.comp (contDiff_endH C e)).clm_apply
    (contDiff_const.prodMk (((contDiff_endH C e).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)))))

lemma fderiv_endH_per (e : PEnd X.B) (m : NPar X.B) (t : ℝ) (v : EndV X) : fderiv ℝ (endH C e) (m, t + 1, v) = fderiv ℝ (endH C e) (m, t, v) := by
  have h1 : (fun q : NPar X.B × ℝ × EndV X => endH C e (q + (0, 1, 0))) = endH C e := funext fun ⟨m, t, v⟩ => by
    change endH C e (m + 0, t + 1, v + 0) = _
    rw [add_zero, add_zero, endH_per]
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := endH C e) (x := (m, t, v)) ((0, 1, 0) : NPar X.B × ℝ × EndV X)
  rw [h1] at h2
  rw [h2]
  exact congrArg _ (Prod.ext (add_zero m).symm (Prod.ext rfl (add_zero v).symm))

/-- **The coefficients** of the value of the filled section on `∂_s` near the end `e`. -/
def endCoef {T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)} (hT : ContDiff ℝ ∞ T) (e : PEnd X.B) : EndCoef (NPar X.B) (EndV X) (ℝ × (Fin X.N → ℝ)) where
  A q := (T (endH C e q, loopC e (ZSp.par X.v₀, q.2.1) + q.2.2.1.2, 0)).comp ((1 / 2 : ℝ) • endL C e q)
  B q := (T (endH C e q, loopC e (ZSp.par X.v₀, q.2.1) + q.2.2.1.2, 0)).comp ((1 / 2 : ℝ) • (𝒜.aK (endH C e q)).comp (endL C e q))
  g q := endG C T e q - endG C T e (q.1, q.2.1, 0)
  smooth_A := (hT.comp (contDiff_base C e)).clm_comp (ContDiff.const_smul (1 / 2 : ℝ) (contDiff_endL C e))
  smooth_B := (hT.comp (contDiff_base C e)).clm_comp (ContDiff.const_smul (1 / 2 : ℝ) ((𝒜.contDiff_aK.comp (contDiff_endH C e)).clm_comp (contDiff_endL C e)))
  smooth_g := (contDiff_endG C hT e).sub ((contDiff_endG C hT e).comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_const)))
  per_A m t v := by simp only [endL, endH_per, fderiv_endH_per, loopC_per]
  per_B m t v := by simp only [endL, endH_per, fderiv_endH_per, loopC_per]
  per_g m t v := by simp only [endG, endH_per, fderiv_endH_per, loopC_per]
  zero_g m t := sub_self _

/-- **At `v = x = 0` the part without derivatives is `0`**, for `n` near `n₀`. -/
theorem endG_zero (T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)) (e : PEnd X.B) : ∀ᶠ m in 𝓝 (0 : NPar X.B), ∀ t, endG C T e (m, t, 0) = 0 := by
  filter_upwards [endH_zero C e] with m hm t
  have h1 : fderiv ℝ (endH C e) (m, t, 0) (0, 1, 0) = fderiv ℝ (loopC e) (ZSp.par X.v₀ + m, t) (0, 1) := by
    have a1 : HasDerivAt (fun t : ℝ => ((m, t, 0) : NPar X.B × ℝ × EndV X)) (0, 1, 0) t := (hasDerivAt_const t m).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0))
    have a2 := (((contDiff_endH C e).differentiable (by simp)) (m, t, 0)).hasFDerivAt.comp_hasDerivAt t a1
    have a3 : HasDerivAt (fun t : ℝ => ((ZSp.par X.v₀ + m, t) : NPar X.B × ℝ)) (0, 1) t := (hasDerivAt_const t _).prodMk (hasDerivAt_id t)
    have a4 := (((contDiff_loopC e).differentiable (by simp)) (ZSp.par X.v₀ + m, t)).hasFDerivAt.comp_hasDerivAt t a3
    exact a2.unique (a4.congr_of_eventuallyEq (Eventually.of_forall hm))
  rw [endG, hm, h1, hol_loop, smul_zero, map_zero]

/-! ## 4. The value near the puncture -/

/-- A family with the contraction estimate and `s_b(0) → 0` is small for small arguments. -/
lemma small_of_contracts {G V V' : Type*} [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {b₀ : G} {s : G → V → V'} {R : V →L[ℝ] V'} (hs : Contracts s (fun _ => R) b₀) (hs0 : Tendsto (fun b => s b 0) (𝓝 b₀) (𝓝 0)) :
    ∀ η > 0, ∃ r > 0, ∀ᶠ b in 𝓝 b₀, ∀ x, ‖x‖ < r → ‖s b x‖ < η := fun η hη => by
  obtain ⟨r, hr, h1⟩ := hs 1 one_pos
  refine ⟨min r (η / 2 / (‖R‖ + 1)), lt_min hr (by positivity), ?_⟩
  filter_upwards [h1, hs0.eventually (Metric.ball_mem_nhds 0 (half_pos hη))] with b h2 h3 x hx
  have h4 := h2 x 0 (hx.trans_le (min_le_left _ _)) (by rwa [norm_zero])
  rw [sub_zero, one_mul] at h4
  have h5 : ‖x‖ * (‖R‖ + 1) < η / 2 := (lt_div_iff₀ (by positivity)).1 (hx.trans_le (min_le_right _ _))
  have h6 : ‖s b 0‖ < η / 2 := by simpa using h3
  calc ‖s b x‖ = ‖(s b x - s b 0 - R x) + R x + s b 0‖ := by congr 1; abel
    _ ≤ ‖x‖ + ‖R‖ * ‖x‖ + ‖s b 0‖ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h4 (R.le_opNorm x))) le_rfl)
    _ < η := by nlinarith

/-- What holds near the centre of a disc holds for large `s`. -/
lemma exists_large {x : X.Srf.S} {φ : OpenPartialHomeomorph X.Srf.S ℂ} (hφ : X.Srf.IsHolChart φ x) {p : X.Srf.S → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ q : ℝ × ℝ, s₀ ≤ q.1 → p (X.Srf.polar φ q) := by
  have h1 : Tendsto φ.symm (𝓝 0) (𝓝 x) := by
    have h2 := φ.continuousAt_symm (show (0 : ℂ) ∈ φ.target by rw [← hφ.2.1]; exact φ.map_source hφ.1)
    have h3 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
    rw [ContinuousAt, h3] at h2; exact h2
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff.1 (h1.eventually hp)
  refine ⟨max 1 (-Real.log r / (2 * Real.pi) + 1), le_max_left _ _, fun q hq => h4 (y := expPolar q) ?_⟩
  rw [dist_zero_right, norm_expPolar', ← Real.lt_log_iff_exp_lt hr]
  have h5 := (le_max_right _ _).trans hq
  have h6 : -Real.log r < q.1 * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).1 (by linarith)
  linarith

/-- The first component of the map near the end, as a function of `(s, t)`. -/
def endW (e : PEnd X.B) (m : NPar X.B) (v : ℝ × ℝ → EndV X) (q : ℝ × ℝ) : ℝ × (Fin X.N → ℝ) :=
  (e.sgn * perOf X.B e.pt * q.1 + e.cst (ZSp.par X.v₀ + m) + (v q).1.1 + (v q).2.1, endH C e (m, q.2, v q))

theorem hasFDerivAt_endW (e : PEnd X.B) (m : NPar X.B) {v : ℝ × ℝ → EndV X} {q : ℝ × ℝ} (hv : DifferentiableAt ℝ v q) : ∃ L : ℝ × ℝ →L[ℝ] ℝ × (Fin X.N → ℝ), HasFDerivAt (endW C e m v) L q ∧
    L (1, 0) = (e.sgn * perOf X.B e.pt, 0) + endL C e (m, q.2, v q) (fderiv ℝ v q (1, 0)) ∧
    L (0, 1) = (0, fderiv ℝ (endH C e) (m, q.2, v q) (0, 1, 0)) + endL C e (m, q.2, v q) (fderiv ℝ v q (0, 1)) := by
  have h1 := hv.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((m, q.2, v q) : NPar X.B × ℝ × EndV X)) ((0 : ℝ × ℝ →L[ℝ] NPar X.B).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ v q))) q :=
    (hasFDerivAt_const m q).prodMk (hasFDerivAt_snd.prodMk h1)
  have h3 := (((contDiff_endH C e).differentiable (by simp)) (m, q.2, v q)).hasFDerivAt.comp q h2
  have h4 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul (e.sgn * perOf X.B e.pt)).add_const (e.cst (ZSp.par X.v₀ + m))).add h1.fst.fst |>.add h1.snd.fst
  refine ⟨_, h4.prodMk h3, ?_, ?_⟩
  · rw [endL_apply]
    refine Prod.ext ?_ ?_
    · change e.sgn * perOf X.B e.pt * 1 + (fderiv ℝ v q (1, 0)).1.1 + (fderiv ℝ v q (1, 0)).2.1 = e.sgn * perOf X.B e.pt + _
      rw [mul_one, add_assoc]
    · exact (zero_add _).symm
  · rw [endL_apply]
    refine Prod.ext ?_ ?_
    · change e.sgn * perOf X.B e.pt * 0 + (fderiv ℝ v q (0, 1)).1.1 + (fderiv ℝ v q (0, 1)).2.1 = 0 + _
      rw [mul_zero, zero_add, zero_add]
    · change fderiv ℝ (endH C e) (m, q.2, v q) (0, 1, fderiv ℝ v q (0, 1)) = _ + fderiv ℝ (endH C e) (m, q.2, v q) (0, 0, fderiv ℝ v q (0, 1))
      rw [← map_add]
      exact congrArg _ (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (zero_add _).symm))

/-- **The value of the expression `crCo` on `∂_s`** for a map which is `endW` near the end. -/
theorem crCo_end {T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)} (hT : ContDiff ℝ ∞ T) (e : PEnd X.B) {m : NPar X.B} (hm : ∀ t, endG C T e (m, t, 0) = 0) {v : ℝ × ℝ → EndV X} {q : ℝ × ℝ} (hq : 0 ≤ q.1)
    (hv : DifferentiableAt ℝ v q) {W : X.Srf.S → ℝ × (Fin X.N → ℝ)} (hW : ∀ᶠ q' in 𝓝 q, W (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q') = endW C e m v q')
    {w : X.𝓕.DefPar} (hw : (X.strJ w).J (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q) = X.Srf.j.J (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q))
    (hu : emC X.L (X.B.u (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q)) = loopC e (ZSp.par X.v₀, q.2) + (v q).1.2) :
    crCo 𝒜 T w (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q) ((W (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q)).2, emC X.L (X.B.u (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q)), 0) (X.Srf.d W (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q)) (X.Srf.ds (X.𝓕.𝔅.chart e.pt) (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q)) =
      (endCoef C hT e).expr m q.2 (v q) (fderiv ℝ v q (1, 0)) (fderiv ℝ v q (0, 1)) := by
  have hx : e.pt ∈ (endSystem δ X.hB).pts := (mem_pts_iff X.hB).2 (Or.inl e.pt_mem)
  obtain ⟨hh, hball⟩ := X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx)
  set φ := X.𝓕.𝔅.chart e.pt with hφ
  set y := X.Srf.polar φ q with hy
  have ht : expPolar q ∈ φ.target := hball (by rw [mem_closedBall_zero_iff, norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
  have hys : y ∈ φ.source := φ.map_target ht
  have e1 : φ y = expPolar q := φ.right_inv ht
  obtain ⟨L, hL, l1, l2⟩ := hasFDerivAt_endW C e m hv
  -- the map is differentiable
  have hτ0 : tauP q (φ y) = q := by rw [e1]; exact tauP_self q
  have hτ : DifferentiableAt ℝ (tauP q) (φ y) := by rw [e1]; exact (contDiffAt_tauP q).self_of_nhds.differentiableAt (by simp)
  have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y := (hh.smooth _ hys).mdifferentiableAt (by simp)
  have hφt : Tendsto (fun z => tauP q (φ z)) (𝓝 y) (𝓝 q) := by
    have := hτ.continuousAt.tendsto.comp (φ.continuousAt hys).tendsto
    rw [hτ0] at this; exact this
  have hWd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) W y := by
    have c1 : DifferentiableAt ℝ (fun z : ℂ => endW C e m v (tauP q z)) (φ y) := DifferentiableAt.comp (g := endW C e m v) (f := tauP q) (φ y) (by rw [hτ0]; exact hL.differentiableAt) hτ
    have c2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (fun z => endW C e m v (tauP q (φ z))) y := c1.mdifferentiableAt.comp y hφd
    refine c2.congr_of_eventuallyEq ?_
    obtain ⟨-, -, hev⟩ := eventually_disc hx hq
    filter_upwards [hev, hφt.eventually hW] with z c3 c4
    rw [← c4]; exact congrArg W c3.2.2.1
  obtain ⟨d1, d2⟩ := fderiv_polar hh ht hWd
  have hL' : HasFDerivAt (fun q' => W (X.Srf.polar φ q')) L q := hL.congr_of_eventuallyEq hW
  rw [hL'.fderiv, l1] at d1
  rw [hL'.fderiv, l2] at d2
  have hW0 : (W y).2 = endH C e (m, q.2, v q) := congrArg Prod.snd hW.self_of_nhds
  have hsh : shiftInv X.Srf.j (X.strJ w) y = ContinuousLinearMap.id ℝ E2 := by
    have c1 : shiftJ X.Srf.j (X.strJ w) y = 1 := ContinuousLinearMap.ext fun z => shiftJ_eq_id hw z
    rw [shiftInv, c1, Ring.inverse_one]; rfl
  set H := endH C e (m, q.2, v q) with hH
  have k1 : crCo 𝒜 T w y ((W y).2, emC X.L (X.B.u y), 0) (X.Srf.d W y) (X.Srf.ds φ y) =
      T ((W y).2, emC X.L (X.B.u y), 0) ((1 / 2 : ℝ) • (X.Srf.d W y (X.Srf.ds φ y) + 𝒜.aK (W y).2 (X.Srf.d W y (X.Srf.j.J y (X.Srf.ds φ y))))) := by
    change T _ ((1 / 2 : ℝ) • (X.Srf.d W y (shiftInv X.Srf.j (X.strJ w) y _) + 𝒜.aK (W y).2 (X.Srf.d W y ((X.strJ w).J y (shiftInv X.Srf.j (X.strJ w) y _))))) = _
    rw [hsh, hw]; rfl
  refine k1.trans ?_
  rw [← d1, ← d2, hW0, hu]
  have k2 : (endCoef C hT e).g (m, q.2, v q) = endG C T e (m, q.2, v q) := by
    change _ - endG C T e (m, q.2, 0) = _
    rw [hm, sub_zero]
  rw [EndCoef.expr, k2, endG]
  change _ = T _ ((1 / 2 : ℝ) • endL C e (m, q.2, v q) (fderiv ℝ v q (1, 0))) + T _ ((1 / 2 : ℝ) • 𝒜.aK H (endL C e (m, q.2, v q) (fderiv ℝ v q (0, 1)))) + T _ _
  rw [← map_add, ← map_add, map_add (𝒜.aK H), ← smul_add, ← smul_add]
  refine congrArg _ (congrArg _ ?_)
  abel

variable {C}

/-- **The map near the puncture** is `endW`, for the section after the change of variables. -/
theorem coreW_end {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)} (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) (e : PEnd X.B) (hn : e.pt ∉ X.Srf.nodalPts) (b : KPar X) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) {q : ℝ × ℝ} (hq : 1 ≤ q.1)
    (hχ : C.S.χ (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q) = C.S.χ e.pt) {v : ℝ × ℝ → EndV X}
    (hv : v q = ((cvT X.N).symm ((endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q) (ZSp.rest X.v₀)),
      EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q) (kMap 𝒜 h Φ m (x.1.1, x.2)).2)) :
    emC X.L (X.B.u (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q)) = loopC e (ZSp.par X.v₀, q.2) + (v q).1.2 ∧
      coreW C (srcB 𝒜 h Φ m b x) (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q) = endW C e (kMap 𝒜 h Φ m (x.1.1, x.2)).1 v q := by
  classical
  have hx : e.pt ∈ (endSystem δ X.hB).pts := (mem_pts_iff X.hB).2 (Or.inl e.pt_mem)
  have hq0 : 0 ≤ q.1 := zero_le_one.trans hq
  set φ := X.𝓕.𝔅.chart e.pt with hφ
  set y := X.Srf.polar φ q with hy
  have hyd : y ∈ φ.symm '' closedBall 0 1 := polar_mem_image hq0
  have hp : y ∉ X.B.punct := fun h1 => (X.𝓕.𝔅.isDisk X.hB hx).polar_notMem hq0 ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hβ : Real.smoothTransition q.1 = 1 := Real.smoothTransition.one_of_one_le hq
  -- the map at the centre
  have h1 := X.h₀.1 y hp
  rw [mapOf_eq, hy, stdMap_polar X.hB _ e hq0, ← hy] at h1
  have h2 : (X.B.a y, X.L.emb (X.B.u y)) = (endSystem δ X.hB).ev (ℝ × RN X.N) (by norm_num) 0 y (ZSp.rest X.v₀) + stdVal e.sgn (perOf X.B e.pt) (covOf X.B e.pt) (X.L.emb ∘ X.L.γ e.pt) (e.cst (ZSp.par X.v₀)) (e.phase (ZSp.par X.v₀)) q := by
    rw [← h1]; exact congrArg _ ((congrArg (· • _) hβ).trans (one_smul _ _))
  have ha : X.B.a y = (v q).1.1 + (e.sgn * perOf X.B e.pt * q.1 + e.cst (ZSp.par X.v₀)) := by rw [hv]; exact congrArg Prod.fst h2
  have hu : emC X.L (X.B.u y) = loopC e (ZSp.par X.v₀, q.2) + (v q).1.2 := by
    rw [hv, add_comm]
    exact (congrArg (crdN X.N) (congrArg Prod.snd h2)).trans (map_add _ _ _)
  refine ⟨hu, ?_⟩
  -- the section
  have h3 : SecSp.tot C.D (kerIncl X 𝒜 h 0 (kfix C (srcB 𝒜 h Φ m b x)).1.2.2) y =
      (e.cst (ZSp.par X.v₀ + (kMap 𝒜 h Φ m (x.1.1, x.2)).1) - e.cst (ZSp.par X.v₀), C.D.lam 𝒜 (emC X.L (X.B.u y)) (Pi.single e (loopDiff X.L C.κ (ZSp.par X.v₀) e (ZSp.par X.v₀ + (kMap 𝒜 h Φ m (x.1.1, x.2)).1, q.2)))) + (v q).2 := by
    rw [tot_kfix_off _ hp fun q' h4 => Set.disjoint_left.1 (X.𝓕.𝔅.disjoint_disc (Or.inl e.pt_mem) (Or.inr (pairPt_nodal q')) fun h5 => hn (h5 ▸ pairPt_nodal q')) hyd h4]
    rw [SecSp.tot, val_srcB C hΦ, par_srcB C hΦ, hv, hy, C.D.fld_polar 𝒜 _ e hq0]
    exact congrArg (· + _) ((congrArg (· • _) hβ).trans (one_smul _ _))
  rw [coreW, h3, SectionChart.map, endW, endH, hχ, hu, ha]
  refine Prod.ext ?_ rfl
  change (v q).1.1 + _ + (_ - _ + (v q).2.1) = _
  ring

/-- **The value of the filled section near the puncture `e`** on `∂_s`. -/
theorem IsReadSection.value_end {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)} (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ)
    (e : PEnd X.B) (hn : e.pt ∉ X.Srf.nodalPts) : ∃ (T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)) (hT : ContDiff ℝ ∞ T), ∃ s₁ : ℝ, 1 ≤ s₁ ∧ ∃ ε > 0, ∀ᶠ b in 𝓝 (kPar₀ X),
      ∀ x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m, ‖x‖ < ε → ∀ q : ℝ × ℝ, s₁ ≤ q.1 → ∀ v : ℝ × ℝ → EndV X, DifferentiableAt ℝ v q →
      (∀ q', v q' = ((cvT X.N).symm ((endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q') (ZSp.rest X.v₀)),
        EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q') (kMap 𝒜 h Φ m (x.1.1, x.2)).2)) →
      (mapBundle 𝒜 h).ev le_rfl m (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q) (filM Φ f m b x) (X.Srf.ds (X.𝓕.𝔅.chart e.pt) (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q)) =
        (endCoef C hT e).expr (kMap 𝒜 h Φ m (x.1.1, x.2)).1 q.2 (v q) (fderiv ℝ v q (1, 0)) (fderiv ℝ v q (0, 1)) := by
  have hx : e.pt ∈ (endSystem δ X.hB).pts := (mem_pts_iff X.hB).2 (Or.inl e.pt_mem)
  obtain ⟨T, hT, hv⟩ := hf.value_solved
  obtain ⟨s₀, hs₀, hχ⟩ := exists_large (X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx)).1 (C.S.χ_const e.pt (C.S.sub e.pt hx))
  obtain ⟨ε₂, hε₂, hf₂⟩ := eventually_filM hf hΦ m
  -- the conditions near the centre
  have c1 : Tendsto (fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => (kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).1) (𝓝 (kPar₀ X, 0)) (𝓝 0) := by
    have k1 : Continuous fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => (kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).1 := ((kMap 𝒜 h Φ m).continuous.comp (continuous_snd.fst.fst.prodMk continuous_snd.snd)).fst
    have k2 := k1.tendsto (kPar₀ X, 0)
    have k3 : (kMap 𝒜 h Φ m ((0 : NPar X.B), (0 : secM 𝒜 h m))).1 = 0 := congrArg Prod.fst (map_zero (kMap 𝒜 h Φ m))
    exact (congrArg (fun a => Tendsto _ _ (𝓝 a)) k3).mp k2
  have hc2 : X.center.2 = 0 := (congrArg Prod.snd C.fwd_cen).symm
  have c2 : Tendsto (fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => q.2.1.2) (𝓝 (kPar₀ X, 0)) (𝓝 X.center.2) := by
    rw [hc2]; exact (continuous_snd.fst.snd : Continuous fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => q.2.1.2).tendsto _
  have hq := ((tendsto_srcB C hΦ m).eventually (hv.and (eventually_dom C 4))).and ((c1.eventually (endG_zero C T e)).and (c2.eventually (eventually_mem_O X.center_mem)))
  rw [nhds_prod_eq, eventually_prod_iff] at hq
  obtain ⟨pa, ha, pb, hb, hab⟩ := hq
  obtain ⟨ε₁, hε₁, hb'⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨T, hT, s₀ + 1, by linarith, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [ha, hf₂] with b b1 b2 x hxε q hq v hvd hve
  obtain ⟨⟨d1, -, -, -, d4⟩, d5, d6⟩ := hab b1 (hb' (show dist x 0 < ε₁ by rw [dist_zero_right]; exact hxε.trans_le (min_le_left _ _)))
  have hq0 : 0 ≤ q.1 := by linarith
  have hyd : X.Srf.polar (X.𝓕.𝔅.chart e.pt) q ∈ (X.𝓕.𝔅.chart e.pt).symm '' closedBall 0 1 := polar_mem_image hq0
  have hyp : X.Srf.polar (X.𝓕.𝔅.chart e.pt) q ∉ (endSystem δ X.hB).pts := (X.𝓕.𝔅.isDisk X.hB hx).polar_notMem hq0
  have hlow : IsLow X (C.fwd (inclK (srcB 𝒜 h Φ m b x))) (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q) := fun i c z e' h0 => by
    by_contra h1
    have h2 := d4 i h0
    have h3 : 0 ≤ z.1 := by linarith
    rw [neckPt, necks_φ] at e'
    exact Set.disjoint_left.1 (X.𝓕.𝔅.disjoint_disc (Or.inl e.pt_mem) (Or.inr (nodePt_nodal X.hB (i, c))) fun h5 => hn (h5 ▸ nodePt_nodal X.hB (i, c))) hyd (e' ▸ polar_mem_image h3)
  have hχ0 : Fc.χ (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q) = 0 := by
    have h1 : pairInd X e.pt = 0 := funext fun j => if_neg fun ⟨c, h2⟩ => hn (h2 ▸ pairPt_nodal _)
    exact (Fc.cut.disc e.pt hx q hq0).trans (by rw [h1, smul_zero])
  rw [b2 x (hxε.trans_le (min_le_right _ _)), d1 _ hyp hlow _ (Or.inl hχ0), hχ0]
  refine crCo_end C hT e d5 hq0 hvd ?_ ?_ (coreW_end hΦ m e hn b x (by linarith) (hχ q (by linarith)) (hve q)).1
  · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (show s₀ < q.1 by linarith)] with q' hq'
    have hq' : s₀ < q'.1 := hq'
    exact (coreW_end hΦ m e hn b x (hs₀.trans hq'.le) (hχ q' hq'.le) (hve q')).2
  · exact strJ_free (x := (X.center.1, x.1.2)) hx hn d6 (z := expPolar q) (by rw [norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos])

/-- The parameter `n'` and the pair of the decaying part of the map at the centre and the section `x'`, as an affine map of `((n, v), x)`. -/
theorem exists_endAff (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (m : ℕ) (e : PEnd X.B) :
    ∃ (c : NPar X.B × ((endSystem δ X.hB).sp (EndV X) 3 (Nat.le_succ 2)) m) (R : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] NPar X.B × ((endSystem δ X.hB).sp (EndV X) 3 (Nat.le_succ 2)) m),
      ∀ x, (c + R x).1 = (kMap 𝒜 h Φ m (x.1.1, x.2)).1 ∧ ∀ q', endRd (endSystem δ X.hB) (Nat.le_succ 2) (X.𝓕.𝔅.chart e.pt) e.pt 1 (c + R x).2 q' =
        ((cvT X.N).symm ((endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q') (ZSp.rest X.v₀)),
          EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (X.Srf.polar (X.𝓕.𝔅.chart e.pt) q') (kMap 𝒜 h Φ m (x.1.1, x.2)).2) := by
  obtain ⟨w, hw⟩ := ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).mem_smooth_iff.1 hs m
  obtain ⟨i₁, hi₁⟩ := (endSystem δ X.hB).exists_clmOp (Nat.le_succ 2) ((ContinuousLinearMap.inl ℝ (ℝ × (Fin X.N → ℝ)) (ℝ × (Fin X.N → ℝ))).comp ((cvT X.N).symm : ℝ × RN X.N →L[ℝ] ℝ × (Fin X.N → ℝ)))
  obtain ⟨i₂, hi₂⟩ := (endSystem δ X.hB).exists_clmOp (Nat.le_succ 2) (ContinuousLinearMap.inr ℝ (ℝ × (Fin X.N → ℝ)) (ℝ × (Fin X.N → ℝ)))
  let k : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] NPar X.B × secM 𝒜 h m := (kMap 𝒜 h Φ m).comp (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))
  refine ⟨(0, i₁ m w), ((ContinuousLinearMap.fst ℝ _ _).comp k).prod ((i₂ m).comp ((EndBundle.incS (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m).comp ((ContinuousLinearMap.snd ℝ _ _).comp k))), fun x => ⟨zero_add _, fun q' => ?_⟩⟩
  change endRd (endSystem δ X.hB) (Nat.le_succ 2) (X.𝓕.𝔅.chart e.pt) e.pt 1 (i₁ m w + i₂ m (EndBundle.incS (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (kMap 𝒜 h Φ m (x.1.1, x.2)).2)) q' = _
  generalize hU : i₁ m w + i₂ m (EndBundle.incS (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (kMap 𝒜 h Φ m (x.1.1, x.2)).2) = U
  have a1 : (endSystem δ X.hB).ev (EndV X) (Nat.le_succ 2) m e.pt U = 0 := (EndSystem.ev_mem U).2.1 _ e.pt_mem
  rw [endRd, a1, sub_zero, one_mul, one_mul, ← hU, map_add, hi₁, hi₂, ← hw, EndSystem.ev_toBase]
  exact Prod.ext (add_zero _) (zero_add _)

/-- A family which is smooth on every level, after an affine map, is strictly differentiable. -/
lemma strict_affine {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Y Z : ScBanach} {N : ∀ m, P × Y m → Z m} (hN : SmoothLevels Y Z univ N) (m : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : P × Y m) (R : V →L[ℝ] P × Y m) :
    ∃ N' : V →L[ℝ] Z m, HasStrictFDerivAt (fun x => N m (c + R x)) N' 0 :=
  ⟨_, HasStrictFDerivAt.comp (g := N m) (f := fun x => c + R x) 0 (((hN.contDiffOn m).contDiffAt ((isOpen_univ.prod isOpen_univ).mem_nhds ⟨mem_univ _, mem_univ _⟩)).hasStrictFDerivAt (by simp)) (R.hasStrictFDerivAt.const_add _)⟩

/-- A form near a puncture is determined by its values on `∂_s`, in the polar coordinates for `s ≥ s₁`. -/
lemma ev_eq_of_polar (B : (endSystem δ X.hB).EndBundle (ℝ × (Fin X.N → ℝ))) {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) (s₁ : ℝ) :
    ∃ U : Set X.Srf.S, IsOpen U ∧ x₀ ∈ U ∧ ∀ (m : ℕ) (w w' : (B.sp 2 le_rfl) m), (∀ q : ℝ × ℝ, 0 ≤ q.1 → s₁ ≤ q.1 → neckCut (expPolar q) = 1 → ∃ v, B.ev le_rfl m (X.Srf.polar (X.𝓕.𝔅.chart x₀) q) w (X.Srf.ds (X.𝓕.𝔅.chart x₀) (X.Srf.polar (X.𝓕.𝔅.chart x₀) q)) = v ∧
      B.ev le_rfl m (X.Srf.polar (X.𝓕.𝔅.chart x₀) q) w' = B.antiForm (X.𝓕.𝔅.chart x₀) (X.Srf.polar (X.𝓕.𝔅.chart x₀) q) v) → ∀ z ∈ U, B.ev le_rfl m z w = B.ev le_rfl m z w' := by
  have hd := X.𝓕.𝔅.isDisk X.hB hx
  set φ := X.𝓕.𝔅.chart x₀ with hφ
  have h1 : φ ⁻¹' ball 0 (min (Real.exp (-2 * Real.pi)) (Real.exp (-2 * Real.pi * s₁))) ∈ 𝓝 x₀ :=
    (φ.continuousAt hd.hol.1).preimage_mem_nhds (by rw [hd.hol.2.1]; exact ball_mem_nhds _ (by positivity))
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem h1 (φ.open_source.mem_nhds hd.hol.1))
  refine ⟨U, hUo, hyU, fun m w w' hw z hz => ?_⟩
  by_cases hzy : z = x₀
  · rw [hzy, (B.ev_mem_forms w).1.zero _ hx, (B.ev_mem_forms w').1.zero _ hx]
  obtain ⟨hz1, hz2⟩ := hU hz
  have hz3 : ‖φ z‖ < min (Real.exp (-2 * Real.pi)) (Real.exp (-2 * Real.pi * s₁)) := mem_ball_zero_iff.1 hz1
  obtain ⟨q, hq, rfl⟩ := hd.exists_polar (y := z) ⟨φ z, mem_closedBall_zero_iff.2 ((hz3.le.trans (min_le_left _ _)).trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))), φ.left_inv hz2⟩ hzy
  have hq2 := hd.apply_polar hq
  rw [hq2] at hz3
  have hq1 : s₁ ≤ q.1 := by
    have h2 := hz3.trans_le (min_le_right _ _)
    rw [norm_expPolar', Real.exp_lt_exp] at h2
    nlinarith [Real.pi_pos]
  obtain ⟨v, a1, a2⟩ := hw q hq hq1 (neckCut_eq_one (hz3.le.trans (min_le_left _ _)))
  rw [a2, ← a1]
  exact (antiForm_eq (B.ev_mem_forms w).1 (hd.polar_notMem hq) hd.hol hz2 (by rw [hq2]; exact expPolar_ne _)).symm

/-- **Near a puncture which is not a nodal point the filled section on the level `m` is given by a map of `((n, v), x)` alone**, which is strictly differentiable at `0`. The hypothesis `hs`: the map at the centre is of all classes. -/
theorem IsReadSection.exists_end_map {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)} (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)
    (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (m : ℕ) {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) (hn : x₀ ∉ X.Srf.nodalPts) :
    ∃ (N : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m → ((mapBundle 𝒜 h).sp 2 le_rfl) m) (N' : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) m), HasStrictFDerivAt N N' 0 ∧
      ∃ U : Set X.Srf.S, IsOpen U ∧ x₀ ∈ U ∧ ∃ ε > 0, ∀ᶠ b in 𝓝 (kPar₀ X), ∀ x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m, ‖x‖ < ε → ∀ z ∈ U,
        (mapBundle 𝒜 h).ev le_rfl m z (filM Φ f m b x) = (mapBundle 𝒜 h).ev le_rfl m z (N x) := by
  obtain ⟨e, rfl⟩ := PEnd.exists_pt (((mem_pts_iff X.hB).1 hx).resolve_right hn)
  have hd := X.𝓕.𝔅.isDisk X.hB hx
  set φ := X.𝓕.𝔅.chart e.pt with hφ
  obtain ⟨T, hT, s₁, hs₁, ε, hε, hv⟩ := hf.value_end hΦ m e hn
  obtain ⟨N₁, hN₁, hNv⟩ := exists_endForm₁ (mapBundle 𝒜 h) hd hx (isCut_neckCut hx) (endCoef C hT e)
  obtain ⟨c, R, hR⟩ := exists_endAff Φ hs m e
  obtain ⟨N', hN'⟩ := strict_affine hN₁ m c R
  obtain ⟨U, hU, hxU, hUv⟩ := ev_eq_of_polar (mapBundle 𝒜 h) hx s₁
  refine ⟨_, N', hN', U, hU, hxU, ε, hε, hv.mono fun b hb x hxε => hUv m _ _ fun q hq hq1 hκ => ?_⟩
  obtain ⟨h7, h4⟩ := hR x
  have h3 := hNv m (c + R x).1 (c + R x).2 q hq
  rw [hκ, one_smul] at h3
  exact ⟨_, hb x hxε q hq1 _ (differentiableAt_endRd (Nat.le_succ 2) le_rfl hd (c + R x).2 (by rw [one_mul]; exact hq)) h4,
    h3.trans (congrArg _ (congrArg (fun p => (endCoef C hT e).expr p _ _ _ _) h7))⟩

/-- **The estimate for the filled section near the punctures which are not nodal points**, after a substitution `x ↦ s_b(x)` of the variables. -/
theorem IsReadSection.coreLocalAt_filM_end {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)} (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)
    (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (m : ℕ) {C' E' : Type*} [NormedAddCommGroup C'] [NormedSpace ℝ C'] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {s : KPar X → C' × E' → (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m} {R : C' × E' →L[ℝ] (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m} (hsc : Contracts s (fun _ => R) (kPar₀ X)) (hs0 : Tendsto (fun b => s b 0) (𝓝 (kPar₀ X)) (𝓝 0))
    {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) (hn : x₀ ∉ X.Srf.nodalPts) : CoreLocalAt (mapBundle 𝒜 h) le_rfl m (kPar₀ X) (fun b x => filM Φ f m b (s b x)) x₀ := by
  obtain ⟨N, N', hN, U, hU, hxU, ε, hε, he⟩ := hf.exists_end_map hΦ hs m hx hn
  have hsm := small_of_contracts hsc hs0
  refine ⟨U, hU, hxU, fun b x => N (s b x), fun _ => (N'.comp R).comp (ContinuousLinearMap.inl ℝ C' E'), (N'.comp R).comp (ContinuousLinearMap.inr ℝ C' E'), Fredholm.StrongAt.const _, ?_, ?_⟩
  · have e1 : ((N'.comp R).comp (ContinuousLinearMap.inl ℝ C' E')).coprod ((N'.comp R).comp (ContinuousLinearMap.inr ℝ C' E')) = N'.comp R := ContinuousLinearMap.ext fun x => by
      change N' (R (x.1, 0)) + N' (R (0, x.2)) = N' (R x)
      rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    beta_reduce
    rw [e1]
    intro η hη
    obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff.1 (hN.isLittleO.def (show 0 < η / (2 * (‖R‖ + 1)) by positivity))
    obtain ⟨r₂, hr₂, h2⟩ := hsc (min 1 (η / (2 * (‖N'‖ + 1)))) (by positivity)
    obtain ⟨r₃, hr₃, h3⟩ := hsm r₁ hr₁
    refine ⟨min r₂ r₃, lt_min hr₂ hr₃, ?_⟩
    filter_upwards [h2, h3] with b k2 k3 x x' hx hx'
    have l2 := k2 x x' (hx.trans_le (min_le_left _ _)) (hx'.trans_le (min_le_left _ _))
    have l1 := h1 (y := (s b x, s b x')) (by rw [Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt (k3 x (hx.trans_le (min_le_right _ _))) (k3 x' (hx'.trans_le (min_le_right _ _))))
    simp only at l1
    have l3 : ‖s b x - s b x'‖ ≤ (‖R‖ + 1) * ‖x - x'‖ := by
      calc ‖s b x - s b x'‖ = ‖(s b x - s b x' - R (x - x')) + R (x - x')‖ := by congr 1; abel
        _ ≤ 1 * ‖x - x'‖ + ‖R‖ * ‖x - x'‖ := (norm_add_le _ _).trans (add_le_add (l2.trans (by gcongr; exact min_le_left _ _)) (R.le_opNorm _))
        _ = _ := by ring
    have l4 : ‖N' (s b x - s b x' - R (x - x'))‖ ≤ η / 2 * ‖x - x'‖ := by
      calc _ ≤ ‖N'‖ * (η / (2 * (‖N'‖ + 1)) * ‖x - x'‖) := (N'.le_opNorm _).trans (by gcongr; exact l2.trans (by gcongr; exact min_le_right _ _))
        _ ≤ (‖N'‖ + 1) * (η / (2 * (‖N'‖ + 1)) * ‖x - x'‖) := by gcongr; linarith
        _ = _ := by field_simp
    calc ‖N (s b x) - N (s b x') - N' (R (x - x'))‖ = ‖(N (s b x) - N (s b x') - N' (s b x - s b x')) + N' (s b x - s b x' - R (x - x'))‖ := by rw [map_sub N' (s b x - s b x')]; congr 1; abel
      _ ≤ η / (2 * (‖R‖ + 1)) * ((‖R‖ + 1) * ‖x - x'‖) + η / 2 * ‖x - x'‖ := (norm_add_le _ _).trans (add_le_add (l1.trans (by gcongr)) l4)
      _ = η * ‖x - x'‖ := by field_simp; ring
  · obtain ⟨r, hr, h1⟩ := hsm ε hε
    refine ⟨r, hr, ?_⟩
    filter_upwards [he, h1] with b b1 b2 x hx z hz using b1 _ (b2 x hx) z hz

end SFT.Filler
