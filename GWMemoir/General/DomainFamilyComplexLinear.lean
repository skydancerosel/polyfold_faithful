import GWMemoir.General.DomainFamilyFrozenFamily

/-!
# The partial Kodaira differential is complex linear for the logarithmic gluing profile

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Definition 2.12 and Theorem 2.13, pp. 18–20.

For the logarithmic gluing profile the plumbing constant is the gluing parameter.  In the coordinate `z` of a frozen
neck the structure `j*(b, w)` is the pull-back of the standard structure by `z ↦ z exp(χ(|z|) ℓ)`,
`ℓ = log((a₀ + b)/a₀)`, which depends holomorphically on `b`; outside of the necks it is `j(v₀ + w)`.  So the
derivative of `j*` at `0` satisfies `Dj*(i(b, w)) = j ∘ Dj*(b, w)`, if the deformation has this property, as in
Proposition 2.7.

## Main results

* `fderiv_smul_I_of_conj`, `fderiv_smul_I_of_push`: the derivative of a family of conjugate structures.
* `FrozenBase.fderiv_K_smul_I`: the structures `K(k, c)` on the frozen surface.
* **`LocalFamily.KSfield_frozenJ_smul_I`**: `Dj*(0)(iδ) = i Dj*(0)δ`.
* **`LocalFamily.pks_frozenFamily_smul_I`**: the partial Kodaira differential is complex linear.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Complex

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

/-! ## 1. Linear algebra -/

section Algebra

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

/-- If `A_w S N_w = i A_w S`, with `A_w` complex differentiable in `w` and `A_0 = 1`, then `N'(iδ) = N_0 N'(δ)`. -/
theorem fderiv_smul_I_of_conj {A : W → ℂ →L[ℝ] ℂ} {N : W → E2 →L[ℝ] E2} {S : E2 →L[ℝ] ℂ} {w₀ : W}
    (hA : DifferentiableAt ℂ A w₀) (hA0 : A w₀ = ContinuousLinearMap.id ℝ ℂ) (hN : DifferentiableAt ℝ N w₀)
    (hS : Injective S) (h : ∀ᶠ w in 𝓝 w₀, ∀ v, A w (S (N w v)) = I * A w (S v)) (δ : W) (v : E2) :
    fderiv ℝ N w₀ (I • δ) v = N w₀ (fderiv ℝ N w₀ δ v) := by
  have hAr : HasFDerivAt A ((fderiv ℂ A w₀).restrictScalars ℝ) w₀ := hA.hasFDerivAt.restrictScalars ℝ
  have h0 : ∀ v, S (N w₀ v) = I * S v := fun v => by
    have := h.self_of_nhds v; rwa [hA0] at this
  have key : ∀ δ v, fderiv ℂ A w₀ δ (S (N w₀ v)) + S (fderiv ℝ N w₀ δ v) = I * fderiv ℂ A w₀ δ (S v) := by
    intro δ v
    have h1 : HasFDerivAt (fun w => S (N w v)) _ w₀ :=
      S.hasFDerivAt.comp w₀ (hN.hasFDerivAt.clm_apply (hasFDerivAt_const v w₀))
    have h2 := hAr.clm_apply h1
    have h3 := (hAr.clm_apply (hasFDerivAt_const (S v) w₀)).const_mul I
    have h4 := h2.unique (h3.congr_of_eventuallyEq (h.mono fun w hw => hw v))
    have h5 := congrArg (fun L : W →L[ℝ] ℂ => L δ) h4
    simp [hA0] at h5
    linear_combination h5
  have h1 : ∀ x, fderiv ℂ A w₀ (I • δ) x = I * fderiv ℂ A w₀ δ x := fun x => by
    rw [map_smul]; rfl
  refine hS ?_
  have h2 := key (I • δ) v
  have h3 := key δ v
  rw [h1, h1] at h2
  rw [h0 (fderiv ℝ N w₀ δ v)]
  linear_combination h2 - I * h3

/-- If `S N_w = M_w S` and `M'(iδ) = M_0 M'(δ)`, then `N'(iδ) = N_0 N'(δ)`. -/
theorem fderiv_smul_I_of_push {N M : W → E2 →L[ℝ] E2} {S : E2 →L[ℝ] E2} {w₀ : W} (hN : DifferentiableAt ℝ N w₀)
    (hM : DifferentiableAt ℝ M w₀) (hS : Injective S) (h : ∀ᶠ w in 𝓝 w₀, ∀ v, S (N w v) = M w (S v)) (δ : W)
    (hI : ∀ u, fderiv ℝ M w₀ (I • δ) u = M w₀ (fderiv ℝ M w₀ δ u)) (v : E2) :
    fderiv ℝ N w₀ (I • δ) v = N w₀ (fderiv ℝ N w₀ δ v) := by
  have key : ∀ δ v, S (fderiv ℝ N w₀ δ v) = fderiv ℝ M w₀ δ (S v) := by
    intro δ v
    have h1 : HasFDerivAt (fun w => S (N w v)) _ w₀ :=
      S.hasFDerivAt.comp w₀ (hN.hasFDerivAt.clm_apply (hasFDerivAt_const v w₀))
    have h2 := hM.hasFDerivAt.clm_apply (hasFDerivAt_const (S v) w₀)
    have h5 := congrArg (fun L : W →L[ℝ] E2 => L δ) (h1.unique (h2.congr_of_eventuallyEq (h.mono fun w hw => hw v)))
    simpa using h5
  refine hS ?_
  rw [key, hI, h.self_of_nhds, key]

end Algebra

/-! ## 2. The derivative of the twist -/

/-- The derivative of the twist `z ↦ z exp(χ(|z|) ℓ)` at `z₀`. -/
def twistDeriv (r : ℝ) (z₀ ℓ : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.exp (twistCut r z₀ * ℓ) • ContinuousLinearMap.id ℝ ℂ +
    (z₀ * (ℓ * Complex.exp (twistCut r z₀ * ℓ))) • ofRealCLM.comp (fderiv ℝ (twistCut r) z₀)

lemma differentiableAt_twistCut {r : ℝ} {z₀ : ℂ} (hz : z₀ ≠ 0) : DifferentiableAt ℝ (twistCut r) z₀ := by
  have h1 : ContDiffAt ℝ ∞ (twistCut r) z₀ :=
    Real.smoothTransition.contDiffAt.comp z₀
      (((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz)).div_const _)
  exact h1.differentiableAt (by simp)

lemma hasFDerivAt_twistMap {r : ℝ} {z₀ : ℂ} (hz : z₀ ≠ 0) (ℓ : ℂ) :
    HasFDerivAt (twistMap r ℓ) (twistDeriv r z₀ ℓ) z₀ := by
  have h1 : HasFDerivAt (fun z => (twistCut r z : ℂ)) (ofRealCLM.comp (fderiv ℝ (twistCut r) z₀)) z₀ :=
    ofRealCLM.hasFDerivAt.comp z₀ (differentiableAt_twistCut hz).hasFDerivAt
  have h2 : HasFDerivAt (fun z => Complex.exp ((twistCut r z : ℂ) * ℓ)) _ z₀ := (h1.mul_const ℓ).cexp
  refine ((hasFDerivAt_id z₀).mul h2).congr_fderiv ?_
  ext <;> simp [twistDeriv] <;> ring

lemma twistDeriv_zero (r : ℝ) (z₀ : ℂ) : twistDeriv r z₀ 0 = ContinuousLinearMap.id ℝ ℂ := by
  simp [twistDeriv]

lemma differentiable_twistDeriv (r : ℝ) (z₀ : ℂ) : Differentiable ℂ (twistDeriv r z₀) := by
  have h1 : Differentiable ℂ fun ℓ : ℂ => Complex.exp (twistCut r z₀ * ℓ) := by fun_prop
  have h2 : Differentiable ℂ fun ℓ : ℂ => z₀ * (ℓ * Complex.exp (twistCut r z₀ * ℓ)) := by fun_prop
  exact (h1.smul_const _).add (h2.smul_const _)

/-! ## 3. The structures on the frozen surface -/

namespace FrozenBase

variable {m : ℕ} {X Y : NodalSurface m} {B : FrozenBase X Y} (T : TwistFamily B.𝒟 B.c₀)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

/-- **The derivative of `K(k, c)`** along a family with `c` holomorphic and `Dk(iδ) = k ∘ Dk(δ)`. -/
theorem fderiv_K_smul_I {τ : W → GluePar B.𝒟} {w₀ : W} (h0 : τ w₀ = (⟨B.k₀, B.agrees⟩, B.c₀))
    (h1 : SmoothJ (fun w => (τ w).1.1) w₀) (h2 : ContDiffAt ℝ ∞ (fun w => (τ w).2.1) w₀)
    (h3 : DifferentiableAt ℂ (fun w => (τ w).2.1) w₀) {δ : W}
    (hI : ∀ p u, fderiv ℝ (fun w => (τ w).1.1.J p) w₀ (I • δ) u =
      (τ w₀).1.1.J p (fderiv ℝ (fun w => (τ w).1.1.J p) w₀ δ u)) (y : Y.S) (v : E2) :
    fderiv ℝ (fun w => (K T (τ w)).J y) w₀ (I • δ) v =
      (K T (τ w₀)).J y (fderiv ℝ (fun w => (K T (τ w)).J y) w₀ δ v) := by
  have hc0 : (τ w₀).2.1 = B.c₀.1 := by rw [h0]
  have hV : (τ w₀).2.1 ∈ T.V := by rw [hc0]; exact T.mem
  have hK : DifferentiableAt ℝ (fun w => (K T (τ w)).J y) w₀ :=
    (SmoothFamilyAt.contDiffAt (smoothJ_K T hV h1 h2) y).differentiableAt (by simp)
  have hVe : ∀ᶠ w in 𝓝 w₀, (τ w).2.1 ∈ T.V := h2.continuousAt.eventually (T.isOpen.mem_nhds hV)
  obtain ⟨p, hp, rfl⟩ := B.exists_q y
  have hint : ∀ᶠ w in 𝓝 w₀, Intertwines (K T (τ w)) (τ w).1.1 (fun y => T.Φ (τ w).2.1 (B.sec hp y)) (B.q p) :=
    hVe.mono fun w hw => (eventually_intertwines_sec T hp).self_of_nhds (τ w) hw
  have hsec := (contMDiffAt_sec hp).continuousAt
  rw [ContinuousAt, sec_q hp] at hsec
  obtain ⟨S, hS, hSi⟩ := immersive_sec hp
  by_cases hf : B.Free p
  · -- outside of the frozen discs
    refine fderiv_smul_I_of_push (S := S) hK
      ((SmoothFamilyAt.contDiffAt h1 p).differentiableAt (by simp)) hSi ?_ δ (hI p) v
    have hfree : ∀ᶠ y in 𝓝 (B.q p), B.Free (B.sec hp y) := hsec.eventually (B.isOpen_free.mem_nhds hf)
    filter_upwards [hint] with w ⟨T', a1, a2⟩ v
    have a3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => T.Φ (τ w).2.1 (B.sec hp y)) (B.q p) S :=
      hS.congr_of_eventuallyEq (hfree.mono fun y hy => T.off _ _ hy)
    have a4 : T' = S := hasMFDerivAt_unique a1 a3
    have a5 := a2 v
    rw [a4] at a5
    dsimp only at a5
    rwa [sec_q hp, T.off _ _ hf] at a5
  · -- in a frozen disc
    obtain ⟨x, hx0, hx⟩ : ∃ x, B.c₀.at' x ≠ 0 ∧ p ∈ B.𝒟.cdisk x 1 := by
      by_contra h; push Not at h; exact hf h
    set φ := B.𝒟.chart x with hφdef
    have hφ : HolChart X.j φ := ⟨(B.𝒟.hol x).smooth, (B.𝒟.hol x).smooth_symm, (B.𝒟.hol x).holo⟩
    have hr0 : 0 < ‖B.c₀.at' x‖ := norm_pos_iff.2 hx0
    have hr1 : ‖B.c₀.at' x‖ < 1 := B.c₀.norm_lt x
    have hz : φ p ≠ 0 := fun h => hp x hx0 ⟨hx.1, by
      change ‖φ p‖ ≤ _; rw [h, norm_zero]; exact norm_nonneg _⟩
    let ell : W → ℂ := fun w => Complex.log ((τ w).2.1 (nodeOf x) / B.c₀.at' x)
    have hell0 : ell w₀ = 0 := by
      change Complex.log ((τ w₀).2.1 (nodeOf x) / B.c₀.at' x) = 0
      rw [hc0]
      change Complex.log (B.c₀.at' x / B.c₀.at' x) = 0
      rw [div_self hx0, Complex.log_one]
    have hell : DifferentiableAt ℂ ell w₀ := by
      have h4 : DifferentiableAt ℂ (fun w => (τ w).2.1 (nodeOf x)) w₀ := differentiableAt_pi.1 h3 (nodeOf x)
      have h5 : DifferentiableAt ℂ (fun w => (τ w).2.1 (nodeOf x) / B.c₀.at' x) w₀ := by
        simp only [div_eq_mul_inv]; exact h4.mul_const _
      refine h5.clog ?_
      rw [hc0]
      change B.c₀.at' x / B.c₀.at' x ∈ _
      rw [div_self hx0]; exact Complex.one_mem_slitPlane
    -- the twist in the coordinate, near `p`
    have htw : ∀ᶠ p' in 𝓝 p, ∀ c ∈ T.V, φ (T.Φ c p') =
        twistMap ‖B.c₀.at' x‖ (Complex.log (c (nodeOf x) / B.c₀.at' x)) (φ p') := by
      have a1 : ∀ᶠ p' in 𝓝 p, ∀ x', x' ≠ x → p' ∉ B.𝒟.cdisk x' 1 := eventually_all.2 fun x' => by
        by_cases h : x' = x
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · filter_upwards [(SmallDiskStructure.isClosed_cdisk (𝒟 := B.𝒟) x' le_rfl).isOpen_compl.mem_nhds
            fun h' => h (SmallDiskStructure.eq_of_mem h' hx)] with p' h' _ using h'
      filter_upwards [a1, φ.open_source.mem_nhds hx.1] with p' a2 a3 c hc
      by_cases h : p' ∈ B.𝒟.cdisk x 1
      · exact (T.disc c hc x p' hx0 h).2
      · rw [T.off c p' fun x' _ => by
          by_cases h' : x' = x
          · rw [h']; exact h
          · exact a2 x' h']
        refine (twistMap_of_one_le hr1 hr0 _ (le_of_lt ?_)).symm
        by_contra h'
        exact h ⟨a3, not_lt.1 h'⟩
    have hS' : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => φ (B.sec hp y)) (B.q p) ((dc φ p).comp S) := by
      refine HasMFDerivAt.comp (I' := 𝓘(ℝ, E2)) (B.q p) (g := φ) (f := B.sec hp) ?_ hS
      rw [sec_q hp]; exact hφ.smoothChart.hasMFDerivAt hx.1
    refine fderiv_smul_I_of_conj (A := fun w => twistDeriv ‖B.c₀.at' x‖ (φ p) (ell w)) (S := (dc φ p).comp S)
      ((differentiable_twistDeriv _ _ _).comp w₀ hell) (by rw [hell0]; exact twistDeriv_zero _ _) hK ?_ ?_ δ v
    · intro u u' h
      have h' : dci φ p (dc φ p (S u)) = dci φ p (dc φ p (S u')) := congrArg (dci φ p) h
      rw [hφ.smoothChart.dci_dc hx.1, hφ.smoothChart.dci_dc hx.1] at h'
      exact hSi h'
    · filter_upwards [hint, hVe] with w ⟨T', a1, a2⟩ hw v
      have hd := (T.disc _ hw x p hx0 hx).1
      have b1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => φ (T.Φ (τ w).2.1 (B.sec hp y))) (B.q p)
          ((dc φ (T.Φ (τ w).2.1 p)).comp T') := by
        refine HasMFDerivAt.comp (I' := 𝓘(ℝ, E2)) (B.q p) (g := φ)
          (f := fun y => T.Φ (τ w).2.1 (B.sec hp y)) ?_ a1
        rw [sec_q hp]; exact hφ.smoothChart.hasMFDerivAt hd.1
      have b2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => φ (T.Φ (τ w).2.1 (B.sec hp y))) (B.q p)
          ((twistDeriv ‖B.c₀.at' x‖ (φ p) (ell w)).comp ((dc φ p).comp S)) := by
        have b3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (twistMap ‖B.c₀.at' x‖ (ell w)) (φ (B.sec hp (B.q p)))
            (twistDeriv ‖B.c₀.at' x‖ (φ p) (ell w)) := by
          rw [sec_q hp]; exact (hasFDerivAt_twistMap hz _).hasMFDerivAt
        exact (HasMFDerivAt.comp (I' := 𝓘(ℝ, ℂ)) (B.q p) (f := fun y => φ (B.sec hp y)) b3 hS').congr_of_eventuallyEq
          ((hsec.eventually htw).mono fun y hy => hy _ hw)
      have b4 : ∀ u, dc φ (T.Φ (τ w).2.1 p) (T' u) =
          twistDeriv ‖B.c₀.at' x‖ (φ p) (ell w) (dc φ p (S u)) := fun u =>
        congrArg (fun L : E2 →L[ℝ] ℂ => L u) (hasMFDerivAt_unique b1 b2)
      have b5 := a2 v
      dsimp only at b5
      rw [sec_q hp, (τ w).1.2 x _ hd] at b5
      change twistDeriv ‖B.c₀.at' x‖ (φ p) (ell w) (dc φ p (S _)) =
        I * twistDeriv ‖B.c₀.at' x‖ (φ p) (ell w) (dc φ p (S v))
      rw [← b4, ← b4, b5]
      exact hφ.holo _ hd.1 _

end FrozenBase

/-! ## 4. The partial Kodaira differential -/

namespace LocalFamily

open FrozenBase

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} (hs : F.Short .logarithmic) (o₀ : F.O)

/-- **`Dj*(0)(iδ) = i Dj*(0)δ`** for the structures `j*(b, w)` on `α_{o₀}`. -/
theorem KSfield_frozenJ_smul_I (h𝔡 : F.𝔡.IsStronglyComplex)
    (h : SmoothJ (frozenJ hs o₀) 0) (δ : F.Npar o₀ × F.𝔡.E) :
    KSfield (frozenJ hs o₀) h (I • δ) = I • KSfield (frozenJ hs o₀) h δ := by
  classical
  let τ : F.Npar o₀ × F.𝔡.E → F.O := fun w => if h : addPar o₀ w ∈ F.O then ⟨_, h⟩ else o₀
  have h2 : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), addPar o₀ w ∈ F.O :=
    (contDiff_addPar o₀).continuous.continuousAt.eventually (by
      rw [addPar_zero]; exact F.isOpen_O.mem_nhds o₀.2)
  have h6 : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), (τ w).1 = addPar o₀ w ∧
      frozenJ hs o₀ w = K (frozenTwist hs o₀) (F.gpar .logarithmic (τ w)) := by
    filter_upwards [h2] with w h
    have e : τ w = ⟨_, h⟩ := dif_pos h
    exact ⟨by rw [e], by rw [e]; exact dif_pos h⟩
  have hτ0 : τ 0 = o₀ := Subtype.ext (h6.self_of_nhds.1.trans (addPar_zero o₀))
  have h7 : ContDiffAt ℝ ∞ (fun w => (τ w).1) 0 :=
    (contDiff_addPar o₀).contDiffAt.congr_of_eventuallyEq (h6.mono fun _ h => h.1)
  obtain ⟨h8, h9⟩ := smooth_gpar hs h7
  have h10 : DifferentiableAt ℂ (fun w => (F.gpar .logarithmic (τ w)).2.1) 0 := by
    refine differentiableAt_pi.2 fun e => ?_
    have h11 : DifferentiableAt ℂ (fun w : F.Npar o₀ × F.𝔡.E => (twoScale.1 : ℂ) ^ 2 * (addPar o₀ w).1 e) 0 := by
      refine DifferentiableAt.const_mul (DifferentiableAt.const_add _ ?_) _
      exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α.X.nodes => ℂ) e).comp
        (F.Npar o₀).subtypeL).comp (ContinuousLinearMap.fst ℂ (F.Npar o₀) F.𝔡.E)).differentiableAt
    refine h11.congr_of_eventuallyEq (h6.mono fun w hw => ?_)
    refine (innerPar_val (hs (τ w)) e).trans ?_
    rw [c, GluingProfile.par_val]
    exact congrArg (fun o : F.Param => (twoScale.1 : ℂ) ^ 2 * o.1 e) hw.1
  have hk : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∀ p,
      (F.gpar .logarithmic (τ w)).1.1.J p = (F.𝔡.j (o₀.1.2 + w.2)).J p := h6.mono fun w hw p => by
    change (F.𝔡.j (τ w).1.2).J p = _
    rw [hw.1]; rfl
  have hI : ∀ p u, fderiv ℝ (fun w => (F.gpar .logarithmic (τ w)).1.1.J p) 0 (I • δ) u =
      (F.gpar .logarithmic (τ 0)).1.1.J p (fderiv ℝ (fun w => (F.gpar .logarithmic (τ w)).1.1.J p) 0 δ u) := by
    intro p u
    have e : (fun w => (F.gpar .logarithmic (τ w)).1.1.J p) =ᶠ[𝓝 (0 : F.Npar o₀ × F.𝔡.E)]
        fun w => (F.𝔡.j (o₀.1.2 + w.2)).J p := hk.mono fun w hw => hw p
    have a1 : HasFDerivAt (fun v => (F.𝔡.j v).J p) (fderiv ℝ (fun v => (F.𝔡.j v).J p) o₀.1.2)
        (o₀.1.2 + (0 : F.Npar o₀ × F.𝔡.E).2) := by
      have : o₀.1.2 + (0 : F.Npar o₀ × F.𝔡.E).2 = o₀.1.2 := add_zero _
      rw [this]
      exact ((SmoothFamilyAt.contDiffAt (F.smoothJ o₀) p).differentiableAt (by simp)).hasFDerivAt
    have a2 : HasFDerivAt (fun w : F.Npar o₀ × F.𝔡.E => (F.𝔡.j (o₀.1.2 + w.2)).J p)
        ((fderiv ℝ (fun v => (F.𝔡.j v).J p) o₀.1.2).comp (ContinuousLinearMap.snd ℝ (F.Npar o₀) F.𝔡.E)) 0 :=
      HasFDerivAt.comp (0 : F.Npar o₀ × F.𝔡.E) (g := fun v => (F.𝔡.j v).J p)
        (f := fun w : F.Npar o₀ × F.𝔡.E => o₀.1.2 + w.2) a1 (hasFDerivAt_snd.const_add _)
    rw [e.fderiv_eq, a2.fderiv, hk.self_of_nhds p]
    have a3 := congrArg (fun A : Omega01 (F.𝔡.j o₀.1.2) => A.val p u) (h𝔡 o₀.1.2 (F.v_mem o₀) δ.2)
    rw [Omega01.smul_apply, KSfield_apply, KSfield_apply, I_re, I_im, zero_smul, one_smul, zero_add] at a3
    have a4 : o₀.1.2 + (0 : F.Npar o₀ × F.𝔡.E).2 = o₀.1.2 := add_zero _
    rw [a4]
    exact a3
  have key := fderiv_K_smul_I (frozenTwist hs o₀) (τ := fun w => F.gpar .logarithmic (τ w)) (w₀ := 0)
    (congrArg (F.gpar .logarithmic) hτ0) h8 h9 h10 hI
  refine Omega01.ext fun y v => ?_
  rw [Omega01.smul_apply, KSfield_apply, KSfield_apply, I_re, I_im, zero_smul, one_smul, zero_add]
  have e : (fun w => (frozenJ hs o₀ w).J y) =ᶠ[𝓝 0]
      fun w => (K (frozenTwist hs o₀) (F.gpar .logarithmic (τ w))).J y := h6.mono fun w hw => by
    dsimp only; rw [hw.2]
  rw [e.fderiv_eq, h6.self_of_nhds.2]
  exact key y v

/-- **The partial Kodaira differential is complex linear** for the logarithmic gluing profile, if `𝔡` satisfies
`Dj(v)(iδ) = j(v) ∘ Dj(v)δ` as in Proposition 2.7. -/
theorem pks_frozenFamily_smul_I (h𝔡 : F.𝔡.IsStronglyComplex) (w : F.Npar o₀ × F.𝔡.E) :
    (frozenFamily hs o₀).pks (I • w) = I • (frozenFamily hs o₀).pks w := by
  refine (congrArg (H1.mk _ _) (KSfield_frozenJ_smul_I hs o₀ h𝔡 (frozenFamily hs o₀).smooth w)).trans ?_
  exact map_smul (imDbar (frozenJ hs o₀ 0) (F.surf .logarithmic o₀).Z).mkQ I _

end LocalFamily

end GWMemoir.General
