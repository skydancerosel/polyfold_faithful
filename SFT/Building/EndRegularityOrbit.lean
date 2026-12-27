import SFT.Building.EndRegularityFrame
import SFT.Building.InteriorRegularity
import SFT.Filler.TubeMaps

/-!
# Regularity at the periodic orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3, Definition 18.21 and §18.3; HWZ, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, Proposition 4.18, for the corresponding statement at the nodal points.

* `exists_tubeFun`: a smooth map `Ψ : Q → ℝ^d`, `d = dim Q`, which is the coordinate of a tube near the orbit, an endomorphism `𝐉` of `ℝ × ℝ^d` which corresponds to `J̃`, and the inverse
  for functions.
* `emb_polar_equation`: the equation `V_s + 𝐉(V) V_t = 2 e(∂_s)` for `V = (a, Ψ ∘ u)`, `e = ½ (T ũ + J̃ T ũ j)`.
* **`hasEnd_succ`**, **`hasOrbitRegularity`**: a map of class `(k, δ)` at a puncture, asymptotic to `P`, for which `½ (T ũ + J̃ T ũ j)` is of class `(k, δ')`, `k ≥ 3`, `0 < δ ≤ δ' < 2π`, `δ'` admissible for
  `P`, is of class `(k + 1, δ')`.

The dimension of `Q` is `2n - 1` with `n ≥ 2`, as for the coordinates of the tube.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Orbit SFT.Fredholm

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {Z : Set X.S} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ}

/-! ## 1. The equation in an embedding -/

section Equation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {J : Q → ℝ × E →L[ℝ] ℝ × E} {Ψ : Q → V}

/-- **The equation in polar coordinates**, read by a smooth map `Ψ : Q → V`: `V_s + A V_t = 2 e(∂_s)`, `V = (a, Ψ ∘ u)`, if `A` corresponds to `J̃` at the point. -/
theorem emb_polar_equation (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Ψ) (hφ : X.IsHolChart φ x) {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target) (hZ : X.polar φ p ∉ Z)
    (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a (X.polar φ p)) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.polar φ p)) {A : ℝ × V →L[ℝ] ℝ × V}
    (hJ : ∀ w, A (hatV E Ψ (u (X.polar φ p)) w) = hatV E Ψ (u (X.polar φ p)) (J (u (X.polar φ p)) w)) :
    DifferentiableAt ℝ (fun p => (a (X.polar φ p), Ψ (u (X.polar φ p)))) p ∧
    fderiv ℝ (fun p => (a (X.polar φ p), Ψ (u (X.polar φ p)))) p (1, 0) + A (fderiv ℝ (fun p => (a (X.polar φ p), Ψ (u (X.polar φ p)))) p (0, 1)) =
      (2 : ℝ) • hatV E Ψ (u (X.polar φ p)) (crForm Z J a u (X.polar φ p) (X.ds φ (X.polar φ p))) := by
  obtain ⟨h1, h2'⟩ := d_emb hΨ ha hu
  have h2 : ∀ v, X.d (fun z => (a z, Ψ (u z))) (X.polar φ p) v = hatV E Ψ (u (X.polar φ p)) (X.tmap a u (X.polar φ p) v) := fun v => by rw [h2']; rfl
  have h3' := NodedSurface.d_polar hφ hp h1
  have h3 := h3'.fderiv
  refine ⟨h3'.differentiableAt, ?_⟩
  have h4 : φ (X.polar φ p) = expPolar p := φ.right_inv hp
  have h5 : X.polar φ p ∈ φ.source := φ.map_target hp
  have e1 : ((expPolar p • areaPLin : ℝ × ℝ →L[ℝ] ℂ)) (1, 0) = -2 * Real.pi * φ (X.polar φ p) := by
    rw [h4]; simp only [_root_.smul_apply, areaPLin_apply]; simp; ring
  have e2 : ((expPolar p • areaPLin : ℝ × ℝ →L[ℝ] ℂ)) (0, 1) = Complex.I * (-2 * Real.pi * φ (X.polar φ p)) := by
    rw [h4]; simp only [_root_.smul_apply, areaPLin_apply]; simp; ring
  rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2, ← hφ.J_vec h5, h2, h2,
    hJ, crForm_of_notMem hZ, ← map_add, ← map_smul, smul_smul]
  norm_num [NodedSurface.ds]

/-- The class of a form, read by `Ψ`. -/
theorem end_hatV (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Ψ) {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {e : X.S → ℝ × E}
    (h : ∀ (c : ℝ) (f : Q → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → P1WiEnd k δ fun p => dTest c f (u (X.polar φ p)) (e (X.polar φ p))) :
    P1WiEnd k δ fun p => hatV E Ψ (u (X.polar φ p)) (e (X.polar φ p)) := by
  refine end_of_coords hδ fun ℓ => ?_
  let ℓ₂ : V →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.inr ℝ ℝ V)
  refine (h (ℓ (1, 0)) (fun q => ℓ₂ (Ψ q)) (ℓ₂.contDiff.contMDiff.comp hΨ)).congr (s₁ := 0) fun p _ => ?_
  have h1 : ∀ q, dEmb (V := ℝ) E (fun q => ℓ₂ (Ψ q)) q = ℓ₂.comp (dEmb E Ψ q) := fun q =>
    ((ℓ₂.hasFDerivAt.hasMFDerivAt).comp q ((hΨ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv
  rw [dTest_apply, h1, hatV_apply]
  set w := e (X.polar φ p)
  rw [show (w.1, dEmb E Ψ (u (X.polar φ p)) w.2) = w.1 • ((1 : ℝ), (0 : V)) + (0, dEmb E Ψ (u (X.polar φ p)) w.2) by ext <;> simp, map_add, map_smul, smul_eq_mul, mul_comm]
  rfl

end Equation

/-! ## 2. The coordinates of the tube -/

section Orbit

variable {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-- **The coordinates of a tube around the orbit**, as a smooth map on `Q`, with a smooth `𝐉` corresponding to `J̃` near the orbit, and the inverse for functions. -/
theorem exists_tubeFun [T2Space Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) :
    ∃ (c : OrbitChart E (γ.1 : S¹ → Q) (Fin (finrank ℝ E))) (A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E)))
      (Ψ : Q → Fin (finrank ℝ E) → ℝ) (O : Set Q), ContDiff ℝ ∞ A ∧ c.Extends J A ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) ∞ Ψ ∧ IsOpen O ∧ (∀ t, γ.1 t ∈ O) ∧
      (∀ q ∈ O, Ψ q = c.Φ q) ∧ (∀ q ∈ O, ∀ w, A (Ψ q) (hatV E Ψ q w) = hatV E Ψ q (J.Jtilde q w)) ∧
      ∀ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → ∃ G : (Fin (finrank ℝ E) → ℝ) → ℝ, ContDiff ℝ ∞ G ∧ ∃ O' : Set Q, IsOpen O' ∧ (∀ t, γ.1 t ∈ O') ∧ ∀ q ∈ O', G (Ψ q) = f q := by
  obtain ⟨c, e, A, hs, he, hsym, hA, hE⟩ := exists_orbitTube hn J hP hγ (Fintype.card_fin _)
  obtain ⟨N, Φ₀, hΦ₀⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨T, -⟩ := SFT.Filler.exists_tubeData γ.2.continuous c ⟨e, hs, he, hsym⟩ hΦ₀ isCompact_empty (empty_subset _)
  let Ψ : Q → Fin (finrank ℝ E) → ℝ := fun q => (SFT.Filler.toRN _).symm (T.f (Φ₀ q))
  have hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) ∞ Ψ := ((SFT.Filler.toRN _).symm.contDiff.comp T.smooth_f).contMDiff.comp hΦ₀.contMDiff
  have h1 : ∀ q ∈ T.O, Ψ q = c.Φ q := fun q hq => by
    change (SFT.Filler.toRN _).symm (T.f (Φ₀ q)) = _
    rw [T.f_eq q hq, SFT.Filler.phiRN, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨c, A, Ψ, T.O, hA, hE, hΨ, T.isOpen, T.mem, h1, fun q hq w => ?_, fun f hf => ?_⟩
  · have h2 : dEmb E Ψ q = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) c.Φ q :=
      Filter.EventuallyEq.mfderiv_eq (by filter_upwards [T.isOpen.mem_nhds hq] with y hy using h1 y hy)
    rw [hatV_apply, hatV_apply, h1 q hq, h2]
    exact hE q (T.subset hq) w.1 w.2
  · have hK : IsCompact (c.Φ '' range γ.1) := (isCompact_range γ.2.continuous).image_of_continuousOn (c.smooth.continuousOn.mono (range_subset_iff.2 c.mem))
    obtain ⟨G, hG, -, hG1, -⟩ := SFT.exists_cutoff e.open_target hK (by
      rintro _ ⟨q, ⟨t, rfl⟩, rfl⟩
      rw [← he]; exact e.map_source (hs ▸ c.mem t)) (hf.comp_contMDiffOn hsym).contDiffOn
    obtain ⟨B, hB, hB1, hB2⟩ := mem_nhdsSet_iff_exists.1 hG1
    refine ⟨G, hG, T.O ∩ (Ψ ⁻¹' B), T.isOpen.inter (hB.preimage hΨ.continuous), fun t => ⟨T.mem t, ?_⟩, fun q hq => ?_⟩
    · change Ψ (γ.1 t) ∈ B
      rw [h1 _ (T.mem t)]; exact hB1 ⟨_, ⟨t, rfl⟩, rfl⟩
    · have h3 : G (Ψ q) = f (e.symm (Ψ q)) := hB2 hq.2
      rw [h3, h1 q hq.1, ← he, e.left_inv (hs ▸ T.subset hq.1)]

/-! ## 3. The regularity -/

/-- **Regularity at a puncture.** -/
theorem hasEnd_succ [T2Space Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) {k : ℕ} {d d' ε : ℝ} (hk : 3 ≤ k) (h0 : 0 < d) (hd : d ≤ d') (h2π : d' < 2 * Real.pi) (hP : IsReebOrbit H P)
    (hadm : IsAdmissibleWeight J P d') (hε : IsEndSign ε) (hZ : ∀ᶠ y in 𝓝[≠] x, y ∉ Z) (hc : ∀ᶠ y in 𝓝[≠] x, ContinuousAt a y ∧ ContinuousAt u y)
    (hl : ∀ᶠ y in 𝓝[≠] x, X.IsHlocNear (F := ℝ) k a y ∧ X.IsHlocNear (F := E) k u y)
    (hF : ∀ φ, X.IsHolChart φ x → ∀ (c : ℝ) (f : Q → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      P1WiEnd k d' fun p => dTest c f (u (X.polar φ p)) (crForm Z J.Jtilde a u (X.polar φ p) (X.ds φ (X.polar φ p))))
    (hend : X.HasEnd k d ε P a u x) : X.HasEnd (k + 1) d' ε P a u x := by
  have h0' : 0 < d' := h0.trans_le hd
  obtain ⟨φ, hφ, c₀, γ, hγ, hrep⟩ := hend.exists_rep hε h0.le (hc.mono fun _ h => h.1) (hc.mono fun _ h => h.2)
  obtain ⟨b, hb⟩ : ∃ b : Bool, SFT.Filler.sgn b = ε := by
    rcases hε with rfl | rfl
    · exact ⟨true, SFT.Filler.sgn_true⟩
    · exact ⟨false, SFT.Filler.sgn_false⟩
  obtain ⟨c, A, Ψ, O, hA, hE, hΨ, hO, hγO, hΨc, hAJ, hinv⟩ := exists_tubeFun (J := J) hn hP hγ
  obtain ⟨S, Δ, Γ, hΔ, hg, hΓJ, hΓq, hΓs⟩ := exists_frameLoop hP hγ c (Fintype.card_fin _) hA hE hadm h2π b
  rw [hb] at hΓs
  simp only [hb] at hΓq
  have hΓq' : ∀ t, Γ.q t = (0, Ψ (γ.1 ((ε * P.k * t : ℝ) : S¹))) := fun t => by rw [hΓq, hΨc _ (hγO _)]
  -- the map minus the cylinder
  set h : ℝ × ℝ → SFT.Orbit.Tgt (Fin (finrank ℝ E)) := fun p => (a (X.polar φ p) - (ε * P.T * p.1 + c₀), Ψ (u (X.polar φ p)) - Ψ (γ.1 ((ε * P.k * p.2 : ℝ) : S¹))) with hh
  have cu : ∀ {k : ℕ} {d : ℝ}, 0 ≤ d → X.EndRep k d ε P a u φ c₀ γ → P1WiEnd k d fun p => Ψ (u (X.polar φ p)) - Ψ (γ.1 ((ε * P.k * p.2 : ℝ) : S¹)) := fun hd hr =>
    end_of_coords hd fun ℓ => (hr.u_cls (fun q => ℓ (Ψ q)) (ℓ.contDiff.contMDiff.comp hΨ)).congr (s₁ := 0) fun p _ => (map_sub ℓ _ _).symm
  have ch : P1WiEnd k d h := ((hrep.a_cls.clm (ContinuousLinearMap.inl ℝ ℝ (Fin (finrank ℝ E) → ℝ))).add
    ((cu h0.le hrep).clm (ContinuousLinearMap.inr ℝ ℝ (Fin (finrank ℝ E) → ℝ)))).congr (s₁ := 0) fun p _ => by simp [hh]
  -- the right-hand side
  have cg : P1WiEnd k d' fun p => (2 : ℝ) • hatV E Ψ (u (X.polar φ p)) (crForm Z J.Jtilde a u (X.polar φ p) (X.ds φ (X.polar φ p))) :=
    (end_hatV (e := fun y => crForm Z J.Jtilde a u y (X.ds φ y)) hΨ h0'.le (hF φ hφ)).clm ((2 : ℝ) • ContinuousLinearMap.id ℝ _)
  -- the points near the puncture
  have hmd : ∀ᶠ y in 𝓝[≠] x, y ∉ Z ∧ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y ∧ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y := by
    have hc' : ∀ᶠ y in 𝓝[≠] x, ∀ᶠ z in 𝓝 y, ContinuousAt a z ∧ ContinuousAt u z := by
      filter_upwards [eventually_eventually_nhdsWithin.2 hc, self_mem_nhdsWithin] with y h1 h2
      rwa [isOpen_compl_singleton.nhdsWithin_eq h2] at h1
    filter_upwards [hZ, hl, hc'] with y h1 h2 h3
    exact ⟨h1, (NodedSurface.contMDiffAt_of_isHlocNear hk (h3.mono fun _ h => h.1) h2.1).mdifferentiableAt one_ne_zero,
      (NodedSurface.contMDiffAt_of_isHlocNear hk (h3.mono fun _ h => h.2) h2.2).mdifferentiableAt one_ne_zero⟩
  obtain ⟨s₁, hs₁⟩ := hφ.exists_polar_mem hmd
  obtain ⟨s₂, hs₂⟩ := hrep.eventually_mem hk (W := fun _ => O) (hO.preimage continuous_snd) (fun _ => rfl) fun t => hγO _
  have hsol : Γ.Sol h fun p => (2 : ℝ) • hatV E Ψ (u (X.polar φ p)) (crForm Z J.Jtilde a u (X.polar φ p) (X.ds φ (X.polar φ p))) := by
    refine ⟨max s₁ s₂, fun p hp => ?_⟩
    obtain ⟨m0, m1, m2, m3⟩ := hs₁ p ((le_max_left _ _).trans hp)
    have m4 := hs₂ p ((le_max_right _ _).trans hp)
    obtain ⟨e0, e1⟩ := emb_polar_equation (J := J.Jtilde) hΨ hφ m0 m1 m2 m3 (A := A (Ψ (u (X.polar φ p)))) (hAJ _ m4)
    have dq : HasFDerivAt (fun p : ℝ × ℝ => Γ.q p.2) ((ContinuousLinearMap.toSpanSingleton ℝ (deriv Γ.q p.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((Γ.smooth_q.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p hasFDerivAt_snd
    have ds : HasFDerivAt (fun p : ℝ × ℝ => ((ε * P.T * p.1 + c₀, 0) : SFT.Orbit.Tgt (Fin (finrank ℝ E))))
        (((ε * P.T) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] (Fin (finrank ℝ E) → ℝ))) p :=
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (ε * P.T)).add_const c₀).prodMk (hasFDerivAt_const _ _)
    have eh : h = fun p => (a (X.polar φ p), Ψ (u (X.polar φ p))) - ((ε * P.T * p.1 + c₀, 0) : SFT.Orbit.Tgt (Fin (finrank ℝ E))) - Γ.q p.2 := funext fun p => by
      rw [hΓq']; simp [hh]
    have dh := ((e0.hasFDerivAt.sub ds).sub dq).fderiv
    have dh' : fderiv ℝ h p = _ := (congrArg (fun f => fderiv ℝ f p) eh).trans dh
    have e2 : (Γ.q p.2 + h p).2 = Ψ (u (X.polar φ p)) := by rw [hΓq']; simp [hh]
    have e3 := hΓs p.2
    refine Eq.trans ?_ e1
    rw [hΓJ, hΓJ, e2, dh']
    have e4 : A (Γ.q p.2).2 (deriv Γ.q p.2) = -((ε * P.T, 0) : SFT.Orbit.Tgt (Fin (finrank ℝ E))) := eq_neg_of_add_eq_zero_right e3
    simp only [sub_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, e4]
    simp only [_root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one, mul_zero,
      _root_.zero_apply, zero_smul, one_smul, sub_zero, map_sub]
    rw [show (((0 : ℝ), (0 : Fin (finrank ℝ E) → ℝ)) : SFT.Orbit.Tgt (Fin (finrank ℝ E))) = 0 from rfl, map_zero]
    abel
  have key := Γ.regularity hg hk h0 hd hΔ ch cg hsol
  refine NodedSurface.EndRep.hasEnd hε (by omega) hφ hγ (c := c₀) ⟨?_, fun f hf => ?_⟩
  · exact key.clm (ContinuousLinearMap.fst ℝ ℝ (Fin (finrank ℝ E) → ℝ))
  · obtain ⟨G, hG, O', hO', hγO', hGf⟩ := hinv f hf
    obtain ⟨s₃, hs₃⟩ := hrep.eventually_mem hk (W := fun _ => O') (hO'.preimage continuous_snd) (fun _ => rfl) fun t => hγO' _
    have h1 := key.clm (ContinuousLinearMap.snd ℝ ℝ (Fin (finrank ℝ E) → ℝ))
    refine (end_comp_loop_vec (by omega) h1 (w := fun t => Ψ (γ.1 ((ε * P.k * t : ℝ) : S¹))) ?_ (fun t => ?_) hG).congr (s₁ := s₃) fun p hp => ?_
    · have h2 : ContDiff ℝ ∞ fun t => (Γ.q t).2 := contDiff_snd.comp Γ.smooth_q
      simpa only [hΓq'] using h2
    · simp only [hε.coe_add_one]
    · change G (Ψ _ + (Ψ (u (X.polar φ p)) - Ψ _)) - G (Ψ _) = _
      rw [add_sub_cancel, hGf _ (hs₃ p hp), hGf _ (hγO' _)]

/-- **Regularity at the periodic orbits.** -/
theorem hasOrbitRegularity [T2Space Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) (J : H.CompatibleJ) : HasOrbitRegularity J :=
  fun _ _ _ _ _ _ _ _ _ _ hk h0 hd h2 hP ha hε _ hZ hc hl hF h => hasEnd_succ hn hk h0 hd h2 hP ha hε hZ hc hl hF h

end Orbit

end SFT
