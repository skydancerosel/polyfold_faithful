import SFT.Building.PubLimLength

/-!
# The phase on a neck

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.3 and 10.2.  On a neck near a periodic orbit of multiplicity `k` the map to `Q` determines the angular coordinate only up to
`1/k`.  Along a connected set on which the map to `Q` is almost constant the angular coordinate itself is almost constant.

* `exists_pow_gap`: unit vectors on a connected set with `h^k` near `1` and one value `1` are near `1`.
* `exists_loop_inj`: points of an embedded loop which are near have near parameters.
* **`PubLim.Setup.phase_near`**: on a neck at a puncture `u_n` is near `γ(± k t + m_n)` with one phase `m_n`, whether the neck is glued or not.
* **`PubLim.Setup.dir_osc`**: the direction of the coordinate is almost constant on connected sets in the neck on which `u_n` is almost constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

/-! ## 1. Unit vectors -/

theorem exists_pos_lt {T : Type} [TopologicalSpace T] {K : Set T} (hK : IsCompact K) {f : T → ℝ} (hf : ContinuousOn f K) (h : ∀ x ∈ K, 0 < f x) : ∃ ρ, 0 < ρ ∧ ∀ x ∈ K, ρ < f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · obtain ⟨x, hx, h1⟩ := hK.exists_isMinOn hne hf
    exact ⟨f x / 2, half_pos (h x hx), fun y hy => (half_lt_self (h x hx)).trans_le (h1 hy)⟩

/-- **Unit vectors on a connected set** with `h^k` near `1` and one value `1` are near `1`. -/
theorem exists_pow_gap {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) : ∃ ε, 0 < ε ∧ ∀ {T : Type} [TopologicalSpace T] (A : Set T) (h : T → ℂ), IsPreconnected A → ContinuousOn h A → (∀ t ∈ A, ‖h t‖ = 1) → (∀ t ∈ A, ‖h t ^ k - 1‖ < ε) →
    ∀ t₀ ∈ A, h t₀ = 1 → ∀ t ∈ A, ‖h t - 1‖ < η := by
  have hfin : {w : ℂ | w ^ k = 1}.Finite := by
    refine ((Polynomial.nthRoots k (1 : ℂ)).toFinset.finite_toSet).subset fun w hw => ?_
    simpa [Polynomial.mem_nthRoots hk] using hw
  obtain ⟨η', ⟨h1, h2⟩, h3⟩ := ((Ioo_infinite hη).sdiff (hfin.image fun w => ‖w - 1‖)).nonempty
  have hK : IsCompact {w : ℂ | ‖w‖ = 1 ∧ ‖w - 1‖ = η'} := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ((isClosed_eq continuous_norm continuous_const).inter (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)) fun w hw => ?_
    rw [mem_closedBall_zero_iff]; exact hw.1.le
  obtain ⟨ε, hε, h4⟩ := exists_pos_lt hK (f := fun w => ‖w ^ k - 1‖) (by fun_prop) fun w hw => norm_pos_iff.2 fun h => h3 ⟨w, sub_eq_zero.1 h, hw.2⟩
  refine ⟨ε, hε, fun {T} _ A h hA hc hn hp t₀ ht₀ h0 t ht => ?_⟩
  by_contra hcon
  have h5 : IsPreconnected ((fun t => ‖h t - 1‖) '' A) := hA.image _ (hc.sub continuousOn_const).norm
  have h6 : η' ∈ (fun t => ‖h t - 1‖) '' A := h5.ordConnected.out ⟨t₀, ht₀, rfl⟩ ⟨t, ht, rfl⟩ ⟨by simp only [h0, sub_self, norm_zero]; exact h1.le, h2.le.trans (not_lt.1 hcon)⟩
  obtain ⟨s, hs, h7⟩ := h6
  exact absurd (hp s hs) (h4 _ ⟨hn s hs, h7⟩).not_gt

theorem norm_dirOf {z : ℂ} (hz : z ≠ 0) : ‖dirOf z‖ = 1 := by
  rw [dirOf, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

theorem dirOf_mul' (z w : ℂ) : dirOf (z * w) = dirOf z * dirOf w := by
  rw [dirOf, dirOf, dirOf, norm_mul]; push_cast; rw [mul_div_mul_comm]

theorem continuousAt_dirOf {z : ℂ} (hz : z ≠ 0) : ContinuousAt dirOf z :=
  continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm) (by simpa using hz)

theorem dirOf_eq (z : ℂ) : z = (‖z‖ : ℂ) * dirOf z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [dirOf, mul_div_cancel₀]; simpa using hz

theorem dirOf_expPolar (p : ℝ × ℝ) : dirOf (expPolar p) = (AddCircle.toCircle ((-p.2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) := by
  rw [dirOf, GWMemoir.norm_expPolar, AddCircle.toCircle_apply_mk, Circle.coe_exp, expPolar, Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1; push_cast; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m} {J : H.CompatibleJ}

/-- **Points of an embedded loop which are near have near parameters.** -/
theorem exists_loop_inj {N : ℕ} {Φ : Q → RN N} (hΦ : IsProperEmbedding E Φ) (γ : EmbeddedLoop E Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ, 0 < ρ ∧ ∀ x y : AddCircle (1 : ℝ), ‖Φ (γ.1 x) - Φ (γ.1 y)‖ ≤ ρ → ‖(AddCircle.toCircle x : ℂ) - AddCircle.toCircle y‖ < ε := by
  have hK : IsCompact {q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) | ε ≤ ‖(AddCircle.toCircle q.1 : ℂ) - AddCircle.toCircle q.2‖} := (isClosed_le continuous_const (by fun_prop)).isCompact
  have hc : Continuous fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => ‖Φ (γ.1 q.1) - Φ (γ.1 q.2)‖ := by
    have h1 : Continuous fun x => Φ (γ.1 x) := hΦ.contMDiff.continuous.comp γ.2.continuous
    exact ((h1.comp continuous_fst).sub (h1.comp continuous_snd)).norm
  obtain ⟨ρ, hρ, h1⟩ := exists_pos_lt hK hc.continuousOn fun q hq => norm_pos_iff.2 fun h => by
    have h2 := γ.2.inj (hΦ.injective (sub_eq_zero.1 h))
    have h3 : ε ≤ ‖(AddCircle.toCircle q.1 : ℂ) - AddCircle.toCircle q.2‖ := hq
    rw [h2, sub_self, norm_zero] at h3; linarith
  refine ⟨ρ, hρ, fun x y h => ?_⟩
  by_contra hcon
  exact absurd (h1 (x, y) (not_lt.1 hcon)) h.not_gt

/-! ## 2. The necks -/

variable {X : NodalSurface 0} {Z : ℕ → NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))}

namespace PubLim

variable {P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale} {𝒰 : Ultrafilter ℕ}

namespace Setup

variable (S : P.Setup J 𝒟 F l 𝒰) [T2Space Q] [CompactSpace Q]
include S

variable (hm : 2 ≤ m) (δ : WeightSequence J) (D : P.Deg 𝒟 F 𝒰) {A : ℝ} (hA : ∀ n, (NodedSurface.ofNodal (Z n)).surfaceIntegral (pullOm H.om (Bn n).u) ≤ A) {x : General.nodalPts X} {b : Bool} (hb : B.IsSign x.1 (sgn b))
  {R : orbits H} (hR : B.orbit x.1 = some R) {γ : EmbeddedLoop E Q} (hγ : γ ∈ R.1.reps) (hE : EndLimit b R.1 γ.1 (fun p => B.a (𝒟.pt x (expPolar p))) (fun p => B.u (𝒟.pt x (expPolar p))))
  {N : ℕ} {Φ : Q → RN N} (hΦ : IsProperEmbedding E Φ)
include hm δ D hA hb hR hγ hE hΦ

/-- **On a neck at a puncture `u_n` is near `γ(± k t + m_n)`**, with one phase `m_n`, glued or not. -/
theorem phase_near {ε : ℝ} (hε : 0 < ε) : ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n in 𝒰, ∃ k : ℝ, ∀ p : ℝ × ℝ, σ < p.1 → (D.inp.c x n = 0 ∨ ‖D.inp.c x n‖ < Real.exp (-2 * Real.pi * σ) * Real.exp (-2 * Real.pi * p.1)) →
    ‖Φ ((Bn n).u ((D.inp.W x n).symm (expPolar p))) - Φ (γ.1 ((sgn b * R.1.k * p.2 + k : ℝ) : AddCircle (1 : ℝ)))‖ ≤ ε := by
  have hx : x.1 ∈ B.punct := hb.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  have C := D.neck x
  have e : ∀ (c k : ℝ) (p : ℝ × ℝ) (a : ℝ) (q : Q), ‖Φ q - Φ (γ.1 ((sgn b * R.1.k * p.2 + k : ℝ) : AddCircle (1 : ℝ)))‖ ≤ ‖((a, Φ q) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * R.1.T) (sgnK b R.1.k) c k p‖ := fun c k p a q => by
    have h1 : (((a, Φ q) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * R.1.T) (sgnK b R.1.k) c k p).2 = Φ q - Φ (γ.1 ((sgn b * R.1.k * p.2 + k : ℝ) : AddCircle (1 : ℝ))) := by
      rw [← cast_sgnK]; rfl
    rw [← h1]; exact norm_snd_le (E := ℝ) (F := RN N) _
  rcases C.glued with hgl | ⟨hgl, hc⟩
  · have hv0 : ∀ n, ∃ v : ℝ × ℝ, D.inp.c x n ≠ 0 → expPolar v = D.inp.c x n := fun n => by
      by_cases h : D.inp.c x n = 0
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨p, hp, -⟩ := GWMemoir.exists_expPolar_eq h; exact ⟨p, fun _ => hp⟩
    choose v hv' using hv0
    have hv : ∀ᶠ n in 𝒰, expPolar (v n) = D.inp.c x n := hgl.mono fun n hn => hv' n hn.2
    obtain ⟨μ, hμ, S₁, M, hM, hdec⟩ := S.neck_decay hm δ D hA hb hR hγ hE hΦ hv
    obtain ⟨σ, h1, h2, h3⟩ := (((tendsto_exp_neg hμ M).eventually (gt_mem_nhds (half_pos hε))).and ((eventually_gt_atTop S₁).and (eventually_gt_atTop 0))).exists
    refine ⟨σ, h3, ?_⟩
    filter_upwards [hdec, hv, hgl] with n ⟨c, k, b1⟩ b2 b3
    refine ⟨k, fun p hp hcp => ?_⟩
    have h4 := hcp.resolve_left b3.2
    rw [← b2, GWMemoir.norm_expPolar, ← Real.exp_add, Real.exp_lt_exp] at h4
    have h5 : σ < (v n).1 - p.1 := by nlinarith [Real.pi_pos]
    refine (e c k p ((Bn n).a ((D.inp.W x n).symm (expPolar p))) _).trans ((b1 p (h2.trans hp) (by linarith)).trans ?_)
    have h6 : Real.exp (-(μ * p.1)) ≤ Real.exp (-(μ * σ)) := Real.exp_le_exp.2 (by nlinarith)
    have h7 : Real.exp (-(μ * ((v n).1 - p.1))) ≤ Real.exp (-(μ * σ)) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith
  · have hWt : ∀ᶠ n in 𝒰, (D.inp.W x n).target = neckTarget 0 := C.side.target.mono fun n hn => by rw [hn, hc n]
    have hp : ∀ᶠ n in 𝒰, ∀ z ∈ neckTarget 0, z ≠ 0 → (D.inp.W x n).symm z ∉ (Bn n).punct ∧ (D.inp.W x n).symm z ∉ General.nodalPts (Z n) := (S.neck_free C).mono fun n hn => by rwa [hc n] at hn
    have hd : ∀ U : Set Q, IsOpen U → (∀ t, γ.1 t ∈ U) → ∃ S : ℝ, ∀ᶠ n in 𝒰, ∀ p : ℝ × ℝ, S ≤ p.1 → (Bn n).u ((D.inp.W x n).symm (expPolar p)) ∈ U :=
      fun U hU hγU => let ⟨σ, _, h⟩ := S.neck_mem hm δ D hx hR hγ hU hγU; ⟨σ, h.mono fun n hn p hp => hn p hp (Or.inl (hc n))⟩
    have hy : ∀ᶠ n in 𝒰, (D.inp.W x n).symm 0 ∈ (Bn n).punct := by
      rcases 𝒰.em fun n => (D.inp.W x n).symm 0 ∈ (Bn n).punct with h | h
      · exact h
      · exact absurd h (S.end_notMem (S.cylLim_neck D x) C.side.hol hWt hp hA hγ hE hd hm δ)
    obtain ⟨-, μ, hμ, S₁, M, hdec⟩ := S.end_decay (S.cylLim_neck D x) C.side.hol hWt hp hA hγ hE hd hm δ hΦ hy
    have hμ0 : 0 < μ := ((δ.δ 0).pos _).trans hμ
    obtain ⟨σ, h1, h2, h3⟩ := (((tendsto_exp_neg hμ0 M).eventually (gt_mem_nhds hε)).and ((eventually_gt_atTop S₁).and (eventually_gt_atTop 0))).exists
    refine ⟨σ, h3, ?_⟩
    filter_upwards [hdec] with n ⟨c, k, b1⟩
    refine ⟨k, fun p hp _ => (e c k p ((Bn n).a ((D.inp.W x n).symm (expPolar p))) _).trans ?_⟩
    have h4 := b1.bound 0 (by norm_num) p (h2.trans hp) False.elim
    rw [norm_iteratedFDeriv_zero] at h4
    have hM : 0 ≤ M := by
      by_contra hM
      exact absurd ((norm_nonneg _).trans h4) (mul_neg_of_neg_of_pos (not_le.1 hM) (Real.exp_pos _)).not_ge
    refine h4.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM).trans h1.le)
    nlinarith

/-- **The direction of the coordinate is almost constant** on connected sets in the neck on which `u_n` is almost constant. -/
theorem dir_osc {η : ℝ} (hη : 0 < η) : ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < ρ ∧ ∀ᶠ n in 𝒰, ∀ T ⊆ P.nb 𝒟 n x κ, IsPreconnected T → (∀ t ∈ T, D.inp.W x n t ≠ 0) → (∃ q₀, ∀ t ∈ T, ‖Φ ((Bn n).u t) - q₀‖ ≤ ρ) →
    ∀ t ∈ T, ∀ t' ∈ T, ‖dirOf (D.inp.W x n t) - dirOf (D.inp.W x n t')‖ < η := by
  obtain ⟨ε, hε, hgap⟩ := exists_pow_gap (show 0 < R.1.k by exact_mod_cast R.1.k_pos) hη
  obtain ⟨ρ, hρ, hinj⟩ := exists_loop_inj hΦ γ hε
  obtain ⟨σ, hσ, hph⟩ := S.phase_near hm δ D hA hb hR hγ hE hΦ (show 0 < ρ / 4 by positivity)
  have hE0 := Real.exp_pos (-2 * Real.pi * σ)
  have hκ : 0 < min (Real.exp (-2 * Real.pi * σ) / 2) (1 / 4) := lt_min (half_pos hE0) (by norm_num)
  refine ⟨_, ρ / 4, hκ, min_le_right _ _, by positivity, ?_⟩
  filter_upwards [hph, (D.neck x).side.sub _ hκ (min_le_right _ _)] with n ⟨k, b1⟩ b2 T hT hTc hT0 ⟨q₀, hq₀⟩
  have h2κ : 2 * min (Real.exp (-2 * Real.pi * σ) / 2) (1 / 4) ≤ Real.exp (-2 * Real.pi * σ) := by linarith [min_le_left (Real.exp (-2 * Real.pi * σ) / 2) (1 / 4)]
  -- polar coordinates of the points
  have key : ∀ t ∈ T, ∃ p : ℝ × ℝ, expPolar p = D.inp.W x n t ∧ ‖Φ (γ.1 ((sgn b * R.1.k * p.2 + k : ℝ) : AddCircle (1 : ℝ))) - q₀‖ ≤ ρ / 2 := fun t ht => by
    obtain ⟨p, hp, -⟩ := GWMemoir.exists_expPolar_eq (hT0 t ht)
    obtain ⟨h1, h2, h3⟩ := b2 t (hT ht)
    have h4 : (D.inp.W x n).symm (expPolar p) = t := by rw [hp]; exact (D.inp.W x n).left_inv h1
    have h5 := b1 p (by rw [← hp, GWMemoir.norm_expPolar] at h2; have := h2.trans_le h2κ; rw [Real.exp_lt_exp] at this; nlinarith [Real.pi_pos])
      (h3.imp_right fun h => h.trans_le (by rw [← hp, GWMemoir.norm_expPolar]; exact mul_le_mul_of_nonneg_right h2κ (Real.exp_pos _).le))
    rw [h4] at h5
    refine ⟨p, hp, ?_⟩
    have h6 := norm_sub_le_norm_sub_add_norm_sub (Φ (γ.1 ((sgn b * R.1.k * p.2 + k : ℝ) : AddCircle (1 : ℝ)))) (Φ ((Bn n).u t)) q₀
    rw [norm_sub_rev (Φ (γ.1 _)) (Φ ((Bn n).u t))] at h6
    linarith [hq₀ t ht]
  intro t ht t' ht'
  set h : (Z n).S → ℂ := fun s => dirOf (D.inp.W x n s) / dirOf (D.inp.W x n t') with hh
  have hd' := norm_dirOf (hT0 t' ht')
  have hd0 : dirOf (D.inp.W x n t') ≠ 0 := norm_ne_zero_iff.1 (by rw [hd']; exact one_ne_zero)
  have h1 := hgap T h hTc ?_ (fun s hs => ?_) (fun s hs => ?_) t' ht' (div_self hd0) t ht
  · have e : dirOf (D.inp.W x n t) - dirOf (D.inp.W x n t') = (h t - 1) * dirOf (D.inp.W x n t') := by rw [hh]; field_simp
    rw [e, norm_mul, hd', mul_one]; exact h1
  · refine ContinuousOn.div_const (fun s hs => ?_) _
    exact ((continuousAt_dirOf (hT0 s hs)).comp ((D.inp.W x n).continuousAt (b2 s (hT hs)).1)).continuousWithinAt
  · rw [hh, norm_div, hd', norm_dirOf (hT0 s hs), div_one]
  · obtain ⟨p, hp, h2⟩ := key s hs
    obtain ⟨p', hp', h3⟩ := key t' ht'
    have h4 : ‖Φ (γ.1 ((sgn b * R.1.k * p.2 + k : ℝ) : AddCircle (1 : ℝ))) - Φ (γ.1 ((sgn b * R.1.k * p'.2 + k : ℝ) : AddCircle (1 : ℝ)))‖ ≤ ρ := by
      have h6 := norm_sub_le_norm_sub_add_norm_sub (Φ (γ.1 ((sgn b * R.1.k * p.2 + k : ℝ) : AddCircle (1 : ℝ)))) q₀ (Φ (γ.1 ((sgn b * R.1.k * p'.2 + k : ℝ) : AddCircle (1 : ℝ))))
      rw [norm_sub_rev q₀] at h6
      linarith
    have h5 := hinj _ _ h4
    -- the `k`-th power of the quotient
    have e1 : h s = Circle.exp (-(2 * Real.pi) * (p.2 - p'.2)) := by
      rw [hh]; simp only
      rw [← hp, ← hp', dirOf_expPolar, dirOf_expPolar, AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, ← Circle.coe_div, ← Circle.exp_sub]
      congr 2; ring
    have e2 : h s ^ R.1.k = Circle.exp (-(2 * Real.pi) * (R.1.k * (p.2 - p'.2))) := by
      rw [e1, ← Circle.coe_pow, ← Circle.exp_nsmul]; congr 2; rw [nsmul_eq_mul]; ring
    have e3 : ∀ y : ℝ, ‖(Circle.exp (-y) : ℂ) - 1‖ = ‖(Circle.exp y : ℂ) - 1‖ := fun y => by
      have h7 : (Circle.exp (-y) : ℂ) - 1 = -(Circle.exp (-y) : ℂ) * ((Circle.exp y : ℂ) - 1) := by
        have h8 : (Circle.exp (-y) : ℂ) * Circle.exp y = 1 := by rw [← Circle.coe_mul, ← Circle.exp_add]; simp
        linear_combination h8
      rw [h7, norm_mul, norm_neg, Circle.norm_coe, one_mul]
    have e4 : ‖(Circle.exp (sgn b * (2 * Real.pi * (R.1.k * (p.2 - p'.2)))) : ℂ) - 1‖ < ε := by
      rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk] at h5
      have h7 : (Circle.exp (2 * Real.pi / 1 * (sgn b * R.1.k * p.2 + k)) : ℂ) - Circle.exp (2 * Real.pi / 1 * (sgn b * R.1.k * p'.2 + k)) =
          ((Circle.exp (sgn b * (2 * Real.pi * (R.1.k * (p.2 - p'.2)))) : ℂ) - 1) * Circle.exp (2 * Real.pi / 1 * (sgn b * R.1.k * p'.2 + k)) := by
        rw [sub_mul, one_mul, ← Circle.coe_mul, ← Circle.exp_add]; congr 3; ring
      rwa [h7, norm_mul, Circle.norm_coe, mul_one] at h5
    rw [e2, neg_mul, e3]
    cases b
    · rw [sgn_false, neg_one_mul, e3] at e4; exact e4
    · rw [sgn_true, one_mul] at e4; exact e4

end Setup

end PubLim

end SFT
