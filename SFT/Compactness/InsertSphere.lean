import SFT.Compactness.InsertNeck

/-!
# The convergence of the rescaled maps to a trivial cylinder

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  On a neck, or in a punctured disc, on which the maps have the form of a trivial cylinder, the maps `ζ ↦ F_n(r_n ζ)` converge after translation to this cylinder with all derivatives, if the depth of `r_n` tends to
`∞` from both ends.  The proofs are ours.

* `notMem_punct`: a point of a neck is not a puncture of the building.
* `SpecialForm.tendsto_shift`: the convergence, locally uniformly; **`SpecialForm.smoothConv`**: with all derivatives.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Compactness SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {N M : ℕ} {Φ : Q → RN N} {κ : EndKind H} {J : H.CompatibleJ}

/-! ## 1. The punctures -/

theorem _root_.SFT.PubEnd.tendsto_abs {X : NodedSurface} {b : Bool} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q} {z : X.S} (h : PubEnd X H b P a u z) : Tendsto (fun y => |a y|) (𝓝[≠] z) atTop := by
  obtain ⟨φ, hφ, γ, -, h1, -⟩ := h
  have hT := P.T_pos
  obtain ⟨S, hS⟩ := h1.lim_a 0 (P.T / 2) (by positivity)
  refine tendsto_atTop.2 fun R => ?_
  refine hφ.eventually_of_polar_ge (P := fun y => R ≤ |a y|) (s := max (max S 1) (2 * |R| / P.T)) fun p hp => ?_
  have h2 : S ≤ p.1 := (le_max_left _ _).trans ((le_max_left _ _).trans hp)
  have h3 : 1 ≤ p.1 := (le_max_right _ _).trans ((le_max_left _ _).trans hp)
  have h4 : 2 * |R| / P.T ≤ p.1 := (le_max_right _ _).trans hp
  have h5 := hS p.1 h2 p.2
  rw [iteratedDeriv_zero] at h5
  have h6 : |sgn b * P.T| = P.T := by cases b <;> simp [sgn_true, sgn_false, abs_of_pos hT]
  have h7 : P.T / 2 ≤ |a (X.polar φ p) / p.1| := by
    have := abs_sub_abs_le_abs_sub (sgn b * P.T) (a (X.polar φ p) / p.1)
    rw [abs_sub_comm] at this
    linarith
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < p.1), le_div_iff₀ (by linarith)] at h7
  rw [div_le_iff₀ hT] at h4
  linarith [le_abs_self R]

/-- **A point near which the `ℝ`-component is continuous along an injective map is not a puncture.** -/
theorem notMem_punct [T2Space Q] [CompactSpace Q] {X : NodedSurface} {B : BuildingData H X} (hB : B.IsCurveBuilding J) {K : ℝ × ℝ → X.S} {p : ℝ × ℝ} (hK : ContinuousAt K p) (hi : ∀ᶠ p' in 𝓝[≠] p, K p' ≠ K p) (ha : ContinuousAt (fun p => B.a (K p)) p) : K p ∉ B.punct := fun hp => by
  obtain ⟨P, hP⟩ := hB.exists_orbit hp
  have h1 : Tendsto (fun y => |B.a y|) (𝓝[≠] (K p)) atTop := by
    rcases hp with hp | hp
    · exact (hB.end_pos _ hp P hP).tendsto_abs
    · exact (hB.end_neg _ hp P hP).tendsto_abs
  have h2 : Tendsto K (𝓝[≠] p) (𝓝[≠] (K p)) := tendsto_nhdsWithin_iff.2 ⟨hK.tendsto.mono_left nhdsWithin_le_nhds, hi⟩
  exact not_tendsto_nhds_of_tendsto_atTop (h1.comp h2) _ (ha.abs.tendsto.mono_left nhdsWithin_le_nhds)

/-! ## 2. Locally uniform convergence -/

section Conv

variable {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] {D : GluedSeq Y} {x : D.X.S} {ψ : OpenPartialHomeomorph D.X.S ℂ} {r : ℕ → ℝ}
  {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {S C μ : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {c₀ m₀ : ℝ} {q₀ : Q}

/-- The other end of the neck is far from the depth of `r_n`. -/
theorem eventually_far (hr : ∀ n, 0 < r n) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0)) (R : ℝ) : ∀ᶠ n in atTop, parAt x (D.c n) ≠ 0 → R < neckLen (parAt x (D.c n)) - neckLen (r n) := by
  have hrc : ∀ n, (r n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hr n).ne'
  have h1 : Tendsto (fun n => ‖parAt x (D.c n) / (r n : ℂ)‖) atTop (𝓝 0) := by
    refine har.congr fun n => ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n)]
  filter_upwards [eventually_lt_neckLen h1 R] with n h2 h3
  have h4 := h2 (div_ne_zero h3 (hrc n))
  rwa [div_eq_mul_inv, neckLen_mul h3 (inv_ne_zero (hrc n)), neckLen_inv, ← sub_eq_add_neg] at h4

theorem tendsto_depth (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) (R : ℝ) : ∀ᶠ n in atTop, R < neckLen (r n) := by
  have h1 : Tendsto (fun n => ‖(r n : ℂ)‖) atTop (𝓝 0) := by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_zero] using hr0.abs
  exact (eventually_lt_neckLen h1 R).mono fun n h => h (Complex.ofReal_ne_zero.2 (hr n).ne')

/-- At the depth of `r_n` the maps are near the model, and smooth. -/
theorem SpecialForm.small (h : SpecialForm D Φ a u σ a₀ u₀ x ψ (fun _ => ψ.symm) κ S C μ c m q c₀ m₀ q₀) (hμ : 0 ≤ μ) (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0)) (p₀ : ℝ × ℝ) (d : ℝ) :
    ∀ᶠ z : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 p₀, SmallAt (fun p => neckRead Φ (a z.1) (u z.1) (fun w => D.toY z.1 (ψ.symm w)) p - neckModel Φ κ (c z.1) (m z.1) (q z.1) p) (max C 0 * Real.exp (-(μ * d))) (z.2 + (neckLen (r z.1), 0)) ∧
      0 < (z.2 + (neckLen (r z.1), 0)).1 ∧ (parAt x (D.c z.1) ≠ 0 → (z.2 + (neckLen (r z.1), 0)).1 < neckLen (parAt x (D.c z.1))) := by
  have h1 := (h.near.and ((tendsto_depth hr hr0 (|d| + max S 0 + |p₀.1| + 1)).and (eventually_far hr har (|d| + max S 0 + |p₀.1| + 1)))).prod_mk (Metric.ball_mem_nhds p₀ one_pos)
  filter_upwards [h1] with ⟨n, p⟩ ⟨⟨h2, h3, h4⟩, h5⟩
  dsimp only at h2 h3 h4 h5 ⊢
  have h6 : |p.1 - p₀.1| < 1 := (norm_fst_le (p - p₀)).trans_lt (by simpa [dist_eq_norm] using h5)
  have h7 := abs_lt.1 h6
  have h8 := neg_abs_le p₀.1
  have h9 := le_abs_self p₀.1
  have h10 := le_abs_self d
  have h11 := abs_nonneg d
  have h12 : 0 ≤ max S 0 := le_max_right _ _
  have hp : (p + (neckLen (r n), 0)).1 = p.1 + neckLen (r n) := rfl
  refine ⟨((decaysOn_mono_max h2).point (le_max_right _ _) hμ (p := p + (neckLen (r n), 0)) ?_ (fun hf => ?_) (d := d) ?_ fun hf => ?_).1, ?_, fun hf => ?_⟩
  all_goals rw [hp]
  · linarith
  · linarith [h4 hf]
  · linarith
  · linarith [h4 hf]
  · linarith
  · linarith [h4 hf]

/-- **The convergence, locally uniformly in the coordinates `(s, t)`.** -/
theorem SpecialForm.tendsto_shift (hΦ : IsProperEmbedding E Φ) (h : SpecialForm D Φ a u σ a₀ u₀ x ψ (fun _ => ψ.symm) κ S C μ c m q c₀ m₀ q₀) (hμ : 0 < μ) (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : ∀ n, τ n = σ n x + κ.slope * neckLen (r n)) (p₀ : ℝ × ℝ) :
    Tendsto (fun z : ℕ × ℝ × ℝ => neckRead Φ (a z.1) (u z.1) (fun w => D.toY z.1 (ψ.symm w)) (z.2 + (neckLen (r z.1), 0)) - ((τ z.1, 0) : SFT.Tgt N)) (atTop ×ˢ 𝓝 p₀) (𝓝 (neckModel Φ κ c₀ m₀ q₀ p₀)) := by
  have h1 := (pointJetConv_neckModel hΦ κ h.shift h.angle h.point p₀).tendsto_zero
  have h2 : Tendsto (fun z : ℕ × ℝ × ℝ => neckRead Φ (a z.1) (u z.1) (fun w => D.toY z.1 (ψ.symm w)) (z.2 + (neckLen (r z.1), 0)) - neckModel Φ κ (c z.1) (m z.1) (q z.1) (z.2 + (neckLen (r z.1), 0))) (atTop ×ˢ 𝓝 p₀) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h3 : Tendsto (fun d : ℝ => max C 0 * Real.exp (-(μ * d))) atTop (𝓝 0) := by
      have a1 : Tendsto (fun s : ℝ => Real.exp (-(μ * s))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
      simpa using a1.const_mul (max C 0)
    obtain ⟨d, hd⟩ := (h3.eventually_lt_const hε).exists
    filter_upwards [h.small hμ.le hr hr0 har p₀ d] with z hz
    have h4 := hz.1.2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h4
    rw [dist_zero_right]; exact h4.trans_lt hd
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun z => ?_
  rw [neckModel_add, neckModel_shift κ (c z.1 + κ.slope * neckLen (r z.1)), neckModel_shift κ (c z.1 - σ z.1 x), hτ]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_add]; ring
  · simp only [Prod.snd_sub, Prod.snd_add]; abel

/-! ## 3. Convergence with all derivatives -/

theorem expPolar_ne_near (p : ℝ × ℝ) : ∀ᶠ p' in 𝓝[≠] p, expPolar p' ≠ expPolar p := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds p one_pos] with p' h1 h2 h3
  obtain ⟨h4, n, h5⟩ := expPolar_injOn h3
  have h6 : |p'.2 - p.2| < 1 := (norm_snd_le (p' - p)).trans_lt (by simpa [dist_eq_norm] using h1)
  have h7 : |((n : ℤ) : ℝ)| < 1 := by
    have : p'.2 - p.2 = n ∨ p'.2 - p.2 = -n := by first | left; linarith | right; linarith
    rcases this with h | h
    · rwa [h] at h6
    · rwa [h, abs_neg] at h6
  have h8 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
  rw [h8, Int.cast_zero, add_zero] at h5
  exact h2 (Prod.ext h4 h5)

variable [T2Space Q] [CompactSpace Q]

/-- **Near the depth of `r_n` the maps are holomorphic.** -/
theorem SpecialForm.eventually_cylHol {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} (hB : ∀ n, (B n).IsCurveBuilding J) (hΦ : IsProperEmbedding E Φ) (hx : AttachDisk D.𝒟 x ψ)
    (h : SpecialForm D Φ (fun n => (B n).a) (fun n => (B n).u) σ a₀ u₀ x ψ (fun _ => ψ.symm) κ S C μ c m q c₀ m₀ q₀) (hμ : 0 ≤ μ) (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0)) (p₀ : ℝ × ℝ) :
    ∀ᶠ z : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 p₀, ‖expPolar (z.2 + (neckLen (r z.1), 0))‖ < 1 ∧ ∀ᶠ w in 𝓝 (expPolar (z.2 + (neckLen (r z.1), 0))), CylHol J.Jtilde (D.k z.1) (fun q => (B z.1).a (D.toY z.1 q)) (fun q => (B z.1).u (D.toY z.1 q)) (ψ.symm w) := by
  filter_upwards [h.small hμ hr hr0 har p₀ 0] with ⟨n, p'⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  set p := p' + (neckLen (r n), 0) with hp
  obtain ⟨h4, h5⟩ := norm_expPolar_neck h2 h3
  have hann : IsOpen {w : ℂ | ‖parAt x (D.c n)‖ < ‖w‖ ∧ ‖w‖ < 1} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hdom : ∀ w : ℂ, ‖parAt x (D.c n)‖ < ‖w‖ ∧ ‖w‖ < 1 → ψ.symm w ∈ D.𝒟.dom (D.c n) ∧ w ∈ ψ.target := fun w hw => ⟨hx.mem_dom hw.2 (Or.inl hw.1), hx.target (by simpa using hw.2.le)⟩
  have hcont : ∀ w : ℂ, ‖parAt x (D.c n)‖ < ‖w‖ ∧ ‖w‖ < 1 → ContinuousAt (fun w => D.toY n (ψ.symm w)) w := fun w hw =>
    ContinuousAt.comp (g := D.toY n) (f := ψ.symm) (GluedPresentation.continuousAt_toY (P := D.presentation) (hdom w hw).1) (ψ.continuousAt_symm (hdom w hw).2)
  refine ⟨h5, ?_⟩
  -- the point is not a puncture
  have h6 : D.toY n (ψ.symm (expPolar p)) ∉ (B n).punct := by
    refine notMem_punct (hB n) (K := fun p => D.toY n (ψ.symm (expPolar p))) (p := p) ((hcont _ ⟨h4, h5⟩).comp continuous_expPolar.continuousAt) ?_ ?_
    · have h7 : ∀ᶠ p' in 𝓝[≠] p, ‖parAt x (D.c n)‖ < ‖expPolar p'‖ ∧ ‖expPolar p'‖ < 1 := nhdsWithin_le_nhds (continuous_expPolar.continuousAt.preimage_mem_nhds (hann.mem_nhds ⟨h4, h5⟩))
      filter_upwards [h7, expPolar_ne_near p] with p' h8 h9 h10
      exact h9 (hx.injOn ⟨h8.2, (hdom _ h8).1⟩ ⟨h5, (hdom _ ⟨h4, h5⟩).1⟩ ((D.iso n).φ.injective h10))
    · have h7 := (h1.1.add (contDiff_neckModel hΦ κ (c n) (m n) (q n)).contDiffAt).continuousAt
      have h8 := (continuous_fst.continuousAt (x := neckRead Φ (B n).a (B n).u (fun w => D.toY n (ψ.symm w)) p)).comp (f := neckRead Φ (B n).a (B n).u (fun w => D.toY n (ψ.symm w))) (h7.congr (Eventually.of_forall fun p => sub_add_cancel _ _))
      exact h8
  have h7 : ∀ᶠ w in 𝓝 (expPolar p), D.toY n (ψ.symm w) ∉ (B n).punct := (hcont _ ⟨h4, h5⟩).eventually ((hB n).finite_punct.isClosed.isOpen_compl.mem_nhds h6)
  filter_upwards [h7, hann.mem_nhds ⟨h4, h5⟩] with w h8 h9
  exact CylHol.toY D (hdom w h9).1 ((hB n).cylHol h8)

/-- **The rescaled maps converge to the trivial cylinder** with all derivatives, for `ζ ≠ 0, ∞`. -/
theorem SpecialForm.smoothConv {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} (hB : ∀ n, (B n).IsCurveBuilding J) (hΦ : IsProperEmbedding E Φ) (hx : AttachDisk D.𝒟 x ψ) (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) {P : orbits H} {b : Bool}
    (h : SpecialForm D Φ (fun n => (B n).a) (fun n => (B n).u) σ a₀ u₀ x ψ (fun _ => ψ.symm) (some (P, b)) S C μ c m q c₀ m₀ q₀) (hμ : 0 < μ) (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : ∀ n, τ n = σ n x + EndKind.slope (some (P, b)) * neckLen (r n)) {s : S2} (hs1 : s ≠ inftyS) (hs0 : s ≠ zeroS) :
    SmoothConvAt E2 ℝ atTop (fun n s => (B n).a (D.toY n (ψ.symm (r n * zetaS s))) - τ n) (cylA (some (P, b)) c₀) s ∧ SmoothConvAt E2 E atTop (fun n s => (B n).u (D.toY n (ψ.symm (r n * zetaS s)))) (cylU P b m₀) s := by
  let X₀ : NodalSurface 0 := NodalSurface.keepMarks sphere3 ⟨Fin.elim0, fun i => i.elim0⟩
  have hO : ∀ᶠ y in 𝓝 s, y ≠ inftyS ∧ y ≠ zeroS := inter_mem (isOpen_ne.mem_nhds hs1) (isOpen_ne.mem_nhds hs0)
  -- the coordinates `(s, t)` near a point
  have loc : ∀ y : S2, y ≠ inftyS → y ≠ zeroS → ∃ (e : S2 → ℝ × ℝ), Tendsto e (𝓝 y) (𝓝 (e y)) ∧ (∀ᶠ y' in 𝓝 y, expPolar (e y') = zetaS y') ∧ zetaS.symm (expPolar (e y)) = y := fun y h1 h2 => by
    have hys : y ∈ zetaS.source := mem_zetaS_source.2 h1
    obtain ⟨g, hg, hg'⟩ := exists_local_cyl (zetaS_ne_zero hys h2)
    refine ⟨fun y => g (zetaS y), hg.continuousAt.tendsto.comp (zetaS.continuousAt hys), (zetaS.continuousAt hys).eventually hg', ?_⟩
    rw [hg'.self_of_nhds, zetaS.left_inv hys]
  have hL : ∀ n (p : ℝ × ℝ) (z : ℂ), expPolar p = z → expPolar (p + (neckLen (r n), 0)) = r n * z := fun n p z hz => by
    rw [GWMemoir.General.expPolar_add, hz, expPolar_neckLen (Complex.ofReal_ne_zero.2 (hr n).ne'), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n), mul_comm]
  have hC : ∀ y : S2, y ≠ inftyS → y ≠ zeroS → Tendsto (fun z : ℕ × S2 => (((B z.1).a (D.toY z.1 (ψ.symm (r z.1 * zetaS z.2))) - τ z.1, Φ ((B z.1).u (D.toY z.1 (ψ.symm (r z.1 * zetaS z.2))))) : SFT.Tgt N)) (atTop ×ˢ 𝓝 y) (𝓝 (cylA (some (P, b)) c₀ y, Φ (cylU P b m₀ y))) := fun y h1 h2 => by
    obtain ⟨e, he1, he2, he3⟩ := loc y h1 h2
    have h3 := (h.tendsto_shift hΦ hμ hr hr0 har hτ (e y)).comp (tendsto_id.prodMap he1)
    rw [← cylRead, he3] at h3
    refine h3.congr' ?_
    filter_upwards [tendsto_snd.eventually he2] with z hz
    have h4 := hL z.1 _ _ hz
    refine Prod.ext ?_ ?_
    · change (B z.1).a (D.toY z.1 (ψ.symm (expPolar (e z.2 + (neckLen (r z.1), 0))))) - τ z.1 = _
      rw [h4]
    · change Φ ((B z.1).u (D.toY z.1 (ψ.symm (expPolar (e z.2 + (neckLen (r z.1), 0)))))) - 0 = _
      rw [h4, sub_zero]
  have hH : ∀ᶠ z : ℕ × S2 in atTop ×ˢ 𝓝 s, CylHol J.Jtilde jStd (fun s => (B z.1).a (D.toY z.1 (ψ.symm (r z.1 * zetaS s))) - τ z.1) (fun s => (B z.1).u (D.toY z.1 (ψ.symm (r z.1 * zetaS s)))) z.2 := by
    obtain ⟨e, he1, he2, he3⟩ := loc s hs1 hs0
    filter_upwards [(tendsto_id.prodMap he1).eventually (h.eventually_cylHol hB hΦ hx hμ.le hr hr0 har (e s)), tendsto_snd.eventually he2, tendsto_snd.eventually (zetaS.open_source.mem_nhds (mem_zetaS_source.2 hs1))] with ⟨n, s'⟩ ⟨h1, h2⟩ h3 h4
    dsimp only [id, Prod.map] at h1 h2 h3 h4 ⊢
    rw [hL n _ _ h3] at h1 h2
    obtain ⟨ψ', a1, a2, a3⟩ := hx.holChart_ball (hk n)
    have a1' : HolChart (D.k n) ψ' := ⟨a1.smooth, a1.smooth_symm, a1.holo⟩
    obtain ⟨O, b1, b2, b3⟩ := _root_.eventually_nhds_iff.1 (h2.and (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)))
    have h5 := CylHol.isPlaneCurve a1' (O := O) (fun w hw => a2 (b1 w hw).2) fun w hw => by rw [a3]; exact (b1 w hw).1
    have hO' : IsOpen ((fun w : ℂ => (0 : ℂ) + r n • w) ⁻¹' O) := b2.preimage (by fun_prop)
    have h6 := h5.affine b2 (x := 0) (t := r n) (mapsTo_preimage _ _) (τ n)
    have h7 : ∀ s'' : S2, ψ'.symm (0 + r n • zetaS s'') = ψ.symm (r n * zetaS s'') := fun s'' => by rw [a3, zero_add, Complex.real_smul]
    refine cylHol_of_isPlaneCurve holChart_zetaS hO' h6 h4 ?_ (Eventually.of_forall fun s'' => ?_) (Eventually.of_forall fun s'' => ?_)
    · change (0 : ℂ) + r n • zetaS s' ∈ O
      rw [zero_add, Complex.real_smul]; exact b3
    · dsimp only; rw [h7]
    · dsimp only; rw [h7]
  have hemb := hΦ.isClosedEmbedding.isEmbedding
  exact smoothConv_of_cylHol (X := X₀) (kk := fun _ => jStd) (l := atTop) J.toCylJ.smooth J.toCylJ.sq tendsto_const_nhds hH (hO.mono fun y hy => cylHol_cyl P b c₀ m₀ hy.2 hy.1)
    (hO.mono fun y hy => (continuous_fst.tendsto _).comp (hC y hy.1 hy.2)) (hO.mono fun y hy => hemb.tendsto_nhds_iff.2 ((continuous_snd.tendsto _).comp (hC y hy.1 hy.2)))

end Conv

end SFT.Compactness
