import SFT.Compactness.NeckCoord
import SFT.Compactness.NeckSmallArea
import SFT.Compactness.LimitData

/-!
# No area is lost in the necks

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.7 and 10.2.3.  The statements and the proofs are ours.

* `mem_annulus_expPolar`, `annulus_subset_expPolar`: a neck `|c|/ρ < |z| < ρ` in the coordinates `(s, t)`.
* `SmallWindows`: a bound for the gradient on the discs which avoid a set, and small areas of the windows of the cylinders which avoid it.
* `NeckCoord.image_subset`: the neck in the coordinate of `X` lies in the neck in the coordinates of the glued surfaces.
* **`noNeckLoss_of_windows`**: if holomorphic buildings satisfy `SmallWindows` for their special points, then no area is lost in the necks and at the marked points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

/-! ## 1. Necks in the coordinates `(s, t)` -/

theorem lt_exp_iff_radLog {r s : ℝ} (hr : 0 < r) : r < Real.exp (-2 * Real.pi * s) ↔ s < radLog r := by
  have h1 := Real.pi_pos
  conv_lhs => rw [← exp_radLog hr, Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith

theorem exp_lt_iff_radLog {r s : ℝ} (hr : 0 < r) : Real.exp (-2 * Real.pi * s) < r ↔ radLog r < s := by
  have h1 := Real.pi_pos
  conv_lhs => rw [← exp_radLog hr, Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith

theorem radLog_div {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) : radLog (c / ρ) = radLog c - radLog ρ := by
  rw [radLog, radLog, radLog, Real.log_div hc.ne' hρ.ne']; ring

/-- **The neck in the coordinates `(s, t)`.** -/
theorem expPolar_mem_annulus {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) : expPolar p ∈ annulus (‖c‖ / ρ) ρ ↔ radLog ρ < p.1 ∧ (c ≠ 0 → p.1 < neckLen c - radLog ρ) := by
  change (‖c‖ / ρ < ‖expPolar p‖ ∧ ‖expPolar p‖ < ρ) ↔ _
  rw [GWMemoir.norm_expPolar, exp_lt_iff_radLog hρ, and_comm]
  refine and_congr_right fun _ => ?_
  by_cases hc : c = 0
  · simp [hc, Real.exp_pos]
  · have h1 := norm_pos_iff.2 hc
    rw [lt_exp_iff_radLog (by positivity), radLog_div h1 hρ]
    exact ⟨fun h _ => h, fun h => h hc⟩

theorem exists_expPolar {z : ℂ} (hz : z ≠ 0) : ∃ p : ℝ × ℝ, expPolar p = z := by
  have h1 := norm_pos_iff.2 hz
  refine ⟨(radLog ‖z‖, -Complex.arg z / (2 * Real.pi)), ?_⟩
  have hπ := Real.pi_ne_zero
  rw [expPolar]
  conv_rhs => rw [← Complex.exp_log hz]
  congr 1
  rw [Complex.log, radLog]
  push_cast
  field_simp
  ring

/-- **The image of a neck** in the coordinates `(s, t)`. -/
theorem annulus_eq_image {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : annulus (‖c‖ / ρ) ρ = expPolar '' {p | radLog ρ < p.1 ∧ (c ≠ 0 → p.1 < neckLen c - radLog ρ)} := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, rfl⟩ := exists_expPolar (norm_pos_iff.1 ((div_nonneg (norm_nonneg c) hρ.le).trans_lt hz.1))
    exact ⟨p, (expPolar_mem_annulus hρ p).1 hz, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (expPolar_mem_annulus hρ p).2 hp

theorem tendsto_neckLen {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (r : ℝ) : ∀ᶠ n in atTop, c n ≠ 0 → r < neckLen (c n) := by
  have h1 : Tendsto (fun n => ‖c n‖) atTop (𝓝 0) := by simpa using hc.norm
  filter_upwards [h1.eventually_lt_const (Real.exp_pos (-2 * Real.pi * r))] with n hn h0
  exact (lt_exp_iff_radLog (norm_pos_iff.2 h0)).1 hn

/-! ## 2. One neck of one building -/

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {Φ : Q → RN N}

/-- **The gradient is bounded and the windows have small area**, off a set `Z`: the gradient is at most `C₁` at the centre of each holomorphic disc which avoids `Z`, and on each holomorphic cylinder the part `|s' - s| < W` has area less than `ħ` if the part `|s' - s| < W + 1` avoids `Z`. -/
structure SmallWindows {X : NodedSurface} [MeasurableSpace X.S] [BorelSpace X.S] (B : BuildingData H X) (Φ : Q → RN N) (Z : Set X.S) (C₁ W ħ : ℝ) : Prop where
  grad : ∀ ψ : OpenPartialHomeomorph X.S ℂ, HolChart X.j ψ → ball 0 1 ⊆ ψ.target → (∀ z ∈ ball (0 : ℂ) 1, ψ.symm z ∉ Z) → ‖fderiv ℝ (ambC Φ (fun z => B.a (ψ.symm z)) fun z => B.u (ψ.symm z)) 0‖ ≤ C₁
  window : ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ∀ s : ℝ, (∀ p : ℝ × ℝ, |p.1 - s| < W + 1 → expPolar p ∈ φ.target ∧ X.polar φ p ∉ Z) → B.areaMeasure (X.polar φ '' (Ioo (s - W) (s + W) ×ˢ univ)) < ENNReal.ofReal ħ

/-- **A neck of a building**: the form and the decay of the area, with constants which depend on `ρ` only. -/
theorem exists_neck_form_of_windows (J : H.CompatibleJ) (hn : 2 ≤ k) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (C₁ : ℝ) :
    ∃ (ħ W L ν : ℝ) (μ : orbits H → Bool → ℝ) (K : Set (EndKind H)), 0 < ħ ∧ 0 < W ∧ 0 < L ∧ 0 < ν ∧ (∀ P b, δ.δ (some P) < μ P b) ∧ K.Finite ∧ ∀ ρ : ℝ, 0 < ρ → ∃ S C A : ℝ, 0 ≤ A ∧
      ∀ (X : NodedSurface) [MeasurableSpace X.S] [BorelSpace X.S] (B : BuildingData H X), B.IsCurveBuilding J → ∀ Z : Set X.S, B.punct ⊆ Z → SmallWindows B Φ Z C₁ W ħ → ∀ (c : ℂ) (T : ℂ → X.S), (c ≠ 0 → 2 * S < neckLen c) →
        (∃ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ ∧ annulus (‖c‖ / ρ) ρ ⊆ φ.target ∧ ∀ z, φ.symm z = T z) → (∀ z ∈ annulus (‖c‖ / ρ) ρ, T z ∉ Z) →
          (∃ κ ∈ K, ∃ c', ∃ m ∈ Icc (0 : ℝ) 1, ∃ q : Q, DecaysBoth S C (κ.rate μ μ₀) (c ≠ 0) (neckLen c) (neckRead Φ B.a B.u T) (neckModel Φ κ c' m q)) ∧
          ∀ r, 0 < r → S ≤ radLog r → B.areaMeasure (T '' annulus (‖c‖ / r) r) ≤ ENNReal.ofReal (A * Real.exp (-(ν * radLog r))) := by
  obtain ⟨ħ, W, L, ν, μ, K, hħ, hW, hL, hν, hμ, hK, key⟩ := exists_form_of_windows J hn hN hΦ δ h0 h2 C₁
  choose C A hA key using key
  refine ⟨ħ, W, L + 1, ν, μ, K, hħ, hW, by linarith, hν, hμ, hK, fun ρ hρ => ⟨radLog ρ + 1 + L, C (radLog ρ + 1), A (radLog ρ + 1), hA _, fun X _ _ B hB Z hZ hw c T hR ⟨φ, hφ, hφt, hφT⟩ hT => ?_⟩⟩
  have e : ∀ p, X.polar φ p = T (expPolar p) := fun p => hφT _
  have hin : ∀ p : ℝ × ℝ, radLog ρ < p.1 → (c ≠ 0 → p.1 < neckLen c - radLog ρ) → expPolar p ∈ φ.target ∧ X.polar φ p ∉ Z := fun p h1 h2 => by
    have h3 := (expPolar_mem_annulus hρ p).2 ⟨h1, h2⟩
    exact ⟨hφt h3, by rw [e]; exact hT _ h3⟩
  have h5 := key (radLog ρ + 1) X B hB Z hZ hw.grad φ hφ (c ≠ 0) (neckLen c) (fun h => by linarith [hR h]) (fun p hp => by
    rw [mem_cylI_top] at hp
    exact hin p (by linarith [hp.1]) fun h => by linarith [hp.2 h]) fun s hs => hw.window φ hφ s fun p hp => by
      have hp' := abs_lt.1 hp
      -- the points at distance less than `1` from the window
      have h7 : ∃ s'' ∈ Ioo (s - W) (s + W), |p.1 - s''| < 1 := by
        refine ⟨s + W / (W + 1) * (p.1 - s), ?_, ?_⟩
        · have h8 : |W / (W + 1) * (p.1 - s)| < W := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < W / (W + 1)), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            exact mul_lt_mul_of_pos_left hp hW
          have := abs_lt.1 h8
          exact ⟨by linarith, by linarith⟩
        · have h8 : p.1 - (s + W / (W + 1) * (p.1 - s)) = (p.1 - s) / (W + 1) := by field_simp; ring
          rw [h8, abs_div, abs_of_pos (by positivity : 0 < W + 1), div_lt_one (by positivity)]
          exact hp
      obtain ⟨s'', h9, h10⟩ := h7
      have h11 := hs h9
      rw [mem_cylI_top] at h11
      have h12 := abs_lt.1 h10
      exact hin p (by linarith [h11.1]) fun h => by linarith [h11.2 h]
  have eF : (fun p => ((B.a (X.polar φ p), Φ (B.u (X.polar φ p))) : SFT.Tgt N)) = neckRead Φ B.a B.u T := funext fun p => by rw [e]; rfl
  rw [eF] at h5
  refine ⟨h5.1, fun r hr hs => ?_⟩
  have h6 := h5.2 (radLog r) hs
  rw [annulus_eq_image hr, ← image_comp]
  refine le_trans (measure_mono ?_) h6
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp, e p⟩

/-! ## 3. No area is lost -/

variable {M : ℕ} {Y : ℕ → NodalSurface M}

/-- The neck in the coordinate of `X` lies in the neck in the coordinates of the glued surfaces, at a point which is not nodal. -/
theorem NeckCoord.neckImage_subset {D : GluedSeq Y} {x : D.X.S} (hx : x ∉ nodalPts D.X) {χ : OpenPartialHomeomorph D.X.S ℂ} (hχ : AttachDisk D.𝒟 x χ) {ζ : ℕ → ℂ → D.X.S} {ρ : ℝ} (h : NeckCoord D x χ ζ ρ) {r : ℝ} (hr : 0 < r) :
    ∃ r' : ℝ, 0 < r' ∧ ∀ᶠ n in atTop, neckImage D x χ n r' ⊆ (fun z => D.toY n (ζ n z)) '' annulus (‖parAt x (D.c n)‖ / r) r := by
  obtain ⟨g, g0, g1, g2⟩ := h.inv
  have h1 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 0, ‖g p.1 p.2‖ < r := by
    have := g1.tendsto.norm
    rw [norm_zero] at this
    exact this.eventually_lt_const hr
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.1 (h1.and g2)
  obtain ⟨r', hr', hrV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min r' 1, lt_min hr' one_pos, hU.mono fun n hn => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [parAt_of_notMem hx, norm_zero, zero_div] at hz ⊢
  obtain ⟨h3, h4⟩ := hUV hn (hrV (mem_ball_zero_iff.2 (hz.2.trans_le (min_le_left _ _))))
  refine ⟨g n z, ⟨norm_pos_iff.2 fun h0 => ?_, h3⟩, congrArg (D.toY n) h4⟩
  dsimp only at h4
  rw [h0, h.center] at h4
  have h5 := χ.right_inv (hχ.target (mem_closedBall_zero_iff.2 (hz.2.le.trans (min_le_right _ _))))
  rw [← h4, hχ.zero] at h5
  exact absurd hz.1 (by rw [← h5, norm_zero]; exact lt_irrefl _)

/-- The measurable structure of a surface without its marked points; used as a local instance. -/
@[reducible] def ofNodalMeasurable (Y : NodalSurface M) [h : MeasurableSpace Y.S] : MeasurableSpace (NodedSurface.ofNodal Y).S := h

theorem ofNodalBorel (Y : NodalSurface M) [MeasurableSpace Y.S] [h : BorelSpace Y.S] : @BorelSpace (NodedSurface.ofNodal Y).S _ (ofNodalMeasurable Y) := h

attribute [local instance] ofNodalMeasurable ofNodalBorel

/-- The points of a neck are not special in `Y_n`. -/
theorem toY_neck_notMem [∀ n, MeasurableSpace (Y n).S] {D : GluedSeq Y} {n : ℕ} {q : D.X.S} (h : q ∈ D.𝒟.dom (D.c n) ∧ q ∉ D.X.special) : D.toY n q ∉ (Y n).special := toY_notMem_special (P := D.presentation) h.1 h.2

/-- **No area is lost in the necks and at the marked points.**  For each bound `C₁` of the gradient there are `ħ` and `W` such that: if holomorphic buildings on the glued surfaces `Y_n` have punctures at special points only, and off the special points the gradient is at most `C₁` and the windows of length `2W` have area less than `ħ`, then
no area is lost. -/
theorem exists_noNeckLoss_of_windows (J : H.CompatibleJ) (hn : 2 ≤ k) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (C₁ : ℝ) :
    ∃ ħ W : ℝ, 0 < ħ ∧ 0 < W ∧ ∀ {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] (D : GluedSeq Y) (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))), (∀ n, (B n).IsCurveBuilding J) → (∀ n, (B n).punct ⊆ (Y n).special) →
      (∀ n, SmallWindows (B n) Φ (Y n).special C₁ W ħ) → NoNeckLoss D fun n => (B n).areaMeasure := by
  obtain ⟨δ⟩ := exists_weightSelector (J := J) hN
  obtain ⟨ħ, W, L, ν, μ, K, hħ, hW, hL, hν, hμ, hK, key⟩ := exists_neck_form_of_windows J hn hN hΦ δ one_pos (by linarith [Real.pi_gt_three]) C₁
  refine ⟨ħ, W, hħ, hW, fun {M Y} _ _ D B hB hp hw => ?_⟩
  have hc : ∀ x, Tendsto (fun n => parAt x (D.c n)) atTop (𝓝 0) := fun x => by
    by_cases hx : x ∈ nodalPts D.X
    · exact (D.c_lim ⟨x, hx⟩).congr fun n => (parAt_of_eq x (D.c n) (y := ⟨x, hx⟩) rfl).symm
    · exact tendsto_const_nhds.congr fun n => (parAt_of_notMem hx (D.c n)).symm
  -- the area of a neck in the coordinates of the glued surfaces
  have main : ∀ (x : D.X.S) (χ : OpenPartialHomeomorph D.X.S ℂ) (ζ : ℕ → ℂ → D.X.S) (ρ : ℝ), NeckCoord D x χ ζ ρ → (∀ᶠ n in atTop, ∀ z ∈ annulus (‖parAt x (D.c n)‖ / ρ) ρ, ζ n z ∈ D.𝒟.dom (D.c n) ∧ ζ n z ∉ D.X.special) →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, (B n).areaMeasure ((fun z => D.toY n (ζ n z)) '' annulus (‖parAt x (D.c n)‖ / r) r) < ε := fun x χ ζ ρ hζ hoff ε hε => by
    obtain ⟨S, C, A, hA, hkey⟩ := key ρ hζ.pos
    have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal (A * Real.exp (-(ν * s)))) atTop (𝓝 0) := by
      have a1 : Tendsto (fun s : ℝ => Real.exp (-(ν * s))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hν)
      have a2 := (ENNReal.continuous_ofReal.tendsto _).comp (a1.const_mul A)
      rwa [mul_zero, ENNReal.ofReal_zero] at a2
    obtain ⟨s, hs, hsS⟩ := ((h1.eventually_lt_const hε).and (eventually_ge_atTop S)).exists
    have hr : radLog (Real.exp (-2 * Real.pi * s)) = s := by
      rw [radLog, Real.log_exp]; field_simp [Real.pi_ne_zero]
    refine ⟨Real.exp (-2 * Real.pi * s), Real.exp_pos _, ?_⟩
    filter_upwards [hζ.chart, hoff, tendsto_neckLen (hc x) (2 * S)] with n ⟨φ, hφ, h2, h3⟩ h4 h5
    have h6 := (hkey (NodedSurface.ofNodal (Y n)) (B n) (hB n) (Y n).special (hp n) (hw n) (parAt x (D.c n)) (fun z => D.toY n (ζ n z)) h5 ⟨φ, hφ, h2, h3⟩ fun z hz => toY_neck_notMem (h4 z hz)).2 _ (Real.exp_pos _) (by rw [hr]; exact hsS)
    rw [hr] at h6
    exact h6.trans_lt hs
  refine ⟨fun y => LimMass.zero_of fun c hc => ?_, fun i χ hχ => LimMass.zero_of fun c hc => ?_⟩
  · exact main y.1 _ _ 1 (neckCoord_nodal D y) (Eventually.of_forall fun n z hz => neck_off_nodal D y n hz) c hc
  · have hx := GWMemoir.General.marked_not_mem_nodalPts (X := D.X) i
    obtain ⟨ζ, ρ, h1⟩ := exists_neckCoord D hx hχ
    obtain ⟨r, hr, h3⟩ := main _ χ ζ ρ h1.toNeckCoord h1.off c hc
    obtain ⟨r', hr', h4⟩ := h1.toNeckCoord.neckImage_subset hx hχ hr
    exact ⟨r', hr', (h3.and h4).mono fun n hn => (measure_mono hn.2).trans_lt hn.1⟩

end SFT.Compactness
