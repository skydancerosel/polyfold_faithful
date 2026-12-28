import SFT.Compactness.LimitData
import SFT.Compactness.AreaMeasure
import SFT.Compactness.PlaneCurve
import GWMemoir.General.BubbleTreeUnstable

/-!
# Added marked points in the limit data

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.  Points are added to the domains so that the gradient of the curves is bounded; at the end they are forgotten.  The added points are
marked points of the presentation at which the curves are smooth.  The statements and the proofs are ours.

* `LimitData.exists_depth`: for each `ε` there are a depth `d` and `n₀` such that for `n ≥ n₀` the area of each neck beyond the depth `d`, and of the punctured disc of radius `e^{-2πd}` at each marked point, is less than `ε`.
* `GluedSeq.forget`, `NoNeckLoss.forget`, `LimitData.forget`: the presentation with the marked points `i ∈ ι` only.
* `HolSeqOn`: the maps are holomorphic near a point, `ν_n` is their `ω`-area there, and their energy is bounded.
* **`PointLimit J`**: the statement that the maps converge at a point if they converge near it and no area is lost there.  It is a definition; it is proved in `SFT/Compactness/PointLimit.lean` (`pointLimit`).
* **`LimitData.exists_forget`**: if `PointLimit J` holds, then the added points can be forgotten in the limit data.
* `LimitData.of_building`: a holomorphic building, as a constant sequence, has limit data.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Compactness

variable {m M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S]
variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]
variable {D : GluedSeq Y} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν : ∀ n, Measure (Y n).S} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}

/-! ## 1. The area in terms of the depth -/

theorem NoLossAt.exists_depth {x : D.X.S} {χ : OpenPartialHomeomorph D.X.S ℂ} (h : NoLossAt D ν x χ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ d₀ : ℝ, ∀ d ≥ d₀, ∀ᶠ n in atTop, ν n (neckImage D x χ n (Real.exp (-(2 * Real.pi * d)))) < ε := by
  obtain ⟨ρ, hρ, h1⟩ := h.upper ε hε
  refine ⟨-Real.log ρ / (2 * Real.pi), fun d hd => h1.mono fun n hn => (measure_mono (neckImage_mono D x χ n (Real.exp_pos _) ?_)).trans_lt hn⟩
  have h2 := (div_le_iff₀ (by positivity)).1 hd
  calc Real.exp (-(2 * Real.pi * d)) ≤ Real.exp (Real.log ρ) := Real.exp_le_exp.2 (by linarith)
    _ = ρ := Real.exp_log hρ

/-- **No loss of area, in terms of the depth**: one depth `d` and one `n₀` for all nodal points and all marked points. -/
theorem LimitData.exists_depth (h : LimitData (E := E) D a u ν σ a₀ u₀) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ) (hχ : ∀ i, AttachDisk D.𝒟 (D.X.marked i) (χ i)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (d : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, (∀ y : nodalPts D.X, ν n (neckImage D y.1 (D.𝒟.chart y) n (Real.exp (-(2 * Real.pi * d)))) < ε) ∧
      ∀ i, ν n (neckImage D (D.X.marked i) (χ i) n (Real.exp (-(2 * Real.pi * d)))) < ε := by
  choose d₁ h1 using fun y : nodalPts D.X => (h.necks.node y).exists_depth hε
  choose d₂ h2 using fun i => (h.necks.marked i (χ i) (hχ i)).exists_depth hε
  obtain ⟨c₁, hc₁⟩ := (finite_range d₁).bddAbove
  obtain ⟨c₂, hc₂⟩ := (finite_range d₂).bddAbove
  have h3 := (eventually_all.2 fun y => h1 y (max c₁ c₂) ((hc₁ (mem_range_self y)).trans (le_max_left _ _))).and
    (eventually_all.2 fun i => h2 i (max c₁ c₂) ((hc₂ (mem_range_self i)).trans (le_max_right _ _)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h3
  exact ⟨max c₁ c₂, n₀, hn₀⟩

/-! ## 2. Fewer marked points -/

/-- **The presentation with the marked points `i ∈ ι` only.** -/
def _root_.GWMemoir.General.GluedSeq.forget {Y : ℕ → NodalSurface M} (D : GluedSeq Y) (ι : Fin m ↪ Fin M) : GluedSeq fun n => NodalSurface.keepMarks (Y n) ι :=
  D.forgetMarks ι fun _ => NodalSurface.Iso.refl _

instance (X : NodalSurface M) (ι : Fin m ↪ Fin M) [h : MeasurableSpace X.S] : MeasurableSpace (NodalSurface.keepMarks X ι).S := h

theorem forget_toY {Y : ℕ → NodalSurface M} (D : GluedSeq Y) (ι : Fin m ↪ Fin M) (n : ℕ) (p : D.X.S) : (D.forget ι).toY n p = D.toY n p := rfl

/-- **No area is lost in the necks after some marked points are forgotten.** -/
theorem NoNeckLoss.forget (h : NoNeckLoss D ν) (hν : ∀ n y, ν n {y} = 0) (ι : Fin m ↪ Fin M) : NoNeckLoss (D.forget ι) ν where
  node y := h.node y
  marked i χ hχ := by
    obtain ⟨φ, hφ⟩ := exists_attachDisk_marked D.𝒟 (ι i)
    have h1 := h.marked (ι i) φ hφ
    refine LimMass.zero_of fun c hc => ?_
    obtain ⟨ρ, hρ, h2⟩ := h1.upper c hc
    have hO : φ.source ∩ φ ⁻¹' ball 0 ρ ∈ 𝓝 (D.X.marked (ι i)) := (φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hφ.mem, by rw [mem_preimage, hφ.zero]; exact mem_ball_self hρ⟩
    have hχ0 : Tendsto χ.symm (𝓝 0) (𝓝 (D.X.marked (ι i))) := by
      have := (χ.continuousAt_symm (hχ.target (mem_closedBall_self zero_le_one))).tendsto
      rwa [hχ.symm_zero] at this
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 (hχ0.eventually hO)
    refine ⟨r, hr, h2.mono fun n hn => ?_⟩
    have hs : neckImage (D.forget ι) (D.X.marked (ι i)) χ n r ⊆ neckImage D (D.X.marked (ι i)) φ n ρ ∪ {D.toY n (D.X.marked (ι i))} := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨e1, e2⟩ := hrB (mem_ball_zero_iff.2 hw.2)
      by_cases h0 : φ (χ.symm w) = 0
      · refine Or.inr (congrArg (D.toY n) ?_)
        rw [← φ.left_inv e1, h0, hφ.symm_zero]
      · exact Or.inl ⟨φ (χ.symm w), mem_annulus_marked D (ι i) n h0 (mem_ball_zero_iff.1 e2), congrArg (D.toY n) (φ.left_inv e1)⟩
    calc ν n (neckImage (D.forget ι) (D.X.marked (ι i)) χ n r) ≤ ν n (neckImage D (D.X.marked (ι i)) φ n ρ) + ν n {D.toY n (D.X.marked (ι i))} := (measure_mono hs).trans (measure_union_le _ _)
      _ < c := by rw [hν, add_zero]; exact hn

/-- **The limit data after some marked points are forgotten**, if the maps converge at the forgotten points.  The limits may be changed at the marked points. -/
theorem LimitData.forget (h : LimitData (E := E) D a u ν σ a₀ u₀) (hν : ∀ n y, ν n {y} = 0) (ι : Fin m ↪ Fin M) {a₁ : D.X.S → ℝ} {u₁ : D.X.S → Q} (ha : ∀ p ∉ range D.X.marked, a₁ p = a₀ p) (hu : ∀ p ∉ range D.X.marked, u₁ p = u₀ p)
    (hc : ∀ i ∉ range ι, SmoothConvAt E2 ℝ atTop (fun n p => a n (D.toY n p) - σ n p) a₁ (D.X.marked i) ∧ SmoothConvAt E2 E atTop (fun n p => u n (D.toY n p)) u₁ (D.X.marked i)) :
    LimitData (E := E) (D.forget ι) a u ν σ a₁ u₁ := by
  have key : ∀ p : D.X.S, p ∉ nodalPts D.X → p ∉ range (fun i => D.X.marked (ι i)) →
      SmoothConvAt E2 ℝ atTop (fun n p => a n (D.toY n p) - σ n p) a₁ p ∧ SmoothConvAt E2 E atTop (fun n p => u n (D.toY n p)) u₁ p := fun p h1 h2 => by
    by_cases h3 : p ∈ range D.X.marked
    · obtain ⟨i, rfl⟩ := h3
      exact hc i fun ⟨j, hj⟩ => h2 ⟨j, congrArg _ hj⟩
    · have h4 : ∀ᶠ q in 𝓝 p, q ∉ range D.X.marked := (finite_range _).isClosed.isOpen_compl.mem_nhds h3
      exact ⟨(h.conv_a p h1 h3).congr (Eventually.of_forall fun _ => rfl) (h4.mono ha), (h.conv_u p h1 h3).congr (Eventually.of_forall fun _ => rfl) (h4.mono hu)⟩
  exact ⟨h.shift, fun p h1 h2 => (key p h1 h2).1, fun p h1 h2 => (key p h1 h2).2, h.necks.forget hν ι⟩

/-! ## 3. Points at which the maps are smooth -/

section Added

variable [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {k : ℕ} {H : StableHamiltonian E Q k}

/-- **Holomorphic maps over the set `W ⊆ X`**: for large `n` the map `(a_n, u_n)` is `J̃`-holomorphic at the points of `Y_n` given by `W`; there `ν_n` is the measure of `u_n^*ω`, and the integrals of `φ(a_n) da_n ∧ u_n^*λ` are at most `Λ`. -/
structure HolSeqOn (J : H.CompatibleJ) (D : GluedSeq Y) (a : ∀ n, (Y n).S → ℝ) (u : ∀ n, (Y n).S → Q) (ν : ∀ n, Measure (Y n).S) (Λ : ℝ) (W : Set D.X.S) : Prop where
  hol : ∀ᶠ n in atTop, ∀ q ∈ W, CylHol J.Jtilde (Y n).j (a n) (u n) (D.toY n q)
  area : ∀ᶠ n in atTop, ∀ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ → ∀ A : Set ℂ, MeasurableSet A → A ⊆ φ.target → φ.symm '' A ⊆ D.toY n '' W →
    ν n (φ.symm '' A) = ∫⁻ z in A, ENNReal.ofReal (omDens H (fun z => u n (φ.symm z)) z)
  energy : ∀ᶠ n in atTop, ∀ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ → ∀ A : Set ℂ, MeasurableSet A → A ⊆ φ.target → φ.symm '' A ⊆ D.toY n '' W →
    ∀ f, IsEnergyDensity f → ∫⁻ z in A, ENNReal.ofReal (gradDens f (fun z => a n (φ.symm z)) z) ≤ ENNReal.ofReal Λ

theorem HolSeqOn.mono {J : H.CompatibleJ} {Λ : ℝ} {W W' : Set D.X.S} (h : HolSeqOn J D a u ν Λ W) (hW : W' ⊆ W) : HolSeqOn J D a u ν Λ W' where
  hol := h.hol.mono fun _ h q hq => h q (hW hq)
  area := h.area.mono fun _ h φ hφ A h1 h2 h3 => h φ hφ A h1 h2 (h3.trans (image_mono hW))
  energy := h.energy.mono fun _ h φ hφ A h1 h2 h3 => h φ hφ A h1 h2 (h3.trans (image_mono hW))

/-- **Convergence at a point**, a statement about `J`.  Let `p` be a point which is not nodal, let the maps be holomorphic near `p` with bounded energy, let them converge at the points near `p` other than `p`, and let no area be lost in the punctured disc at `p`.
Then the limits have values at `p` for which `a_n - σ_n` and `u_n` converge at `p` with all derivatives.  No assumption is made on the limits at `p`.  The statement is proved in `SFT/Compactness/PointLimit.lean` (`pointLimit`).  It is used for the added points, and it applies to a point at which a sphere was removed. -/
def PointLimit (J : H.CompatibleJ) : Prop :=
  ∀ {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] (D : GluedSeq Y) (a : ∀ n, (Y n).S → ℝ) (u : ∀ n, (Y n).S → Q) (ν : ∀ n, Measure (Y n).S)
    (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q) (p : D.X.S) (χ : OpenPartialHomeomorph D.X.S ℂ) (Λ : ℝ) (W : Set D.X.S), (∀ n, IsLocallyConstant (σ n)) → p ∉ nodalPts D.X → AttachDisk D.𝒟 p χ → NoLossAt D ν p χ →
    (∀ᶠ q in 𝓝[≠] p, SmoothConvAt E2 ℝ atTop (fun n p => a n (D.toY n p) - σ n p) a₀ q ∧ SmoothConvAt E2 E atTop (fun n p => u n (D.toY n p)) u₀ q) → W ∈ 𝓝 p → HolSeqOn J D a u ν Λ W →
    ∃ (a₁ : D.X.S → ℝ) (u₁ : D.X.S → Q), (∀ q, q ≠ p → a₁ q = a₀ q ∧ u₁ q = u₀ q) ∧
      SmoothConvAt E2 ℝ atTop (fun n p => a n (D.toY n p) - σ n p) a₁ p ∧ SmoothConvAt E2 E atTop (fun n p => u n (D.toY n p)) u₁ p

/-- **The added points can be forgotten**, if `PointLimit J` holds.  The shifts are the same, and the limits are changed at the added points only. -/
theorem LimitData.exists_forget [∀ n, BorelSpace (Y n).S] {J : H.CompatibleJ} (hJ : PointLimit J) (h : LimitData (E := E) D a u ν σ a₀ u₀) (hν : ∀ n y, ν n {y} = 0) (ι : Fin m ↪ Fin M) {Λ : ℝ}
    (hW : ∀ i ∉ range ι, ∃ W ∈ 𝓝 (D.X.marked i), HolSeqOn J D a u ν Λ W) :
    ∃ (a₁ : D.X.S → ℝ) (u₁ : D.X.S → Q), (∀ p, (∀ i ∉ range ι, p ≠ D.X.marked i) → a₁ p = a₀ p ∧ u₁ p = u₀ p) ∧ LimitData (E := E) (D.forget ι) a u ν σ a₁ u₁ := by
  classical
  have h1 : ∀ i, ∃ (b : D.X.S → ℝ) (w : D.X.S → Q), (∀ p, p ≠ D.X.marked i → b p = a₀ p ∧ w p = u₀ p) ∧ (i ∉ range ι →
      SmoothConvAt E2 ℝ atTop (fun n p => a n (D.toY n p) - σ n p) b (D.X.marked i) ∧ SmoothConvAt E2 E atTop (fun n p => u n (D.toY n p)) w (D.X.marked i)) := fun i => by
    by_cases hi : i ∈ range ι
    · exact ⟨a₀, u₀, fun _ _ => ⟨rfl, rfl⟩, fun h => absurd hi h⟩
    · obtain ⟨W, hW1, hW2⟩ := hW i hi
      obtain ⟨χ, hχ⟩ := exists_attachDisk_marked D.𝒟 i
      have h2 : ∀ᶠ q in 𝓝[≠] (D.X.marked i), q ∉ nodalPts D.X ∪ range D.X.marked := by
        have h3 : ∀ᶠ q in 𝓝 (D.X.marked i), q ∉ (nodalPts D.X ∪ range D.X.marked) \ {D.X.marked i} :=
          (((finite_nodalPts D.X).union (finite_range _)).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
        filter_upwards [h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h4 h5 h6 using h4 ⟨h6, h5⟩
      obtain ⟨b, w, e1, e2⟩ := hJ D a u ν σ a₀ u₀ (D.X.marked i) χ Λ W h.shift (GWMemoir.General.marked_not_mem_nodalPts i) hχ (h.necks.marked i χ hχ)
        (h2.mono fun q hq => ⟨h.conv_a q (fun h => hq (Or.inl h)) fun h => hq (Or.inr h), h.conv_u q (fun h => hq (Or.inl h)) fun h => hq (Or.inr h)⟩) hW1 hW2
      exact ⟨b, w, e1, fun _ => e2⟩
  choose b w hbw hconv using h1
  -- the limits with the new values at the added points
  let a₁ : D.X.S → ℝ := fun p => if hp : ∃ i, i ∉ range ι ∧ D.X.marked i = p then b hp.choose p else a₀ p
  let u₁ : D.X.S → Q := fun p => if hp : ∃ i, i ∉ range ι ∧ D.X.marked i = p then w hp.choose p else u₀ p
  have hoff : ∀ p, (∀ i ∉ range ι, p ≠ D.X.marked i) → a₁ p = a₀ p ∧ u₁ p = u₀ p := fun p hp => by
    have h2 : ¬ ∃ i, i ∉ range ι ∧ D.X.marked i = p := fun ⟨i, h3, h4⟩ => hp i h3 h4.symm
    exact ⟨dif_neg h2, dif_neg h2⟩
  have hat : ∀ i ∉ range ι, a₁ (D.X.marked i) = b i (D.X.marked i) ∧ u₁ (D.X.marked i) = w i (D.X.marked i) := fun i hi => by
    have h2 : ∃ j, j ∉ range ι ∧ D.X.marked j = D.X.marked i := ⟨i, hi, rfl⟩
    have h3 : h2.choose = i := D.X.marked.injective h2.choose_spec.2
    exact ⟨(dif_pos h2).trans (by rw [h3]), (dif_pos h2).trans (by rw [h3])⟩
  have hnear : ∀ i ∉ range ι, ∀ᶠ p in 𝓝 (D.X.marked i), a₁ p = b i p ∧ u₁ p = w i p := fun i hi => by
    have h2 : ∀ᶠ p in 𝓝 (D.X.marked i), p ∉ range D.X.marked \ {D.X.marked i} := ((finite_range _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h2] with p hp
    by_cases h3 : p = D.X.marked i
    · rw [h3]; exact hat i hi
    · have h4 := hoff p fun j _ hj => hp ⟨⟨j, hj.symm⟩, h3⟩
      have h5 := hbw i p h3
      exact ⟨h4.1.trans h5.1.symm, h4.2.trans h5.2.symm⟩
  refine ⟨a₁, u₁, hoff, h.forget hν ι (fun p hp => (hoff p fun i _ hi => hp ⟨i, hi.symm⟩).1) (fun p hp => (hoff p fun i _ hi => hp ⟨i, hi.symm⟩).2) fun i hi => ?_⟩
  exact ⟨(hconv i hi).1.congr (Eventually.of_forall fun _ => rfl) ((hnear i hi).mono fun _ h => h.1), (hconv i hi).2.congr (Eventually.of_forall fun _ => rfl) ((hnear i hi).mono fun _ h => h.2)⟩

end Added

/-! ## 4. A building as a constant sequence -/

section Building

variable [FiniteDimensional ℝ E] [T2Space Q] [CompactSpace Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ}

/-- **A holomorphic building of finite energy, as a constant sequence, has limit data**, if its punctures are among the marked points and the nodal points.  The measure is the `ω`-area, and the condition `2 ≤ k` is the one of `IsCurveBuilding.areaMeasure_univ_le`. -/
theorem LimitData.of_building (hk : 2 ≤ k) (hH : H.IsNondegenerate) {X : NodalSurface M} [hm : MeasurableSpace X.S] [hb : BorelSpace X.S] (𝒟 : SmallDiskStructure X) {B : BuildingData H (NodedSurface.ofNodal X)} (hB : B.IsCurveBuilding J) {Λ : ℝ} (hΛ : B.EnergyLE Λ)
    (hP : ∀ p ∈ B.punct, p ∈ nodalPts X ∨ p ∈ range X.marked) :
    LimitData (E := E) (constSeq 𝒟) (fun _ => B.a) (fun _ => B.u) (fun _ => @BuildingData.areaMeasure _ _ _ _ _ _ _ _ _ H (NodedSurface.ofNodal X) hm B) (fun _ _ => 0) B.a B.u := by
  let _ : MeasurableSpace (NodedSurface.ofNodal X).S := hm
  have _ : BorelSpace (NodedSurface.ofNodal X).S := hb
  have hf : @IsFiniteMeasure X.S hm B.areaMeasure := ⟨(hB.areaMeasure_univ_le hk hH hΛ).trans_lt ENNReal.ofReal_lt_top⟩
  have hp : ∀ p, p ∉ nodalPts X → p ∉ range X.marked → p ∉ B.punct := fun p h1 h2 h3 => (hP p h3).elim h1 h2
  exact LimitData.const (μ := B.areaMeasure) 𝒟 (fun x => measure_singleton (μ := B.areaMeasure) x) (fun p h1 h2 => hB.smooth_a p (hp p h1 h2)) fun p h1 h2 => hB.smooth_u p (hp p h1 h2)

end Building

end SFT.Compactness
