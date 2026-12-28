import SFT.Compactness.AreaGap
import SFT.Compactness.LimitHolomorphic
import SFT.Compactness.Contraction
import SFT.Compactness.NeckLoss
import SFT.Compactness.NeckKind
import SFT.Compactness.InsertNeck
import SFT.Compactness.GluedPubForms

/-!
# Closed curves of small area

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Section 10.2.  Let `Y_n` be closed surfaces without special points which converge to one unstable component `D.X`: a sphere or a torus without nodes, or a sphere with two of
its points identified.  If the curves on `Y_n` leave no area on `D.X`, then the area of `Y_n` is `0` for some `n`.  The statement and the proof are ours.

The limit is holomorphic with `u₀^*ω = 0`.  Without nodes it is constant.  At a pair of nodes the curve on the neck is near a trivial cylinder or near a constant.  Along a trivial cylinder of period `T` the function `a_n` changes by `T` times the length of the neck, but on the rest of the closed
surface by a bounded amount; so it is near a constant, `a₀` is bounded, and the limit is constant, by Liouville.  In all cases `u_n(Y_n)` lies in a small ball of `Q` for large `n`, so `u_n` is homotopic to a constant map, and the area is `0`.

* **`LimitData.isVert`**: where no area is left, the limit is holomorphic with `u₀^*ω = 0`.
* `exists_nhds_area_zero`: a closed curve in a small ball has area `0`.
* `LimitData.exists_neck_const`: the neck of a closed curve is near a constant.
* `const_of_isVert_bounded`: a bounded vertical map on a sphere without two points is constant.
* **`exists_area_zero_of_closed`**: the statement above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Fredholm

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] {ν : ∀ n, Measure (Y n).S} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {Λ : ℝ}
  {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q}

/-! ## 1. Points without area -/

/-- The limits are holomorphic off the special points. -/
theorem LimitData.cylHol_of_holSeq {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) (hH : HolSeq J Y a u ν Λ) {p : D.X.S} (hp : p ∉ D.X.special) : CylHol J.Jtilde D.X.j a₀ u₀ p := by
  have hp1 : p ∉ range D.X.marked := fun h => hp (Or.inl h)
  have hp2 : p ∉ nodalPts D.X := fun h => hp (Or.inr h)
  refine h.cylHol hp2 hp1 ?_
  have h1 : Tendsto (fun n : ℕ => (n, p)) atTop (atTop ×ˢ 𝓝 p) := tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [h1.eventually (D.eventually_mem_dom hp2)] with n hn using hH.hol n _ (toY_notMem_special (P := D.presentation) hn hp)

/-- A holomorphic map the density of which vanishes in a coordinate is vertical. -/
theorem isVert_of_omDens {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) {z : ℂ} (hz : z ∈ φ.target) {a : X.S → ℝ} {u : X.S → Q} (h : CylHol J.Jtilde X.j a u (φ.symm z)) (h0 : omDens H (fun z => u (φ.symm z)) z = 0) :
    IsVert J X a u (φ.symm z) := by
  refine ⟨h, fun v => ?_⟩
  by_contra hv
  have hsy := hφ.smooth_symm z hz
  have h1 : 0 ≤ pullOm H.om u (φ.symm z) v (X.j.J (φ.symm z) v) := om_nonneg_of_hol (h.holo v)
  have h2 := isPosAt_of_one (j := X.j) (lt_of_le_of_ne h1 (Ne.symm hv))
  have h3 : dens (pullOm H.om u) φ z = 0 := (dens_pullOm (hsy.mdifferentiableAt (by simp)) (h.smooth_u.mdifferentiableAt (by simp))).trans h0
  have h4 : dInv φ z 1 ≠ 0 := fun h5 => by
    have h6 := HasMFDerivAt.comp z ((hφ.smooth _ (φ.map_target hz)).mdifferentiableAt (by simp)).hasMFDerivAt (hsy.mdifferentiableAt (by simp)).hasMFDerivAt
    have h7 : (φ ∘ φ.symm) =ᶠ[𝓝 z] fun z => z := by filter_upwards [φ.open_target.mem_nhds hz] with y hy using φ.right_inv hy
    have h8 := (h6.congr_of_eventuallyEq h7.symm).mfderiv
    have h10 : (1 : ℂ) = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm z) : E2 →L[ℝ] ℂ) (dInv φ z 1) :=
      (congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) (mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := z))).symm.trans (congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) h8)
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (h10.trans ((congrArg (fun v : E2 => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm z) : E2 →L[ℝ] ℂ) v) h5).trans (map_zero _)))
  have h5 := h2 _ h4
  rw [← dInv_I hφ hz] at h5
  exact h5.ne' h3

/-- **Where no area is left, the limit is vertical**: `(a₀, u₀)` is holomorphic and `u₀^*ω = 0` at a point `p` off the special points with `NullAt D ν p`. -/
theorem LimitData.isVert {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) (hH : HolSeq J Y a u ν Λ) {p : D.X.S} (hp : p ∉ D.X.special) (h0 : NullAt D ν p) :
    IsVert J (NodedSurface.ofNodal D.X) a₀ u₀ p := by
  have hp2 : p ∉ nodalPts D.X := fun h => hp (Or.inr h)
  have hne : Nonempty D.X.S := ⟨p⟩
  have hhol := h.cylHol_of_holSeq hH hp
  obtain ⟨m, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨O, hO, hO0⟩ := h0
  have hsp : IsOpen D.X.specialᶜ := (finite_special D.X).isClosed.isOpen_compl
  obtain ⟨φ, s, f, hφ, hps, hφ0, hφW, hs, hst, hf, hΨ⟩ := D.exists_charts hp2 (inter_mem hO (hsp.mem_nhds hp))
  have hst' : ∀ z ∈ ball (0 : ℂ) s, z ∈ φ.target := fun z hz => hst (ball_subset_closedBall hz)
  have hsy : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm z := hφ.smooth_symm
  have hs0 : φ.symm 0 = p := by rw [← hφ0, φ.left_inv hps]
  -- the maps in the coordinates
  let w : ℕ → ℂ → Q := fun n z => u n (D.toY n (f n (φ.symm z)))
  have hoff : ∀ z ∈ ball (0 : ℂ) s, φ.symm z ∉ D.X.special := fun z hz => (hφW (φ.map_target (hst' z hz))).2
  have hE : ∀ z ∈ ball (0 : ℂ) s, SmoothConvAt E2 E atTop (fun n q => u n (D.toY n (f n q))) u₀ (φ.symm z) := fun z hz =>
    SmoothConvAt.comp (f := fun n q => f n q) (g := fun q => q) (x := φ.symm z) (h.conv_u _ (fun h => hoff z hz (Or.inr h)) fun h => hoff z hz (Or.inl h)) (hf _)
  have hconv : ∀ z ∈ ball (0 : ℂ) s, SmoothConvAt ℂ E atTop w (fun z => u₀ (φ.symm z)) z := fun z hz => by
    have h2 : SmoothConvAt ℂ E2 atTop (fun _ : ℕ => φ.symm) φ.symm z := smoothConvAt_const (by
      filter_upwards [φ.open_target.mem_nhds (hst' z hz)] with y hy using hsy y hy)
    exact (hE z hz).comp h2
  have hjet : ∀ z ∈ ball (0 : ℂ) s, PointJetConv ⊤ atTop (fun n z => Φ (w n z)) (fun z => Φ (u₀ (φ.symm z))) z := fun z hz =>
    smoothConvAt_iff_pointJetConv.1 (SmoothConvAt.comp (f₂ := fun _ => Φ) (g₂ := Φ) (smoothConvAt_const (Eventually.of_forall fun q => hΦ.contMDiff q)) (hconv z hz))
  -- a disc on which the maps are holomorphic
  obtain ⟨r, hr, hrs, hrd⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) r, f n (φ.symm z) ∈ D.𝒟.dom (D.c n) := by
    have h1 : Tendsto (fun q : ℕ × ℂ => (q.1, f q.1 (φ.symm q.2))) (atTop ×ˢ 𝓝 0) (atTop ×ˢ 𝓝 p) := by
      refine tendsto_fst.prodMk ?_
      have h2 := (φ.continuousAt_symm (hst' 0 (mem_ball_self hs))).tendsto
      rw [hs0] at h2
      exact (hf p).tendsto.comp (tendsto_id.prodMap h2)
    obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 (h1.eventually (D.eventually_mem_dom hp2))
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
    exact ⟨min r s, lt_min hr hs, min_le_right _ _, hA.mono fun n hn z hz => hAB hn (hrB (ball_subset_ball (min_le_left _ _) hz))⟩
  have hrs' : ball (0 : ℂ) r ⊆ ball 0 s := ball_subset_ball hrs
  have hcur0 : IsPlaneCurve J (ball 0 r) (fun z => a₀ (φ.symm z)) fun z => u₀ (φ.symm z) :=
    CylHol.isPlaneCurve hφ (fun z hz => hst' z (hrs' hz)) fun z hz => h.cylHol_of_holSeq hH (hoff z (hrs' hz))
  have hcn : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (w n) (ball 0 r) ∧ ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omDens H (w n) z) ≤ ν n (D.toY n '' O) := by
    filter_upwards [hΨ, hrd] with n ⟨Ψ, k1, k2, k3⟩ k4
    have k5 : ∀ z ∈ ball (0 : ℂ) r, Ψ.symm z ∉ (Y n).special := fun z hz => by
      rw [(k3 z (hrs' hz)).2]
      exact toY_notMem_special (P := D.presentation) (k4 z hz) (k3 z (hrs' hz)).1.2
    have k6 : IsPlaneCurve J (ball 0 r) (fun z => a n (Ψ.symm z)) fun z => u n (Ψ.symm z) := CylHol.isPlaneCurve k1 (hrs'.trans k2) fun z hz => hH.hol n _ (k5 z hz)
    have k7 : EqOn (omDens H (w n)) (omDens H fun z => u n (Ψ.symm z)) (ball 0 r) := fun z hz => by
      have h1 : w n =ᶠ[𝓝 z] fun z => u n (Ψ.symm z) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (congrArg (u n) (k3 y (hrs' hy)).2).symm
      simp only [omDens, dQ, h1.mfderiv_eq, h1.eq_of_nhds]
    refine ⟨k6.smooth_u.congr fun z hz => (congrArg (u n) (k3 z (hrs' hz)).2).symm, ?_⟩
    rw [setLIntegral_congr_fun measurableSet_ball fun z hz => congrArg ENNReal.ofReal (k7 hz), ← hH.area n Ψ k1 _ measurableSet_ball (hrs'.trans k2) (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact k5 z hz))]
    refine measure_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (k3 z (hrs' hz)).1.1, (k3 z (hrs' hz)).2.symm⟩
  have hlim : ∀ z ∈ ball (0 : ℂ) r, Tendsto (fun n => omDens H (w n) z) atTop (𝓝 (omDens H (fun z => u₀ (φ.symm z)) z)) := fun z hz => by
    have h1 : Tendsto (fun n : ℕ => (n, z)) atTop (atTop ×ˢ 𝓝 z) := tendsto_id.prodMk tendsto_const_nhds
    refine tendsto_omDens hΦ ?_ ((hcur0.smooth_u.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)) ((hΦ.contMDiff.continuous.tendsto _).comp ((hconv z (hrs' hz)).tendsto.comp h1)) ((hjet z (hrs' hz)).fderiv_top.tendsto_zero.comp h1)
    filter_upwards [hcn] with n hn using (hn.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  -- the limit has no area
  have hF : ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omDens H (fun z => u₀ (φ.symm z)) z) = 0 := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hcn
    have h1 : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (omDens H (w (n + n₀)) z)) (volume.restrict (ball 0 r)) := fun n =>
      ((continuousOn_omDens isOpen_ball (hn₀ _ (Nat.le_add_left _ _)).1).aemeasurable measurableSet_ball).ennreal_ofReal
    refine le_antisymm ?_ zero_le
    calc ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omDens H (fun z => u₀ (φ.symm z)) z)
        = ∫⁻ z in ball (0 : ℂ) r, liminf (fun n => ENNReal.ofReal (omDens H (w (n + n₀)) z)) atTop := setLIntegral_congr_fun measurableSet_ball fun z hz =>
          ((ENNReal.continuous_ofReal.tendsto _).comp ((hlim z hz).comp (tendsto_add_atTop_nat n₀))).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omDens H (w (n + n₀)) z)) atTop := lintegral_liminf_le' h1
      _ ≤ liminf (fun n => ν (n + n₀) (D.toY (n + n₀) '' O)) atTop := liminf_le_liminf (Eventually.of_forall fun n => (hn₀ _ (Nat.le_add_left _ _)).2)
      _ = 0 := (hO0.comp (tendsto_add_atTop_nat n₀)).liminf_eq
  have hc0 : ContinuousOn (omDens H fun z => u₀ (φ.symm z)) (ball 0 r) := continuousOn_omDens isOpen_ball hcur0.smooth_u
  have hzero : omDens H (fun z => u₀ (φ.symm z)) 0 = 0 := by
    have h1 := (lintegral_eq_zero_iff' ((hc0.aemeasurable measurableSet_ball).ennreal_ofReal)).1 hF
    have h2 : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r), omDens H (fun z => u₀ (φ.symm z)) z = 0 := by
      filter_upwards [h1, ae_restrict_mem measurableSet_ball] with z hz hz'
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 hz) (hcur0.omDens_nonneg hz')
    exact Measure.eqOn_open_of_ae_eq h2 isOpen_ball hc0 continuousOn_const (mem_ball_self hr)
  exact (congrArg (IsVert J (NodedSurface.ofNodal D.X) a₀ u₀) hs0).mp
    (isVert_of_omDens (X := NodedSurface.ofNodal D.X) hφ (hst' 0 (mem_ball_self hs)) ((congrArg (CylHol J.Jtilde D.X.j a₀ u₀) hs0).mpr hhol) hzero)

/-! ## 2. Closed curves near a point -/

/-- **Closed curves near a point have no area**: the map is homotopic to a constant map. -/
theorem exists_nhds_area_zero (hn : 2 ≤ k) (hN : H.IsNondegenerate) (q₀ : Q) : ∃ O ∈ 𝓝 q₀, ∀ (X : NodedSurface) [MeasurableSpace X.S] [BorelSpace X.S] (B : BuildingData H X), B.IsCurveBuilding J → B.punct = ∅ → (∀ y, B.u y ∈ O) → B.areaMeasure univ = 0 := by
  obtain ⟨δ⟩ := exists_weightSequence J hN
  let ψ := chartAt E q₀
  have hq := mem_chart_source E q₀
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 ψ.open_target (ψ q₀) (ψ.map_source hq)
  refine ⟨ψ.source ∩ ψ ⁻¹' ball (ψ q₀) r, inter_mem (ψ.open_source.mem_nhds hq) (ψ.continuousAt hq (isOpen_ball.mem_nhds (mem_ball_self hr))), fun X _ _ B hB hP hu => ?_⟩
  by_cases hne : Nonempty X.S
  swap
  · have : IsEmpty X.S := not_nonempty_iff.1 hne
    rw [univ_eq_empty_iff.2 this, measure_empty]
  rw [hB.areaMeasure_univ hn hN]
  have hcu : Continuous B.u := continuous_iff_continuousAt.2 fun y => (hB.isEndMap hn δ).continuousAt (by rw [hP]; exact notMem_empty y)
  let h : unitInterval → X.S → Q := fun t y => ψ.symm (ψ (B.u y) + (t : ℝ) • (ψ q₀ - ψ (B.u y)))
  have hin : ∀ (t : unitInterval) y, ψ (B.u y) + (t : ℝ) • (ψ q₀ - ψ (B.u y)) ∈ ball (ψ q₀) r := fun t y => (convex_ball _ _).add_smul_sub_mem (hu y).2 (mem_ball_self hr) t.2
  have h1 : IsEndMap H X 3 B.punct ∅ fun _ => q₀ := by
    rw [hP]
    exact ⟨finite_empty, finite_empty, fun x _ _ => contMDiffAt_const, fun x _ hx => absurd hx (notMem_empty x), fun x hx => absurd hx (notMem_empty x)⟩
  have hψu : Continuous fun y => ψ (B.u y) := ψ.continuousOn.comp_continuous hcu fun y => (hu y).1
  have hc : Continuous (uncurry h) := ψ.continuousOn_symm.comp_continuous
    ((hψu.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul (continuous_const.sub (hψu.comp continuous_snd)))) fun p => hrt (hin p.1 p.2)
  have h2 := integral_eq_of_orbit_homotopy_univ (h := h) le_rfl (hB.isEndMap hn δ) h1 hc.continuousOn (fun z hz => by rw [hP] at hz; exact absurd hz (notMem_empty z)) (fun z _ => by
    change ψ.symm (ψ (B.u z) + (0 : ℝ) • (ψ q₀ - ψ (B.u z))) = _
    rw [zero_smul, add_zero, ψ.left_inv (hu z).1]) fun z _ => by
    change ψ.symm (ψ (B.u z) + (1 : ℝ) • (ψ q₀ - ψ (B.u z))) = _
    rw [one_smul, add_sub_cancel, ψ.left_inv hq]
  have h3 : X.surfaceIntegral (pullOm H.om fun _ : X.S => q₀) = 0 := by
    rw [show (pullOm H.om fun _ : X.S => q₀) = fun _ => 0 from funext fun y => pullOm_eq_zero mfderiv_const]
    exact surfaceIntegral_zero (X := X.conn)
  rw [h2, h3, ENNReal.ofReal_zero]

/-! ## 3. The neck of a closed curve -/

/-- A property which holds for large `n` near each point of a compact set holds on this set for large `n`. -/
theorem eventually_forall_compact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {P : ℕ → X → Prop} (h : ∀ p ∈ K, ∀ᶠ t : ℕ × X in atTop ×ˢ 𝓝 p, P t.1 t.2) : ∀ᶠ n in atTop, ∀ p ∈ K, P n p := by
  refine hK.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ p ∈ s, P n p) (Eventually.of_forall fun n p hp => absurd hp (notMem_empty p)) (fun s t hst ht => ht.mono fun n hn p hp => hn p (hst hp))
    (fun s t hs ht => (hs.and ht).mono fun n hn p hp => hp.elim (hn.1 p) (hn.2 p)) fun p hp => ?_
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 (h p hp)
  exact ⟨{q | B q}, mem_nhdsWithin_of_mem_nhds hB, hA.mono fun n hn q hq => hAB hn hq⟩

/-- On a compact set of points which are not special the functions `a_n - σ_n` are bounded. -/
theorem LimitData.exists_bound {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) {K : Set D.X.S} (hK : IsCompact K) (hs : ∀ p ∈ K, p ∉ D.X.special) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ p ∈ K, |a n (D.toY n p) - σ n p| ≤ C := by
  have hc : ContinuousOn a₀ K := fun p hp => (h.conv_a p (fun h => hs p hp (Or.inr h)) fun h => hs p hp (Or.inl h)).cont.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨C + 1, eventually_forall_compact hK (P := fun n p => |a n (D.toY n p) - σ n p| ≤ C + 1) fun p hp => ?_⟩
  have h1 := (h.conv_a p (fun h => hs p hp (Or.inr h)) fun h => hs p hp (Or.inl h)).tendsto
  filter_upwards [(h1.abs).eventually (gt_mem_nhds (lt_of_le_of_lt (hC p hp) (lt_add_one C)))] with t ht using ht.le

/-- The inverse of the coordinate on a glued neck, `z ↦ toY_n (χ_x⁻¹ z)`, is the inverse of a holomorphic chart of `Y_n`. -/
theorem exists_neckChart (D : GluedSeq Y) (n : ℕ) (x : nodalPts D.X) (hc : (D.c n).at' x ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ ∧ (∀ p : ℝ × ℝ, 0 < p.1 → p.1 < neckLen ((D.c n).at' x) → expPolar p ∈ φ.target) ∧ ∀ z, φ.symm z = D.toY n (D.𝒟.pt x z) := by
  have h0 := iso_holChart₂ (D.iso n).symm (SmallDiskStructure.annulusChart_hol (𝒟 := D.𝒟) (c := D.c n) (x := x) (D.agrees n))
  refine ⟨nodeChartY D n x, ⟨h0.smooth, h0.smooth_symm, h0.holo⟩, fun p h1 h2 => ?_, fun z => rfl⟩
  have h3 : expPolar p ∈ (D.𝒟.annulusChart (D.c n) x).target := by
    rw [SmallDiskStructure.annulusChart_target hc]
    have h4 := (expPolar_mem_annulus (c := (D.c n).at' x) one_pos p).2 (by rw [show radLog 1 = 0 by simp [radLog], sub_zero]; exact ⟨h1, fun _ => h2⟩)
    rw [div_one] at h4
    exact h4
  exact ⟨h3, mem_univ _⟩

/-- The two coordinates of a glued neck: `s` on one side is `R - s` on the other. -/
theorem toY_pt_partner (D : GluedSeq Y) (n : ℕ) (x : nodalPts D.X) (hc : (D.c n).at' x ≠ 0) {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : p.1 < neckLen ((D.c n).at' x)) :
    D.toY n (D.𝒟.pt x (expPolar p)) = D.toY n (D.𝒟.pt (partner x) ((D.c n).at' x / expPolar p)) ∧ ‖(D.c n).at' x / expPolar p‖ = Real.exp (-2 * Real.pi * (neckLen ((D.c n).at' x) - p.1)) := by
  obtain ⟨h3, h4⟩ := norm_expPolar_neck h1 fun _ => h2
  have h5 : ‖(D.c n).at' x / expPolar p‖ < 1 := by rw [norm_div]; exact (div_lt_one ((norm_nonneg _).trans_lt h3)).2 h3
  refine ⟨congrArg (D.iso n).φ (SmallDiskStructure.relAt_pt hc h4 h5 (mul_div_cancel₀ _ (expPolar_ne_zero p))).proj_eq, ?_⟩
  have h6 := norm_pos_iff.2 hc
  rw [norm_div, GWMemoir.norm_expPolar, ← Real.exp_log h6, ← Real.exp_sub]
  congr 1
  rw [neckLen]
  have := Real.pi_ne_zero
  field_simp
  ring

theorem pt_mem_component {X : NodalSurface M} (𝒟 : SmallDiskStructure X) (x : nodalPts X) {z : ℂ} (h1 : ‖z‖ ≤ 1) : 𝒟.pt x z ∈ connectedComponent x.1 :=
  (SmallDiskStructure.isPreconnected_cdisk x).subset_connectedComponent (SmallDiskStructure.self_mem_cdisk x zero_le_one) (SmallDiskStructure.pt_mem_cdisk h1 h1)

theorem EndKind.rate_pos {δ : WeightSelector J} {μ : orbits H → Bool → ℝ} (hμ : ∀ P b, δ.δ (some P) < μ P b) {μ₀ : ℝ} (h0 : 0 < μ₀) : ∀ κ : EndKind H, 0 < κ.rate μ μ₀
  | none => h0
  | some (P, b) => (δ.pos _).trans (hμ P b)

variable [∀ n, BorelSpace (Y n).S] {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {m : ℕ} {Φ : Q → RN m}

attribute [local instance] ofNodalMeasurable ofNodalBorel

/-- **The neck of a closed curve**: let the area of `Y_n` converge to `0`, and let the two sides of a glued neck lie on the same component of `D.X`.  Then the map on the neck is near a constant, not near a trivial cylinder: `a_n` changes along a trivial cylinder by its slope times the length of
the neck, and on the rest by a bounded amount. -/
theorem LimitData.exists_neck_const (hn : 2 ≤ k) (hN : H.IsNondegenerate) (hB : ∀ n, (B n).IsCurveBuilding J) {Λ' : ℝ} (hΛ : ∀ n, (B n).EnergyLE Λ') (hP : ∀ n, (B n).punct = ∅) (hΦ : IsProperEmbedding E Φ)
    {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) ν σ a₀ u₀) (hA : Tendsto (fun n => (B n).areaMeasure univ) atTop (𝓝 0))
    (hm : range D.X.marked = ∅) (x : nodalPts D.X) (hc : ∀ n, (D.c n).at' x ≠ 0) (hx : (partner x).1 ∈ connectedComponent x.1) :
    ∃ (S C : ℝ) (c : ℕ → ℝ) (q : ℕ → Q), 0 < S ∧ ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, S < p.1 → p.1 < neckLen ((D.c n).at' x) / 2 + 2 →
      ‖neckRead Φ (B n).a (B n).u (fun z => D.toY n (D.𝒟.pt x z)) p - ((c n, Φ (q n)) : SFT.Tgt m)‖ ≤ C * Real.exp (-p.1) := by
  obtain ⟨δ⟩ := exists_weightSelector (J := J) hN
  obtain ⟨ħ, L, μ, K, hħ, hL, hμ, hK, key⟩ := exists_form_of_small_area J hn hN hΦ δ one_pos (by linarith [Real.pi_gt_three]) Λ'
  obtain ⟨C, hC⟩ := key 0
  set R : ℕ → ℝ := fun n => neckLen ((D.c n).at' x) with hR
  have hRt : Tendsto R atTop atTop := tendsto_atTop.2 fun r => (tendsto_neckLen (D.c_lim x) r).mono fun n h1 => (h1 (hc n)).le
  set F : ℕ → ℝ × ℝ → SFT.Tgt m := fun n => neckRead Φ (B n).a (B n).u fun z => D.toY n (D.𝒟.pt x z) with hF
  -- the forms
  have h1 : ∀ᶠ n in atTop, ∃ κ ∈ K, ∃ c, ∃ q : ℝ × Q, DecaysBoth L C (κ.rate μ 1) True (R n) (F n) (neckModel Φ κ c q.1 q.2) := by
    filter_upwards [hRt.eventually_ge_atTop (2 * 0 + 2 * L), hA.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hħ))] with n h2 h3
    obtain ⟨φ, f1, f2, f3⟩ := exists_neckChart D n x (hc n)
    have hI : ∀ s : ℝ, s ∈ cylI ((0 : ℝ) : WithBot ℝ) (cylTop True 0 (R n)) → 0 < s ∧ s < R n := fun s hs => by
      refine ⟨WithBot.coe_lt_coe.1 hs.1, ?_⟩
      have h4 := hs.2
      rw [cylTop, if_pos trivial, sub_zero] at h4
      exact WithTop.coe_lt_coe.1 h4
    obtain ⟨κ, hκ, c, m', -, q, h4⟩ := hC (NodedSurface.ofNodal (Y n)) (B n) (hB n) (hΛ n) φ f1 True (R n) (fun _ => h2) (fun p hp => ⟨f2 p (hI _ hp).1 (hI _ hp).2, by rw [hP n]; exact notMem_empty _⟩)
      ((measure_mono (subset_univ _)).trans_lt h3)
    refine ⟨κ, hκ, c, (m', q), ?_⟩
    rw [zero_add] at h4
    have h5 : (fun p => (((B n).a ((NodedSurface.ofNodal (Y n)).polar φ p), Φ ((B n).u ((NodedSurface.ofNodal (Y n)).polar φ p))) : SFT.Tgt m)) = F n := funext fun p => by
      change (((B n).a (φ.symm (expPolar p)), Φ ((B n).u (φ.symm (expPolar p)))) : SFT.Tgt m) = _
      rw [f3]; rfl
    rwa [h5] at h4
  -- bounds on two circles
  set s₁ : ℝ := L + 1 with hs₁
  set r₁ : ℝ := Real.exp (-2 * Real.pi * s₁) with hr₁
  have hr0 : 0 < r₁ := Real.exp_pos _
  have hr1 : r₁ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hcirc : ∀ y : nodalPts D.X, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ = r₁ → |(B n).a (D.toY n (D.𝒟.pt y z)) - σ n (D.𝒟.pt y z)| ≤ C := fun y => by
    have h2 : IsCompact (D.𝒟.pt y '' sphere 0 r₁) := (isCompact_sphere _ _).image_of_continuousOn ((SmallDiskStructure.continuousOn_pt y).mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hr1)))
    obtain ⟨C, h3⟩ := h.exists_bound h2 (by
      rintro _ ⟨z, hz, rfl⟩ (h4 | h4)
      · rw [hm] at h4; exact h4
      · have h5 := mem_sphere_zero_iff_norm.1 hz
        exact pt_notMem_nodalPts (h5.le.trans hr1) (norm_pos_iff.1 (h5 ▸ hr0)) h4)
    exact ⟨C, h3.mono fun n hn z hz => hn _ ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩⟩
  obtain ⟨C₁, hC₁⟩ := hcirc x
  obtain ⟨C₂, hC₂⟩ := hcirc (partner x)
  have hσ : ∀ n (y : nodalPts D.X), y.1 ∈ connectedComponent x.1 → ∀ z : ℂ, ‖z‖ ≤ 1 → σ n (D.𝒟.pt y z) = σ n x.1 := fun n y hy z hz =>
    (h.shift n).apply_eq_of_isPreconnected isPreconnected_connectedComponent (connectedComponent_eq hy ▸ pt_mem_component D.𝒟 y hz) mem_connectedComponent
  -- the slope is zero
  have hbig : ∀ᶠ n in atTop, ∀ κ ∈ K, κ.slope ≠ 0 → 2 * C + C₁ + C₂ < |κ.slope| * (R n - 2 * s₁) := hK.eventually_all.2 fun κ _ => by
    by_cases h0 : κ.slope = 0
    · exact Eventually.of_forall fun n h => absurd h0 h
    · have h2 : Tendsto (fun n => |κ.slope| * (R n - 2 * s₁)) atTop atTop := (tendsto_atTop_add_const_right _ (-(2 * s₁)) hRt).const_mul_atTop (abs_pos.2 h0)
      exact (h2.eventually_gt_atTop _).mono fun n hn _ => hn
  have h2 : ∀ᶠ n in atTop, ∃ q : ℝ × Q, ∀ p : ℝ × ℝ, L < p.1 → p.1 < R n / 2 + 2 → ‖F n p - ((q.1, Φ q.2) : SFT.Tgt m)‖ ≤ C * Real.exp (-p.1) := by
    filter_upwards [h1, hbig, hC₁, hC₂, hRt.eventually_ge_atTop (2 * s₁)] with n ⟨κ, hκ, c, ⟨m', q⟩, hd⟩ g1 g2 g3 g4
    have hrate := EndKind.rate_pos (δ := δ) hμ one_pos κ
    have b1 : ∀ p : ℝ × ℝ, L < p.1 → p.1 < R n / 2 + 2 → ‖F n p - neckModel Φ κ c m' q p‖ ≤ C * Real.exp (-(κ.rate μ 1 * p.1)) := fun p hp hp' => by
      have := hd.left.bound 0 (by norm_num) p hp fun _ => hp'
      rwa [norm_iteratedFDeriv_zero] at this
    have hs1 : L < s₁ := by linarith
    have hs2 : s₁ < R n / 2 + 2 := by linarith
    have b2 := b1 (s₁, 0) hs1 hs2
    have b3 := (hd.right trivial 0).bound 0 (by norm_num) (s₁, 0) hs1 fun _ => hs2
    rw [norm_iteratedFDeriv_zero] at b3
    have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans b2) (Real.exp_pos _)
    have b4 : C * Real.exp (-(κ.rate μ 1 * s₁)) ≤ C := mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hrate.le (by linarith))))
    have b5 := (norm_fst_le _).trans (b2.trans b4)
    have b6 := (norm_fst_le _).trans (b3.trans b4)
    rw [Prod.fst_sub, neckModel_fst, Real.norm_eq_abs] at b5 b6
    have hR1 : 0 < R n - s₁ ∧ R n - s₁ < R n := ⟨by linarith, by linarith⟩
    obtain ⟨t1, t2⟩ := toY_pt_partner D n x (hc n) (p := (R n - s₁, 0 - 0)) hR1.1 hR1.2
    have e1 : ‖expPolar (s₁, 0)‖ = r₁ := GWMemoir.norm_expPolar _
    have e2 : ‖(D.c n).at' x / expPolar (R n - s₁, 0 - 0)‖ = r₁ := t2.trans (by rw [hr₁]; congr 2; change R n - (R n - s₁) = s₁; ring)
    have a1 := g2 _ e1
    have a2 := g3 _ e2
    rw [hσ n x mem_connectedComponent _ (e1.le.trans hr1)] at a1
    rw [hσ n (partner x) hx _ (e2.le.trans hr1), ← t1] at a2
    have h0 : κ.slope = 0 := by
      by_contra h0
      have h3 := g1 κ hκ h0
      have h4 : κ.slope * (R n - 2 * s₁) = -((F n (R n - s₁, 0 - 0)).1 - (κ.slope * (R n - s₁) + c)) + ((F n (s₁, 0)).1 - (κ.slope * s₁ + c)) + ((F n (R n - s₁, 0 - 0)).1 - σ n x.1) - ((F n (s₁, 0)).1 - σ n x.1) := by ring
      rw [← abs_of_nonneg (show 0 ≤ R n - 2 * s₁ by linarith), ← abs_mul, h4] at h3
      have h5 : |-((F n (R n - s₁, 0 - 0)).1 - (κ.slope * (R n - s₁) + c)) + ((F n (s₁, 0)).1 - (κ.slope * s₁ + c)) + ((F n (R n - s₁, 0 - 0)).1 - σ n x.1) - ((F n (s₁, 0)).1 - σ n x.1)| ≤ C + C + C₂ + C₁ :=
        (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact b6) b5)) a2)) a1)
      linarith
    rcases κ with _ | ⟨P, b⟩
    · refine ⟨(c, q), fun p hp hp' => (b1 p hp hp').trans_eq ?_⟩
      change C * Real.exp (-(1 * p.1)) = _
      rw [one_mul]
    · exact absurd h0 (EndKind.slope_ne_zero P b)
  obtain ⟨f, hf⟩ := h2.choice
  exact ⟨L, C, fun n => (f n).1, fun n => (f n).2, hL, hf⟩

/-- The bound of `exists_neck_const` at a node `x`. -/
def NeckConst (D : GluedSeq Y) (B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (Φ : Q → RN m) (x : nodalPts D.X) (S C : ℝ) (c : ℕ → ℝ) (q : ℕ → Q) : Prop :=
  ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, S < p.1 → p.1 < neckLen ((D.c n).at' x) / 2 + 2 → ‖neckRead Φ (B n).a (B n).u (fun z => D.toY n (D.𝒟.pt x z)) p - ((c n, Φ (q n)) : SFT.Tgt m)‖ ≤ C * Real.exp (-p.1)

section Near

variable {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {x : nodalPts D.X} {S C : ℝ} {c : ℕ → ℝ} {q : ℕ → Q}

theorem NeckConst.nonneg (hc : ∀ n, (D.c n).at' x ≠ 0) (h : NeckConst D B Φ x S C c q) : 0 ≤ C := by
  obtain ⟨n, h1, h2⟩ := (h.and ((tendsto_neckLen (D.c_lim x) (2 * (S + 1))).mono fun n h1 => h1 (hc n))).exists
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h1 (S + 1, 0) (by simp) (by change S + 1 < _; linarith))) (Real.exp_pos _)

/-- Near the node the limit `a₀` is bounded. -/
theorem NeckConst.exists_bound (hL : LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) ν σ a₀ u₀) (hm : range D.X.marked = ∅) (hc : ∀ n, (D.c n).at' x ≠ 0) (hS : 0 < S) (h : NeckConst D B Φ x S C c q) :
    ∃ r M : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ < r → |a₀ (D.𝒟.pt x w)| ≤ M := by
  have hC := h.nonneg hc
  have hr1 : Real.exp (-2 * Real.pi * S) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hlim : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → Tendsto (fun n => (B n).a (D.toY n (D.𝒟.pt x w)) - σ n x.1) atTop (𝓝 (a₀ (D.𝒟.pt x w))) := fun w h0 h1 => by
    have h2 := (hL.conv_a _ (pt_notMem_nodalPts h1 h0) (by rw [hm]; exact notMem_empty _)).tendsto.comp (tendsto_id.prodMk (tendsto_const_nhds (x := D.𝒟.pt x w)))
    refine h2.congr fun n => ?_
    exact congrArg (fun t => (B n).a (D.toY n (D.𝒟.pt x w)) - t) ((hL.shift n).apply_eq_of_isPreconnected isPreconnected_connectedComponent (pt_mem_component D.𝒟 x h1) mem_connectedComponent)
  have hw1 : ‖expPolar (S + 1, 0)‖ ≤ 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by change -2 * Real.pi * (S + 1) ≤ 0; nlinarith [Real.pi_pos])
  refine ⟨Real.exp (-2 * Real.pi * S), 2 * C + |a₀ (D.𝒟.pt x (expPolar (S + 1, 0)))|, Real.exp_pos _, hr1, fun w h0 h1 => ?_⟩
  have h2 : S < (SFT.cyl w).1 := by
    rw [← expPolar_cyl h0, GWMemoir.norm_expPolar, Real.exp_lt_exp] at h1
    nlinarith [Real.pi_pos]
  have hb : ∀ p : ℝ × ℝ, S < p.1 → ∀ᶠ n in atTop, |(B n).a (D.toY n (D.𝒟.pt x (expPolar p))) - c n| ≤ C := fun p hp => by
    filter_upwards [h, (tendsto_neckLen (D.c_lim x) (2 * p.1)).mono fun n h1 => h1 (hc n)] with n h3 h4
    refine (norm_fst_le _).trans ((h3 p hp (by linarith)).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (by linarith))))
  have h5 := (hlim w h0 (h1.le.trans hr1)).sub (hlim _ (expPolar_ne_zero (S + 1, 0)) hw1)
  have h6 : |a₀ (D.𝒟.pt x w) - a₀ (D.𝒟.pt x (expPolar (S + 1, 0)))| ≤ 2 * C := by
    refine le_of_tendsto h5.abs ?_
    filter_upwards [hb (SFT.cyl w) h2, hb (S + 1, 0) (by change S < S + 1; linarith)] with n h7 h8
    rw [expPolar_cyl h0] at h7
    rw [show ∀ s t r d : ℝ, s - r - (t - r) = (s - d) - (t - d) from fun s t r d => by ring]
    exact (abs_sub _ _).trans ((add_le_add h7 h8).trans_eq (two_mul C).symm)
  have h7 := abs_sub_abs_le_abs_sub (a₀ (D.𝒟.pt x w)) (a₀ (D.𝒟.pt x (expPolar (S + 1, 0))))
  linarith

/-- If the limit `u₀` is constant, then on a small neck the maps `u_n` are near this constant. -/
theorem NeckConst.near (hL : LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) ν σ a₀ u₀) (hm : range D.X.marked = ∅) (hc : ∀ n, (D.c n).at' x ≠ 0) (hS : 0 < S) (hΦ : IsProperEmbedding E Φ) (h : NeckConst D B Φ x S C c q)
    {q₀ : Q} (hq : ∀ p ∉ nodalPts D.X, u₀ p = q₀) {O : Set Q} (hO : O ∈ 𝓝 q₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ n in atTop, ∀ w : ℂ, w ≠ 0 → ‖w‖ < r → √‖(D.c n).at' x‖ ≤ ‖w‖ → (B n).u (D.toY n (D.𝒟.pt x w)) ∈ O := by
  have hC := h.nonneg hc
  obtain ⟨V, hV, hVO⟩ := (IsProperEmbedding.isClosedEmbedding (E := E) hΦ).isInducing.nhds_eq_comap q₀ ▸ hO
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨s, hsS, hs⟩ : ∃ s, S < s ∧ C * Real.exp (-s) < ε / 4 := by
    have h1 : Tendsto (fun s : ℝ => C * Real.exp (-s)) atTop (𝓝 0) := by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    exact ((eventually_gt_atTop S).and (h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))).exists
  have hw1 : ‖expPolar (s, 0)‖ ≤ 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by change -2 * Real.pi * s ≤ 0; nlinarith [Real.pi_pos])
  have h2 : Tendsto (fun n => Φ ((B n).u (D.toY n (D.𝒟.pt x (expPolar (s, 0)))))) atTop (𝓝 (Φ q₀)) := by
    have h3 := pt_notMem_nodalPts (𝒟 := D.𝒟) (x := x) hw1 (expPolar_ne_zero (s, 0))
    have h4 := (hL.conv_u _ h3 (by rw [hm]; exact notMem_empty _)).tendsto.comp (tendsto_id.prodMk (tendsto_const_nhds (x := D.𝒟.pt x (expPolar (s, 0)))))
    rw [hq _ h3] at h4
    exact (hΦ.contMDiff.continuous.tendsto _).comp h4
  have hr1 : Real.exp (-2 * Real.pi * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  refine ⟨Real.exp (-2 * Real.pi * s), Real.exp_pos _, hr1, ?_⟩
  filter_upwards [h, (tendsto_neckLen (D.c_lim x) (2 * s)).mono fun n h1 => h1 (hc n), Metric.tendsto_nhds.1 h2 (ε / 4) (by positivity)] with n h3 h4 h5 w h0 hw hw'
  refine hVO (hεV ?_)
  have h6 : s < (SFT.cyl w).1 := by
    rw [← expPolar_cyl h0, GWMemoir.norm_expPolar, Real.exp_lt_exp] at hw
    nlinarith [Real.pi_pos]
  have h7 := h3 (SFT.cyl w) (hsS.trans h6) (cyl_fst_le (hc n) hw')
  have h8 := h3 (s, 0) hsS (by change s < _; linarith)
  have h9 := (norm_snd_le _).trans (h7.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h6.le)) hC))
  have h10 := (norm_snd_le _).trans h8
  have h11 : ‖Φ ((B n).u (D.toY n (D.𝒟.pt x w))) - Φ (q n)‖ ≤ C * Real.exp (-s) := by
    have h13 : ‖Φ ((B n).u (D.toY n (D.𝒟.pt x (expPolar (SFT.cyl w))))) - Φ (q n)‖ ≤ C * Real.exp (-s) := h9
    rwa [expPolar_cyl h0] at h13
  have h12 : ‖Φ ((B n).u (D.toY n (D.𝒟.pt x (expPolar (s, 0))))) - Φ (q n)‖ ≤ C * Real.exp (-s) := h10
  have h13 : Φ ((B n).u (D.toY n (D.𝒟.pt x w))) - Φ q₀ = (Φ ((B n).u (D.toY n (D.𝒟.pt x w))) - Φ (q n)) - (Φ ((B n).u (D.toY n (D.𝒟.pt x (expPolar (s, 0))))) - Φ (q n)) + (Φ ((B n).u (D.toY n (D.𝒟.pt x (expPolar (s, 0))))) - Φ q₀) := by abel
  rw [mem_ball, dist_eq_norm, h13]
  rw [dist_eq_norm] at h5
  have h14 := (norm_add_le (Φ ((B n).u (D.toY n (D.𝒟.pt x w))) - Φ (q n) - (Φ ((B n).u (D.toY n (D.𝒟.pt x (expPolar (s, 0))))) - Φ (q n))) (Φ ((B n).u (D.toY n (D.𝒟.pt x (expPolar (s, 0))))) - Φ q₀))
  have h15 := norm_sub_le (Φ ((B n).u (D.toY n (D.𝒟.pt x w))) - Φ (q n)) (Φ ((B n).u (D.toY n (D.𝒟.pt x (expPolar (s, 0))))) - Φ (q n))
  linarith

end Near

/-- Each point of `Y_n` has a representative which lies on the larger half of each neck. -/
theorem exists_toY_half (D : GluedSeq Y) (n : ℕ) (ζ : (Y n).S) : ∃ p ∈ D.𝒟.dom (D.c n), D.toY n p = ζ ∧ ∀ y : nodalPts D.X, p ∈ D.𝒟.disk y 1 → √‖(D.c n).at' y‖ ≤ ‖D.𝒟.chart y p‖ := by
  obtain ⟨p, hp, rfl⟩ := D.presentation.exists_toY n ζ
  by_cases h : ∀ y : nodalPts D.X, p ∈ D.𝒟.disk y 1 → √‖(D.c n).at' y‖ ≤ ‖D.𝒟.chart y p‖
  · exact ⟨p, hp, rfl, h⟩
  push Not at h
  obtain ⟨y, h1, h2⟩ := h
  have h3 : (D.c n).at' y ≠ 0 := fun h3 => by
    rw [h3, norm_zero, Real.sqrt_zero] at h2
    exact absurd h2 (not_lt.2 (norm_nonneg _))
  have h4 := SmallDiskStructure.relAt_trans h3 h1 ((SmallDiskStructure.mem_dom_iff (SmallDiskStructure.disk_subset_cdisk _ _ h1)).1 hp h3)
  refine ⟨_, h4.symm.mem_dom, ((GluedPresentation.toY_eq_iff (P := D.presentation) h4.mem_dom h4.symm.mem_dom).2 (Or.inr ⟨y, h4⟩)).symm, fun y' hy' => ?_⟩
  obtain rfl := SmallDiskStructure.eq_of_mem (SmallDiskStructure.disk_subset_cdisk _ _ hy') (SmallDiskStructure.disk_subset_cdisk _ _ h4.2.2.1)
  have h5 := congrArg norm h4.2.2.2
  rw [norm_mul] at h5
  rw [(D.c n).at_partner]
  have h6 : 0 < ‖D.𝒟.chart y p‖ := norm_pos_iff.2 h4.chart_ne_zero
  have h7 := Real.mul_self_sqrt (norm_nonneg ((D.c n).at' y))
  by_contra h8
  push Not at h8
  have h9 := mul_lt_mul'' h2 h8 h6.le (norm_nonneg _)
  rw [h5, h7] at h9
  exact lt_irrefl _ h9

/-! ## 4. Vertical maps on a sphere with two points -/

omit [∀ n, MeasurableSpace (Y n).S] in
/-- **A vertical map on a sphere without two points, with bounded `ℝ`-component, is constant.** -/
theorem const_of_isVert_bounded {X : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {z z' : X.S} (hs : SimplyConnectedSpace (connectedComponent z)) (hz' : z' ∈ connectedComponent z) (hne : z ≠ z')
    (h : ∀ y ∈ connectedComponent z, y ≠ z → y ≠ z' → IsVert J X a u y) {C : ℝ} (hC : ∀ y ∈ connectedComponent z, y ≠ z → y ≠ z' → |a y| ≤ C) : ∃ q₀, ∀ y ∈ connectedComponent z, y ≠ z → y ≠ z' → u y = q₀ := by
  classical
  obtain ⟨N, Φ', hΦ'⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨Φ, ⟨𝒜⟩⟩ : ∃ Φ : Q → Fin N → ℝ, Nonempty (Ambient J Φ) := ⟨_, SFT.Fredholm.exists_ambient J (hΦ'.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))⟩
  obtain ⟨φ, φ', hc⟩ := NodedSurface.exists_cylCoord hs hz' hne
  have ht : ∀ w : ℂ, w ∈ φ.target := fun w => hc.target ▸ mem_univ w
  let e : ℂ → ℂ := fun ζ => Complex.exp (-2 * Real.pi * ζ)
  have hmem : ∀ ζ : ℂ, φ.symm (e ζ) ∈ connectedComponent z ∧ φ.symm (e ζ) ≠ z ∧ φ.symm (e ζ) ≠ z' := fun ζ => by
    have h3 : φ.symm (e ζ) ∈ φ.source := φ.map_target (ht _)
    have h4 : φ (φ.symm (e ζ)) = e ζ := φ.right_inv (ht _)
    rw [hc.source] at h3
    refine ⟨h3.1, fun h5 => ?_, h3.2⟩
    rw [h5, hc.pos.2.1] at h4
    exact Complex.exp_ne_zero _ h4.symm
  have hv : ∀ ζ : ℂ, IsVert J X a u (φ.symm (e ζ)) := fun ζ => h _ (hmem ζ).1 (hmem ζ).2.1 (hmem ζ).2.2
  have he : ∀ ζ, HasFDerivAt e ((ContinuousLinearMap.toSpanSingleton ℂ (e ζ * (-2 * Real.pi))).restrictScalars ℝ) ζ := fun ζ => by
    have h3 : HasDerivAt e (e ζ * (-2 * Real.pi)) ζ := by
      have h4 := ((hasDerivAt_id ζ).const_mul (-2 * (Real.pi : ℂ))).cexp
      rw [mul_one] at h4; exact h4
    exact h3.hasFDerivAt.restrictScalars ℝ
  have hes : ContDiff ℝ ∞ e := by
    have h3 : ContDiff ℝ ∞ fun ζ : ℂ => -2 * (Real.pi : ℂ) * ζ := contDiff_const.mul contDiff_id
    exact h3.cexp
  let A : ℂ → ℝ := fun ζ => a (φ.symm (e ζ))
  let V : ℂ → Fin N → ℝ := fun ζ => Φ (u (φ.symm (e ζ)))
  have hA : ContDiff ℝ ∞ A := contDiff_iff_contDiffAt.2 fun ζ => ((hv ζ).read 𝒜 hc.pos (ht _)).1.comp ζ hes.contDiffAt
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun ζ => ((hv ζ).read 𝒜 hc.pos (ht _)).2.1.comp ζ hes.contDiffAt
  have hflow : ∀ ζ w, fderiv ℝ V ζ w = -(fderiv ℝ A ζ (Complex.I * w)) • Ambient.rho 𝒜 (V ζ) := fun ζ w => by
    obtain ⟨f1, f2, f3⟩ := (hv ζ).read 𝒜 hc.pos (ht _)
    have g1 := ((f1.differentiableAt (by simp)).hasFDerivAt.comp ζ (he ζ)).fderiv
    have g2 := ((f2.differentiableAt (by simp)).hasFDerivAt.comp ζ (he ζ)).fderiv
    rw [show fderiv ℝ A ζ = _ from g1, show fderiv ℝ V ζ = _ from g2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, f3]
    refine congrArg (fun x : ℂ => -(fderiv ℝ (fun z => a (φ.symm z)) (e ζ) x) • Ambient.rho 𝒜 (V ζ)) ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hH : ∀ ζ, InnerProductSpace.HarmonicAt A ζ := fun ζ =>
    harmonicAt_of_flow (Eventually.of_forall fun y => hA.contDiffAt) (Eventually.of_forall fun y => hV.contDiffAt) (contDiff_rho 𝒜) (Eventually.of_forall hflow) (Eventually.of_forall fun y => rho_ne_zero 𝒜 _)
  have hAc : ∀ ζ, A ζ = A 0 := const_of_harmonic_le hH (ε := 1) (M := C) one_ne_zero fun ζ => by
    rw [one_mul]; exact (le_abs_self _).trans (hC _ (hmem ζ).1 (hmem ζ).2.1 (hmem ζ).2.2)
  have hVc : ∀ ζ, V ζ = V 0 := fun ζ => is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hV.differentiable (by simp)) (fun ζ => by
    ext1 w
    rw [hflow, show A = fun _ => A 0 from funext hAc, fderiv_const_apply]; simp) ζ 0
  refine ⟨u (φ.symm (e 0)), fun y hy h1 h2 => ?_⟩
  have h3 : y ∈ φ.source := by rw [hc.source]; exact ⟨hy, h2⟩
  have h4 : φ y ≠ 0 := fun h4 => h1 (φ.injOn h3 hc.pos.1 (h4.trans hc.pos.2.1.symm))
  have h5 : e (Complex.log (φ y) / (-2 * Real.pi)) = φ y := by
    change Complex.exp (-2 * Real.pi * (Complex.log (φ y) / (-2 * Real.pi))) = _
    rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), Complex.exp_log h4]
  have h6 := 𝒜.emb.injective (hVc (Complex.log (φ y) / (-2 * Real.pi)))
  rwa [h5, φ.left_inv h3] at h6

/-! ## 5. Closed curves -/

omit [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] in
theorem areaMeasure_singleton {X : NodedSurface} [MeasurableSpace X.S] [BorelSpace X.S] (B : BuildingData H X) (y : X.S) : B.areaMeasure {y} = 0 := measure_singleton y

/-- **The area of a closed curve is `0`** for some `n`, if the surfaces `Y_n` have no special points and `D.X` is one unstable component without area. -/
theorem exists_area_zero_of_closed (hn : 2 ≤ k) (hN : H.IsNondegenerate) (hB : ∀ n, (B n).IsCurveBuilding J) {Λ' : ℝ} (hΛ : ∀ n, (B n).EnergyLE Λ') (hP : ∀ n, (B n).punct ⊆ (Y n).special)
    (hH : HolSeq J Y (fun n => (B n).a) (fun n => (B n).u) (fun n => (B n).areaMeasure) Λ) {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}
    (h : LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) (fun n => (B n).areaMeasure) σ a₀ u₀) {x₀ : D.X.S} (hall : ∀ z, z ∈ connectedComponent x₀) (hun : D.X.IsUnstableComponent x₀)
    (hV : ∀ p, p ∉ D.X.special → NullAt D (fun n => (B n).areaMeasure) p) (hno : ∀ n, (Y n).special = ∅) : ∃ n, (B n).areaMeasure univ = 0 := by
  classical
  obtain ⟨m, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  have hP' : ∀ n, (B n).punct = ∅ := fun n => subset_empty_iff.1 ((hP n).trans (hno n).le)
  have hm : range D.X.marked = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨i, rfl⟩
    have h1 : (Y 0).marked i ∈ (Y 0).special := Or.inl ⟨i, rfl⟩
    rw [hno 0] at h1; exact h1
  have hsp : D.X.special = nodalPts D.X := by
    change range D.X.marked ∪ nodalPts D.X = _
    rw [hm, empty_union]
  have hc : ∀ (x : nodalPts D.X) n, (D.c n).at' x ≠ 0 := fun x n h0 => by
    have h1 : D.toY n x.1 ∈ (Y n).special := Or.inr ((GluedPresentation.toY_mem_nodalPts_iff (P := D.presentation) ((SmallDiskStructure.nodal_mem_dom_iff x).2 h0)).2 x.2)
    rw [hno n] at h1; exact h1
  have hcomp : ∀ y z : D.X.S, y ∈ connectedComponent z := fun y z => connectedComponent_eq (hall z) ▸ hall y
  have hvert : ∀ p ∉ nodalPts D.X, IsVert J (NodedSurface.ofNodal D.X) a₀ u₀ p := fun p hp => h.isVert hH (hsp ▸ hp) (hV p (hsp ▸ hp))
  -- the total area converges to `0`
  have hA : Tendsto (fun n => (B n).areaMeasure univ) atTop (𝓝 0) := by
    have h1 := tendsto_area_of_unresolved (P := D.presentation) (ν := fun n => (B n).areaMeasure) h.necks (fun n y => areaMeasure_singleton (B n) y) isClopen_univ (fun p _ hp => hV p hp) (Eventually.of_forall fun n x _ => Or.inl (mem_univ _))
    refine h1.congr fun n => congrArg _ (eq_univ_of_forall fun ζ => ?_)
    obtain ⟨p, hp, e⟩ := D.presentation.exists_toY n ζ
    exact ⟨p, ⟨mem_univ _, hp⟩, e⟩
  have hneck : ∀ x : nodalPts D.X, ∃ (S C : ℝ) (c : ℕ → ℝ) (q : ℕ → Q), 0 < S ∧ NeckConst D B Φ x S C c q := fun x => h.exists_neck_const hn hN hB hΛ hP' hΦ hA hm x (hc x) (hcomp _ _)
  -- the limit is constant
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, ∀ p ∉ nodalPts D.X, u₀ p = q₀ := by
    rcases isEmpty_or_nonempty (nodalPts D.X) with hem | ⟨⟨x⟩⟩
    · have h1 := const_of_isVert (J := J) (X := NodedSurface.ofNodal D.X) (a := a₀) (u := u₀) (P := ∅) finite_empty (x := x₀) (fun y _ _ => hvert y fun hy => hem.elim ⟨y, hy⟩) (ε := 1) one_ne_zero fun z _ hz => absurd hz (notMem_empty z)
      exact ⟨u₀ x₀, fun p _ => (h1 p (hall p)).2.2⟩
    have hu : connectedComponent x₀ = univ := eq_univ_of_forall hall
    have hxs : x.1 ∈ D.X.special ∩ connectedComponent x₀ := ⟨Or.inr x.2, hall _⟩
    obtain ⟨hs, h2⟩ := hun.resolve_right fun h1 => (h1.2 ▸ hxs : x.1 ∈ (∅ : Set D.X.S))
    rw [hsp, hu, inter_univ] at h2
    have hpx : x.1 ≠ (partner x).1 := fun e => partner_ne x (Subtype.ext e.symm)
    have h3 : ({x.1, (partner x).1} : Set D.X.S) = nodalPts D.X := eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [x.2, (partner x).2]) (by rw [ncard_pair hpx]; exact h2) (finite_nodalPts D.X)
    have hoff : ∀ y : D.X.S, y ≠ x.1 → y ≠ (partner x).1 → y ∉ nodalPts D.X := fun y h4 h5 h6 => by
      rw [← h3] at h6; exact h6.elim h4 h5
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y ∉ nodalPts D.X, |a₀ y| ≤ C := by
      choose S C c q hS hN' using hneck
      choose r M' hr0 hr1 hr using fun x => (hN' x).exists_bound h hm (hc x) (hS x)
      have : Finite (nodalPts D.X) := (finite_nodalPts D.X).to_subtype
      have hK : IsCompact (⋃ x : nodalPts D.X, D.𝒟.disk x (r x))ᶜ := (isOpen_iUnion fun x => SmallDiskStructure.isOpen_disk x (r x)).isClosed_compl.isCompact
      obtain ⟨C₀, h4⟩ := hK.exists_bound_of_continuousOn (f := a₀) fun p hp => (h.conv_a p (fun h2 => hp (mem_iUnion.2 ⟨⟨p, h2⟩, SmallDiskStructure.self_mem_disk _ (hr0 _)⟩)) (by rw [hm]; exact notMem_empty _)).cont.continuousWithinAt
      obtain ⟨C₁, h5⟩ := Finite.exists_le M'
      refine ⟨max C₀ C₁, fun y hy => ?_⟩
      by_cases h6 : y ∈ ⋃ x : nodalPts D.X, D.𝒟.disk x (r x)
      · obtain ⟨z, hz⟩ := mem_iUnion.1 h6
        have h7 : D.𝒟.chart z y ≠ 0 := chart_ne_zero (SmallDiskStructure.disk_subset_cdisk _ _ (SmallDiskStructure.disk_mono (hr1 z) hz)) hy
        have h8 := hr z _ h7 hz.2
        rw [SmallDiskStructure.pt_chart hz.1] at h8
        exact h8.trans ((h5 z).trans (le_max_right _ _))
      · exact (h4 y h6).trans (le_max_left _ _)
    have hsx : SimplyConnectedSpace (connectedComponent x.1) := by rw [← connectedComponent_eq (hall x.1)]; exact hs
    obtain ⟨q₀, h4⟩ := const_of_isVert_bounded (J := J) (X := NodedSurface.ofNodal D.X) (a := a₀) (u := u₀) hsx (hcomp _ _) hpx (fun y _ h4 h5 => hvert y (hoff y h4 h5)) (C := C) fun y _ h4 h5 => hC y (hoff y h4 h5)
    exact ⟨q₀, fun p hp => h4 p (hcomp _ _) (fun e => hp (e ▸ x.2)) fun e => hp (e ▸ (partner x).2)⟩
  -- the maps `u_n` are near this constant
  obtain ⟨O, hO, hO'⟩ := exists_nhds_area_zero (J := J) hn hN q₀
  have hnear : ∀ᶠ n in atTop, ∀ ζ, (B n).u ζ ∈ O := by
    choose S C c q hS hN' using hneck
    choose r hr0 hr1 hr using fun x => (hN' x).near h hm (hc x) (hS x) hΦ hq₀ hO
    have : Finite (nodalPts D.X) := (finite_nodalPts D.X).to_subtype
    have hK : IsCompact (⋃ x : nodalPts D.X, D.𝒟.disk x (r x))ᶜ := (isOpen_iUnion fun x => SmallDiskStructure.isOpen_disk x (r x)).isClosed_compl.isCompact
    have h1 := eventually_forall_compact hK (P := fun n p => (B n).u (D.toY n p) ∈ O) fun p hp => by
      have h2 : p ∉ nodalPts D.X := fun h2 => hp (mem_iUnion.2 ⟨⟨p, h2⟩, SmallDiskStructure.self_mem_disk _ (hr0 _)⟩)
      have h3 := (h.conv_u p h2 (by rw [hm]; exact notMem_empty _)).tendsto
      rw [hq₀ p h2] at h3
      exact h3.eventually hO
    filter_upwards [h1, eventually_all.2 hr] with n h2 h3 ζ
    obtain ⟨p, hp, rfl, h4⟩ := exists_toY_half D n ζ
    by_cases h5 : p ∈ ⋃ x : nodalPts D.X, D.𝒟.disk x (r x)
    · obtain ⟨x, hx⟩ := mem_iUnion.1 h5
      have h6 := h4 x (SmallDiskStructure.disk_mono (hr1 x) hx)
      have h7 := h3 x (D.𝒟.chart x p) (norm_pos_iff.1 ((Real.sqrt_pos.2 (norm_pos_iff.2 (hc x n))).trans_le h6)) hx.2 h6
      rwa [SmallDiskStructure.pt_chart hx.1] at h7
    · exact h2 p h5
  obtain ⟨n, hn'⟩ := hnear.exists
  exact ⟨n, hO' _ _ (hB n) (hP' n) hn'⟩

end SFT.Compactness
