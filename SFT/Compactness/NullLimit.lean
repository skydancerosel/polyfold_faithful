import SFT.Compactness.AreaGap
import SFT.Compactness.LimitHolomorphic
import SFT.Compactness.Contraction
/-!
# Points of the limit without area

* `tendsto_omDens_moving`: the density of `u^*ω` converges at points which move.
* **`LimitData.nullAt_of_vert`**: where `u₀^*ω = 0` near a point off the special points, the area of the maps near the point tends to `0`.  This is the converse of `LimitData.isVert`.
* `IsLimitCyl.pullOm_eq_zero`: `u₀^*ω = 0` on a component which is a trivial cylinder.
-/

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] {ν : ∀ n, Measure (Y n).S} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {Λ : ℝ}
  {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q}

/-- The limits of a sequence of holomorphic maps are holomorphic off the special points. -/
theorem LimitData.cylHol_off {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) (hH : HolSeq J Y a u ν Λ) {p : D.X.S} (hp : p ∉ D.X.special) : CylHol J.Jtilde D.X.j a₀ u₀ p :=
  h.cylHol_of_special (Eventually.of_forall fun n q hq => hH.hol n q hq) hp

omit [CompactSpace Q] in
/-- **The density of `u^*ω` converges at points which move.** -/
theorem tendsto_omDens_moving {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} {l : Filter ι} {Φ : Q → V} (hΦ : IsProperEmbedding E Φ) {u : ι → ℂ → Q} {u' : ℂ → Q} {ζ : ι → ℂ} {z : ℂ} (hu : ∀ᶠ n in l, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u n) (ζ n))
    (hu' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z) (h0 : Tendsto (fun n => Φ (u n (ζ n))) l (𝓝 (Φ (u' z)))) (h1 : Tendsto (fun n => fderiv ℝ (fun w => Φ (u n w)) (ζ n)) l (𝓝 (fderiv ℝ (fun w => Φ (u' w)) z))) :
    Tendsto (fun n => omDens H (u n) (ζ n)) l (𝓝 (omDens H u' z)) := by
  have : Nonempty Q := ⟨u' z⟩
  obtain ⟨B, hB, hB'⟩ := exists_om_ext (H := H) hΦ
  have h2 : ∀ v : ℂ, Tendsto (fun n => fderiv ℝ (fun w => Φ (u n w)) (ζ n) v) l (𝓝 (fderiv ℝ (fun w => Φ (u' w)) z v)) := fun v => ((ContinuousLinearMap.apply ℝ V v).continuous.tendsto _).comp h1
  have h4 : Tendsto (fun n => B (Φ (u n (ζ n)))) l (𝓝 (B (Φ (u' z)))) := (hB (u' z)).tendsto.comp h0
  have h5 : Tendsto (fun n => B (Φ (u n (ζ n))) (fderiv ℝ (fun w => Φ (u n w)) (ζ n) 1)) l (𝓝 (B (Φ (u' z)) (fderiv ℝ (fun w => Φ (u' w)) z 1))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (B (Φ (u' z)), fderiv ℝ (fun w => Φ (u' w)) z 1)).comp (h4.prodMk_nhds (h2 1))
  have h3 : Tendsto (fun n => B (Φ (u n (ζ n))) (fderiv ℝ (fun w => Φ (u n w)) (ζ n) 1) (fderiv ℝ (fun w => Φ (u n w)) (ζ n) Complex.I)) l (𝓝 (B (Φ (u' z)) (fderiv ℝ (fun w => Φ (u' w)) z 1) (fderiv ℝ (fun w => Φ (u' w)) z Complex.I))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (B (Φ (u' z)) (fderiv ℝ (fun w => Φ (u' w)) z 1), fderiv ℝ (fun w => Φ (u' w)) z Complex.I)).comp (h5.prodMk_nhds (h2 Complex.I))
  rw [fderiv_emb hΦ hu', fderiv_emb hΦ hu', hB'] at h3
  refine h3.congr' ?_
  filter_upwards [hu] with n hn
  rw [fderiv_emb hΦ hn, fderiv_emb hΦ hn, hB']
  rfl

/-- **Where the limit is vertical, no area is left**: if `u₀^*ω = 0` near a point off the special points, then `NullAt` holds there. -/
theorem LimitData.nullAt_of_vert {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) (hH : HolSeq J Y a u ν Λ) {p : D.X.S} (hp : p ∉ D.X.special) (h0 : ∀ᶠ q in 𝓝 p, pullOm H.om u₀ q = 0) :
    NullAt D ν p := by
  have hp2 : p ∉ nodalPts D.X := fun h => hp (Or.inr h)
  have hne : Nonempty D.X.S := ⟨p⟩
  obtain ⟨m, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  have hsp : IsOpen D.X.specialᶜ := (finite_special D.X).isClosed.isOpen_compl
  obtain ⟨φ, s, f, hφ, hps, hφ0, hφW, hs, hst, hf, hΨ⟩ := D.exists_charts hp2 (inter_mem h0 (hsp.mem_nhds hp))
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
    CylHol.isPlaneCurve hφ (fun z hz => hst' z (hrs' hz)) fun z hz => h.cylHol_off hH (hoff z (hrs' hz))
  have hcn : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (w n) (ball 0 r) ∧ ∀ t ≤ r, ν n ((fun z => D.toY n (f n (φ.symm z))) '' ball 0 t) = ∫⁻ z in ball (0 : ℂ) t, ENNReal.ofReal (omDens H (w n) z) := by
    filter_upwards [hΨ, hrd] with n ⟨Ψ, k1, k2, k3⟩ k4
    have k5 : ∀ z ∈ ball (0 : ℂ) r, Ψ.symm z ∉ (Y n).special := fun z hz => by
      rw [(k3 z (hrs' hz)).2]
      exact toY_notMem_special (P := D.presentation) (k4 z hz) (k3 z (hrs' hz)).1.2
    have k6 : IsPlaneCurve J (ball 0 r) (fun z => a n (Ψ.symm z)) fun z => u n (Ψ.symm z) := CylHol.isPlaneCurve k1 (hrs'.trans k2) fun z hz => hH.hol n _ (k5 z hz)
    have k7 : EqOn (omDens H (w n)) (omDens H fun z => u n (Ψ.symm z)) (ball 0 r) := fun z hz => by
      have h1 : w n =ᶠ[𝓝 z] fun z => u n (Ψ.symm z) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (congrArg (u n) (k3 y (hrs' hy)).2).symm
      simp only [omDens, dQ, h1.mfderiv_eq, h1.eq_of_nhds]
    refine ⟨k6.smooth_u.congr fun z hz => (congrArg (u n) (k3 z (hrs' hz)).2).symm, fun t ht => ?_⟩
    have ht' : ball (0 : ℂ) t ⊆ ball 0 r := ball_subset_ball ht
    rw [setLIntegral_congr_fun measurableSet_ball fun z hz => congrArg ENNReal.ofReal (k7 (ht' hz)), ← hH.area n Ψ k1 _ measurableSet_ball ((ht'.trans hrs').trans k2) (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact k5 z (ht' hz)))]
    exact congrArg (ν n) (image_congr fun z hz => (k3 z (hrs' (ht' hz))).2.symm)
  have hlim : ∀ z ∈ ball (0 : ℂ) r, Tendsto (fun q : ℕ × ℂ => omDens H (w q.1) q.2) (atTop ×ˢ 𝓝 z) (𝓝 (omDens H (fun z => u₀ (φ.symm z)) z)) := fun z hz => by
    refine tendsto_omDens_moving hΦ ?_ ((hcur0.smooth_u.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)) ((hΦ.contMDiff.continuous.tendsto _).comp (hconv z (hrs' hz)).tendsto) (hjet z (hrs' hz)).fderiv_top.tendsto_zero
    filter_upwards [hcn.prod_mk (isOpen_ball.mem_nhds hz)] with q hq using (hq.1.1.contMDiffAt (isOpen_ball.mem_nhds hq.2)).mdifferentiableAt (by simp)
  have hz0 : ∀ z ∈ ball (0 : ℂ) r, omDens H (fun z => u₀ (φ.symm z)) z = 0 := fun z hz => by
    have h1 := (hφW (φ.map_target (hst' z (hrs' hz)))).1
    have h2 := dens_pullOm (om := H.om) (φ := φ) (u := u₀) ((hsy z (hst' z (hrs' hz))).mdifferentiableAt (by simp)) ((h.cylHol_off hH (hoff z (hrs' hz))).smooth_u.mdifferentiableAt (by simp))
    refine h2.symm.trans ?_
    have h3 : pullOm H.om u₀ (φ.symm z) = 0 := h1
    simp only [dens, h3]
    rfl
  -- a bound for the densities near the point
  obtain ⟨t, ht, htr, hb⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) t, omDens H (w n) z ≤ 1 := by
    have h1 := (hlim 0 (mem_ball_self hr)).eventually_le_const (u := 1) (by rw [hz0 0 (mem_ball_self hr)]; exact one_pos)
    obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 h1
    obtain ⟨t, ht, htB⟩ := Metric.mem_nhds_iff.1 hB
    exact ⟨min t r, lt_min ht hr, min_le_right _ _, hA.mono fun n hn z hz => hAB hn (htB (ball_subset_ball (min_le_left _ _) hz))⟩
  have htr' : ball (0 : ℂ) t ⊆ ball 0 r := ball_subset_ball htr
  have hint : Tendsto (fun n => ∫⁻ z in ball (0 : ℂ) t, ENNReal.ofReal (omDens H (w n) z)) atTop (𝓝 0) := by
    have h1 : ∫⁻ _ in ball (0 : ℂ) t, (0 : ℝ≥0∞) = 0 := lintegral_zero
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hcn.and hb)
    refine (tendsto_add_atTop_iff_nat n₀).1 ?_
    rw [← h1]
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun n => ?_) (fun n => ?_) ?_ ?_
    · exact (((continuousOn_omDens isOpen_ball (hn₀ _ (Nat.le_add_left _ _)).1.1).mono htr').aemeasurable measurableSet_ball).ennreal_ofReal
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using (ENNReal.ofReal_le_ofReal ((hn₀ _ (Nat.le_add_left _ _)).2 z hz)).trans_eq ENNReal.ofReal_one
    · rw [lintegral_one, Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have h2 := (hlim z (htr' hz)).comp (tendsto_id.prodMk (tendsto_const_nhds (x := z)))
      have h3 := ((ENNReal.continuous_ofReal.tendsto _).comp h2).comp (tendsto_add_atTop_nat n₀)
      rwa [hz0 z (htr' hz), ENNReal.ofReal_zero] at h3
  -- a neighbourhood which the discs contain
  have h1 : Tendsto (fun q : ℕ × D.X.S => (f q.1).symm q.2) (atTop ×ˢ 𝓝 p) (𝓝 p) := (smoothConvAt_symm_id hf p).tendsto
  have h2 : ∀ᶠ q in 𝓝 p, q ∈ φ.source ∧ φ q ∈ ball (0 : ℂ) t :=
    (φ.open_source.eventually_mem hps).and ((φ.continuousAt hps).eventually (isOpen_ball.mem_nhds (by rw [hφ0]; exact mem_ball_self ht)))
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 (h1.eventually h2)
  refine ⟨{q | B q}, hB, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hint (Eventually.of_forall fun _ => zero_le) ?_⟩
  filter_upwards [hA, hcn] with n hn hcn'
  rw [← hcn'.2 t htr]
  refine measure_mono ?_
  rintro _ ⟨q, hq, rfl⟩
  have h3 := hAB hn hq
  exact ⟨φ ((f n).symm q), h3.2, by simp only [φ.left_inv h3.1, Diffeomorph.apply_symm_apply]⟩

/-! ## The components which are trivial cylinders -/

omit [FiniteDimensional ℝ E] [T2Space Q] [CompactSpace Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- `u^*ω = 0` at a point where the differential of `u` has a kernel. -/
theorem pullOm_eq_zero_of_ker {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {om : Form E Q 2} {u : S → Q} {y : S} {v : E2} (hv : v ≠ 0) (h : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v = 0) : pullOm om u y = 0 := by
  have key : ∀ (T : E2 →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ), (∀ e, B e e = 0) → T v = 0 → B.bilinearComp T T = 0 := fun T B hB hT => by
    have h1 : 1 ≤ Module.finrank ℝ (LinearMap.ker T.toLinearMap) := Submodule.one_le_finrank_iff.2 fun h2 => hv ((Submodule.mem_bot ℝ).1 (h2 ▸ LinearMap.mem_ker.2 hT))
    have h2 := T.toLinearMap.finrank_range_add_finrank_ker
    have h3 : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
    have h4 : Module.finrank ℝ (LinearMap.range T.toLinearMap) ≤ 1 := by omega
    obtain ⟨⟨e, he⟩, h5⟩ := finrank_le_one_iff.1 h4
    have h6 : ∀ w, ∃ c : ℝ, T w = c • e := fun w => (h5 ⟨T w, w, rfl⟩).imp fun c hc => (congrArg Subtype.val hc).symm
    ext x y
    obtain ⟨c, hc⟩ := h6 x
    obtain ⟨d, hd⟩ := h6 y
    change B (T x) (T y) = 0
    rw [hc, hd]; simp [hB]
  exact key _ _ (fun e => twoL_self _ _) h

omit [T2Space Q] [CompactSpace Q] in
/-- **On a trivial cylinder `u₀^*ω = 0`**, off the two points. -/
theorem IsLimitCyl.pullOm_eq_zero {X : NodalSurface M} {a₀ : X.S → ℝ} {u₀ : X.S → Q} {x : X.S} (h : IsLimitCyl H X a₀ u₀ x) (hs : ∀ p ∉ X.special, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u₀ p) {p : X.S} (hp : p ∈ connectedComponent x) (hps : p ∉ X.special) : pullOm H.om u₀ p = 0 := by
  obtain ⟨-, z, z', hz, φ, φ', hc, P, γ, hγ, c, hf⟩ := h
  have : Nonempty (NodedSurface.ofNodal X).S := ⟨x⟩
  have hsp : ∀ q, q = z ∨ q = z' → q ∈ X.special ∧ q ∈ connectedComponent x := fun q hq => by
    have h1 : q ∈ (nodalPts X ∪ range X.marked) ∩ connectedComponent x := by rw [hz]; exact hq
    exact ⟨h1.1.elim Or.inr Or.inl, h1.2⟩
  have hCz : connectedComponent z = connectedComponent x := (connectedComponent_eq (hsp z (Or.inl rfl)).2).symm
  have hpφ : p ∈ φ.source := by
    rw [hc.source]
    exact ⟨hCz ▸ hp, fun h1 => hps (hsp p (Or.inr h1)).1⟩
  set w : ℂ := φ p with hw
  have hpw : φ.symm w = p := φ.left_inv hpφ
  have hw0 : w ≠ 0 := fun h1 => hps (hsp p (Or.inl (by rw [← hpw, h1, ← hc.pos.2.1, φ.left_inv hc.pos.1]))).1
  have hwt : w ∈ φ.target := φ.map_source hpφ
  have hsy : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm w (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm w) := ((hc.pos.holChart.smooth_symm w hwt).mdifferentiableAt (by simp)).hasMFDerivAt
  -- the map is constant along the rays
  obtain ⟨⟨s, θ⟩, hsθ⟩ := exists_expPolar hw0
  have hray : ∀ ρ : ℝ, 0 < ρ → u₀ (φ.symm ((ρ : ℂ) * w)) = u₀ (φ.symm w) := fun ρ hρ => by
    have h1 : (ρ : ℂ) * w = expPolar (s - Real.log ρ / (2 * Real.pi), θ) := by
      rw [← hsθ, expPolar_eq, expPolar_eq]
      have h2 : -2 * Real.pi * (s - Real.log ρ / (2 * Real.pi)) = Real.log ρ + -2 * Real.pi * s := by field_simp; ring
      rw [h2, Real.exp_add, Real.exp_log hρ]; push_cast; ring
    have h3 := (hf (s - Real.log ρ / (2 * Real.pi), θ)).2
    have h4 := (hf (s, θ)).2
    rw [h1, ← hsθ]
    exact h3.trans h4.symm
  have hg : HasDerivAt (fun ρ : ℝ => (ρ : ℂ) * w) w 1 := by simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const w
  have hv : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm w : ℂ →L[ℝ] E2) w ≠ 0 := fun h5 => by
    have h6 := HasMFDerivAt.comp w ((hc.pos.holChart.smooth _ (φ.map_target hwt)).mdifferentiableAt (by simp)).hasMFDerivAt hsy
    have h7 : (φ ∘ φ.symm) =ᶠ[𝓝 w] fun z => z := by filter_upwards [φ.open_target.mem_nhds hwt] with y hy using φ.right_inv hy
    have h8 := (h6.congr_of_eventuallyEq h7.symm).mfderiv
    have h10 : w = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm w) : E2 →L[ℝ] ℂ) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm w : ℂ →L[ℝ] E2) w) :=
      (congrArg (fun T : ℂ →L[ℝ] ℂ => T w) (mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := w))).symm.trans (congrArg (fun T : ℂ →L[ℝ] ℂ => T w) h8)
    exact hw0 (h10.trans ((congrArg (fun v : E2 => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm w) : E2 →L[ℝ] ℂ) v) h5).trans (map_zero _)))
  refine pullOm_eq_zero_of_ker hv ?_
  have k1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u₀ ∘ φ.symm) w ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u₀ p : E2 →L[ℝ] E).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm w : ℂ →L[ℝ] E2)) := by
    have := (hs p hps).hasMFDerivAt
    rw [← hpw] at this ⊢
    exact HasMFDerivAt.comp w this hsy
  have k2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun ρ : ℝ => (ρ : ℂ) * w) 1 (ContinuousLinearMap.toSpanSingleton ℝ w) := hg.hasFDerivAt.hasMFDerivAt
  have k0 : ((1 : ℝ) : ℂ) * w = w := by rw [Complex.ofReal_one, one_mul]
  have k3 := HasMFDerivAt.comp (1 : ℝ) (g := u₀ ∘ φ.symm) (f := fun ρ : ℝ => (ρ : ℂ) * w) (g' := (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u₀ p : E2 →L[ℝ] E).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm w : ℂ →L[ℝ] E2)) (show HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u₀ ∘ φ.symm) (((1 : ℝ) : ℂ) * w) _ by rw [k0]; exact k1) k2
  have k4 : ((u₀ ∘ φ.symm) ∘ fun ρ : ℝ => (ρ : ℂ) * w) =ᶠ[𝓝 1] fun _ => u₀ (φ.symm w) := by
    filter_upwards [lt_mem_nhds one_pos] with ρ hρ using hray ρ hρ
  have k5 := (k3.congr_of_eventuallyEq k4.symm).mfderiv
  have k6 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => u₀ (φ.symm w)) 1 : ℝ →L[ℝ] E) = 0 := mfderiv_const
  have k7 := congrArg (fun T : ℝ →L[ℝ] E => T 1) (k5.symm.trans k6)
  refine Eq.trans ?_ k7
  change _ = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u₀ p : E2 →L[ℝ] E) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm w : ℂ →L[ℝ] E2) (ContinuousLinearMap.toSpanSingleton ℝ w 1))
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]

end SFT.Compactness
