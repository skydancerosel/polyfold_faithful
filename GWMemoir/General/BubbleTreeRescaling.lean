import GWMemoir.General.BubbleTreeMass

/-!
# Rescaling at a point of concentration and on a neck

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  `(Q, ω)` is a closed symplectic manifold and `J` is compatible with
`ω`.  The maps `u_k` are defined on the annuli `{a_k < |z| < b}`, `a_k → 0`, and converge on
`0 < |z| < b`; the energy which is not seen by the limit lies on `{a_k / ρ < |z| < ρ}`, `ρ → 0`.

* `smoothLocConv_of_smoothConvAt`: the converse of `SmoothLocConv.smoothConvAt`.
* `SmoothLocConv.exists_extend`: convergence across a point of small mass.
* **`exists_rescaling`**: for scales `r_k → 0` with little energy on `{r_k < |z| < ρ₀}` the maps
  `u_k(r_k z)` converge off a finite set to a `J`-holomorphic plane `w` with `w(∞) = v(0)`, the
  connecting neck has mass `0`, and the masses of the limit add up to at most the mass of `u_k`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-! ## 1. Preparations -/

lemma energy_const (x : Q) (A : Set ℂ) : energy om J (fun _ => x) A = 0 := by
  have h : ∀ z, energyDensity om J (fun _ : ℂ => x) z = 0 := fun z => by
    have h1 : du E (fun _ : ℂ => x) z = 0 := mfderiv_const
    simp [energyDensity, h1, sqNorm_zero]
  simp [energy, h]

/-- The change of the energy under `z ↦ x + r z`. -/
lemma energy_comp_affine {u : ℂ → Q} {O : Set ℂ} (hu : IsJHol J u O) (hO : IsOpen O) (x : ℂ) {r : ℂ}
    (hr : r ≠ 0) {A : Set ℂ} (hA : MeasurableSet A) (hAO : ∀ z ∈ A, x + r * z ∈ O) :
    energy om J (fun z => u (x + r * z)) A = energy om J u ((fun z => x + r * z) '' A) :=
  have hd : Differentiable ℂ fun z : ℂ => x + r * z := by fun_prop
  energy_comp_hol (om := om) hu hO (hO.preimage hd.continuous) hd.differentiableOn
    (fun _ hz => hz) hA hAO fun z _ w _ h => mul_left_cancel₀ hr (add_left_cancel h)

lemma IsJHol.comp_affine {u : ℂ → Q} {O : Set ℂ} (hu : IsJHol J u O) (hO : IsOpen O) (x r : ℂ) :
    IsJHol J (fun z => u (x + r * z)) ((fun z => x + r * z) ⁻¹' O) :=
  have hd : Differentiable ℂ fun z : ℂ => x + r * z := by fun_prop
  hu.comp_hol hO (hO.preimage hd.continuous) hd.differentiableOn fun _ hz => hz

lemma preimage_mul_annulus {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    (fun z : ℂ => 0 + (r : ℂ) * z) ⁻¹' annulus (r * a) (r * b) = annulus a b := by
  ext z
  simp only [annulus, mem_preimage, mem_ofPred_eq, zero_add, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr]

lemma image_mul_annulus {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    (fun z : ℂ => 0 + (r : ℂ) * z) '' annulus a b = annulus (r * a) (r * b) := by
  rw [← preimage_mul_annulus hr, image_preimage_eq]
  intro z
  exact ⟨z / r, by simp only [zero_add]; field_simp [hr.ne']⟩

/-- The energy of a rescaled map on an annulus. -/
lemma energy_scale_annulus {u : ℂ → Q} {a b : ℝ} (hu : IsJHol J u (annulus a b)) {r : ℝ}
    (hr : 0 < r) {c d : ℝ} (hc : a ≤ r * c) (hd : r * d ≤ b) :
    energy om J (fun z => u (0 + (r : ℂ) * z)) (annulus c d) =
      energy om J u (annulus (r * c) (r * d)) := by
  rw [energy_comp_affine hu (isOpen_annulus _ _) 0 (by exact_mod_cast hr.ne')
    (isOpen_annulus c d).measurableSet, image_mul_annulus hr]
  intro z hz
  rw [← preimage_mul_annulus hr] at hz
  exact annulus_mono hc hd hz

/-- Small discs have small energy. -/
lemma exists_small_ball {v : ℂ → Q} {O : Set ℂ} (hO : IsOpen O) (hv : IsJHol J v O) {p : ℂ}
    (hp : p ∈ O) {c : ℝ≥0∞} (hc : 0 < c) {R : ℝ} (hR : 0 < R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ closedBall p ρ ⊆ O ∧ energy om J v (closedBall p ρ) < c := by
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hp)
  obtain ⟨B, hB⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn
    ((hv.continuousOn_energyDensity (om := om) hO).mono hrO)
  have h1 : Tendsto (fun ρ : ℝ => ENNReal.ofReal B * volume (closedBall p ρ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ρ : ℝ => ENNReal.ofReal (B * (ρ ^ 2 * Real.pi))) (𝓝 0)
        (𝓝 (ENNReal.ofReal (B * (0 ^ 2 * Real.pi)))) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
      ENNReal.ofReal_zero] at h2
    refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ0 : (0 : ℝ) ≤ ρ := le_of_lt hρ
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p (mem_closedBall_self hr.le))
    rw [Complex.volume_closedBall, ENNReal.ofReal_mul hB0, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hρ0]
    congr 2
    exact ENNReal.ofReal_coe_nnreal (p := NNReal.pi)
  obtain ⟨ρ, h3, h4⟩ := ((h1.eventually_lt_const hc).and
    (Ioo_mem_nhdsGT (lt_min hr hR))).exists
  have h5 : closedBall p ρ ⊆ closedBall p r :=
    closedBall_subset_closedBall (h4.2.le.trans (min_le_left _ _))
  refine ⟨ρ, h4.1, h4.2.trans_le (min_le_right _ _), h5.trans hrO, lt_of_le_of_lt ?_ h3⟩
  rw [← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_closedBall fun z hz => ENNReal.ofReal_le_ofReal ?_
  exact (le_abs_self _).trans (hB z (h5 hz))

/-- The mass vanishes at the points near which the maps converge. -/
lemma SmoothLocConv.limMass_zero {u : ℕ → ℂ → Q} {v : ℂ → Q} {O : Set ℂ} {D : ℕ → Set ℂ}
    (h : SmoothLocConv E u v O) (hO : IsOpen O) (hv : IsJHol J v O)
    (hD : Exhausts D O) (hu : ∀ k, IsJHol J (u k) (D k)) {p : ℂ} (hp : p ∈ O) :
    LimMass (fun ρ k => energy om J (u k) (ball p ρ ∩ D k)) 0 := by
  refine LimMass.zero_of fun c hc => ?_
  obtain ⟨ρ, hρ, -, hsub, h1⟩ := exists_small_ball (om := om) hO hv hp hc one_pos
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [(h.tendsto_energy hO hv hD hu (isCompact_closedBall p ρ) hsub).eventually_lt_const
    h1] with k hk
  exact (energy_mono _ (inter_subset_left.trans ball_subset_closedBall)).trans_lt hk

/-- A condition which holds near the points of a compact set holds on the compact set. -/
lemma eventually_forall_of_prod {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {K : Set X}
    (hK : IsCompact K) {P : ι → X → Prop} (h : ∀ y ∈ K, ∀ᶠ p in l ×ˢ 𝓝 y, P p.1 p.2) :
    ∀ᶠ k in l, ∀ y ∈ K, P k y := by
  refine hK.induction_on (p := fun s => ∀ᶠ k in l, ∀ y ∈ s, P k y) (by simp)
    (fun s t hst ht => ht.mono fun k hk y hy => hk y (hst hy))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with k a b y hy using hy.elim (a y) (b y)) fun y hy => ?_
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 (h y hy)
  exact ⟨{z | B z}, mem_nhdsWithin_of_mem_nhds hB, hA.mono fun k hk z hz => hAB hk hz⟩

/-- Convergence of all jets gives the convergence of `HolomorphicLimits`. -/
theorem smoothLocConv_of_smoothConvAt {u : ℕ → ℂ → Q} {v : ℂ → Q} {O : Set ℂ} (hO : IsOpen O)
    (h : ∀ z ∈ O, SmoothConvAt ℂ E atTop u v z) : SmoothLocConv E u v O := by
  intro z hz
  set q := v z with hq
  have hcont : ContinuousOn v O := fun y hy => (h y hy).cont.continuousWithinAt
  have hV : IsOpen (O ∩ v ⁻¹' (chartAt E q).source) :=
    hcont.isOpen_inter_preimage hO (chartAt E q).open_source
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hV.mem_nhds ⟨hz, mem_chart_source E (v z)⟩)
  have hjet : ∀ y ∈ closedBall z r, PointJetConv ⊤ atTop (fun k => chartRead (E := E) q (u k))
      (chartRead (E := E) q v) y := by
    intro y hy
    have h1 := h y (hsub hy).1
    have h2 : SmoothConvAt E E atTop (fun _ : ℕ => (fun x : Q => chartAt E q x))
        (fun x => chartAt E q x) (v y) := by
      refine smoothConvAt_const ?_
      filter_upwards [(chartAt E q).open_source.mem_nhds (hsub hy).2] with x hx
      exact (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := q)).contMDiffAt
        ((chartAt E q).open_source.mem_nhds hx)
    exact smoothConvAt_iff_pointJetConv.1 (h2.comp h1)
  have hsrc : ∀ y ∈ closedBall z r, ∀ᶠ p in atTop ×ˢ 𝓝 y, u p.1 p.2 ∈ (chartAt E q).source :=
    fun y hy => (h y (hsub hy).1).tendsto.eventually ((chartAt E q).open_source.mem_nhds (hsub hy).2)
  refine ⟨q, r, hr, fun y hy => (hsub (ball_subset_closedBall hy)).1,
    fun y hy => (hsub (ball_subset_closedBall hy)).2, ?_, fun n =>
    (PointJetConv.tendstoUniformlyOn (isCompact_closedBall z r) hjet n).mono ball_subset_closedBall⟩
  exact (eventually_forall_of_prod (isCompact_closedBall z r) hsrc).mono fun k hk y hy =>
    hk y (ball_subset_closedBall hy)

/-- Convergence of the maps shifted by `x_k → 0`. -/
lemma SmoothLocConv.shift {u : ℕ → ℂ → Q} {v : ℂ → Q} {O O' : Set ℂ} {D : ℕ → Set ℂ}
    (h : SmoothLocConv E u v O) (hO : IsOpen O) (hO' : IsOpen O') (hOO : O' ⊆ O)
    (hv : IsJHol J v O) (hD : Exhausts D O)
    (hu : ∀ k, IsJHol J (u k) (D k)) {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 0)) :
    SmoothLocConv E (fun k z => u k (x k + z)) v O' := by
  refine smoothLocConv_of_smoothConvAt hO' fun z hz => ?_
  have h1 : SmoothConvAt ℂ E atTop u v (0 + z) := by
    rw [zero_add]
    refine h.smoothConvAt (hOO hz) ?_ ?_
    · filter_upwards [hD.eventually_nhds hO (hOO hz)] with p hp
      exact (hu p.1).smooth.contMDiffAt ((hD.isOpen _).mem_nhds hp)
    · filter_upwards [hO.mem_nhds (hOO hz)] with y hy
      exact hv.smooth.contMDiffAt (hO.mem_nhds hy)
  have h2 : PointJetConv ⊤ atTop (fun k (z : ℂ) => x k + z) (fun z => 0 + z) z := by
    have h3 := (PointJetConv.of_const (N := ⊤) (y := z) hx).prodMk
      (PointJetConv.const (N := ⊤) (l := (atTop : Filter ℕ)) (g := fun z : ℂ => z) (y := z)
        (Eventually.of_forall fun _ => contDiffAt_id))
    exact PointJetConv.smooth_comp (g₂ := fun p : ℂ × ℂ => p.1 + p.2)
      (Eventually.of_forall fun p => contDiff_add.contDiffAt) h3
  have h4 := h1.comp (E₁ := ℂ) (f := fun k (z : ℂ) => x k + z) (g := fun z => 0 + z) (x := z)
    (smoothConvAt_iff_pointJetConv.2 h2)
  simpa only [zero_add] using h4

/-- The limit is determined up to equality on the open set. -/
lemma SmoothLocConv.congr_lim {u : ℕ → ℂ → Q} {v v' : ℂ → Q} {O : Set ℂ}
    (h : SmoothLocConv E u v O) (hv : EqOn v' v O) : SmoothLocConv E u v' O := by
  intro z hz
  obtain ⟨q, r, hr, h1, h2, h3, h6⟩ := h z hz
  refine ⟨q, r, hr, h1, fun w hw => by rw [hv (h1 hw)]; exact h2 hw, h3, fun n =>
    (h6 n).congr_right fun w hw => ?_⟩
  have h7 : chartRead (E := E) q v =ᶠ[𝓝 w] chartRead (E := E) q v' := by
    filter_upwards [isOpen_ball.mem_nhds hw] with x hx
    simp only [chartRead, hv (h1 hx)]
  exact (h7.iteratedFDeriv ℝ n).self_of_nhds

/-- **Convergence across a point of small mass.** -/
theorem SmoothLocConv.exists_extend [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {ε : ℝ}
    (hε : IsSmallEnergy om J ε) {O : Set ℂ} {D : ℕ → Set ℂ} {u : ℕ → ℂ → Q} {C : ℝ≥0∞}
    (hO : IsOpen O) (hD : Exhausts D O) (hu : ∀ k, IsJHol J (u k) (D k)) (hC : C ≠ ⊤)
    (hE : ∀ k, energy om J (u k) (D k) ≤ C) {v : ℂ → Q} (hv : IsJHol J v O) {p : ℂ}
    (h : SmoothLocConv E u v (O \ {p})) {m : ℝ≥0∞}
    (hm : LimMass (fun ρ k => energy om J (u k) (ball p ρ ∩ D k)) m) (hmε : m < ENNReal.ofReal ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ SmoothLocConv E (fun k => u (φ k)) v O := by
  obtain ⟨φ, F, v', m', hφ, hFO, hv', hconv, hF, -⟩ := exists_limit_masses hJ hε hO hD hu hC hE
  have hO' : IsOpen (O \ {p}) := hO.sdiff isClosed_singleton
  have hF0 : F = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨h1, h2⟩ := hF q hq
    by_cases hqp : q = p
    · subst hqp
      exact absurd (h1.trans_eq (h2.unique (hm.comp hφ.tendsto_atTop))) (not_le.2 hmε)
    · have h3 := (h.comp_index hφ.tendsto_atTop).limMass_zero (om := om) hO'
        (hv.mono sdiff_subset) ((hD.comp hφ.tendsto_atTop).mono sdiff_subset) (fun k => hu _)
        (p := q) ⟨hFO hq, hqp⟩
      rw [h2.unique h3] at h1
      exact absurd h1 (not_le.2 (ENNReal.ofReal_pos.2 hε.pos))
  subst hF0
  rw [Finset.coe_empty, sdiff_empty] at hconv
  refine ⟨φ, hφ, ?_⟩
  have h4 : EqOn v' v (O \ {p}) := fun z hz => tendsto_nhds_unique (hconv.tendsto hz.1)
    ((h.comp_index hφ.tendsto_atTop).tendsto hz)
  have h5 : EqOn v' v O := by
    exact h4.of_subset_closure hv'.smooth.continuousOn hv.smooth.continuousOn sdiff_subset
      ((dense_compl_singleton p).open_subset_closure_inter hO)
  exact hconv.congr_lim h5.symm

/-- Finitely many disjoint discs away from a compact set. -/
lemma exists_disjoint_balls_off (F : Finset ℂ) {K : Set ℂ} (hK : IsClosed K)
    (hF : ∀ p ∈ F, p ∉ K) : ∃ ρ : ℝ, 0 < ρ ∧ ((F : Set ℂ).PairwiseDisjoint fun p => ball p ρ) ∧
      ∀ p ∈ F, Disjoint (ball p ρ) K := by
  classical
  obtain ⟨ρ, hρ, hd⟩ := exists_disjoint_balls F
  obtain ⟨σ, hσ, hσF⟩ : ∃ σ : ℝ, 0 < σ ∧ ∀ p ∈ F, Disjoint (ball p σ) K := by
    clear hd
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s ha ih =>
      obtain ⟨σ, hσ, h⟩ := ih fun p hp => hF p (Finset.mem_insert_of_mem hp)
      obtain ⟨τ, hτ, h2⟩ := Metric.isOpen_iff.1 hK.isOpen_compl a (hF a (Finset.mem_insert_self _ _))
      refine ⟨min σ τ, lt_min hσ hτ, fun p hp => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact disjoint_left.2 fun z hz => h2 (ball_subset_ball (min_le_right _ _) hz)
      · exact (h p hp).mono_left (ball_subset_ball (min_le_left _ _))
  exact ⟨min ρ σ, lt_min hρ hσ, hd.mono fun p => ball_subset_ball (min_le_left _ _),
    fun p hp => (hσF p hp).mono_left (ball_subset_ball (min_le_right _ _))⟩

lemma LimMass.eventually_le_add {e : ℝ → ℕ → ℝ≥0∞} {m : ℝ≥0∞} (h : LimMass e m) (hm : m ≠ ⊤)
    {η : ℝ≥0∞} (hη : 0 < η) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ k in atTop, m ≤ e ρ k + η := by
  by_cases h0 : m = 0
  · exact Eventually.of_forall fun k => by rw [h0]; exact zero_le
  · filter_upwards [h.lower ρ hρ (m - η) (ENNReal.sub_lt_self hm h0 hη.ne')] with k hk
    exact tsub_le_iff_right.1 hk.le

/-! ## 2. The rescaled maps -/

/-- The data of a neck `{a_k < |z| < b}` at the point `0`: the maps `u_k` converge for `|z| > 0` and
`M` is the mass at `0`. -/
structure BubbleNeckData (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (u : ℕ → ℂ → Q)
    (a : ℕ → ℝ) (b : ℝ) (v : ℂ → Q) (M : ℝ≥0∞) : Prop where
  hb : 0 < b
  ha : ∀ k, 0 ≤ a k
  ha0 : Tendsto a atTop (𝓝 0)
  hol : ∀ k, IsJHol J (u k) (annulus (a k) b)
  bdd : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, energy om J (u k) (annulus (a k) b) ≤ C
  lim : IsJHol J v (ball 0 b)
  conv : SmoothLocConv E u v (ball 0 b \ {0})
  mass : LimMass (fun ρ k => energy om J (u k) (annulus (a k / ρ) ρ)) M

namespace BubbleNeckData

variable {u : ℕ → ℂ → Q} {a : ℕ → ℝ} {b : ℝ} {v : ℂ → Q} {M : ℝ≥0∞}

lemma comp (h : BubbleNeckData om J u a b v M) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    BubbleNeckData om J (fun k => u (φ k)) (fun k => a (φ k)) b v M where
  hb := h.hb
  ha := fun _ => h.ha _
  ha0 := h.ha0.comp hφ
  hol := fun _ => h.hol _
  bdd := h.bdd.imp fun _ hC => ⟨hC.1, fun _ => hC.2 _⟩
  lim := h.lim
  conv := h.conv.comp_index hφ
  mass := h.mass.comp hφ

lemma exhausts (h : BubbleNeckData om J u a b v M) :
    Exhausts (fun k => annulus (a k) b) (ball 0 b \ {0}) := by
  refine ⟨fun _ => isOpen_annulus _ _, fun K hK hKc => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne continuous_norm.continuousOn
  have h0 : 0 < ‖z₀‖ := norm_pos_iff.2 (hK hz₀).2
  filter_upwards [h.ha0.eventually_lt_const h0] with k hk z hz
  exact ⟨hk.trans_le (hmin hz), by simpa using (hK hz).1⟩

lemma mass_ne_top (h : BubbleNeckData om J u a b v M) : M ≠ ⊤ := by
  obtain ⟨C, hC, hE⟩ := h.bdd
  refine ne_top_of_le_ne_top hC (h.mass.le_of_eventually (ρ := min b 1) (lt_min h.hb one_pos)
    (Eventually.frequently (Eventually.of_forall fun k => (energy_mono _ (annulus_mono ?_
      (min_le_left _ _))).trans (hE k))))
  rw [le_div_iff₀ (lt_min h.hb one_pos)]
  exact mul_le_of_le_one_right (h.ha k) (min_le_right _ _)

/-- The energies on closed annuli converge. -/
lemma tendsto_energy_annulus (h : BubbleNeckData om J u a b v M) {s t : ℝ} (hs : 0 < s) (ht : t < b) :
    Tendsto (fun k => energy om J (u k) {z | s ≤ ‖z‖ ∧ ‖z‖ ≤ t}) atTop
      (𝓝 (energy om J v {z | s ≤ ‖z‖ ∧ ‖z‖ ≤ t})) := by
  refine h.conv.tendsto_energy (isOpen_ball.sdiff isClosed_singleton) (h.lim.mono sdiff_subset)
    h.exhausts h.hol ?_ fun z hz => ⟨by simpa using hz.2.trans_lt ht, fun h0 => ?_⟩
  · refine (isCompact_closedBall (0 : ℂ) t).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2
  · rw [mem_singleton_iff.1 h0] at hz
    have := hz.1
    rw [norm_zero] at this
    linarith

end BubbleNeckData

/-- The result of the rescaling of a neck by `r_k`: the maps `u_k(r_k z)` converge off `F ∪ {0}` to the
`J`-holomorphic plane `w` with value `v(0)` at infinity; `m` and `M'` are the masses at the points of
`F` and at `0`, and there is no energy between the scales `r_k` and `1`. -/
structure Rescaled (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (ε : ℝ)
    (u : ℕ → ℂ → Q) (a : ℕ → ℝ) (b : ℝ) (v : ℂ → Q) (M : ℝ≥0∞) (r : ℕ → ℝ) (w : ℂ → Q)
    (F : Finset ℂ) (m : ℂ → ℝ≥0∞) (M' : ℝ≥0∞) : Prop where
  pos : ∀ k, 0 < r k
  le : ∀ k, a k ≤ r k
  r0 : Tendsto r atTop (𝓝 0)
  ar0 : Tendsto (fun k => a k / r k) atTop (𝓝 0)
  norm_le : ∀ p ∈ F, p ≠ 0 ∧ ‖p‖ ≤ 1
  hol : IsJHol J w univ
  conv : SmoothLocConv E (fun k z => u k (0 + (r k : ℂ) * z)) w ({0}ᶜ \ F)
  mass : ∀ p ∈ F, ENNReal.ofReal ε ≤ m p ∧ LimMass (fun ρ k => energy om J
    (fun z => u k (0 + (r k : ℂ) * z)) (ball p ρ ∩ annulus (a k / r k) (b / r k))) (m p)
  mass_zero : LimMass (fun ρ k => energy om J (fun z => u k (0 + (r k : ℂ) * z))
    (annulus (a k / r k / ρ) ρ)) M'
  mass_zero' : M' = 0 ∨ ENNReal.ofReal ε ≤ M'
  neck : LimMass (fun ρ k => energy om J (u k) (annulus (r k / ρ) ρ)) 0
  infinity : Tendsto w (cocompact ℂ) (𝓝 (v 0))
  sum_le : M' + ∑ p ∈ F, m p + energy om J w univ ≤ M

lemma monotone_neck (u : ℂ → Q) {a : ℝ} (ha : 0 ≤ a) :
    Monotone fun ρ : ℝ => energy om J u (annulus (a / ρ) ρ) := by
  intro ρ ρ' hρ
  rcases le_or_gt ρ 0 with h0 | h0
  · have : annulus (a / ρ) ρ = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      linarith [norm_nonneg z, hz.2]
    simp only [this]
    exact energy_mono _ (empty_subset _)
  · exact energy_mono _ (annulus_mono (div_le_div_of_nonneg_left ha h0 hρ) hρ)

section Rescale

variable {u : ℕ → ℂ → Q} {a : ℕ → ℝ} {b : ℝ} {v : ℂ → Q} {M : ℝ≥0∞} {r : ℕ → ℝ}

lemma rescale_exhausts (hb : 0 < b) (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0))
    (har0 : Tendsto (fun k => a k / r k) atTop (𝓝 0)) :
    Exhausts (fun k => annulus (a k / r k) (b / r k)) {0}ᶜ := by
  refine ⟨fun _ => isOpen_annulus _ _, fun K hK hKc => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne continuous_norm.continuousOn
  have h0 : 0 < ‖z₀‖ := norm_pos_iff.2 (hK hz₀)
  obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
  have h1 : Tendsto (fun k => r k * R) atTop (𝓝 0) := by simpa using hr0.mul_const R
  filter_upwards [har0.eventually_lt_const h0, h1.eventually_lt_const hb] with k hk hk' z hz
  refine ⟨hk.trans_le (hmin hz), (hR z hz).trans_lt ?_⟩
  rw [lt_div_iff₀ (hr k), mul_comm]; exact hk'

lemma BubbleNeckData.rescale_hol (h : BubbleNeckData om J u a b v M) (hr : ∀ k, 0 < r k) (k : ℕ) :
    IsJHol J (fun z => u k (0 + (r k : ℂ) * z)) (annulus (a k / r k) (b / r k)) := by
  have h1 := (h.hol k).comp_affine (isOpen_annulus _ _) 0 (r k : ℂ)
  have h2 := preimage_mul_annulus (hr k) (a k / r k) (b / r k)
  rw [mul_div_cancel₀ _ (hr k).ne', mul_div_cancel₀ _ (hr k).ne'] at h2
  rwa [h2] at h1

lemma BubbleNeckData.rescale_energy (h : BubbleNeckData om J u a b v M) (hr : ∀ k, 0 < r k) (k : ℕ) {c d : ℝ}
    (hc : a k ≤ r k * c) (hd : r k * d ≤ b) :
    energy om J (fun z => u k (0 + (r k : ℂ) * z)) (annulus c d) =
      energy om J (u k) (annulus (r k * c) (r k * d)) :=
  energy_scale_annulus (h.hol k) (hr k) hc hd

lemma energy_add_le (u : ℂ → Q) {A B C : Set ℂ} (hB : MeasurableSet B) (hd : Disjoint A B)
    (hA : A ⊆ C) (hB' : B ⊆ C) : energy om J u A + energy om J u B ≤ energy om J u C := by
  rw [energy, energy, ← lintegral_union hB hd]
  exact energy_mono u (union_subset hA hB')

/-- The masses of the rescaled maps add up to at most `M`. -/
lemma BubbleNeckData.rescale_sum_le (h : BubbleNeckData om J u a b v M) (hr : ∀ k, 0 < r k)
    (hr0 : Tendsto r atTop (𝓝 0)) (har0 : Tendsto (fun k => a k / r k) atTop (𝓝 0))
    {w : ℂ → Q} {F : Finset ℂ} {m : ℂ → ℝ≥0∞} {M' : ℝ≥0∞} (hF : ∀ p ∈ F, p ≠ 0)
    (hw : IsJHol J w univ)
    (hconv : SmoothLocConv E (fun k z => u k (0 + (r k : ℂ) * z)) w ({0}ᶜ \ F))
    (hm : ∀ p ∈ F, LimMass (fun ρ k => energy om J
      (fun z => u k (0 + (r k : ℂ) * z)) (ball p ρ ∩ annulus (a k / r k) (b / r k))) (m p))
    (hM' : LimMass (fun ρ k => energy om J (fun z => u k (0 + (r k : ℂ) * z))
      (annulus (a k / r k / ρ) ρ)) M') :
    M' + ∑ p ∈ F, m p + energy om J w univ ≤ M := by
  classical
  have hD := rescale_exhausts h.hb hr hr0 har0
  have hO' : IsOpen ({0}ᶜ \ F : Set ℂ) := isOpen_compl_singleton.sdiff F.finite_toSet.isClosed
  set W : ℕ → ℂ → Q := fun k z => u k (0 + (r k : ℂ) * z) with hW
  have hMt := h.mass_ne_top
  -- the total energy
  have htot : ∀ η : ℝ≥0∞, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop,
      energy om J (W k) (annulus (a k / r k / ρ) (ρ / r k)) ≤ M + η := by
    intro η hη
    obtain ⟨ρ, hρ, h1⟩ := h.mass.upper (M + η) (ENNReal.lt_add_right hMt hη.ne')
    refine ⟨min ρ (min b 1), lt_min hρ (lt_min h.hb one_pos), ?_⟩
    filter_upwards [h1] with k hk
    set ρ' := min ρ (min b 1) with hρ'
    have hρ0 : 0 < ρ' := lt_min hρ (lt_min h.hb one_pos)
    have l1 : ρ' ≤ ρ := min_le_left _ _
    have l2 : ρ' ≤ b := (min_le_right _ _).trans (min_le_left _ _)
    have l3 : ρ' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hrk := hr k
    have e1 : r k * (a k / r k / ρ') = a k / ρ' := by field_simp
    have e2 : r k * (ρ' / r k) = ρ' := by field_simp
    rw [h.rescale_energy hr k (by
      rw [e1, le_div_iff₀ hρ0]; exact mul_le_of_le_one_right (h.ha k) l3) (by rwa [e2]), e1, e2]
    exact (energy_mono _ (annulus_mono (div_le_div_of_nonneg_left (h.ha k) hρ0 l1) l1)).trans hk.le
  have key : ∀ K ⊆ ({0}ᶜ \ F : Set ℂ), IsCompact K →
      M' + ∑ p ∈ F, m p + energy om J w K ≤ M := by
    intro K hK hKc
    have hFK : ∀ p ∈ insert 0 F, p ∉ K := fun p hp hpK => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact (hK hpK).1 rfl
      · exact (hK hpK).2 hp
    obtain ⟨δ₀, hδ₀, hdis, hdK⟩ := exists_disjoint_balls_off (insert 0 F) hKc.isClosed hFK
    have h0F : (0 : ℂ) ∉ F := fun h0 => hF 0 h0 rfl
    have hKE := hconv.tendsto_energy (om := om) hO' (hw.mono (subset_univ _))
      (hD.mono sdiff_subset) (h.rescale_hol hr) hKc hK
    -- an estimate with an error
    have hη : ∀ η : ℝ≥0∞, 0 < η → η ≠ ⊤ →
        M' + ∑ p ∈ F, m p + energy om J w K ≤ M + (F.card + 3 : ℕ) * η := by
      intro η hη hηt
      obtain ⟨ρ, hρ, h1⟩ := htot η hη
      set δ := min δ₀ (min ρ 1) with hδ
      have hδ0 : 0 < δ := lt_min hδ₀ (lt_min hρ one_pos)
      have l1 : δ ≤ δ₀ := min_le_left _ _
      have l2 : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
      set σ := δ / 2 with hσ
      have hσ0 : 0 < σ := by positivity
      have hσδ : σ < δ₀ := by linarith
      have hσρ : σ ≤ ρ := by linarith
      have hballs : ∀ p ∈ F, closedBall p σ ⊆ ball p δ₀ := fun p _ => closedBall_subset_ball hσδ
      have h0b : ∀ p ∈ F, Disjoint (ball (0 : ℂ) δ₀) (ball p δ₀) := fun p hp =>
        hdis (by simp) (by simp [hp]) (Ne.symm (hF p hp))
      -- all sets lie in the large annulus
      have hcptK : ∀ᶠ k in atTop, K ∪ ⋃ p ∈ F, closedBall p σ ⊆
          annulus (a k / r k / ρ) (ρ / r k) := by
        have hD' := rescale_exhausts (a := fun k => a k / ρ) (b := ρ) hρ hr hr0 (by
          have := har0.div_const ρ
          rw [zero_div] at this
          exact this.congr fun k => by rw [div_right_comm])
        have h2 := hD'.sub (K ∪ ⋃ p ∈ F, closedBall p σ) (union_subset
          (hK.trans fun z hz => hz.1) (iUnion₂_subset fun p hp z hz h0 => ?_))
          (hKc.union (F.isCompact_biUnion fun p _ => isCompact_closedBall _ _))
        · simpa only [div_right_comm] using h2
        · rw [mem_singleton_iff.1 h0] at hz
          exact disjoint_left.1 (h0b p hp) (mem_ball_self hδ₀) (hballs p hp hz)
      have hMt' : M' ≠ ⊤ := by
        refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hMt, hηt⟩)
          (hM'.le_of_eventually hσ0 (Eventually.frequently ?_))
        filter_upwards [h1, hr0.eventually_lt_const one_pos] with k h3 h4
        refine (energy_mono _ (annulus_mono ?_ ?_)).trans h3
        · exact div_le_div_of_nonneg_left (div_nonneg (h.ha k) (hr k).le) hσ0 hσρ
        · exact hσρ.trans (le_div_self hρ.le (hr k) h4.le)
      have hmt : ∀ p ∈ F, m p ≠ ⊤ := fun p hp => by
        refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hMt, hηt⟩)
          ((hm p hp).le_of_eventually hσ0 (Eventually.frequently ?_))
        filter_upwards [h1, hcptK] with k h3 h4
        exact (energy_mono _ ((inter_subset_left.trans ball_subset_closedBall).trans
          ((subset_biUnion_of_mem (u := fun p => closedBall p σ) hp).trans
            (subset_union_right.trans h4)))).trans h3
      have hKt : ∀ᶠ k in atTop, energy om J w K ≤ energy om J (W k) K + η := by
        by_cases h0 : energy om J w K = 0
        · exact Eventually.of_forall fun k => by rw [h0]; exact zero_le
        · have hKt : energy om J w K ≠ ⊤ := by
            refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hMt, hηt⟩) (le_of_tendsto hKE ?_)
            filter_upwards [h1, hcptK] with k h3 h4
            exact (energy_mono _ (subset_union_left.trans h4)).trans h3
          filter_upwards [hKE.eventually_const_lt (ENNReal.sub_lt_self hKt h0 hη.ne')] with k hk
          exact tsub_le_iff_right.1 hk.le
      have hmk : ∀ᶠ k in atTop, ∀ p ∈ F, m p ≤ energy om J (W k)
          (ball p σ ∩ annulus (a k / r k) (b / r k)) + η := (eventually_all_finset F).2 fun p hp =>
        (hm p hp).eventually_le_add (hmt p hp) hη hσ0
      obtain ⟨k, h2, h3, h4, h5, h6, h7⟩ := (h1.and (hcptK.and (hKt.and (hmk.and
        ((hM'.eventually_le_add hMt' hη hσ0).and (hr0.eventually_lt_const one_pos)))))).exists
      set D := annulus (a k / r k) (b / r k) with hDk
      have hDm : MeasurableSet D := (isOpen_annulus _ _).measurableSet
      set U : Set ℂ := ⋃ p ∈ F, ball p σ ∩ D with hU
      have hUb : ∀ z ∈ U, ∃ p ∈ F, z ∈ ball p σ := fun z hz => by
        obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 hz
        exact ⟨p, hp, hz.1⟩
      have hUm : MeasurableSet U := F.measurableSet_biUnion fun p _ => isOpen_ball.measurableSet.inter hDm
      have s1 : ∑ p ∈ F, energy om J (W k) (ball p σ ∩ D) ≤ energy om J (W k) U :=
        sum_energy_le _ F (fun p _ => isOpen_ball.measurableSet.inter hDm)
          (fun p hp q hq hpq => ((hdis (by simp [Finset.mem_coe.1 hp]) (by simp [Finset.mem_coe.1 hq])
            hpq).mono (ball_subset_ball hσδ.le) (ball_subset_ball hσδ.le)).mono inter_subset_left
            inter_subset_left) fun p hp => subset_biUnion_of_mem (u := fun p => ball p σ ∩ D) hp
      have s2 : energy om J (W k) U + energy om J (W k) K ≤ energy om J (W k) (U ∪ K) := by
        refine energy_add_le _ hKc.measurableSet (disjoint_left.2 fun z hz hzK => ?_)
          subset_union_left subset_union_right
        obtain ⟨p, hp, hz⟩ := hUb z hz
        exact disjoint_left.1 (hdK p (Finset.mem_insert_of_mem hp)) (ball_subset_ball hσδ.le hz) hzK
      have s3 : energy om J (W k) (annulus (a k / r k / σ) σ) + energy om J (W k) (U ∪ K) ≤
          energy om J (W k) (annulus (a k / r k / ρ) (ρ / r k)) := by
        refine energy_add_le _ (hUm.union hKc.measurableSet) (disjoint_left.2 fun z hz hzK => ?_) ?_ ?_
        · have hz0 : z ∈ ball (0 : ℂ) δ₀ := by simpa using hz.2.trans hσδ
          rcases hzK with hz' | hz'
          · obtain ⟨p, hp, hz'⟩ := hUb z hz'
            exact disjoint_left.1 (h0b p hp) hz0 (ball_subset_ball hσδ.le hz')
          · exact disjoint_left.1 (hdK 0 (Finset.mem_insert_self _ _)) hz0 hz'
        · refine annulus_mono ?_ ?_
          · exact div_le_div_of_nonneg_left (div_nonneg (h.ha k) (hr k).le) hσ0 hσρ
          · exact hσρ.trans (le_div_self hρ.le (hr k) h7.le)
        · refine union_subset (fun z hz => ?_) (subset_union_left.trans h3)
          obtain ⟨p, hp, hz⟩ := hUb z hz
          exact h3 (Or.inr (mem_iUnion₂.2 ⟨p, hp, ball_subset_closedBall hz⟩))
      calc M' + ∑ p ∈ F, m p + energy om J w K
          ≤ (energy om J (W k) (annulus (a k / r k / σ) σ) + η) +
            ∑ p ∈ F, (energy om J (W k) (ball p σ ∩ D) + η) + (energy om J (W k) K + η) := by
            gcongr with p hp; exact h5 p hp
        _ = energy om J (W k) (annulus (a k / r k / σ) σ) +
            (∑ p ∈ F, energy om J (W k) (ball p σ ∩ D) + energy om J (W k) K) +
              (F.card + 2 : ℕ) * η := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ (M + η) + (F.card + 2 : ℕ) * η := by
            exact add_le_add ((add_le_add le_rfl ((add_le_add s1 le_rfl).trans s2)).trans
              (s3.trans h2)) le_rfl
        _ = _ := by push_cast; ring
    -- the error tends to zero
    have h2 : Tendsto (fun η : ℝ≥0∞ => M + (F.card + 3 : ℕ) * η) (𝓝[>] 0) (𝓝 (M + (F.card + 3 : ℕ) * 0)) :=
      (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul tendsto_id
        (Or.inr (ENNReal.natCast_ne_top _)))).mono_left nhdsWithin_le_nhds
    rw [mul_zero, add_zero] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0∞) < 1 by simp)] with η hη0
    exact hη η hη0.1 (hη0.2.trans ENNReal.one_lt_top).ne
  -- all of `ℂ`
  have hA : M' + ∑ p ∈ F, m p ≤ M := by
    simpa [energy] using key ∅ (empty_subset _) isCompact_empty
  have hAt := ne_top_of_le_ne_top hMt hA
  have h3 : energy om J w ({0}ᶜ \ F) ≤ M - (M' + ∑ p ∈ F, m p) :=
    energy_le_of_isCompact hO' fun K hK hKc => ENNReal.le_sub_of_add_le_left hAt (key K hK hKc)
  have h4 : energy om J w univ = energy om J w ({0}ᶜ \ F) := by
    refine setLIntegral_congr ?_
    have h5 : ({0}ᶜ \ F : Set ℂ) = univ \ ((insert 0 F : Finset ℂ) : Set ℂ) := by
      ext z; simp [not_or]
    rw [h5]
    exact (sdiff_null_ae_eq_self ((insert 0 F).finite_toSet.measure_zero _)).symm
  rw [h4]
  calc _ ≤ (M' + ∑ p ∈ F, m p) + (M - (M' + ∑ p ∈ F, m p)) := by gcongr
    _ = M := add_tsub_cancel_of_le hA
/-- **Rescaling.**  Let `r_k → 0`, `a_k / r_k → 0`, and let the energy of `u_k` on
`{r_k < |z| < ρ₀}` be bounded by a number below the threshold.  Then a subsequence of `u_k(r_k z)`
converges in the sense of `Rescaled`. -/
theorem BubbleNeckData.exists_rescaling [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {ε : ℝ}
    (hε : IsSmallEnergy om J ε) (h : BubbleNeckData om J u a b v M) (hr : ∀ k, 0 < r k)
    (hle : ∀ k, a k ≤ r k) (hr0 : Tendsto r atTop (𝓝 0))
    (har0 : Tendsto (fun k => a k / r k) atTop (𝓝 0)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρb : ρ₀ ≤ b)
    {ε₁ : ℝ≥0∞} (hε₁ : ε₁ < ENNReal.ofReal ε)
    (hout : ∀ᶠ k in atTop, energy om J (u k) (annulus (r k) ρ₀) ≤ ε₁) :
    ∃ (φ : ℕ → ℕ) (w : ℂ → Q) (F : Finset ℂ) (m : ℂ → ℝ≥0∞) (M' : ℝ≥0∞), StrictMono φ ∧
      Rescaled om J ε (fun k => u (φ k)) (fun k => a (φ k)) b v M (fun k => r (φ k)) w F m M' := by
  classical
  obtain ⟨C, hC, hE⟩ := h.bdd
  have hD := rescale_exhausts h.hb hr hr0 har0
  have hWE : ∀ k, energy om J (fun z => u k (0 + (r k : ℂ) * z))
      (annulus (a k / r k) (b / r k)) ≤ C := fun k => by
    have e1 : r k * (a k / r k) = a k := mul_div_cancel₀ _ (hr k).ne'
    have e2 : r k * (b / r k) = b := mul_div_cancel₀ _ (hr k).ne'
    rw [h.rescale_energy hr k e1.ge e2.le, e1, e2]
    exact hE k
  obtain ⟨φ, F, w₀, m, hφ, hF0, hw₀, hconv, hm, hEw⟩ := exists_limit_masses hJ hε
    isOpen_compl_singleton hD (h.rescale_hol hr) hC hWE
  -- the limit extends over `0`
  obtain ⟨w, hw, hww⟩ := exists_extension_finset hJ (om := om) isOpen_univ {0} (by simp) (u := w₀)
    (by simpa [← compl_eq_univ_sdiff] using hw₀)
    (by simpa [← compl_eq_univ_sdiff] using ne_top_of_le_ne_top hC hEw)
  have hww' : EqOn w w₀ {0}ᶜ := by simpa [← compl_eq_univ_sdiff] using hww
  have hconv' := hconv.congr_lim fun z hz => (hww' hz.1)
  have hEw' : energy om J w univ ≠ ⊤ := by
    have h1 : energy om J w univ = energy om J w {0}ᶜ :=
      (setLIntegral_congr (by
        rw [compl_eq_univ_sdiff]
        exact sdiff_null_ae_eq_self (measure_singleton _))).symm
    rw [h1, energy_congr isOpen_compl_singleton hww']
    exact ne_top_of_le_ne_top hC hEw
  -- the masses of the necks
  obtain ⟨ψ, μ, hψ, hμ⟩ := exists_limMass (ι := Bool)
    (fun i ρ k => cond i
      (energy om J (fun z => u (φ k) (0 + (r (φ k) : ℂ) * z)) (annulus (a (φ k) / r (φ k) / ρ) ρ))
      (energy om J (u (φ k)) (annulus (r (φ k) / ρ) ρ)))
    (fun i k => by
      cases i
      · exact monotone_neck _ (hr _).le
      · exact monotone_neck _ (div_nonneg (h.ha _) (hr _).le))
  have hχ : StrictMono fun k => φ (ψ k) := hφ.comp hψ
  have hχt := hχ.tendsto_atTop
  have h' := h.comp hχt
  have hμ0 := hμ false
  have hμ1 := hμ true
  simp only [cond_false, cond_true] at hμ0 hμ1
  have hneck0 : μ false = 0 := by
    refine neckMass_eq_zero hε h.hb (fun k => (hr (φ (ψ k))).le) (fun k => (h.hol _).mono
      (annulus_mono (hle _) le_rfl)) hμ0 (lt_of_le_of_lt ?_ hε₁)
    refine hμ0.le_of_eventually (ρ := min ρ₀ 1) (lt_min hρ₀ one_pos) (Eventually.frequently ?_)
    filter_upwards [hχt.eventually hout] with k hk
    refine (energy_mono _ (annulus_mono ?_ (min_le_left _ _))).trans hk
    rw [le_div_iff₀ (lt_min hρ₀ one_pos)]
    exact mul_le_of_le_one_right (hr _).le (min_le_right _ _)
  rw [hneck0] at hμ0
  -- the values at infinity
  have hr0' := hr0.comp hχt
  have hFn : ∀ p ∈ F, ‖p‖ ≤ 1 := by
    intro p hp
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hm p hp
    refine absurd (h1.trans (h2.le_of_eventually (ρ := ‖p‖ - 1) (by linarith)
      (Eventually.frequently ?_))) (not_le.2 hε₁)
    have h3 : Tendsto (fun k => r (φ k) * (2 * ‖p‖ - 1)) atTop (𝓝 0) := by
      simpa using (hr0.comp hφ.tendsto_atTop).mul_const (2 * ‖p‖ - 1)
    filter_upwards [hφ.tendsto_atTop.eventually hout, h3.eventually_lt_const hρ₀] with k h4 h5
    have h6 : ball p (‖p‖ - 1) ∩ annulus (a (φ k) / r (φ k)) (b / r (φ k)) ⊆
        annulus 1 (2 * ‖p‖ - 1) := fun z hz => by
      have h7 := hz.1
      rw [mem_ball, dist_eq_norm] at h7
      have h8 := norm_sub_norm_le p z
      have h9 := norm_sub_norm_le z p
      rw [norm_sub_rev] at h8
      exact ⟨by linarith, by linarith⟩
    refine (energy_mono _ h6).trans ?_
    rw [h.rescale_energy hr (φ k) (by rw [mul_one]; exact hle _) (h5.le.trans hρb), mul_one]
    exact (energy_mono _ (annulus_mono le_rfl h5.le)).trans h4
  have hinf : Tendsto w (cocompact ℂ) (𝓝 (v 0)) := by
    obtain ⟨x', hx', -⟩ := removable_singularity_at_infinity hJ hw hEw'
    have hsq : ∀ t : ℝ, 0 < t → ∀ᶠ k in atTop, r (φ (ψ k)) ≤ t * t := fun t ht =>
      (hr0'.eventually_lt_const (show (0 : ℝ) < t * t by positivity)).mono fun _ h => h.le
    have hx : v 0 = x' := by
      refine neck_match hε h.hb (fun k => (hr (φ (ψ k))).le) (fun k => (h.hol _).mono
        (annulus_mono (hle _) le_rfl)) hμ0 (y := fun t => v t) (y' := fun t => w ((t⁻¹ : ℝ) : ℂ))
        (z := fun t _ => (t : ℂ)) (z' := fun t k => ((r (φ (ψ k)) * t⁻¹ : ℝ) : ℂ)) ?_ ?_ ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : (0 : ℝ) < t := ht
        filter_upwards [hsq t ht0] with k hk
        rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        exact ⟨by exact_mod_cast ht0.ne', hk, le_rfl⟩
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : (0 : ℝ) < t := ht
        filter_upwards [hsq t ht0] with k hk
        have h1 : 0 < r (φ (ψ k)) * t⁻¹ := mul_pos (hr _) (inv_pos.2 ht0)
        rw [Complex.norm_real, Real.norm_of_nonneg h1.le]
        refine ⟨by exact_mod_cast h1.ne', le_of_eq (by field_simp), ?_⟩
        rw [← div_eq_mul_inv, div_le_iff₀ ht0]; exact hk
      · filter_upwards [Ioo_mem_nhdsGT h.hb] with t ht
        refine h'.conv.tendsto ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
        · simpa using ht.1.ne'
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        have h1 : 1 < t⁻¹ := (one_lt_inv₀ ht.1).2 ht.2
        have h2 := (hconv'.comp_index hψ.tendsto_atTop).tendsto (z := ((t⁻¹ : ℝ) : ℂ)) ⟨by
          rw [mem_compl_singleton_iff]; exact_mod_cast (zero_lt_one.trans h1).ne', fun hF => ?_⟩
        · refine h2.congr fun k => ?_
          simp only [zero_add]
          push_cast
          rfl
        · have h3 := hFn _ hF
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
          linarith
      · have h1 : ContinuousAt v 0 := (h.lim.smooth.continuousOn).continuousAt (ball_mem_nhds _ h.hb)
        have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
          have := Complex.continuous_ofReal.tendsto 0
          rw [Complex.ofReal_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact h1.tendsto.comp h2
      · refine hx'.comp ?_
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_inv_nhdsGT_zero.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 ht).le]
    rwa [hx]
  -- the inner neck
  obtain ⟨R, hR⟩ := hr0.bddAbove_range
  have hR' : ∀ k, r k ≤ max R 1 := fun k => (hR ⟨k, rfl⟩).trans (le_max_left _ _)
  have hR0 : 0 < max R 1 := lt_max_of_lt_right one_pos
  have hM0 : μ true = 0 ∨ ENNReal.ofReal ε ≤ μ true := by
    by_contra hcon
    push Not at hcon
    exact hcon.1 (neckMass_eq_zero hε (b := b / max R 1) (div_pos h.hb hR0)
      (fun k => div_nonneg (h.ha _) (hr _).le) (fun k => (h.rescale_hol hr _).mono
        (annulus_mono le_rfl (div_le_div_of_nonneg_left h.hb.le (hr _) (hR' _)))) hμ1 hcon.2)
  have hm' : ∀ p ∈ F, _ := fun p hp => (hm p hp).2.comp hψ.tendsto_atTop
  exact ⟨fun k => φ (ψ k), w, F, m, μ true, hχ,
    { pos := fun k => hr _
      le := fun k => hle _
      r0 := hr0'
      ar0 := har0.comp hχt
      norm_le := fun p hp => ⟨hF0 hp, hFn p hp⟩
      hol := hw
      conv := hconv'.comp_index hψ.tendsto_atTop
      mass := fun p hp => ⟨(hm p hp).1, hm' p hp⟩
      mass_zero := hμ1
      mass_zero' := hM0
      neck := hμ0
      infinity := hinf
      sum_le := h'.rescale_sum_le (fun k => hr _) hr0' (har0.comp hχt) (fun p hp => hF0 hp) hw
        (hconv'.comp_index hψ.tendsto_atTop) hm' hμ1 }⟩

end Rescale

end GWMemoir.General
