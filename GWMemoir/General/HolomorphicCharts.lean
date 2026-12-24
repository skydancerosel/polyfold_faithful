import GWMemoir.General.HolomorphicEnergy

/-!
# Charts of a closed target with uniform constants

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104): the constants of the compactness argument depend on `(Q, ω, J)`
only, since `Q` is compact.

* `ChartDomain J q R`: the ball of radius `R` in the chart at `q` on which the frame adapted to `J`
  is invertible.
* `HolCover ω J`: finitely many such balls, whose parts of radius `R/8` cover `Q`, with one
  constant that compares the norm `|·|_J` with the norm of `E` in the charts;
  **`exists_holCover`**: it exists on every closed `Q` with a tame `J`.
* **`HolCover.capture`**: a path of length `≤ ρ` stays in one chart ball.
* `HolCover.capture_closedBall`: so does a disc on which `r |du|` is small.
* `IsJHol.continuousOn_energyDensity`, `exists_open_chartRead`.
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

/-! ## 1. One chart -/

/-- The ball of radius `R` in the chart at `q` lies in the image of the chart, and the frame
adapted to `J` is invertible on it. -/
structure ChartDomain (J : AlmostComplexStructure E Q) (q : Q) (R : ℝ) : Prop where
  pos : 0 < R
  sub : ball (chartAt E q q) R ⊆ (chartAt E q).target
  dom : FrameDomain (chartJ J q) (chartAt E q q) (ball (chartAt E q q) R)

theorem exists_chartDomain (J : AlmostComplexStructure E Q) (q : Q) : ∃ R, ChartDomain J q R := by
  obtain ⟨R, hR, h1, h2⟩ := exists_frameDomain (chartAt E q).open_target (contDiffOn_chartJ J q)
    (fun y hy v => chartJ_sq J q hy v) ((chartAt E q).map_source (mem_chart_source E q))
  exact ⟨R, hR, h1, h2⟩

lemma ChartDomain.half_sub {J : AlmostComplexStructure E Q} {q : Q} {R : ℝ}
    (h : ChartDomain J q R) :
    closedBall (chartAt E q q) (R / 2) ⊆ ball (chartAt E q q) R :=
  closedBall_subset_ball (by linarith [h.pos])

lemma ChartDomain.mono {J : AlmostComplexStructure E Q} {q : Q} {R R' : ℝ}
    (h : ChartDomain J q R) (h0 : 0 < R') (hR : R' ≤ R) : ChartDomain J q R' :=
  ⟨h0, (ball_subset_ball hR).trans h.sub,
    h.dom.mono (ball_subset_ball hR) isOpen_ball (mem_ball_self h0)⟩

/-- A positive function, homogeneous of degree `2` in the second variable, is comparable with the
square of the norm. -/
lemma exists_sq_compare {K : Set E} (hK : IsCompact K) {S : E → E → ℝ}
    (hS : ContinuousOn (fun p : E × E => S p.1 p.2) (K ×ˢ univ))
    (hpos : ∀ y ∈ K, ∀ a, a ≠ 0 → 0 < S y a) (hh : ∀ y a (c : ℝ), S y (c • a) = c ^ 2 * S y a) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ y ∈ K, ∀ a,
      m * ‖a‖ ≤ Real.sqrt (S y a) ∧ Real.sqrt (S y a) ≤ M * ‖a‖ := by
  have hc : IsCompact (K ×ˢ sphere (0 : E) 1) := hK.prod (isCompact_sphere _ _)
  have h1 : ContinuousOn (fun p : E × E => S p.1 p.2) (K ×ˢ sphere (0 : E) 1) :=
    hS.mono (prod_mono le_rfl (subset_univ _))
  have hp : ∀ p ∈ K ×ˢ sphere (0 : E) 1, 0 < S p.1 p.2 := fun p hp =>
    hpos _ hp.1 _ fun h => by have := hp.2; rw [h] at this; simp at this
  obtain ⟨A, hA0, hA⟩ := exists_bound_on_compact hc h1
  obtain ⟨B, hB0, hB⟩ := exists_bound_on_compact hc (h1.inv₀ fun p h => (hp p h).ne')
  refine ⟨Real.sqrt (1 / (B + 1)), Real.sqrt (A + 1), by positivity, by positivity,
    fun y hy a => ?_⟩
  by_cases ha : a = 0
  · subst ha
    have : S y 0 = 0 := by simpa using hh y 0 0
    simp [this]
  have hn := norm_pos_iff.2 ha
  set b := ‖a‖⁻¹ • a with hb
  have hbs : (y, b) ∈ K ×ˢ sphere (0 : E) 1 := ⟨hy, by
    rw [mem_sphere_zero_iff_norm, hb, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  have e : S y a = ‖a‖ ^ 2 * S y b := by
    rw [← hh, hb, smul_inv_smul₀ hn.ne']
  have h2 := hp _ hbs
  have h3 : S y b ≤ A + 1 := by
    have := hA _ hbs
    rw [Real.norm_of_nonneg h2.le] at this; linarith
  have h4 : 1 / (B + 1) ≤ S y b := by
    have h6 : ‖(S y b)⁻¹‖ ≤ B := hB _ hbs
    rw [norm_inv, Real.norm_of_nonneg h2.le, inv_le_iff_one_le_mul₀ h2] at h6
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e2 : Real.sqrt (S y a) = Real.sqrt (S y b) * ‖a‖ := by
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le, mul_comm]
  rw [e2]
  exact ⟨mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h4) hn.le,
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h3) hn.le⟩

/-! ## 2. Finitely many charts -/

/-- Constants chosen for finitely many indices can be taken to be equal. -/
lemma exists_uniform_const {ι : Type*} (I : Finset ι) {P : ι → ℝ → Prop}
    (hmono : ∀ i C C', C ≤ C' → P i C → P i C') (h : ∀ i ∈ I, ∃ C, P i C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ I, P i C := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert i I hi ih =>
    obtain ⟨C, hC0, hC⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨C', hC'⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨max C C', le_max_of_le_left hC0, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hmono _ _ _ (le_max_right _ _) hC'
    · exact hmono _ _ _ (le_max_left _ _) (hC j hj)

/-- On the closed ball of radius `R / 2` in the chart at `q` the norm `|·|_J`, the norm of `E` and the
norm in the adapted frame are comparable, with the constant `C`. -/
structure NormCompare (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (q : Q)
    (R C : ℝ) : Prop where
  le_sq : ∀ y ∈ closedBall (chartAt E q q) (R / 2), ∀ a, ‖a‖ ≤ C * Real.sqrt (chartSq om J q y a)
  sq_le : ∀ y ∈ closedBall (chartAt E q q) (R / 2), ∀ a, Real.sqrt (chartSq om J q y a) ≤ C * ‖a‖
  le_frame : ∀ y ∈ closedBall (chartAt E q q) (R / 2), ∀ v,
    ‖v‖ ≤ C * Real.sqrt (chartSq om J q y (frame (chartJ J q) (chartAt E q q) y v))
  frame_le : ∀ y ∈ closedBall (chartAt E q q) (R / 2), ∀ v,
    Real.sqrt (chartSq om J q y (frame (chartJ J q) (chartAt E q q) y v)) ≤ C * ‖v‖

lemma NormCompare.mono {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {q : Q}
    {R C C' : ℝ} (h : NormCompare om J q R C) (hC : C ≤ C') : NormCompare om J q R C' where
  le_sq y hy a := (h.le_sq y hy a).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
  sq_le y hy a := (h.sq_le y hy a).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  le_frame y hy a := (h.le_frame y hy a).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
  frame_le y hy a := (h.frame_le y hy a).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

lemma compare_aux {m M n s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (hn : 0 ≤ n)
    (h : m * n ≤ s ∧ s ≤ M * n) : n ≤ max m⁻¹ M * s ∧ s ≤ max m⁻¹ M * n := by
  refine ⟨?_, h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)⟩
  calc n = m⁻¹ * (m * n) := by field_simp
    _ ≤ m⁻¹ * s := mul_le_mul_of_nonneg_left h.1 (inv_nonneg.2 hm.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hs

theorem exists_normCompare {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}
    (ht : IsTame om J) {q : Q} {R : ℝ} (hR : ChartDomain J q R) :
    ∃ C, NormCompare om J q R C := by
  have hKc : IsCompact (closedBall (chartAt E q q) (R / 2)) := isCompact_closedBall _ _
  have hKt : closedBall (chartAt E q q) (R / 2) ⊆ (chartAt E q).target :=
    hR.half_sub.trans hR.sub
  obtain ⟨m, M, hm, -, h⟩ := exists_sq_compare hKc (S := chartSq om J q)
    ((contDiffOn_chartSq om J q).continuousOn.mono (prod_mono hKt le_rfl))
    (fun y hy a ha => ht.chartSq_pos q (hKt hy) ha) fun y a c => chartSq_smul q y a c
  have hΦ : ContinuousOn (fun p : E × E => frame (chartJ J q) (chartAt E q q) p.1 p.2)
      (closedBall (chartAt E q q) (R / 2) ×ˢ univ) :=
    (((contDiffOn_frame hR.dom.smooth (chartAt E q q)).continuousOn.mono
      hR.half_sub).comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd
  have hS : ContinuousOn (fun p : E × E =>
      chartSq om J q p.1 (frame (chartJ J q) (chartAt E q q) p.1 p.2))
      (closedBall (chartAt E q q) (R / 2) ×ˢ univ) :=
    ContinuousOn.comp (g := fun p : E × E => chartSq om J q p.1 p.2)
      (f := fun p : E × E => (p.1, frame (chartJ J q) (chartAt E q q) p.1 p.2))
      (contDiffOn_chartSq om J q).continuousOn (continuousOn_fst.prodMk hΦ)
      fun p hp => ⟨hKt hp.1, mem_univ _⟩
  have hpos : ∀ y ∈ closedBall (chartAt E q q) (R / 2), ∀ a, a ≠ 0 →
      0 < chartSq om J q y (frame (chartJ J q) (chartAt E q q) y a) := by
    intro y hy a ha
    refine ht.chartSq_pos q (hKt hy) fun h0 => ha ?_
    rw [← hR.dom.inverse_frame (hR.half_sub hy) a, h0, map_zero]
  have hhom : ∀ y a (c : ℝ), chartSq om J q y (frame (chartJ J q) (chartAt E q q) y (c • a)) =
      c ^ 2 * chartSq om J q y (frame (chartJ J q) (chartAt E q q) y a) := by
    intro y a c
    rw [map_smul, chartSq_smul]
  obtain ⟨m', M', hm', -, h'⟩ := exists_sq_compare hKc
    (S := fun y a => chartSq om J q y (frame (chartJ J q) (chartAt E q q) y a)) hS hpos hhom
  have h1 := fun y hy a => compare_aux hm (Real.sqrt_nonneg _) (norm_nonneg _) (h y hy a)
  have h2 := fun y hy a => compare_aux hm' (Real.sqrt_nonneg _) (norm_nonneg _) (h' y hy a)
  have h3 : NormCompare om J q R (max (max m⁻¹ M) (max m'⁻¹ M')) :=
    { le_sq := fun y hy a => (h1 y hy a).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      sq_le := fun y hy a => (h1 y hy a).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      le_frame := fun y hy a => (h2 y hy a).1.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
      frame_le := fun y hy a => (h2 y hy a).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) }
  exact ⟨_, h3⟩

/-- Finitely many chart balls of `Q`, adapted to `J`, with uniform constants. -/
structure HolCover (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) where
  /-- The centres. -/
  I : Finset Q
  /-- The radii in the charts. -/
  R : Q → ℝ
  dom : ∀ q ∈ I, ChartDomain J q (R q)
  cover : ∀ x : Q, ∃ q ∈ I, x ∈ (chartAt E q).source ∧
    chartAt E q x ∈ ball (chartAt E q q) (R q / 8)
  /-- The constant of the comparison of the norms. -/
  M : ℝ
  M_pos : 0 < M
  /-- The length for which paths stay in a chart ball. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  ρ_le : ∀ q ∈ I, M * ρ ≤ R q / 8
  cmp : ∀ q ∈ I, NormCompare om J q (R q) M

/-- **Uniform charts on a closed manifold** with a tame almost complex structure, with prescribed
radii in the charts. -/
theorem exists_holCover_of [CompactSpace Q] {om : SymplecticForm E Q}
    {J : AlmostComplexStructure E Q} (ht : IsTame om J) {R : Q → ℝ}
    (hR : ∀ q, ChartDomain J q (R q)) : ∃ Λ : HolCover om J, Λ.R = R := by
  classical
  have hopen : ∀ q : Q, IsOpen ((chartAt E q).source ∩
      chartAt E q ⁻¹' ball (chartAt E q q) (R q / 8)) := fun q =>
    (chartAt E q).isOpen_inter_preimage isOpen_ball
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover _ hopen fun x _ =>
    mem_iUnion.2 ⟨x, mem_chart_source E x, mem_ball_self (by linarith [(hR x).pos])⟩
  have hcov : ∀ x : Q, ∃ q ∈ I, x ∈ (chartAt E q).source ∧
      chartAt E q x ∈ ball (chartAt E q q) (R q / 8) := fun x => by
    have := hI (mem_univ x)
    simp only [mem_iUnion] at this
    obtain ⟨q, hq, h⟩ := this
    exact ⟨q, hq, h⟩
  obtain ⟨M₀, hM0, hM₀⟩ := exists_uniform_const I (P := fun q C => NormCompare om J q (R q) C)
    (fun q C C' hC h => h.mono hC) fun q _ => exists_normCompare ht (hR q)
  obtain ⟨C₃, hC30, hC3⟩ := exists_uniform_const I (P := fun q C => (R q)⁻¹ ≤ C)
    (fun q C C' hC h => h.trans hC) fun q _ => ⟨_, le_rfl⟩
  set M := M₀ + 1 with hM
  have hM0 : 0 < M := by positivity
  have hM1 : ∀ q ∈ I, NormCompare om J q (R q) M := fun q hq => (hM₀ q hq).mono (by linarith)
  exact ⟨{ I := I
           R := R
           dom := fun q _ => hR q
           cover := hcov
           M := M
           M_pos := hM0
           ρ := 1 / (8 * M * (C₃ + 1))
           ρ_pos := by positivity
           ρ_le := fun q hq => by
             have h3 := hC3 q hq
             have h4 := (hR q).pos
             have h5 : 1 ≤ R q * (C₃ + 1) := by
               rw [inv_le_iff_one_le_mul₀ h4] at h3; nlinarith
             rw [show M * (1 / (8 * M * (C₃ + 1))) = 1 / (8 * (C₃ + 1)) by field_simp,
               div_le_iff₀ (by positivity)]
             linarith
           cmp := hM1 }, rfl⟩

/-- **Uniform charts on a closed manifold** with a tame almost complex structure. -/
theorem exists_holCover [CompactSpace Q] {om : SymplecticForm E Q}
    {J : AlmostComplexStructure E Q} (ht : IsTame om J) : Nonempty (HolCover om J) := by
  choose R hR using fun q : Q => exists_chartDomain J q
  obtain ⟨Λ, -⟩ := exists_holCover_of ht hR
  exact ⟨Λ⟩

/-! ## 3. Short paths stay in a chart ball -/

/-- A continuous path which starts in the closed set `P` and which, as long as it stays in the open
set `N ⊇ P`, lies in `P`, stays in `P`. -/
lemma path_stays {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {P N : Set X} (hP : IsClosed P)
    (hN : IsOpen N) (hPN : P ⊆ N) (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 ∈ P)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (∀ τ ∈ Icc 0 t, γ τ ∈ N) → γ t ∈ P) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P := by
  have hA : ¬ (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Nᶜ).Nonempty := by
    intro hne
    have hc : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Nᶜ) :=
      isCompact_Icc.of_isClosed_subset
        (hγ.preimage_isClosed_of_isClosed isClosed_Icc hN.isClosed_compl) inter_subset_left
    obtain ⟨t₀, ht₀, hmin⟩ := hc.exists_isLeast hne
    have h1 : ∀ τ ∈ Icc (0 : ℝ) 1, τ < t₀ → γ τ ∈ N := fun τ hτ hlt => by
      by_contra hcon
      exact absurd (hmin ⟨hτ, hcon⟩) (not_le.2 hlt)
    have hpos : 0 < t₀ := by
      rcases ht₀.1.1.eq_or_lt with h2 | h2
      · exact absurd (hPN h0) (h2 ▸ ht₀.2)
      · exact h2
    have h2 : ∀ᶠ τ in 𝓝[<] t₀, γ τ ∈ P := by
      filter_upwards [Ioo_mem_nhdsLT hpos] with τ hτ
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le.trans ht₀.1.2⟩
      exact h τ hτ' fun σ hσ => h1 σ ⟨hσ.1, hσ.2.trans hτ'.2⟩ (hσ.2.trans_lt hτ.2)
    have h3 : Tendsto γ (𝓝[<] t₀) (𝓝 (γ t₀)) := by
      refine (hγ t₀ ht₀.1).tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsLT hpos] with τ hτ using ⟨hτ.1.le, hτ.2.le.trans ht₀.1.2⟩
    exact ht₀.2 (hPN (hP.mem_of_tendsto h3 h2))
  intro t ht
  refine h t ht fun τ hτ => ?_
  by_contra hcon
  exact hA ⟨τ, ⟨hτ.1, hτ.2.trans ht.2⟩, hcon⟩

namespace HolCover

variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} (Λ : HolCover om J)

/-- The points of `Q` whose image in the chart at `q` lies in the closed ball of radius `R q / 4`. -/
def inner (q : Q) : Set Q :=
  (chartAt E q).source ∩ chartAt E q ⁻¹' closedBall (chartAt E q q) (Λ.R q / 4)

/-- The points of `Q` whose image in the chart at `q` lies in the open ball of radius `R q / 8`. -/
def start (q : Q) : Set Q :=
  (chartAt E q).source ∩ chartAt E q ⁻¹' ball (chartAt E q q) (Λ.R q / 8)

lemma exists_start (x : Q) : ∃ q ∈ Λ.I, x ∈ Λ.start q := Λ.cover x

variable {Λ}

lemma mem_half {q : Q} (hq : q ∈ Λ.I) {x : Q} (hx : x ∈ Λ.inner q) :
    chartAt E q x ∈ closedBall (chartAt E q q) (Λ.R q / 2) :=
  closedBall_subset_closedBall (by linarith [(Λ.dom q hq).pos]) hx.2

lemma isClosed_inner [T2Space Q] {q : Q} (hq : q ∈ Λ.I) : IsClosed (Λ.inner q) := by
  have hsub : closedBall (chartAt E q q) (Λ.R q / 4) ⊆ (chartAt E q).target :=
    (closedBall_subset_ball (by linarith [(Λ.dom q hq).pos])).trans (Λ.dom q hq).sub
  have h1 : Λ.inner q = (chartAt E q).symm '' closedBall (chartAt E q q) (Λ.R q / 4) := by
    rw [(chartAt E q).symm_image_eq_source_inter_preimage hsub, inner]
  rw [h1]
  exact ((isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt E q).continuousOn_symm.mono hsub)).isClosed

lemma start_subset_inner {q : Q} (hq : q ∈ Λ.I) : Λ.start q ⊆ Λ.inner q := fun _ hx =>
  ⟨hx.1, ball_subset_closedBall (ball_subset_ball (by linarith [(Λ.dom q hq).pos]) hx.2)⟩

/-- **A path of length `≤ ρ` stays in a chart ball.**  The path is `t ↦ u(c + t w)`, and the length
is bounded through a function `β` with `|du(w)| ≤ β'`. -/
theorem capture [T2Space Q] {q : Q} (hq : q ∈ Λ.I) {u : ℂ → Q} {O : Set ℂ}
    (hO : IsOpen O) (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u O) {c w : ℂ}
    (hcw : ∀ t ∈ Icc (0 : ℝ) 1, c + t • w ∈ O) (hc : u c ∈ Λ.start q) {β β' : ℝ → ℝ}
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt β (β' t) t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (sqNorm om J (u (c + t • w)) (du E u (c + t • w) w)) ≤ β' t)
    (hρ : β 1 - β 0 ≤ Λ.ρ) :
    ∀ t ∈ Icc (0 : ℝ) 1, u (c + t • w) ∈ Λ.inner q ∧
      ‖chartAt E q (u (c + t • w)) - chartAt E q (u c)‖ ≤ Λ.M * (β t - β 0) := by
  set e := chartAt E q with he
  have hR := (Λ.dom q hq).pos
  set N : Set Q := e.source ∩ e ⁻¹' ball (e q) (Λ.R q / 2) with hN
  have hNo : IsOpen N := e.isOpen_inter_preimage isOpen_ball
  have hPN : Λ.inner q ⊆ N := fun x hx =>
    ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩
  have hβmono : MonotoneOn β (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hβ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hβ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hβ t (interior_subset ht)).deriv]
    exact (Real.sqrt_nonneg _).trans (hd t (interior_subset ht))
  have key : ∀ t ∈ Icc (0 : ℝ) 1, (∀ τ ∈ Icc 0 t, u (c + τ • w) ∈ N) →
      ‖e (u (c + t • w)) - e (u c)‖ ≤ Λ.M * (β t - β 0) := by
    intro t ht htN
    have hsub : ∀ τ ∈ Icc 0 t, τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => ⟨hτ.1, hτ.2.trans ht.2⟩
    have hder : ∀ τ ∈ Icc 0 t, HasDerivAt (fun τ : ℝ => chartRead (E := E) q u (c + τ • w))
        (dchart e (u (c + τ • w)) (du E u (c + τ • w) w)) τ := by
      intro τ hτ
      have hτO := hcw τ (hsub τ hτ)
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (c + τ • w) :=
        (hu.contMDiffAt (hO.mem_nhds hτO)).mdifferentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (chartRead (E := E) q u) (c + τ • w) :=
        (((contMDiffAt_of_mem_maximalAtlas (chartAt_mem q) (htN τ hτ).1).comp (c + τ • w)
          (hu.contMDiffAt (hO.mem_nhds hτO))).contDiffAt).differentiableAt (by simp)
      have h3 : HasDerivAt (fun τ : ℝ => c + τ • w) w τ := by
        simpa using ((hasDerivAt_id τ).smul_const w).const_add c
      have h4 := h2.hasFDerivAt.comp_hasDerivAt τ h3
      rwa [fderiv_chartRead (htN τ hτ).1 h1] at h4
    have hbound : ∀ τ ∈ Icc 0 t, ‖dchart e (u (c + τ • w)) (du E u (c + τ • w) w)‖ ≤
        Λ.M * β' τ := by
      intro τ hτ
      refine ((Λ.cmp q hq).le_sq _ (ball_subset_closedBall (htN τ hτ).2) _).trans
        (mul_le_mul_of_nonneg_left ?_ Λ.M_pos.le)
      rw [← sqNorm_eq_chartSq om J q (htN τ hτ).1]
      exact hd τ (hsub τ hτ)
    have h5 := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun τ : ℝ => chartRead (E := E) q u (c + τ • w) - chartRead (E := E) q u c)
      (B := fun τ => Λ.M * (β τ - β 0)) (B' := fun τ => Λ.M * β' τ) (a := 0) (b := t)
      (fun τ hτ => ((hder τ hτ).sub_const _).continuousAt.continuousWithinAt)
      (fun τ hτ => ((hder τ (Ico_subset_Icc_self hτ)).sub_const _).hasDerivWithinAt)
      (by simp) (fun τ hτ => (((hβ τ (hsub τ hτ)).sub_const _).const_mul
        _).continuousAt.continuousWithinAt)
      (fun τ hτ => (((hβ τ (hsub τ (Ico_subset_Icc_self hτ))).sub_const _).const_mul
        _).hasDerivWithinAt)
      (fun τ hτ => hbound τ (Ico_subset_Icc_self hτ)) (x := t) ⟨ht.1, le_rfl⟩
    exact h5
  have hstay := path_stays (γ := fun t : ℝ => u (c + t • w)) (isClosed_inner hq) hNo hPN
    (hu.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hcw)
    (by simpa using start_subset_inner hq hc) fun t ht htN => by
      refine ⟨(htN t ⟨ht.1, le_rfl⟩).1, ?_⟩
      have h1 := key t ht htN
      have h2 : β t ≤ β 1 := hβmono ht ⟨zero_le_one, le_rfl⟩ ht.2
      have h3 : Λ.M * (β t - β 0) ≤ Λ.R q / 8 :=
        (mul_le_mul_of_nonneg_left (by linarith) Λ.M_pos.le).trans (Λ.ρ_le q hq)
      have h4 : dist (e (u c)) (e q) < Λ.R q / 8 := hc.2
      rw [mem_preimage, mem_closedBall]
      calc _ ≤ dist (e (u (c + t • w))) (e (u c)) + dist (e (u c)) (e q) := dist_triangle _ _ _
        _ ≤ Λ.R q / 8 + Λ.R q / 8 := add_le_add ((dist_eq_norm _ _).le.trans (h1.trans h3)) h4.le
        _ = _ := by ring
  exact fun t ht => ⟨hstay t ht, key t ht fun τ hτ =>
    hPN (hstay τ ⟨hτ.1, hτ.2.trans ht.2⟩)⟩

/-- A disc on which `|du| ≤ a` with `r a ≤ ρ` is mapped into a chart ball. -/
theorem capture_closedBall [T2Space Q] {q : Q} (hq : q ∈ Λ.I) {u : ℂ → Q}
    {O : Set ℂ} (hO : IsOpen O) (hu : IsJHol J u O) {c : ℂ} {r a : ℝ} (hr : 0 ≤ r)
    (hsub : closedBall c r ⊆ O) (hc : u c ∈ Λ.start q)
    (hd : ∀ z ∈ closedBall c r, Real.sqrt (energyDensity om J u z) ≤ a) (hρ : r * a ≤ Λ.ρ) :
    ∀ z ∈ closedBall c r, u z ∈ Λ.inner q ∧
      ‖chartAt E q (u z) - chartAt E q (u c)‖ ≤ Λ.M * (r * a) := by
  intro z hz
  have hzn : ‖z - c‖ ≤ r := by simpa [dist_eq_norm] using hz
  have ha : 0 ≤ a := (Real.sqrt_nonneg _).trans (hd c (mem_closedBall_self hr))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (z - c) ∈ closedBall c r := fun t ht => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzn
  have h := capture hq hO hu.smooth (c := c) (w := z - c) (fun t ht => hsub (hmem t ht)) hc
    (β := fun t => r * a * t) (β' := fun _ => r * a)
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul (r * a))
    (fun t ht => by
      rw [hu.sqNorm_du (hsub (hmem t ht)), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)]
      exact mul_le_mul hzn (hd _ (hmem t ht)) (Real.sqrt_nonneg _) hr) (by simpa using hρ)
    1 ⟨zero_le_one, le_rfl⟩
  simpa using h

end HolCover

/-! ## 4. Local consequences -/

section Local

variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {u : ℂ → Q} {O : Set ℂ}

/-- The energy density is continuous. -/
lemma IsJHol.continuousOn_energyDensity (h : IsJHol J u O) (hO : IsOpen O) :
    ContinuousOn (energyDensity om J u) O := by
  intro z hz
  set e := chartAt E (u z)
  set O' := O ∩ u ⁻¹' e.source with hO'
  have hO'o : IsOpen O' := h.smooth.continuousOn.isOpen_inter_preimage hO e.open_source
  have hz' : z ∈ O' := ⟨hz, mem_chart_source E (u z)⟩
  have hf : IsLocalCurve (chartJ J (u z)) O' (chartRead (E := E) (u z) u) :=
    (h.mono inter_subset_left).isLocalCurve hO'o fun w hw => hw.2
  have h1 : ContinuousOn (fun w => chartSq om J (u z) (chartRead (E := E) (u z) u w)
      (fderiv ℝ (chartRead (E := E) (u z) u) w 1)) O' :=
    ContinuousOn.comp (g := fun p : E × E => chartSq om J (u z) p.1 p.2)
      (f := fun w => (chartRead (E := E) (u z) u w, fderiv ℝ (chartRead (E := E) (u z) u) w 1))
      (contDiffOn_chartSq om J (u z)).continuousOn (hf.smooth.continuousOn.prodMk
      ((hf.smooth.continuousOn_fderiv_of_isOpen hO'o (by simp)).clm_apply continuousOn_const))
      fun w hw => ⟨e.map_source hw.2, mem_univ _⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine (h1.continuousAt (hO'o.mem_nhds hz')).congr ?_
  filter_upwards [hO'o.mem_nhds hz'] with w hw
  exact (h.energyDensity_eq_chartSq hO hw.1 hw.2).symm

/-- On the part of `O` mapped into a chart ball, `u` is a local curve with values in it. -/
lemma HolCover.exists_open_chartRead {Λ : HolCover om J} {q : Q} (hq : q ∈ Λ.I) (hO : IsOpen O)
    (h : IsJHol J u O) {A : Set ℂ} (hA : A ⊆ O) (hin : ∀ z ∈ A, u z ∈ Λ.inner q) :
    ∃ O', IsOpen O' ∧ A ⊆ O' ∧ O' ⊆ O ∧ MapsTo u O' (chartAt E q).source ∧
      IsLocalCurve (chartJ J q) O' (chartRead (E := E) q u) ∧
      MapsTo (chartRead (E := E) q u) O' (closedBall (chartAt E q q) (Λ.R q / 2)) := by
  set e := chartAt E q
  have hR := (Λ.dom q hq).pos
  set O' := O ∩ u ⁻¹' (e.source ∩ e ⁻¹' ball (e q) (Λ.R q / 2)) with hO'
  have hO'o : IsOpen O' :=
    h.smooth.continuousOn.isOpen_inter_preimage hO (e.isOpen_inter_preimage isOpen_ball)
  have h1 : MapsTo u O' e.source := fun z hz => hz.2.1
  have h2 : closedBall (e q) (Λ.R q / 4) ⊆ ball (e q) (Λ.R q / 2) :=
    closedBall_subset_ball (by linarith)
  have h3 : O' ⊆ O := inter_subset_left
  have h4 : A ⊆ O' := fun z hz => ⟨hA hz, (hin z hz).1, h2 (hin z hz).2⟩
  have h5 : MapsTo (chartRead (E := E) q u) O' (closedBall (e q) (Λ.R q / 2)) := fun z hz =>
    ball_subset_closedBall hz.2.2
  exact ⟨O', hO'o, h4, h3, h1, (h.mono h3).isLocalCurve hO'o h1, h5⟩

/-- The size of the derivative in the frame and the energy density. -/
lemma HolCover.frameVec_compare {Λ : HolCover om J} {q : Q} (hq : q ∈ Λ.I) (hO : IsOpen O)
    (h : IsJHol J u O) {z : ℂ} (hz : z ∈ O) (hs : u z ∈ (chartAt E q).source)
    (hm : chartAt E q (u z) ∈ closedBall (chartAt E q q) (Λ.R q / 2)) :
    ‖frameVec (chartJ J q) (chartAt E q q) (chartRead (E := E) q u) z‖ ≤
        Λ.M * Real.sqrt (energyDensity om J u z) ∧
      Real.sqrt (energyDensity om J u z) ≤
        Λ.M * ‖frameVec (chartJ J q) (chartAt E q q) (chartRead (E := E) q u) z‖ := by
  rw [h.energyDensity_eq_chartSq hO hz hs]
  have e1 := (Λ.dom q hq).dom.frame_inverse ((Λ.dom q hq).half_sub hm)
    (fderiv ℝ (chartRead (E := E) q u) z 1)
  have h1 := (Λ.cmp q hq).le_frame _ hm
    (frameVec (chartJ J q) (chartAt E q q) (chartRead (E := E) q u) z)
  have h2 := (Λ.cmp q hq).frame_le _ hm
    (frameVec (chartJ J q) (chartAt E q q) (chartRead (E := E) q u) z)
  have e2 : frame (chartJ J q) (chartAt E q q) (chartAt E q (u z))
      (frameVec (chartJ J q) (chartAt E q q) (chartRead (E := E) q u) z) =
      fderiv ℝ (chartRead (E := E) q u) z 1 := e1
  rw [e2] at h1 h2
  exact ⟨h1, h2⟩

end Local

end GWMemoir.General
