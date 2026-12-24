import GWMemoir.General.DeformationFinite

/-!
# Hölder estimates for `∂̄` on a closed surface

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, p. 15: "The analysis can be based on Hölder or Sobolev spaces."

The norms are the Hölder norms with exponent `1/2` of the readings in the discs of an atlas.

## Main results

* `HolOn S f b`: `|f| ≤ b` and `|f(z) - f(w)| ≤ b |z - w|^{1/2}` on `S`; sums and products.
* `DiscAtlas.HolE`: the Hölder norm of a field of endomorphisms;
  **`DiscAtlas.exists_hol_compare`**: the Hölder norms in the discs of the atlas bound those of the
  readings in every chart, over compact sets.
* **`DiscAtlas.exists_regularity`**: the reading `f` of a vector field `V` and its derivative `Df` are
  bounded in the Hölder norm by `|V|` and the Hölder norm of `∂̄V`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Hölder functions -/

section Hol

variable {W W₁ W₂ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W₁]
  [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]

/-- **The Hölder norm** (exponent `1/2`) of `f` on `S` is at most `b`. -/
def HolOn (S : Set ℂ) (f : ℂ → W) (b : ℝ) : Prop :=
  (∀ z ∈ S, ‖f z‖ ≤ b) ∧ ∀ z ∈ S, ∀ w ∈ S, ‖f z - f w‖ ≤ b * √‖z - w‖

variable {S : Set ℂ} {f g : ℂ → W} {a b : ℝ}

lemma HolOn.mono (h : HolOn S f a) (hab : a ≤ b) : HolOn S f b :=
  ⟨fun z hz => (h.1 z hz).trans hab, fun z hz w hw => (h.2 z hz w hw).trans
    (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))⟩

lemma HolOn.subset {S' : Set ℂ} (h : HolOn S f a) (hS : S' ⊆ S) : HolOn S' f a :=
  ⟨fun z hz => h.1 z (hS hz), fun z hz w hw => h.2 z (hS hz) w (hS hw)⟩

lemma HolOn.congr (h : HolOn S f a) (hfg : ∀ z ∈ S, g z = f z) : HolOn S g a :=
  ⟨fun z hz => by rw [hfg z hz]; exact h.1 z hz,
    fun z hz w hw => by rw [hfg z hz, hfg w hw]; exact h.2 z hz w hw⟩

lemma HolOn.add (hf : HolOn S f a) (hg : HolOn S g b) : HolOn S (fun z => f z + g z) (a + b) :=
  ⟨fun z hz => (norm_add_le _ _).trans (add_le_add (hf.1 z hz) (hg.1 z hz)),
    fun z hz w hw => by
      rw [add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hf.2 z hz w hw) (hg.2 z hz w hw))⟩

lemma HolOn.clm (L : W →L[ℝ] W₁) (hf : HolOn S f a) : HolOn S (fun z => L (f z)) (‖L‖ * a) :=
  ⟨fun z hz => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.1 z hz) (norm_nonneg _)),
    fun z hz w hw => by
      rw [← map_sub, mul_assoc]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.2 z hz w hw) (norm_nonneg _))⟩

lemma HolOn.neg (hf : HolOn S f a) : HolOn S (fun z => -f z) a :=
  ⟨fun z hz => by rw [norm_neg]; exact hf.1 z hz,
    fun z hz w hw => by rw [← neg_sub', norm_neg]; exact hf.2 z hz w hw⟩

lemma HolOn.sub (hf : HolOn S f a) (hg : HolOn S g b) : HolOn S (fun z => f z - g z) (a + b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- **Products** for a bilinear map of norm at most `1`. -/
lemma HolOn.bilin (B : W →L[ℝ] W₁ →L[ℝ] W₂) (hB : ∀ u v, ‖B u v‖ ≤ ‖u‖ * ‖v‖) {g : ℂ → W₁}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : HolOn S f a) (hg : HolOn S g b) :
    HolOn S (fun z => B (f z) (g z)) (2 * (a * b)) := by
  refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
  · have h1 := (hB (f z) (g z)).trans (mul_le_mul (hf.1 z hz) (hg.1 z hz) (norm_nonneg _) ha)
    nlinarith [mul_nonneg ha hb]
  · have e : B (f z) (g z) - B (f w) (g w) = B (f z - f w) (g z) + B (f w) (g z - g w) := by
      rw [map_sub, map_sub, _root_.sub_apply]; abel
    rw [e]
    have hs := Real.sqrt_nonneg ‖z - w‖
    have h1 := (hB (f z - f w) (g z)).trans (mul_le_mul (hf.2 z hz w hw) (hg.1 z hz)
      (norm_nonneg _) (mul_nonneg ha hs))
    have h2 := (hB (f w) (g z - g w)).trans (mul_le_mul (hf.1 w hw) (hg.2 z hz w hw)
      (norm_nonneg _) ha)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring

/-- A Lipschitz function on a set of diameter at most `4` is Hölder continuous. -/
lemma holOn_of_lipschitz (ha : 0 ≤ a) (hS : ∀ z ∈ S, ‖z‖ ≤ 2) (h1 : ∀ z ∈ S, ‖f z‖ ≤ a)
    (h2 : ∀ z ∈ S, ∀ w ∈ S, ‖f z - f w‖ ≤ a * ‖z - w‖) : HolOn S f (2 * a) := by
  refine ⟨fun z hz => (h1 z hz).trans (by linarith), fun z hz w hw => (h2 z hz w hw).trans ?_⟩
  have h3 : ‖z - w‖ ≤ 4 := (norm_sub_le _ _).trans (by linarith [hS z hz, hS w hw])
  have h4 : √‖z - w‖ ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h3
  have h5 := Real.mul_self_sqrt (norm_nonneg (z - w))
  have h6 := Real.sqrt_nonneg ‖z - w‖
  calc a * ‖z - w‖ = a * (√‖z - w‖ * √‖z - w‖) := by rw [h5]
    _ ≤ a * (2 * √‖z - w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 h6) ha
    _ = 2 * a * √‖z - w‖ := by ring

/-- A smooth function is Hölder continuous on the disc of radius `r ≤ 2`. -/
lemma exists_holOn_of_contDiffOn {O : Set ℂ} (hO : IsOpen O) {r : ℝ} (hr : r ≤ 2)
    (hS : closedBall 0 r ⊆ O) (hf : ContDiffOn ℝ ∞ f O) :
    ∃ b, 0 ≤ b ∧ HolOn (closedBall 0 r) f b := by
  have hK : IsCompact (closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
  obtain ⟨b₁, h1⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hS)
  obtain ⟨b₂, h2⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hO (by simp)).mono hS)
  refine ⟨2 * (|b₁| + |b₂|), by positivity, holOn_of_lipschitz (by positivity)
    (fun z hz => (mem_closedBall_zero_iff.1 hz).trans hr) (fun z hz => (h1 z hz).trans ?_)
    fun z hz w hw => ?_⟩
  · linarith [le_abs_self b₁, abs_nonneg b₂]
  · refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x hx =>
      (hf.contDiffAt (hO.mem_nhds (hS hx))).differentiableAt (by simp)) (fun x hx => (h2 x hx).trans ?_)
      (convex_closedBall 0 r) hw hz
    linarith [le_abs_self b₂, abs_nonneg b₁]

/-- **From local to global Hölder bounds** on a compact set, uniformly for a class of functions. -/
lemma exists_holOn_of_local {K : Set ℂ} (hK : IsCompact K) (𝒞 : (ℂ → W) → ℝ → Prop)
    (h0 : ∀ f b, 𝒞 f b → 0 ≤ b)
    (hsup : ∃ C, 0 ≤ C ∧ ∀ f b, 𝒞 f b → ∀ z ∈ K, ‖f z‖ ≤ C * b)
    (hloc : ∀ z₀ ∈ K, ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ f b, 𝒞 f b → ∀ z ∈ ball z₀ r, ∀ w ∈ ball z₀ r,
      ‖f z - f w‖ ≤ C * b * √‖z - w‖) :
    ∃ C, 0 ≤ C ∧ ∀ f b, 𝒞 f b → HolOn K f (C * b) := by
  classical
  obtain ⟨C₀, hC₀, hs⟩ := hsup
  choose! r hr c hc0 hc using hloc
  obtain ⟨t, htK, ht⟩ := hK.elim_finite_subcover_image (b := K) (c := fun z => ball z (r z))
    (fun z _ => isOpen_ball) (fun z hz => mem_biUnion hz (mem_ball_self (hr z hz)))
  obtain ⟨htf, ht⟩ := ht
  obtain ⟨δ, hδ, hδb⟩ := lebesgue_number_lemma_of_metric (ι := t) hK
    (c := fun z => ball z.1 (r z.1)) (fun z => isOpen_ball)
    (fun z hz => by
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hzy⟩)
  have := htf.fintype
  have hsum0 : 0 ≤ ∑ z : t, c z.1 := Finset.sum_nonneg fun z _ => hc0 _ (htK z.2)
  have hδs : 0 < √δ := Real.sqrt_pos.2 hδ
  refine ⟨C₀ + ∑ z : t, c z.1 + 2 * C₀ / √δ, by positivity, fun f b hf => ?_⟩
  have hb := h0 f b hf
  have hq : 0 ≤ 2 * C₀ / √δ := by positivity
  refine ⟨fun z hz => (hs f b hf z hz).trans (mul_le_mul_of_nonneg_right (by linarith) hb),
    fun z hz w hw => ?_⟩
  have hsq := Real.sqrt_nonneg ‖z - w‖
  by_cases hzw : ‖z - w‖ < δ
  · obtain ⟨y, hy⟩ := hδb z hz
    have h1 := hc y.1 (htK y.2) f b hf z (hy (mem_ball_self hδ)) w
      (hy (by rw [mem_ball, dist_comm, dist_eq_norm]; exact hzw))
    have h2 : c y.1 ≤ ∑ z : t, c z.1 :=
      Finset.single_le_sum (f := fun z : t => c z.1) (fun z _ => hc0 _ (htK z.2)) (Finset.mem_univ y)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hb) hsq)
  · have h1 : ‖f z - f w‖ ≤ 2 * C₀ * b := (norm_sub_le _ _).trans (by
      linarith [hs f b hf z hz, hs f b hf w hw])
    have h2 : 1 ≤ √‖z - w‖ / √δ := (one_le_div hδs).2 (Real.sqrt_le_sqrt (not_lt.1 hzw))
    calc ‖f z - f w‖ ≤ 2 * C₀ * b * 1 := by rw [mul_one]; exact h1
      _ ≤ 2 * C₀ * b * (√‖z - w‖ / √δ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * C₀ / √δ * b * √‖z - w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hb) hsq

/-- The local estimate for a change of the chart. -/
lemma exists_local_change {Λ : ℂ → W →L[ℝ] W₁} {τ : ℂ → ℂ} {z₀ : ℂ} (hΛ : ContDiffAt ℝ 1 Λ z₀)
    (hτ : ContDiffAt ℝ 1 τ z₀) (hτ1 : ∀ᶠ z in 𝓝 z₀, ‖τ z‖ ≤ 1) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (h : ℂ → W) (b : ℝ), HolOn (closedBall 0 1) h b →
      ∀ z ∈ ball z₀ r, ∀ w ∈ ball z₀ r,
        ‖Λ z (h (τ z)) - Λ w (h (τ w))‖ ≤ C * b * √‖z - w‖ := by
  obtain ⟨L₁, t₁, ht₁, hL₁⟩ := hΛ.exists_lipschitzOnWith
  obtain ⟨L₂, t₂, ht₂, hL₂⟩ := hτ.exists_lipschitzOnWith
  have hb : ∀ᶠ z in 𝓝 z₀, ‖Λ z‖ < ‖Λ z₀‖ + 1 :=
    hΛ.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hτ1.and hb).and ((Filter.eventually_mem_set.2 ht₁).and (Filter.eventually_mem_set.2 ht₂)))
  refine ⟨min r (1 / 2), by positivity, (‖Λ z₀‖ + 1) * √L₂ + L₁, by positivity,
    fun h b hh z hz w hw => ?_⟩
  have hz' := hrb z (ball_subset_ball (min_le_left _ _) hz)
  have hw' := hrb w (ball_subset_ball (min_le_left _ _) hw)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hh.1 0 (by simp))
  have hzw : ‖z - w‖ ≤ 1 := by
    have h1 := mem_ball.1 (ball_subset_ball (min_le_right _ _) hz)
    have h2 := mem_ball.1 (ball_subset_ball (min_le_right _ _) hw)
    rw [← dist_eq_norm]
    linarith [dist_triangle_right z w z₀]
  have hsq := Real.sqrt_nonneg ‖z - w‖
  have hle : ‖z - w‖ ≤ √‖z - w‖ := by
    have h5 := Real.mul_self_sqrt (norm_nonneg (z - w))
    have h6 : √‖z - w‖ ≤ 1 := Real.sqrt_le_one.2 hzw
    nlinarith
  have hτz := mem_closedBall_zero_iff.2 hz'.1.1
  have hτw := mem_closedBall_zero_iff.2 hw'.1.1
  have e : Λ z (h (τ z)) - Λ w (h (τ w)) = Λ z (h (τ z) - h (τ w)) + (Λ z - Λ w) (h (τ w)) := by
    rw [map_sub, _root_.sub_apply]; abel
  have h1 : ‖h (τ z) - h (τ w)‖ ≤ b * (√L₂ * √‖z - w‖) := by
    refine (hh.2 _ hτz _ hτw).trans (mul_le_mul_of_nonneg_left ?_ hb0)
    rw [← Real.sqrt_mul L₂.coe_nonneg]
    refine Real.sqrt_le_sqrt ?_
    have := hL₂.dist_le_mul z hz'.2.2 w hw'.2.2
    rwa [dist_eq_norm, dist_eq_norm] at this
  have h2 : ‖Λ z - Λ w‖ ≤ L₁ * √‖z - w‖ := by
    have := hL₁.dist_le_mul z hz'.2.1 w hw'.2.1
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hle L₁.2)
  rw [e]
  calc _ ≤ (‖Λ z₀‖ + 1) * (b * (√L₂ * √‖z - w‖)) + L₁ * √‖z - w‖ * b :=
        (norm_add_le _ _).trans (add_le_add
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hz'.1.2.le h1 (norm_nonneg _)
            (by positivity)))
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h2 (hh.1 _ hτw) (norm_nonneg _)
            (mul_nonneg L₁.2 hsq))))
    _ = _ := by ring

/-- A function which is Hölder continuous on the disc of radius `2` and vanishes for `|z| ≥ 2` is Hölder
continuous. -/
lemma HolOn.extend (h : HolOn (closedBall 0 2) f b) (h0 : ∀ z, 2 ≤ ‖z‖ → f z = 0) :
    HolOn univ f b := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (h.1 0 (by simp))
  have key : ∀ z w, ‖z‖ ≤ 2 → 2 < ‖w‖ → ‖f z - f w‖ ≤ b * √‖z - w‖ := fun z w hz hw => by
    have hc : ContinuousOn (fun t : ℝ => ‖z + t • (w - z)‖) (Icc 0 1) := by fun_prop
    obtain ⟨t, ht, ht2⟩ := intermediate_value_Icc zero_le_one hc
      (show (2 : ℝ) ∈ Icc _ _ by simpa using ⟨hz, hw.le⟩)
    have ht2 : ‖z + t • (w - z)‖ = 2 := ht2
    rw [h0 w hw.le, ← h0 _ ht2.ge]
    refine (h.2 z (mem_closedBall_zero_iff.2 hz) _ (mem_closedBall_zero_iff.2 ht2.le)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hb0)
    rw [show z - (z + t • (w - z)) = t • (z - w) by simp only [smul_sub]; ring, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine ⟨fun z _ => ?_, fun z _ w _ => ?_⟩
  · by_cases hz : ‖z‖ ≤ 2
    · exact h.1 z (mem_closedBall_zero_iff.2 hz)
    · rw [h0 z (not_le.1 hz).le, norm_zero]; exact hb0
  · by_cases hz : ‖z‖ ≤ 2 <;> by_cases hw : ‖w‖ ≤ 2
    · exact h.2 z (mem_closedBall_zero_iff.2 hz) w (mem_closedBall_zero_iff.2 hw)
    · exact key z w hz (not_le.1 hw)
    · rw [norm_sub_rev, norm_sub_rev z w]; exact key w z hw (not_le.1 hz)
    · rw [h0 z (not_le.1 hz).le, h0 w (not_le.1 hw).le, sub_zero, norm_zero]
      exact mul_nonneg hb0 (Real.sqrt_nonneg _)

end Hol

/-! ## 2. The Hölder norm of fields, and the comparison of charts -/

variable {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S}

namespace DiscAtlas

variable {Z : Set X.S} (𝒜 : DiscAtlas k Z)

/-- The Hölder norm of a vector field in the discs of the atlas. -/
def HolV (V : X.S → E2) (b : ℝ) : Prop := ∀ i, HolOn (closedBall 0 1) (readV (𝒜.ψ i) V) b

/-- **The Hölder norm of a field of endomorphisms** in the discs of the atlas. -/
def HolE (A : X.S → E2 →L[ℝ] E2) (b : ℝ) : Prop :=
  ∀ i, HolOn (closedBall 0 1) (readE (𝒜.ψ i) A) b

lemma HolE.bddE {𝒜 : DiscAtlas k Z} {A : X.S → E2 →L[ℝ] E2} {b : ℝ} (h : 𝒜.HolE A b) :
    𝒜.BddE A b := fun i z hz => (h i).1 z (mem_closedBall_zero_iff.2 hz)

lemma HolV.bddV {𝒜 : DiscAtlas k Z} {V : X.S → E2} {b : ℝ} (h : 𝒜.HolV V b) :
    𝒜.BddV V b := fun i z hz => (h i).1 z (mem_closedBall_zero_iff.2 hz)

/-- Every smooth field has a finite Hölder norm. -/
lemma exists_holE {A : X.S → E2 →L[ℝ] E2} (hA : SmoothField A) : ∃ b, 0 ≤ b ∧ 𝒜.HolE A b := by
  choose b hb0 hb using fun i => exists_holOn_of_contDiffOn (𝒜.ψ i).open_target one_le_two
    ((closedBall_subset_closedBall one_le_two).trans (𝒜.target i)) (hA.contDiffOn (𝒜.smooth i))
  exact ⟨∑ i, b i, Finset.sum_nonneg fun i _ => hb0 i, fun i => (hb i).mono
    (Finset.single_le_sum (fun i _ => hb0 i) (Finset.mem_univ i))⟩

/-- **The comparison of the Hölder norms** in different charts. -/
theorem exists_hol_compare [Nonempty X.S] {φ : OpenPartialHomeomorph X.S ℂ} (hφ : SmoothChart φ)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ φ.target) : ∃ C, 0 ≤ C ∧
      (∀ V b, 𝒜.HolV V b → HolOn K (readV φ V) (C * b)) ∧
      ∀ A b, 𝒜.HolE A b → HolOn K (readE φ A) (C * b) := by
  obtain ⟨i₀, -, -⟩ := 𝒜.cover (Classical.arbitrary X.S)
  obtain ⟨C, hC, hV, hE⟩ := 𝒜.exists_bound hφ hK hKt
  have hdata : ∀ z₀ ∈ K, ∃ i, φ.symm z₀ ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i (φ.symm z₀)‖ < 1 ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ φ.target ∧ φ.symm z ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i (φ.symm z)‖ ≤ 1 := by
    intro z₀ hz₀
    obtain ⟨i, hi, hx⟩ := 𝒜.cover (φ.symm z₀)
    refine ⟨i, hi, hx, ?_⟩
    have h1 : ∀ᶠ x in 𝓝 (φ.symm z₀), x ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i x‖ ≤ 1 := by
      filter_upwards [(𝒜.ψ i).open_source.mem_nhds hi,
        ((𝒜.ψ i).continuousAt hi).norm.eventually (gt_mem_nhds hx)] with x a b using ⟨a, b.le⟩
    have h2 := SmoothChart.eventually_symm (φ := φ) (φ.map_target (hKt hz₀)) h1
    rwa [φ.right_inv (hKt hz₀)] at h2
  have hreg : ∀ i, ∀ z₀ ∈ K, φ.symm z₀ ∈ (𝒜.ψ i).source →
      ContDiffAt ℝ ∞ (fun z => 𝒜.ψ i (φ.symm z)) z₀ ∧
      ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun w => φ ((𝒜.ψ i).symm w)) (𝒜.ψ i (φ.symm z))) z₀ := by
    intro i z₀ hz₀ hi
    have hs := φ.map_target (hKt hz₀)
    have h1 := hφ.contDiffAt_change (𝒜.smooth i) hs hi
    rw [φ.right_inv (hKt hz₀)] at h1
    have h2 := ((𝒜.smooth i).contDiffAt_change hφ hi hs).fderiv_right (m := ∞) (by simp)
    exact ⟨h1, ContDiffAt.fun_comp (g := fderiv ℝ (fun w => φ ((𝒜.ψ i).symm w))) z₀ h2 h1⟩
  obtain ⟨C₁, hC₁, h1⟩ := exists_holOn_of_local hK
    (fun f b => ∃ V, 𝒜.HolV V b ∧ ∀ z ∈ φ.target, f z = readV φ V z)
    (fun f b ⟨V, hV, _⟩ => (norm_nonneg _).trans ((hV i₀).1 0 (by simp)))
    ⟨C, hC, fun f b ⟨V, hVb, hf⟩ z hz => by rw [hf z (hKt hz)]; exact hV V b hVb.bddV z hz⟩ (by
      intro z₀ hz₀
      obtain ⟨i, hi, hx, hev⟩ := hdata z₀ hz₀
      obtain ⟨hτ, hΛ⟩ := hreg i z₀ hz₀ hi
      obtain ⟨r, hr, c, hc, hest⟩ := exists_local_change (hΛ.of_le (by simp)) (hτ.of_le (by simp))
        (hev.mono fun z hz => hz.2.2)
      obtain ⟨r', hr', hrb⟩ := Metric.eventually_nhds_iff_ball.1 hev
      refine ⟨min r r', lt_min hr hr', c, hc, fun f b ⟨V, hVb, hf⟩ z hz w hw => ?_⟩
      have key : ∀ z ∈ ball z₀ (min r r'), f z =
          fderiv ℝ (fun w => φ ((𝒜.ψ i).symm w)) (𝒜.ψ i (φ.symm z))
            (readV (𝒜.ψ i) V (𝒜.ψ i (φ.symm z))) := fun z hz => by
        obtain ⟨a1, a2, -⟩ := hrb z (ball_subset_ball (min_le_right _ _) hz)
        rw [hf z a1, ← readV_change (𝒜.smooth i) hφ V a2 (φ.map_target a1), φ.right_inv a1]
      rw [key z hz, key w hw]
      exact hest _ b (hVb i) z (ball_subset_ball (min_le_left _ _) hz) w
        (ball_subset_ball (min_le_left _ _) hw))
  obtain ⟨C₂, hC₂, h2⟩ := exists_holOn_of_local hK
    (fun f b => ∃ A, 𝒜.HolE A b ∧ ∀ z ∈ φ.target, f z = readE φ A z)
    (fun f b ⟨V, hV, _⟩ => (norm_nonneg _).trans ((hV i₀).1 0 (by simp)))
    ⟨C, hC, fun f b ⟨V, hVb, hf⟩ z hz => by rw [hf z (hKt hz)]; exact hE V b hVb.bddE z hz⟩ (by
      intro z₀ hz₀
      obtain ⟨i, hi, hx, hev⟩ := hdata z₀ hz₀
      obtain ⟨hτ, hΛ⟩ := hreg i z₀ hz₀ hi
      let 𝓑 := ContinuousLinearMap.compL ℝ ℂ ℂ ℂ
      have hΛ' : ContDiffAt ℝ ∞ (fun z => (𝓑 (fderiv ℝ (fun w => φ ((𝒜.ψ i).symm w))
          (𝒜.ψ i (φ.symm z)))).comp (𝓑.flip (fderiv ℝ (fun z => 𝒜.ψ i (φ.symm z)) z))) z₀ :=
        (𝓑.contDiff.contDiffAt.comp z₀ hΛ).clm_comp
          (𝓑.flip.contDiff.contDiffAt.comp z₀ (hτ.fderiv_right (m := ∞) (by simp)))
      obtain ⟨r, hr, c, hc, hest⟩ := exists_local_change (hΛ'.of_le (by simp)) (hτ.of_le (by simp))
        (hev.mono fun z hz => hz.2.2)
      obtain ⟨r', hr', hrb⟩ := Metric.eventually_nhds_iff_ball.1 hev
      refine ⟨min r r', lt_min hr hr', c, hc, fun f b ⟨V, hVb, hf⟩ z hz w hw => ?_⟩
      have key : ∀ z ∈ ball z₀ (min r r'), f z =
          ((𝓑 (fderiv ℝ (fun w => φ ((𝒜.ψ i).symm w)) (𝒜.ψ i (φ.symm z)))).comp
            (𝓑.flip (fderiv ℝ (fun z => 𝒜.ψ i (φ.symm z)) z)))
            (readE (𝒜.ψ i) V (𝒜.ψ i (φ.symm z))) := fun z hz => by
        obtain ⟨a1, a2, -⟩ := hrb z (ball_subset_ball (min_le_right _ _) hz)
        have h3 := readE_change (𝒜.smooth i) hφ V a2 (φ.map_target a1)
        rw [φ.right_inv a1] at h3
        rw [hf z a1, h3]; rfl
      rw [key z hz, key w hw]
      exact hest _ b (hVb i) z (ball_subset_ball (min_le_left _ _) hz) w
        (ball_subset_ball (min_le_left _ _) hw))
  refine ⟨C₁ + C₂, by positivity, fun V b hV => ?_, fun A b hA => ?_⟩
  · have hb : 0 ≤ b := (norm_nonneg _).trans ((hV i₀).1 0 (by simp))
    exact (h1 _ b ⟨V, hV, fun _ _ => rfl⟩).mono (mul_le_mul_of_nonneg_right (by linarith) hb)
  · have hb : 0 ≤ b := (norm_nonneg _).trans ((hA i₀).1 0 (by simp))
    exact (h2 _ b ⟨A, hA, fun _ _ => rfl⟩).mono (mul_le_mul_of_nonneg_right (by linarith) hb)

/-! ## 3. Regularity -/

/-- **The Hölder estimate**: `V`, read in the discs of the atlas, and its derivative are bounded in the
Hölder norm by the uniform norm of `V` and the Hölder norm of `∂̄V`. -/
theorem exists_regularity [Nonempty X.S] : ∃ C, 0 ≤ C ∧ ∀ (V : X.S → E2) (A : Omega01 k) (b : ℝ),
    SmoothVectorField V → IsDbar k V A.val → 𝒜.BddV V b → 𝒜.HolE A.val b → ∀ i,
      HolOn (closedBall 0 1) (readV (𝒜.ψ i) V) (C * b) ∧
        HolOn (closedBall 0 1) (fderiv ℝ (readV (𝒜.ψ i) V)) (C * b) := by
  obtain ⟨C₀, hC₀, h0⟩ := 𝒜.exists_local_bound
  choose c hc0 hcV hcE using fun i => 𝒜.exists_hol_compare (𝒜.smooth i)
    (isCompact_closedBall (0 : ℂ) 2) (𝒜.target i)
  obtain ⟨b₁, hb₁, hβ⟩ := exists_holOn_of_contDiffOn (f := fun z => (discBump z : ℂ)) isOpen_univ
    (le_refl 2) (subset_univ _) contDiff_ofReal_bump.contDiffOn
  obtain ⟨b₂, hb₂, hβ'⟩ := exists_holOn_of_contDiffOn (f := bumpBar) isOpen_univ (le_refl 2)
    (subset_univ _) contDiff_bumpBar.contDiffOn
  obtain ⟨C₂, hC₂, hT⟩ := exists_fderiv_cauchyT_holder
  let C' : 𝒜.ι → ℝ := fun i => 2 * (b₁ * c i) + 2 * (b₂ * (c i * C₀))
  have hC' : ∀ i, 0 ≤ C' i := fun i => by have := hc0 i; positivity
  refine ⟨C₀ + ∑ i, C₂ * C' i, add_nonneg hC₀ (Finset.sum_nonneg fun i _ =>
    mul_nonneg hC₂.le (hC' i)), fun V A b hV hA hb hAb i => ?_⟩
  have hbb : 0 ≤ b := (norm_nonneg _).trans (hb i 0 (by simp))
  have h1 := h0 V A b hV hA hb hAb.bddE
  have hD : ∀ z ∈ closedBall (0 : ℂ) 1, ‖z‖ ≤ 1 := fun z hz => mem_closedBall_zero_iff.1 hz
  have hVh : 𝒜.HolV V (C₀ * b) := fun i => by
    have h2 : HolOn (closedBall 0 1) (𝒜.cutV V i) (C₀ * b) :=
      ⟨fun z _ => (h1 i).1 z, fun z _ w _ => (h1 i).2 z w⟩
    exact h2.congr fun z hz => (cutDisc_eq _ (by linarith [hD z hz])).symm
  have hsum : C₂ * C' i ≤ ∑ i, C₂ * C' i :=
    Finset.single_le_sum (f := fun i => C₂ * C' i) (fun i _ => mul_nonneg hC₂.le (hC' i))
      (Finset.mem_univ i)
  have hs0 : 0 ≤ C₂ * C' i := mul_nonneg hC₂.le (hC' i)
  refine ⟨(hVh i).mono (mul_le_mul_of_nonneg_right (by linarith) hbb), ?_⟩
  -- the right-hand side of the equation for the cut-off reading
  have hs2 : HolOn (closedBall 0 2) (coeff (𝒜.ψ i) A.val) (c i * b) := by
    have h2 := hcE i A.val b hAb
    refine ⟨fun z hz => (norm_coeff_le _ _ _).trans (h2.1 z hz), fun z hz w hw => ?_⟩
    have h3 := (readE (𝒜.ψ i) A.val z - readE (𝒜.ψ i) A.val w).le_opNorm 1
    rw [norm_one, mul_one] at h3
    exact h3.trans (h2.2 z hz w hw)
  have hf2 : HolOn (closedBall 0 2) (readV (𝒜.ψ i) V) (c i * (C₀ * b)) := hcV i V _ hVh
  have hmul : ∀ u v : ℂ, ‖ContinuousLinearMap.mul ℝ ℂ u v‖ ≤ ‖u‖ * ‖v‖ := fun u v => norm_mul_le u v
  have hg : HolOn (closedBall 0 2) (dbar nodeKS_J (𝒜.cutV V i)) (C' i * b) := by
    have h2 := (hβ.bilin (ContinuousLinearMap.mul ℝ ℂ) hmul hb₁ (mul_nonneg (hc0 i) hbb) hs2).add
      (hβ'.bilin (ContinuousLinearMap.mul ℝ ℂ) hmul hb₂
        (mul_nonneg (hc0 i) (mul_nonneg hC₀ hbb)) hf2)
    refine (h2.congr fun z hz => ?_).mono (le_of_eq (by simp only [C']; ring))
    rw [𝒜.dbar_cutV hV hA, cutDisc, real_smul]; rfl
  have hg0 : ∀ z, 2 ≤ ‖z‖ → dbar nodeKS_J (𝒜.cutV V i) z = 0 := fun z hz => by
    rw [𝒜.dbar_cutV hV hA, cutDisc_eq_zero _ hz]
    have : bumpBar z = 0 := by
      have h1 : closure ((closedBall (0 : ℂ) 2)ᶜ) ⊆ bumpBar ⁻¹' {0} :=
        closure_minimal (fun w hw => bumpBar_eq_zero'
          (not_le.1 fun h => hw (mem_closedBall_zero_iff.2 h)))
          (isClosed_singleton.preimage contDiff_bumpBar.continuous)
      rw [closure_compl, interior_closedBall _ (by norm_num)] at h1
      exact h1 fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 hz)
    rw [this, zero_mul, add_zero]
  have hu := 𝒜.contDiff_cutV hV i
  have hge := hg.extend hg0
  obtain ⟨h4, h5⟩ := hT _ (nodeKS_contDiff_dbar hu) (fun z hz => hg0 z hz.le) (C' i * b)
    (fun z => hge.1 z (mem_univ z)) (fun z w => hge.2 z (mem_univ z) w (mem_univ w))
  rw [cauchyT_dbar hu fun z hz => cutDisc_eq_zero _ hz.le] at h4 h5
  have h6 : HolOn (closedBall 0 1) (fderiv ℝ (𝒜.cutV V i)) (C₂ * (C' i * b)) :=
    ⟨fun z _ => h4 z, fun z _ w _ => h5 z w⟩
  refine (h6.congr fun z hz => ?_).mono (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hbb)
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖z‖ < 3 / 2 by linarith [hD z hz]))] with w hw
  exact (cutDisc_eq _ (le_of_lt hw)).symm

end DiscAtlas

end GWMemoir.General
