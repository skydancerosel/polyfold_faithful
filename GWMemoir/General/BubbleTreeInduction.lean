import GWMemoir.General.BubbleTreeStep

/-!
# Attaching spheres until no energy is lost

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  A state of a bubble tree (`BubbleState`) has finitely many points `A`
where energy is lost.  At a point `x ∈ A` a sphere is attached; the weight
`∑_{p ∈ A} (2 ⌊M_p / ε⌋ - [p is not special])` becomes smaller.

* `SphereData.comp`, `SphereData.congr`: subsequences, and maps which agree on the unit disc.
* `exists_sphere_radius`: the radii of the discs on the sphere.
* `treeWeight`, **`StepData.weight_lt`**: the weight drops.
* **`BubbleState.exists_step`**, `BubbleState.exists_step_special`, `BubbleState.exists_step_ordinary`.
* **`BubbleState.exists_final`**: after finitely many steps and for a subsequence, `A = ∅`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ}

/-! ## 1. Subsequences and changes of the maps -/

lemma SmoothLocConv.congr_seq {u u' : ℕ → ℂ → Q} {v : ℂ → Q} {O : Set ℂ} (h : SmoothLocConv E u v O)
    (he : ∀ z ∈ O, ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, EqOn (u k) (u' k) (ball z r)) :
    SmoothLocConv E u' v O := by
  intro z hz
  obtain ⟨q, r, hr, h1, h2, h3, h4⟩ := h z hz
  obtain ⟨r', hr', h5⟩ := he z hz
  have l1 : ball z (min r r') ⊆ ball z r := ball_subset_ball (min_le_left _ _)
  have l2 : ball z (min r r') ⊆ ball z r' := ball_subset_ball (min_le_right _ _)
  refine ⟨q, min r r', lt_min hr hr', l1.trans h1, h2.mono_left l1, ?_, fun n => ?_⟩
  · filter_upwards [h3, h5] with k a b y hy
    rw [← b (l2 hy)]; exact a (l1 hy)
  · refine ((h4 n).mono l1).congr ?_
    filter_upwards [h5] with k hk y hy
    have h6 : chartRead (E := E) q (u k) =ᶠ[𝓝 y] chartRead (E := E) q (u' k) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with t ht
      simp only [chartRead, hk (l2 ht)]
    exact (h6.iteratedFDeriv ℝ n).eq_of_nhds

section Data

variable {ε : ℝ} {u : ℕ → ℂ → Q} {a : ℕ → ℝ} {M : ℝ≥0∞} {r : ℕ → ℝ} {w : ℂ → Q} {q : Q}
  {F : Finset ℂ} {μ : ℂ → ℝ≥0∞} {M' : ℝ≥0∞}

lemma SphereData.comp (R : SphereData om J ε u a M r w q F μ M') {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    SphereData om J ε (fun n => u (φ n)) (fun n => a (φ n)) M (fun n => r (φ n)) w q F μ M' where
  pos _ := R.pos _
  r0 := R.r0.comp hφ
  ar0 := R.ar0.comp hφ
  norm_le := R.norm_le
  hol := R.hol
  fin := R.fin
  conv := R.conv.comp_index hφ
  mass p hp := ⟨(R.mass p hp).1, (R.mass p hp).2.comp hφ⟩
  mass_zero := R.mass_zero.comp hφ
  mass_zero' := R.mass_zero'
  neck := R.neck.comp hφ
  infinity := R.infinity
  sum_le := R.sum_le

lemma rescaled_congr {u' : ℕ → ℂ → Q} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (he : ∀ n z, ‖z‖ < 1 → u n z = u' n z) (B : ℝ) :
    ∀ᶠ n in atTop, EqOn (fun z => u n (0 + (r n : ℂ) * z)) (fun z => u' n (0 + (r n : ℂ) * z)) (ball 0 B) := by
  have h1 : Tendsto (fun n => r n * |B|) atTop (𝓝 0) := by simpa using hr0.mul_const |B|
  filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with n hn z hz
  refine he _ _ ?_
  rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n)]
  exact (mul_le_mul_of_nonneg_left ((mem_ball_zero_iff.1 hz).le.trans (le_abs_self B)) (hr n).le).trans_lt hn

lemma rescaled_congr_conv {u' : ℕ → ℂ → Q} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (he : ∀ n z, ‖z‖ < 1 → u n z = u' n z) {O : Set ℂ}
    (h : SmoothLocConv E (fun n z => u n (0 + (r n : ℂ) * z)) w O) :
    SmoothLocConv E (fun n z => u' n (0 + (r n : ℂ) * z)) w O :=
  h.congr_seq fun z _ => ⟨1, one_pos, (rescaled_congr hr hr0 he (‖z‖ + 1)).mono fun n hn =>
    hn.mono fun y hy => by
      have := norm_sub_norm_le y z
      have h2 := mem_ball_iff_norm.1 hy
      exact mem_ball_zero_iff.2 (by linarith)⟩

lemma SphereData.congr {u' : ℕ → ℂ → Q} (R : SphereData om J ε u a M r w q F μ M')
    (ha : ∀ n, 0 ≤ a n) (he : ∀ n z, ‖z‖ < 1 → u n z = u' n z) :
    SphereData om J ε u' a M r w q F μ M' where
  pos := R.pos
  r0 := R.r0
  ar0 := R.ar0
  norm_le := R.norm_le
  hol := R.hol
  fin := R.fin
  conv := rescaled_congr_conv R.pos R.r0 he R.conv
  mass p hp := by
    refine ⟨(R.mass p hp).1, (R.mass p hp).2.congr_small (ρ₀ := 1)
      (fun _ _ _ h => energy_mono _ (ball_subset_ball h))
      (fun _ _ _ h => energy_mono _ (ball_subset_ball h)) one_pos fun ρ hρ hρ1 => ?_⟩
    filter_upwards [rescaled_congr R.pos R.r0 he (‖p‖ + 1)] with n hn
    refine energy_congr isOpen_ball fun z hz => hn ?_
    have h1 := norm_sub_norm_le z p
    have h2 := mem_ball_iff_norm.1 hz
    exact mem_ball_zero_iff.2 (by linarith)
  mass_zero := by
    refine R.mass_zero.congr_small (ρ₀ := 1) (fun n => monotone_neck _ (div_nonneg (ha n) (R.pos n).le))
      (fun n => monotone_neck _ (div_nonneg (ha n) (R.pos n).le)) one_pos fun ρ hρ hρ1 => ?_
    filter_upwards [rescaled_congr R.pos R.r0 he 1] with n hn
    exact energy_congr (isOpen_annulus _ _) fun z hz => hn (mem_ball_zero_iff.2 (hz.2.trans_le hρ1))
  mass_zero' := R.mass_zero'
  neck := by
    refine R.neck.congr_small (ρ₀ := 1) (fun n => monotone_neck _ (R.pos n).le)
      (fun n => monotone_neck _ (R.pos n).le) one_pos fun ρ hρ hρ1 => Eventually.of_forall fun n => ?_
    exact energy_congr (isOpen_annulus _ _) fun z hz => he n z (hz.2.trans_le hρ1)
  infinity := R.infinity
  sum_le := R.sum_le

end Data

/-- The radii of the discs about the points of concentration. -/
lemma exists_sphere_radius (F : Finset ℂ) (hF : ∀ p ∈ F, p ≠ 0 ∧ ‖p‖ ≤ 1) :
    ∃ (δ : ℝ) (l : SphereScale), (0 < δ ∧ δ ≤ 1) ∧
      (∀ p ∈ F, δ < ‖p‖ ∧ ‖p‖ + δ < 2 ∧ 1 < l.1 * (‖p‖ - δ)) ∧
      ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → 2 * δ < ‖p - p'‖ := by
  classical
  obtain ⟨ρ, hρ, hd⟩ := exists_disjoint_balls (insert 0 F)
  have h1 : ∀ p ∈ insert 0 F, ∀ p' ∈ insert 0 F, p ≠ p' → ρ ≤ ‖p - p'‖ := fun p hp p' hp' hne => by
    by_contra hcon
    refine disjoint_left.1 (hd (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hp') hne) (mem_ball_self hρ) ?_
    exact mem_ball_iff_norm.2 (not_le.1 hcon)
  have h2 : ∀ p ∈ F, ρ ≤ ‖p‖ := fun p hp => by
    have := h1 p (Finset.mem_insert_of_mem hp) 0 (Finset.mem_insert_self _ _) (hF p hp).1
    rwa [sub_zero] at this
  have l1 : min (ρ / 4) (1 / 2) ≤ ρ / 4 := min_le_left _ _
  have l2 : min (ρ / 4) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  refine ⟨min (ρ / 4) (1 / 2), ⟨max 2 (4 / ρ), le_max_left _ _⟩, ⟨by positivity, l2.trans (by norm_num)⟩,
    fun p hp => ⟨by linarith [h2 p hp], by linarith [(hF p hp).2], ?_⟩, fun p hp p' hp' hne => ?_⟩
  · have h3 : 3 * ρ / 4 ≤ ‖p‖ - min (ρ / 4) (1 / 2) := by linarith [h2 p hp]
    calc (1 : ℝ) < 4 / ρ * (3 * ρ / 4) := by field_simp; norm_num
      _ ≤ max 2 (4 / ρ) * (‖p‖ - min (ρ / 4) (1 / 2)) :=
        mul_le_mul (le_max_right _ _) h3 (by positivity) (by positivity)
  · linarith [h1 p (Finset.mem_insert_of_mem hp) p' (Finset.mem_insert_of_mem hp') hne]

/-! ## 2. The weight -/

section Weight

/-- The number of quanta `⌊M / ε⌋`. -/
def quanta (ε : ℝ) (M : ℝ≥0∞) : ℕ := ⌊M.toReal / ε⌋₊

lemma quanta_mono {ε : ℝ} (hε : 0 < ε) {M M' : ℝ≥0∞} (h : M ≤ M') (h' : M' ≠ ⊤) :
    quanta ε M ≤ quanta ε M' :=
  Nat.floor_mono (div_le_div_of_nonneg_right (ENNReal.toReal_mono h' h) hε.le)

lemma quanta_zero (ε : ℝ) : quanta ε 0 = 0 := by simp [quanta]

lemma one_le_quanta {ε : ℝ} (hε : 0 < ε) {M : ℝ≥0∞} (h : ENNReal.ofReal ε ≤ M) (h' : M ≠ ⊤) :
    1 ≤ quanta ε M := by
  refine Nat.le_floor ?_
  rw [Nat.cast_one, le_div_iff₀ hε, one_mul]
  exact (ENNReal.ofReal_le_iff_le_toReal h').1 h

lemma quanta_add {ε : ℝ} (hε : 0 < ε) {M M' : ℝ≥0∞} (h : M ≠ ⊤) (h' : M' ≠ ⊤) :
    quanta ε M + quanta ε M' ≤ quanta ε (M + M') := by
  refine Nat.le_floor ?_
  rw [ENNReal.toReal_add h h', add_div, Nat.cast_add]
  exact add_le_add (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hε.le))
    (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hε.le))

lemma quanta_sum {ε : ℝ} (hε : 0 < ε) (F : Finset ℂ) (μ : ℂ → ℝ≥0∞) (h : ∀ p ∈ F, μ p ≠ ⊤) :
    ∑ p ∈ F, quanta ε (μ p) ≤ quanta ε (∑ p ∈ F, μ p) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
    exact (Nat.add_le_add_left h1 _).trans (quanta_add hε (h a (Finset.mem_insert_self _ _))
      (ENNReal.sum_ne_top.2 fun p hp => h p (Finset.mem_insert_of_mem hp)))

open Classical in
/-- The weight of a point of concentration. -/
def pointWeight (X : NodalSurface m) (ε : ℝ) (M : X.S → ℝ≥0∞) (p : X.S) : ℕ :=
  2 * quanta ε (M p) - if p ∈ X.special then 0 else 1

lemma pointWeight_of_mem {X : NodalSurface m} (ε : ℝ) {M : X.S → ℝ≥0∞} {p : X.S} (h : p ∈ X.special)
    {c : ℝ≥0∞} (hc : M p = c) : pointWeight X ε M p = 2 * quanta ε c := by
  rw [pointWeight, if_pos h, hc, Nat.sub_zero]

lemma pointWeight_of_notMem {X : NodalSurface m} (ε : ℝ) {M : X.S → ℝ≥0∞} {p : X.S} (h : p ∉ X.special)
    {c : ℝ≥0∞} (hc : M p = c) : pointWeight X ε M p = 2 * quanta ε c - 1 := by
  rw [pointWeight, if_neg h, hc]

/-- **The weight of a state.** -/
def treeWeight (X : NodalSurface m) (ε : ℝ) (A : Finset X.S) (M : X.S → ℝ≥0∞) : ℕ :=
  ∑ p ∈ A, pointWeight X ε M p

namespace StepData

variable {ε : ℝ} {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {D : GluedSeq Y} {V : D.X.S → Q}
  {A : Finset D.X.S} {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ} {M : D.X.S → ℝ≥0∞} {C : ℝ≥0∞}
  {x : D.X.S} {l : SphereScale} {r : ℕ → ℝ} {w : ℂ → Q} {F : Finset ℂ} {μ : ℂ → ℝ≥0∞} {M' : ℝ≥0∞}
  {M₁ : D.X.S → ℝ≥0∞} {δ : ℝ}

omit [FiniteDimensional ℝ E] in
lemma attachPt_mem_special_iff {X : NodalSurface m} {x q : X.S} :
    attachPt X x q ∈ (attach X x).special ↔ q ∈ X.special := by
  constructor
  · rintro (⟨i, hi⟩ | h)
    · exact Or.inl ⟨i, attachPt_injective x hi⟩
    · by_cases hq : q = x
      · rw [hq, attachPt_self] at h
        rw [hq]
        exact Or.inr ((inr_mem_nodalPts_iff.1 h).resolve_left zeroS_ne_inftyS).2
      · rw [attachPt_of_ne hq] at h
        exact Or.inr ((inl_mem_nodalPts_iff.1 h).resolve_left hq)
  · rintro (⟨i, hi⟩ | h)
    · exact Or.inl ⟨i, by rw [← hi]; rfl⟩
    · exact Or.inr (nodeOld x ⟨q, h⟩).2

/-- **The weight drops.** -/
theorem weight_lt (T : StepData om J ε U D V A Ψ M C x l r w F μ M' M₁ δ)
    (hε : IsSmallEnergy om J ε) :
    treeWeight (attach D.X x) ε (pts A M₁ x F M') (masses M₁ μ M') < treeWeight D.X ε A M := by
  classical
  have hM : ∀ p ∈ A, M p ≠ ⊤ := fun p hp => (T.state.neckData T.seq hp).mass_ne_top
  have hMx := hM x T.mem
  have hs := T.sphere.sum_le
  have t1 : M' ≠ ⊤ := ne_top_of_le_ne_top hMx (le_trans (le_add_right le_self_add) hs)
  have t2 : ∑ p ∈ F, μ p ≠ ⊤ := ne_top_of_le_ne_top hMx (le_trans (le_add_right le_add_self) hs)
  have t3 : ∀ p ∈ F, μ p ≠ ⊤ := ENNReal.sum_ne_top.1 t2
  -- the points of `S`
  have h1 : ∑ q ∈ oldPts A M₁ x, pointWeight (attach D.X x) ε (masses M₁ μ M') (Sum.inl q : D.X.S ⊕ S2) ≤
      ∑ q ∈ A.erase x, pointWeight D.X ε M q := by
    refine (Finset.sum_le_sum fun q hq => ?_).trans (Finset.sum_le_sum_of_subset fun q hq => ?_)
    · obtain ⟨h1, h2, -⟩ := mem_oldPts.1 hq
      have h3 : (Sum.inl q : D.X.S ⊕ S2) ∈ (attach D.X x).special ↔ q ∈ D.X.special := by
        rw [← attachPt_of_ne h1]; exact attachPt_mem_special_iff
      have h4 : quanta ε (M₁ q) ≤ quanta ε (M q) := quanta_mono T.eps_pos (T.le q h2 h1).1 (hM q h2)
      by_cases h5 : q ∈ D.X.special
      · refine (pointWeight_of_mem (X := attach D.X x) ε (h3.2 h5) (c := M₁ q) rfl).trans_le ?_
        rw [pointWeight_of_mem ε h5 rfl]; omega
      · refine (pointWeight_of_notMem (X := attach D.X x) ε (fun h => h5 (h3.1 h)) (c := M₁ q) rfl).trans_le ?_
        rw [pointWeight_of_notMem ε h5 rfl]; omega
    · obtain ⟨h1, h2, -⟩ := mem_oldPts.1 hq
      exact Finset.mem_erase.2 ⟨h1, h2⟩
  -- the points of `F`
  set g : ℂ → ℕ := fun z => pointWeight (attach D.X x) ε (masses M₁ μ M')
    (Sum.inr (zetaS.symm z) : D.X.S ⊕ S2) with hg
  have h2 : ∀ p ∈ F, g p + 1 = 2 * quanta ε (μ p) := fun p hp => by
    have h0 := T.ne_of_mem hp
    have n1 : (Sum.inr (zetaS.symm p) : D.X.S ⊕ S2) ∉ (attach D.X x).special := by
      have h3 : zetaS.symm p ≠ zeroS := fun h => h0 (by rw [← zetaS_symm_apply p, h, zetaS_zeroS])
      have h4 : zetaS.symm p ≠ inftyS := mem_zetaS_source.1 (zetaS.map_target (mem_univ _))
      rintro (⟨i, hi⟩ | h)
      · rw [attach_marked] at hi
        by_cases h5 : D.X.marked i = x
        · rw [h5, attachPt_self] at hi; exact h3 (Sum.inr_injective hi).symm
        · rw [attachPt_of_ne h5] at hi; exact Sum.inl_ne_inr hi
      · exact (inr_mem_nodalPts_iff.1 h).elim h4 fun h => h3 h.1
    have n2 : masses M₁ μ M' (Sum.inr (zetaS.symm p) : D.X.S ⊕ S2) = μ p := by
      change massS μ M' _ = _
      rw [massS, zetaS_symm_apply, if_neg h0]
    have n3 := one_le_quanta T.eps_pos (T.sphere.mass p hp).1 (t3 p hp)
    have n4 : g p = 2 * quanta ε (μ p) - 1 := pointWeight_of_notMem (X := attach D.X x) ε n1 n2
    omega
  have h3 : ∑ p ∈ F, g p + F.card = 2 * ∑ p ∈ F, quanta ε (μ p) := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  -- the point `0`
  have h4 : g 0 = 2 * quanta ε M' - if x ∈ D.X.special then 0 else 1 := by
    have n2 : masses M₁ μ M' (Sum.inr (zetaS.symm 0) : D.X.S ⊕ S2) = M' := by
      change massS μ M' _ = _
      rw [massS, zetaS_symm_apply, if_pos rfl]
    have n1 : (Sum.inr (zetaS.symm 0) : D.X.S ⊕ S2) ∈ (attach D.X x).special ↔ x ∈ D.X.special := by
      have : (Sum.inr (zetaS.symm 0) : D.X.S ⊕ S2) = attachPt D.X x x := (attachPt_self (X := D.X) x).symm
      rw [this]; exact attachPt_mem_special_iff
    by_cases h : x ∈ D.X.special
    · rw [if_pos h]; exact pointWeight_of_mem (X := attach D.X x) ε (n1.2 h) n2
    · rw [if_neg h]; exact pointWeight_of_notMem (X := attach D.X x) ε (fun h' => h (n1.1 h')) n2
  have h5 : quanta ε M' + ∑ p ∈ F, quanta ε (μ p) + quanta ε (energy om J w univ) ≤ quanta ε (M x) := by
    refine le_trans ?_ (quanta_mono T.eps_pos hs hMx)
    refine le_trans ?_ (quanta_add T.eps_pos (ENNReal.add_ne_top.2 ⟨t1, t2⟩) T.sphere.fin)
    exact Nat.add_le_add_right ((Nat.add_le_add_left (quanta_sum T.eps_pos F μ t3) _).trans
      (quanta_add T.eps_pos t1 t2)) _
  have h6 : (∃ z z', w z ≠ w z') → 1 ≤ quanta ε (energy om J w univ) := fun h =>
    one_le_quanta T.eps_pos (hε.quantum w T.sphere.hol h) T.sphere.fin
  have h7 : 1 ≤ quanta ε (M x) := one_le_quanta T.eps_pos (T.state.mass x T.mem).1 hMx
  have h8 : M' ≠ 0 → 1 ≤ quanta ε M' := fun h =>
    one_le_quanta T.eps_pos (T.sphere.mass_zero'.resolve_left h) t1
  have h9 : ∑ z ∈ planePts F M', g z < pointWeight D.X ε M x := by
    have hstab := T.stab
    rw [← Finset.card_pos] at hstab
    have key : ∑ z ∈ planePts F M', g z = (if M' = 0 then 0 else g 0) + ∑ p ∈ F, g p := by
      rw [planePts]
      split_ifs with h
      · rw [zero_add]
      · rw [Finset.sum_insert fun h0 => T.ne_of_mem h0 rfl]
    rw [key, h4, pointWeight]
    by_cases hx : x ∈ D.X.special <;> by_cases hM0 : M' = 0
    · simp only [hM0, hx, if_true, true_and, ne_eq, not_true_eq_false, and_false, or_false] at hstab ⊢
      rw [hM0, quanta_zero] at h5
      rcases hstab with h | h | h
      · have := h6 h; omega
      · omega
      · omega
    · simp only [hM0, hx, if_true, if_false, true_and, ne_eq, not_false_eq_true, and_true] at hstab ⊢
      have := h8 hM0
      rcases hstab with h | h | h | h
      · have := h6 h; omega
      · omega
      · omega
      · omega
    · simp only [hM0, hx, if_true, if_false, false_and, ne_eq, not_true_eq_false, and_false, or_false,
        false_or] at hstab ⊢
      rw [hM0, quanta_zero] at h5
      rcases hstab with h | h
      · have := h6 h; omega
      · omega
    · simp only [hM0, hx, if_false, false_and, ne_eq, not_false_eq_true, and_true, false_or] at hstab ⊢
      have := h8 hM0
      rcases hstab with h | h | h
      · have := h6 h; omega
      · omega
      · omega
  have h10 : treeWeight (attach D.X x) ε (pts A M₁ x F M') (masses M₁ μ M') =
      ∑ q ∈ oldPts A M₁ x, pointWeight (attach D.X x) ε (masses M₁ μ M') (Sum.inl q : D.X.S ⊕ S2) +
        ∑ z ∈ planePts F M', g z := by
    refine (Finset.sum_disjSum (oldPts A M₁ x) (newPts F M') _).trans ?_
    rw [newPts, Finset.sum_map]; rfl
  rw [h10, treeWeight, ← Finset.add_sum_erase A _ T.mem, add_comm (pointWeight D.X ε M x)]
  exact Nat.add_lt_add_of_le_of_lt h1 h9

end StepData

end Weight

/-! ## 3. One step -/

namespace BubbleState

variable {ε : ℝ} {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {D : GluedSeq Y} {V : D.X.S → Q}
  {A : Finset D.X.S} {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ} {M : D.X.S → ℝ≥0∞} {C : ℝ≥0∞}

/-- There is a state of smaller weight for a subsequence. -/
def HasStep (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (ε : ℝ) {Y : ℕ → NodalSurface m}
    (U : ∀ n, (Y n).S → Q) (N : ℕ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D' : GluedSeq fun n => Y (φ n)) (V' : D'.X.S → Q) (A' : Finset D'.X.S)
    (Ψ' : D'.X.S → OpenPartialHomeomorph D'.X.S ℂ) (M' : D'.X.S → ℝ≥0∞),
    BubbleState om J ε (fun n => U (φ n)) D' V' A' Ψ' M' ∧ treeWeight D'.X ε A' M' < N

lemma HasStep.of_comp {N : ℕ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : HasStep om J ε (Y := fun n => Y (φ n)) (fun n => U (φ n)) N) : HasStep om J ε U N := by
  obtain ⟨φ', hφ', h1⟩ := h
  exact ⟨fun n => φ (φ' n), hφ.comp hφ', h1⟩

/-- **A sphere is attached** at `x ∈ A`, with given scales and rescaled limit. -/
theorem exists_step [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hε : IsSmallEnergy om J ε)
    (h : BubbleState om J ε U D V A Ψ M) (hU : IsHolSeq om J U C) {x : D.X.S} (hx : x ∈ A) {r : ℕ → ℝ}
    {w : ℂ → Q} {F : Finset ℂ} {μ : ℂ → ℝ≥0∞} {M' : ℝ≥0∞}
    (R : SphereData om J ε (fun n z => D.pull U n ((Ψ x).symm z)) (fun n => ‖parAt x (D.c n)‖) (M x)
      r w (V x) F μ M')
    (hz : x ∈ nodalPts D.X ∨ M' ≠ 0 ∨
      SmoothLocConv E (fun n z => D.pull U n ((Ψ x).symm (0 + (r n : ℂ) * z))) w (univ \ F))
    (hst : (∃ z z', w z ≠ w z') ∨ (x ∈ D.X.special ∧ F.Nonempty) ∨ 2 ≤ F.card ∨ (F.Nonempty ∧ M' ≠ 0)) :
    HasStep om J ε U (treeWeight D.X ε A M) := by
  classical
  obtain ⟨δ, l, h1, h2, h3⟩ := exists_sphere_radius F R.norm_le
  have hl := l.pos
  -- the masses at the partner of `x`
  set a : ℕ → ℝ := fun n => l.1 * ‖parAt x (D.c n)‖ / r n with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => div_nonneg (mul_nonneg hl.le (norm_nonneg _)) (R.pos n).le
  have : Finite (nodalPts D.X) := (finite_nodalPts D.X).to_subtype
  obtain ⟨φ₀, mm, hφ₀, hmm⟩ := exists_limMass (fun (y : nodalPts D.X) ρ n =>
    energy om J (fun z => D.pull U n ((Ψ y.1).symm z)) (annulus (a n / ρ) ρ))
    fun y n => monotone_neck _ (ha0 n)
  have e1 : ∀ᶠ n in atTop, r n < 1 / 2 := R.r0.eventually (gt_mem_nhds (by norm_num))
  have e2 : ∀ᶠ n in atTop, l.1 * ‖parAt x (D.c n)‖ < r n := by
    filter_upwards [R.ar0.eventually (gt_mem_nhds (inv_pos.2 hl))] with n hn
    rw [div_lt_iff₀ (R.pos n), ← div_eq_inv_mul, lt_div_iff₀ hl, mul_comm] at hn
    exact hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and e2)
  set φ : ℕ → ℕ := fun n => φ₀ (n + N) with hφd
  have hφ : StrictMono φ := hφ₀.comp (strictMono_shift N)
  have hφN : ∀ n, N ≤ φ n := fun n => (Nat.le_add_left N n).trans (hφ₀.id_le _)
  have hUφ := hU.comp φ
  have hφt := hφ.tendsto_atTop
  set M₁ : D.X.S → ℝ≥0∞ := fun q => if hq : ∃ hq : q ∈ nodalPts D.X, (partner ⟨q, hq⟩).1 = x then
    mm ⟨q, hq.choose⟩ else M q with hM₁
  have k1 : ∀ y : nodalPts D.X, (partner y).1 = x → M₁ y.1 = mm y := fun y hy => by
    simp only [hM₁]; rw [dif_pos ⟨y.2, hy⟩]
  have k2 : ∀ q : D.X.S, (∀ y : nodalPts D.X, y.1 = q → (partner y).1 ≠ x) → M₁ q = M q := fun q hq => by
    simp only [hM₁]; rw [dif_neg fun ⟨h4, h5⟩ => hq ⟨q, h4⟩ rfl h5]
  have k3 : ∀ y : nodalPts D.X, (partner y).1 = x → ∀ n, ‖parAt y.1 (D.c n)‖ = ‖parAt x (D.c n)‖ :=
    fun y hy n => by
      rw [parAt_of_eq x (D.c n) hy, parAt_of_eq y.1 (D.c n) rfl, PlumbingPar.at_partner]
  have k4 : ∀ n, r (φ n) < 1 → ‖parAt x (D.c (φ n))‖ ≤ a (φ n) := fun n hn => by
    rw [ha]; simp only
    rw [le_div_iff₀ (R.pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hn.le.trans (by linarith [l.2])) (norm_nonneg _)
  have k5 : ∀ n, r (φ n) < 1 := fun n => (hN _ (hφN n)).1.trans (by norm_num)
  have T : StepData om J ε (fun n => U (φ n)) (D.comp hφ) V A Ψ M C x l (fun n => r (φ n)) w F μ M' M₁ δ := by
    refine ⟨h.comp hφ, hUφ, hx, R.comp hφt, fun n => (hN _ (hφN n)).1, fun n => (hN _ (hφN n)).2,
      fun q hq hqx => ?_, fun y hy hyA => ?_, fun q _ _ hq => k2 q hq, hε.pos, h1, h2, h3, ?_, hst⟩
    · by_cases hp : ∃ y : nodalPts D.X, y.1 = q ∧ (partner y).1 = x
      · obtain ⟨y, rfl, hy⟩ := hp
        rw [k1 y hy]
        have h4 := (hmm y).comp (strictMono_shift N).tendsto_atTop
        have h5 := (h.neckData hU hq).comp hφt
        refine ⟨h4.le_of_le h5.mass fun ρ hρ => ⟨ρ, hρ, Eventually.frequently (Eventually.of_forall
          fun n => energy_mono _ (annulus_mono (div_le_div_of_nonneg_right ?_ hρ.le) le_rfl))⟩, ?_⟩
        · rw [k3 y hy]; exact k4 n (k5 n)
        · by_cases h6 : mm y < ENNReal.ofReal ε
          · refine Or.inl (neckMass_eq_zero hε one_pos (fun n => ha0 (φ n)) (fun n => ?_) h4 h6)
            refine (h5.hol n).mono (annulus_mono ?_ le_rfl)
            rw [k3 y hy]; exact k4 n (k5 n)
          · exact Or.inr (not_lt.1 h6)
      · rw [k2 q fun y h4 h5 => hp ⟨y, h4, h5⟩]
        exact ⟨le_rfl, Or.inr (h.mass q hq).1⟩
    · rw [k1 y hy]
      exact (hmm y).comp (strictMono_shift N).tendsto_atTop
    · exact hz.imp_right fun h4 => h4.imp_right fun h5 => h5.comp_index hφt
  exact ⟨φ, hφ, T.seq', _, _, _, _, T.newState hJ, T.weight_lt hε⟩

/-- The maps near a point which is not nodal are holomorphic on the whole disc. -/
lemma hol_ball (h : BubbleState om J ε U D V A Ψ M) (hU : IsHolSeq om J U C) {x : D.X.S} (hx : x ∈ A)
    (hn : x ∉ nodalPts D.X) (n : ℕ) :
    IsJHol J (fun z => D.pull U n ((Ψ x).symm z)) (ball 0 1) ∧
      energy om J (fun z => D.pull U n ((Ψ x).symm z)) (ball 0 1) ≤ C :=
  (h.disk x hx).hol_pull hU (h.struct x hx n) isOpen_ball subset_rfl
    fun _ _ => Or.inr (parAt_of_notMem hn _)

/-- **A step at a special point.** -/
theorem exists_step_special [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) (h : BubbleState om J ε U D V A Ψ M) (hU : IsHolSeq om J U C)
    {x : D.X.S} (hx : x ∈ A) (hxs : x ∈ D.X.special) : HasStep om J ε U (treeWeight D.X ε A M) := by
  have hd := h.neckData hU hx
  obtain ⟨φ, r, w, F, μ, M', hφ, R, hst⟩ := hd.exists_rescaling_special hJ hε (h.mass x hx).1
  have hdφ := hd.comp hφ.tendsto_atTop
  have S := R.sphereData hdφ
  have hV : V ((Ψ x).symm 0) = V x := by rw [(h.disk x hx).symm_zero]
  simp only [hV] at S
  have hst' : (∃ z z', w z ≠ w z') ∨ (x ∈ D.X.special ∧ F.Nonempty) ∨ 2 ≤ F.card ∨ (F.Nonempty ∧ M' ≠ 0) :=
    hst.imp_right fun h1 => Or.inl ⟨hxs, h1⟩
  by_cases hz : x ∈ nodalPts D.X ∨ M' ≠ 0
  · exact HasStep.of_comp hφ ((h.comp hφ).exists_step hJ hε (hU.comp φ) hx S
      (hz.imp_right Or.inl) hst')
  · push Not at hz
    obtain ⟨hxn, rfl⟩ := hz
    have e0 : ∀ n, ‖parAt x (D.c n)‖ = 0 := fun n => by rw [parAt_of_notMem hxn, norm_zero]
    have R' := R
    have hdφ' := hdφ
    simp only [e0] at R' hdφ'
    obtain ⟨φ₁, hφ₁, hc⟩ := R'.exists_conv_zero hJ hε hdφ' fun n => (h.hol_ball hU hx hxn (φ n)).1
    exact HasStep.of_comp (hφ.comp hφ₁) ((h.comp (hφ.comp hφ₁)).exists_step hJ hε (hU.comp _) hx
      (S.comp hφ₁.tendsto_atTop) (Or.inr (Or.inr hc)) hst')

/-- **A step at a point which is not special.** -/
theorem exists_step_ordinary [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) (h : BubbleState om J ε U D V A Ψ M) (hU : IsHolSeq om J U C)
    {x : D.X.S} (hx : x ∈ A) (hxs : x ∉ D.X.special) : HasStep om J ε U (treeWeight D.X ε A M) := by
  classical
  have hxn : x ∉ nodalPts D.X := fun h1 => hxs (Or.inr h1)
  have hd := h.neckData hU hx
  have e0 : ∀ n, ‖parAt x (D.c n)‖ = 0 := fun n => by rw [parAt_of_notMem hxn, norm_zero]
  have hm : LimMass (fun ρ k => energy om J (fun z => D.pull U k ((Ψ x).symm z)) (ball 0 ρ ∩ ball 0 1))
      (M x) := by
    have h1 := hd.mass
    simp only [e0, zero_div, energy_punctured] at h1
    refine h1.congr_small (ρ₀ := 1) (fun _ _ _ h => energy_mono _ (ball_subset_ball h))
      (fun _ _ _ h => energy_mono _ (inter_subset_inter_left _ (ball_subset_ball h))) one_pos
      fun ρ _ hρ1 => Eventually.of_forall fun n => ?_
    rw [inter_eq_left.2 (ball_subset_ball hρ1)]
  obtain ⟨φ, z, r, w, F, μ, M', hφ, hz0, hzb, hN, R, hst⟩ := exists_rescaling_ordinary hJ hε one_pos
    (fun n => (h.hol_ball hU hx hxn n).1) hU.ne_top (fun n => (h.hol_ball hU hx hxn n).2) hd.lim hd.conv hm
    (h.mass x hx).1
  have hst' : (∃ z z', w z ≠ w z') ∨ (x ∈ D.X.special ∧ F.Nonempty) ∨ 2 ≤ F.card ∨ (F.Nonempty ∧ M' ≠ 0) :=
    hst.imp_right Or.inr
  have hV : V ((Ψ x).symm 0) = V x := by rw [(h.disk x hx).symm_zero]
  -- convergence at `0`
  obtain ⟨φ₁, hφ₁, hc⟩ : ∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧ (M' ≠ 0 ∨ SmoothLocConv E (fun k y =>
      D.pull U (φ (φ₁ k)) ((Ψ x).symm (z (φ₁ k) + (0 + (r (φ₁ k) : ℂ) * y)))) w (univ \ F)) := by
    by_cases hM : M' = 0
    · subst hM
      obtain ⟨φ₁, hφ₁, h1⟩ := R.exists_conv_zero hJ hε hN fun k => by
        have h1 := (h.hol_ball hU hx hxn (φ k)).1.comp_affine isOpen_ball (z k) 1
        simp only [one_mul] at h1
        refine h1.mono fun y hy => ?_
        rw [mem_preimage, mem_ball_zero_iff]
        exact (norm_add_le _ _).trans_lt (by linarith [hzb k, mem_ball_zero_iff.1 hy])
      exact ⟨φ₁, hφ₁, Or.inr h1⟩
    · exact ⟨id, strictMono_id, Or.inl hM⟩
  have hq : ((1 / 4 : ℝ) : ℂ) ≠ 0 := quarter_ne_zero
  have hmass : LimMass (fun ρ n => energy om J (fun y => D.pull U (φ (φ₁ n)) ((Ψ x).symm
      (z (φ₁ n) + (1 / 4 : ℝ) * y))) (annulus (0 / ρ) ρ)) (M x) := by
    have h1 := hN.mass.comp hφ₁.tendsto_atTop
    have key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ n, energy om J (fun y => D.pull U (φ (φ₁ n)) ((Ψ x).symm
        (z (φ₁ n) + (1 / 4 : ℝ) * y))) (annulus (0 / ρ) ρ) =
        energy om J (fun y => D.pull U (φ (φ₁ n)) ((Ψ x).symm (z (φ₁ n) + y))) (annulus 0 (1 / 4 * ρ)) := by
      intro ρ hρ hρ1 n
      have h2 := energy_scale_annulus (om := om) (hN.hol (φ₁ n)) (r := 1 / 4) (by norm_num) (c := 0) (d := ρ)
        (by simp) (by linarith)
      rw [mul_zero] at h2
      rw [zero_div, ← h2]
      simp only [zero_add]
    refine h1.congr (fun ρ hρ => ⟨1 / 4 * min ρ 1, by positivity, Eventually.of_forall fun n => ?_⟩)
      fun ρ hρ => ⟨min ρ 1, by positivity, Eventually.of_forall fun n => ?_⟩
    · rw [zero_div, ← key _ (by positivity) (min_le_right _ _)]
      exact monotone_neck _ le_rfl (min_le_left ρ 1)
    · change energy om J _ (annulus (0 / min ρ 1) (min ρ 1)) ≤ _
      rw [key _ (by positivity) (min_le_right _ _), zero_div]
      exact energy_mono _ (annulus_mono le_rfl (by
        have := min_le_left ρ 1
        have h3 : 0 < min ρ 1 := by positivity
        linarith))
  have hφφ := hφ.comp hφ₁
  obtain ⟨N, f, k', hf, hm', hh, hk', h2, h3⟩ := (h.comp hφφ).recentre hx hxs
    (hz0.comp hφ₁.tendsto_atTop) hmass
  have S := (((R.sphereData hN).scale (by norm_num : (0 : ℝ) < 1 / 2) hN.hol (s := 1 / 4) (by norm_num)
    (by norm_num)).comp hφ₁.tendsto_atTop).comp (strictMono_shift N).tendsto_atTop
  simp only [hV] at S
  have hsh := strictMono_shift N
  set D₂ := ((D.comp hφφ).comp hsh).adjust f k' hf hm' hh hk' with hD₂
  set Ψ₂ : D.X.S → OpenPartialHomeomorph D.X.S ℂ := update Ψ x (affChart (Ψ x) 0 quarter_ne_zero) with hΨ₂
  have eΨ : Ψ₂ x = affChart (Ψ x) 0 quarter_ne_zero := update_self _ _ _
  have hform : ∀ n y, ‖y‖ < 1 → D.pull U (φ (φ₁ (n + N))) ((Ψ x).symm (z (φ₁ (n + N)) +
      (0 + ((1 / 4 : ℝ) : ℂ) * y))) = D₂.pull (fun n => U (φ (φ₁ (n + N)))) n ((Ψ₂ x).symm y) := fun n y hy => by
    rw [eΨ, zero_add]; exact (h3 n y hy).symm
  have S₂ := S.congr (fun _ => le_rfl) hform
  have e3 : (fun _ : ℕ => (0 : ℝ)) = fun n => ‖parAt x (D₂.c n)‖ :=
    funext fun n => (e0 (φ (φ₁ (n + N)))).symm
  rw [e3] at S₂
  refine HasStep.of_comp (hφφ.comp hsh) ?_
  refine h2.exists_step hJ hε (hU.comp _) hx S₂ (Or.inr (hc.imp_right fun h4 => ?_)) hst'
  refine rescaled_congr_conv (fun n => S₂.pos n) S₂.r0 hform ?_
  refine (h4.comp_index hsh.tendsto_atTop).congr_seq fun y _ => ⟨1, one_pos, Eventually.of_forall
    fun n y' _ => ?_⟩
  change D.pull U _ _ = D.pull U _ _
  congr 3
  push_cast
  ring

/-- **Induction on the weight**: a subsequence has a state without points of concentration. -/
theorem exists_final [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hε : IsSmallEnergy om J ε)
    (h : BubbleState om J ε U D V A Ψ M) (hU : IsHolSeq om J U C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D' : GluedSeq fun n => Y (φ n)) (V' : D'.X.S → Q)
      (Ψ' : D'.X.S → OpenPartialHomeomorph D'.X.S ℂ) (M' : D'.X.S → ℝ≥0∞),
      BubbleState om J ε (fun n => U (φ n)) D' V' ∅ Ψ' M' := by
  obtain ⟨N, hN⟩ : ∃ N, treeWeight D.X ε A M ≤ N := ⟨_, le_rfl⟩
  induction N using Nat.strong_induction_on generalizing Y with
  | _ N ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨id, strictMono_id, D, V, Ψ, M, h⟩
    · have hs : HasStep om J ε U (treeWeight D.X ε A M) := by
        by_cases hxs : x ∈ D.X.special
        · exact h.exists_step_special hJ hε hU hx hxs
        · exact h.exists_step_ordinary hJ hε hU hx hxs
      obtain ⟨φ, hφ, D', V', A', Ψ', M', h1, h2⟩ := hs
      obtain ⟨φ', hφ', h3⟩ := ih _ (h2.trans_le hN) h1 (hU.comp φ) le_rfl
      exact ⟨fun n => φ (φ' n), hφ.comp hφ', h3⟩

end BubbleState

end GWMemoir.General
