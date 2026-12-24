import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Sequences

/-!
# Clusters of a sequence of finite subsets of the plane

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.  Let `b_n : I → ℂ` be injective maps of a finite set
with at least two elements.  After passing to a subsequence the way in which the points `b_n(i)` come together
is described by a nested family of subsets of `I`, the clusters: the diameter `r_C(n)` of a cluster is small
compared with its distance to the other points, and the points `(b_n(i) - p_C(n)) / r_C(n)`, `i ∈ C`, converge,
with two limits equal only for points in a common smaller cluster.

* `ClusterSystem b`: the clusters, with the limits of the normalized points.
* **`exists_clusterSystem`**: existence, for a subsequence.
* `ClusterSystem.exists_least`: the least cluster containing a nonempty set.
* `ClusterSystem.exists_parent`: the least cluster strictly containing a cluster.
* `ClusterSystem.diam_ratio`: `r_{C'} / r_C → 0` for `C' ⊂ C`.
-/

set_option autoImplicit false

open Set Filter Topology Metric Function

noncomputable section

namespace GWMemoir.General

variable {I : Type}

/-- The diameter of the points with index in `C`. -/
def clusterDiam (b : I → ℂ) (C : Finset I) : ℝ := diam (b '' (C : Set I))

lemma dist_le_clusterDiam (b : I → ℂ) {C : Finset I} {i j : I} (hi : i ∈ C) (hj : j ∈ C) :
    ‖b i - b j‖ ≤ clusterDiam b C := by
  rw [← dist_eq_norm]
  exact dist_le_diam_of_mem ((C.finite_toSet.image b).isBounded) ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩

lemma clusterDiam_nonneg (b : I → ℂ) (C : Finset I) : 0 ≤ clusterDiam b C := diam_nonneg

lemma clusterDiam_le {b : I → ℂ} {C : Finset I} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ C, ∀ j ∈ C, ‖b i - b j‖ ≤ r) : clusterDiam b C ≤ r := by
  refine diam_le_of_forall_dist_le hr ?_
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  rw [dist_eq_norm]; exact h i hi j hj

lemma clusterDiam_mono (b : I → ℂ) {C C' : Finset I} (h : C ⊆ C') :
    clusterDiam b C ≤ clusterDiam b C' :=
  clusterDiam_le (clusterDiam_nonneg _ _) fun _ hi _ hj => dist_le_clusterDiam b (h hi) (h hj)

lemma clusterDiam_pos {b : I → ℂ} (hb : Injective b) {C : Finset I} (hC : C.Nontrivial) :
    0 < clusterDiam b C := by
  obtain ⟨i, hi, j, hj, hij⟩ := hC
  exact (norm_pos_iff.2 (sub_ne_zero.2 (hb.ne hij))).trans_le (dist_le_clusterDiam b hi hj)

/-- If the mutual distances are small compared with `s`, so is the diameter. -/
lemma tendsto_clusterDiam_div {b : ℕ → I → ℂ} {C : Finset I} {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h : ∀ i ∈ C, ∀ j ∈ C, Tendsto (fun n => ‖b n i - b n j‖ / s n) atTop (𝓝 0)) :
    Tendsto (fun n => clusterDiam (b n) C / s n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ n in atTop, ∀ i ∈ C, ∀ j ∈ C, ‖b n i - b n j‖ / s n < ε / 2 := by
    refine (Finset.eventually_all C).2 fun i hi => (Finset.eventually_all C).2 fun j hj => ?_
    exact (h i hi j hj).eventually_lt_const (half_pos hε)
  filter_upwards [h1] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (clusterDiam_nonneg _ _) (hs n).le),
    div_lt_iff₀ (hs n)]
  have h2 : clusterDiam (b n) C ≤ ε / 2 * s n :=
    clusterDiam_le (by have := hs n; positivity) fun i hi j hj =>
      ((div_lt_iff₀ (hs n)).1 (hn i hi j hj)).le
  have := hs n
  nlinarith

variable [Fintype I]

/-- **The clusters of a sequence of maps `b_n : I → ℂ`.** -/
structure ClusterSystem (b : ℕ → I → ℂ) where
  /-- the clusters -/
  clusters : Finset (Finset I)
  /-- the index of the centre -/
  centre : Finset I → I
  /-- the limits of the normalized points -/
  w : Finset I → I → ℂ
  univ_mem : Finset.univ ∈ clusters
  nontrivial : ∀ C ∈ clusters, C.Nontrivial
  centre_mem : ∀ C ∈ clusters, centre C ∈ C
  nested : ∀ C ∈ clusters, ∀ C' ∈ clusters, C ⊆ C' ∨ C' ⊆ C ∨ Disjoint C C'
  small : ∀ C ∈ clusters, ∀ i ∈ C, ∀ j ∉ C,
    Tendsto (fun n => clusterDiam (b n) C / ‖b n i - b n j‖) atTop (𝓝 0)
  tendsto_w : ∀ C ∈ clusters, ∀ i ∈ C,
    Tendsto (fun n => (b n i - b n (centre C)) / (clusterDiam (b n) C : ℂ)) atTop (𝓝 (w C i))
  w_eq_iff : ∀ C ∈ clusters, ∀ i ∈ C, ∀ j ∈ C,
    w C i = w C j ↔ i = j ∨ ∃ C' ∈ clusters, C' ⊂ C ∧ i ∈ C' ∧ j ∈ C'

/-- **The clusters exist for a subsequence.** -/
theorem exists_clusterSystem [Nontrivial I] (b : ℕ → I → ℂ) (hb : ∀ n, Injective (b n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (ClusterSystem fun n => b (φ n)) := by
  classical
  let cen : Finset I → I := fun C => if h : C.Nonempty then h.choose else Classical.arbitrary I
  have hcen : ∀ C : Finset I, C.Nontrivial → cen C ∈ C := fun C hC => by
    simp only [cen, dif_pos hC.nonempty]; exact hC.nonempty.choose_spec
  -- the quantities which are to converge
  let F : ℕ → (Finset I × I → ℂ) × (Finset I × I × I → ℝ) := fun n =>
    (fun a => if a.2 ∈ a.1 ∧ a.1.Nontrivial then
        (b n a.2 - b n (cen a.1)) / (clusterDiam (b n) a.1 : ℂ) else 0,
      fun a => min 1 (clusterDiam (b n) a.1 / ‖b n a.2.1 - b n a.2.2‖))
  let K : Set ((Finset I × I → ℂ) × (Finset I × I × I → ℝ)) :=
    (univ.pi fun _ => closedBall 0 1) ×ˢ (univ.pi fun _ => Icc 0 1)
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_closedBall 0 1).prod
    (isCompact_univ_pi fun _ => isCompact_Icc)
  have hF : ∀ n, F n ∈ K := fun n => by
    refine ⟨fun a _ => ?_, fun a _ => ⟨le_min zero_le_one ?_, min_le_left _ _⟩⟩
    · simp only [F]
      split_ifs with h
      · have h1 := clusterDiam_pos (hb n) h.2
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg h1.le,
          div_le_one h1]
        exact dist_le_clusterDiam _ h.1 (hcen _ h.2)
      · exact mem_closedBall_self zero_le_one
    · exact div_nonneg (clusterDiam_nonneg _ _) (norm_nonneg _)
  obtain ⟨L, -, φ, hφ, hL⟩ := hK.tendsto_subseq hF
  refine ⟨φ, hφ, ⟨?_⟩⟩
  set β : ℕ → I → ℂ := fun n => b (φ n) with hβ
  have hβi : ∀ n, Injective (β n) := fun n => hb _
  have hL1 : ∀ C : Finset I, C.Nontrivial → ∀ i ∈ C, Tendsto
      (fun n => (β n i - β n (cen C)) / (clusterDiam (β n) C : ℂ)) atTop (𝓝 (L.1 (C, i))) := by
    intro C hC i hi
    have h1 := (tendsto_pi_nhds.1 ((continuous_fst.tendsto L).comp hL)) (C, i)
    refine h1.congr fun n => ?_
    simp only [comp_apply, F, if_pos (And.intro hi hC)]
    rfl
  have hL2 : ∀ (C : Finset I) (i j : I), L.2 (C, i, j) = 0 →
      Tendsto (fun n => clusterDiam (β n) C / ‖β n i - β n j‖) atTop (𝓝 0) := by
    intro C i j h0
    have h1 := (tendsto_pi_nhds.1 ((continuous_snd.tendsto L).comp hL)) (C, i, j)
    rw [h0] at h1
    refine h1.congr' ?_
    filter_upwards [h1.eventually_lt_const one_pos] with n hn
    exact min_eq_right (le_of_lt ((min_lt_iff.1 hn).resolve_left (lt_irrefl _)))
  have hL3 : ∀ (C : Finset I) (i j : I),
      Tendsto (fun n => clusterDiam (β n) C / ‖β n i - β n j‖) atTop (𝓝 0) → L.2 (C, i, j) = 0 := by
    intro C i j h0
    have h1 := (tendsto_pi_nhds.1 ((continuous_snd.tendsto L).comp hL)) (C, i, j)
    refine tendsto_nhds_unique h1 (h0.congr' ?_)
    filter_upwards [h0.eventually_lt_const one_pos] with n hn
    exact (min_eq_right hn.le).symm
  -- the differences of the normalized points
  have hdiff : ∀ C : Finset I, C.Nontrivial → ∀ i ∈ C, ∀ j ∈ C, Tendsto
      (fun n => ‖β n i - β n j‖ / clusterDiam (β n) C) atTop (𝓝 ‖L.1 (C, i) - L.1 (C, j)‖) := by
    intro C hC i hi j hj
    refine ((hL1 C hC i hi).sub (hL1 C hC j hj)).norm.congr fun n => ?_
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (clusterDiam_nonneg _ _)]
  let 𝒞 : Finset (Finset I) := Finset.univ.filter fun C =>
    C.Nontrivial ∧ ∀ i ∈ C, ∀ j ∉ C, L.2 (C, i, j) = 0
  have hmem : ∀ C, C ∈ 𝒞 ↔ C.Nontrivial ∧ ∀ i ∈ C, ∀ j ∉ C, L.2 (C, i, j) = 0 := fun C => by
    simp [𝒞]
  -- a strictly smaller cluster is relatively small
  have hsub : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, ∀ i ∈ C', ∀ l ∈ C, l ∉ C' → i ∈ C →
      Tendsto (fun n => clusterDiam (β n) C' / clusterDiam (β n) C) atTop (𝓝 0) := by
    intro C hC C' hC' i hi l hl hl' hiC
    refine squeeze_zero (fun n => div_nonneg (clusterDiam_nonneg _ _) (clusterDiam_nonneg _ _))
      (fun n => ?_) (hL2 _ _ _ (((hmem _).1 hC').2 i hi l hl'))
    exact div_le_div_of_nonneg_left (clusterDiam_nonneg _ _)
      (norm_pos_iff.2 (sub_ne_zero.2 ((hβi n).ne fun h => hl' (h ▸ hi))))
      (dist_le_clusterDiam _ hiC hl)
  refine
    { clusters := 𝒞
      centre := cen
      w := fun C i => L.1 (C, i)
      univ_mem := (hmem _).2 ⟨by simpa using Finset.univ_nontrivial, fun i _ j hj =>
        absurd (Finset.mem_univ j) hj⟩
      nontrivial := fun C hC => ((hmem C).1 hC).1
      centre_mem := fun C hC => hcen C ((hmem C).1 hC).1
      nested := ?_
      small := fun C hC i hi j hj => hL2 _ _ _ (((hmem C).1 hC).2 i hi j hj)
      tendsto_w := fun C hC i hi => hL1 C ((hmem C).1 hC).1 i hi
      w_eq_iff := ?_ }
  · intro C hC C' hC'
    by_contra! hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 h1
    obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h2
    obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.1 h3
    have h4 := (hsub C hC C' hC' i hi' x hx hx' hi).mul (hsub C' hC' C hC i hi y hy hy' hi')
    rw [mul_zero] at h4
    refine zero_ne_one (tendsto_nhds_unique h4 (tendsto_const_nhds.congr fun n => ?_))
    have h5 := clusterDiam_pos (hβi n) ((hmem C).1 hC).1
    have h6 := clusterDiam_pos (hβi n) ((hmem C').1 hC').1
    field_simp
  · intro C hC i hi j hj
    have hCn := ((hmem C).1 hC).1
    constructor
    · intro hw
      by_cases hij : i = j
      · exact Or.inl hij
      refine Or.inr ?_
      let E : Finset I := C.filter fun k => L.1 (C, k) = L.1 (C, i)
      have hE : ∀ k, k ∈ E ↔ k ∈ C ∧ L.1 (C, k) = L.1 (C, i) := fun k => Finset.mem_filter
      have hiE : i ∈ E := (hE i).2 ⟨hi, rfl⟩
      have hjE : j ∈ E := (hE j).2 ⟨hj, hw.symm⟩
      have hEr : Tendsto (fun n => clusterDiam (β n) E / clusterDiam (β n) C) atTop (𝓝 0) := by
        refine tendsto_clusterDiam_div (fun n => clusterDiam_pos (hβi n) hCn) fun k hk l hl => ?_
        have h1 := hdiff C hCn k ((hE k).1 hk).1 l ((hE l).1 hl).1
        rwa [((hE k).1 hk).2, ((hE l).1 hl).2, sub_self, norm_zero] at h1
      have hEC : E ⊂ C := by
        refine (Finset.filter_subset _ _).ssubset_of_ne fun h => ?_
        refine zero_ne_one (tendsto_nhds_unique hEr (tendsto_const_nhds.congr fun n => ?_))
        rw [show E = C from h, div_self (clusterDiam_pos (hβi n) hCn).ne']
      refine ⟨E, (hmem E).2 ⟨⟨i, hiE, j, hjE, hij⟩, fun k hk l hl => hL3 _ _ _ ?_⟩, hEC, hiE, hjE⟩
      have hkC := ((hE k).1 hk).1
      by_cases hlC : l ∈ C
      · have h1 : L.1 (C, k) - L.1 (C, l) ≠ 0 := fun h =>
          hl ((hE l).2 ⟨hlC, (sub_eq_zero.1 h).symm.trans ((hE k).1 hk).2⟩)
        have h2 := hEr.div (hdiff C hCn k hkC l hlC) (norm_ne_zero_iff.2 h1)
        rw [zero_div] at h2
        refine h2.congr fun n => ?_
        exact div_div_div_cancel_right₀ (clusterDiam_pos (hβi n) hCn).ne' _ _
      · refine squeeze_zero (fun n => div_nonneg (clusterDiam_nonneg _ _) (norm_nonneg _))
          (fun n => ?_) (hL2 _ _ _ (((hmem C).1 hC).2 k hkC l hlC))
        exact div_le_div_of_nonneg_right (clusterDiam_mono _ hEC.subset) (norm_nonneg _)
    · rintro (rfl | ⟨C', hC', hss, hi', hj'⟩)
      · rfl
      obtain ⟨l, hl, hl'⟩ := Finset.exists_of_ssubset hss
      have h1 := hsub C hC C' hC' i hi' l hl hl' hi
      have h2 : Tendsto (fun n => ‖β n i - β n j‖ / clusterDiam (β n) C) atTop (𝓝 0) :=
        squeeze_zero (fun n => div_nonneg (norm_nonneg _) (clusterDiam_nonneg _ _))
          (fun n => div_le_div_of_nonneg_right (dist_le_clusterDiam _ hi' hj')
            (clusterDiam_nonneg _ _)) h1
      exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique (hdiff C hCn i hi j hj) h2))

namespace ClusterSystem

variable {b : ℕ → I → ℂ} (𝔎 : ClusterSystem b)

/-- `r_{C'} / r_C → 0` for a cluster `C'` strictly inside `C`. -/
theorem diam_ratio {C C' : Finset I} (hC' : C' ∈ 𝔎.clusters) (h : C' ⊂ C)
    (hb : ∀ n, Injective (b n)) :
    Tendsto (fun n => clusterDiam (b n) C' / clusterDiam (b n) C) atTop (𝓝 0) := by
  obtain ⟨l, hl, hl'⟩ := Finset.exists_of_ssubset h
  have hi := 𝔎.centre_mem C' hC'
  refine squeeze_zero (fun n => div_nonneg (clusterDiam_nonneg _ _) (clusterDiam_nonneg _ _))
    (fun n => ?_) (𝔎.small C' hC' _ hi l hl')
  exact div_le_div_of_nonneg_left (clusterDiam_nonneg _ _)
    (norm_pos_iff.2 (sub_ne_zero.2 ((hb n).ne fun h => hl' (h ▸ hi))))
    (dist_le_clusterDiam _ (h.subset hi) hl)

/-- The least cluster containing a nonempty set. -/
theorem exists_least {A : Finset I} (hA : A.Nonempty) :
    ∃ C ∈ 𝔎.clusters, A ⊆ C ∧ ∀ C' ∈ 𝔎.clusters, A ⊆ C' → C ⊆ C' := by
  classical
  obtain ⟨C, hC, hmin⟩ := (𝔎.clusters.filter (A ⊆ ·)).exists_min_image Finset.card
    ⟨_, Finset.mem_filter.2 ⟨𝔎.univ_mem, Finset.subset_univ A⟩⟩
  obtain ⟨hC1, hC2⟩ := Finset.mem_filter.1 hC
  refine ⟨C, hC1, hC2, fun C' hC' hA' => ?_⟩
  rcases 𝔎.nested C hC1 C' hC' with h | h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmin C' (Finset.mem_filter.2 ⟨hC', hA'⟩))).ge
  · obtain ⟨a, ha⟩ := hA
    exact absurd (hA' ha) (Finset.disjoint_left.1 h (hC2 ha))

/-- The least cluster strictly containing a cluster `C ≠ I`. -/
theorem exists_parent {C : Finset I} (hC : C ∈ 𝔎.clusters) (hne : C ≠ Finset.univ) :
    ∃ C₁ ∈ 𝔎.clusters, C ⊂ C₁ ∧ ∀ C' ∈ 𝔎.clusters, C ⊂ C' → C₁ ⊆ C' := by
  classical
  obtain ⟨C₁, hC₁, hmin⟩ := (𝔎.clusters.filter (C ⊂ ·)).exists_min_image Finset.card
    ⟨_, Finset.mem_filter.2 ⟨𝔎.univ_mem, Finset.ssubset_univ_iff.2 hne⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hC₁
  refine ⟨C₁, h1, h2, fun C' hC' hs => ?_⟩
  rcases 𝔎.nested C₁ h1 C' hC' with h | h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmin C' (Finset.mem_filter.2 ⟨hC', hs⟩))).ge
  · exact absurd (hs.subset (𝔎.centre_mem C hC))
      (Finset.disjoint_left.1 h (h2.subset (𝔎.centre_mem C hC)))

/-- The normalized points lie in the closed unit disc. -/
theorem norm_w_le (hb : ∀ n, Injective (b n)) {C : Finset I} (hC : C ∈ 𝔎.clusters) {i : I}
    (hi : i ∈ C) : ‖𝔎.w C i‖ ≤ 1 := by
  refine le_of_tendsto (𝔎.tendsto_w C hC i hi).norm (Eventually.of_forall fun n => ?_)
  have h1 := clusterDiam_pos (hb n) (𝔎.nontrivial C hC)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1.le, div_le_one h1]
  exact dist_le_clusterDiam _ hi (𝔎.centre_mem C hC)

end ClusterSystem

end GWMemoir.General
