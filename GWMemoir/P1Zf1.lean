import GWMemoir.P1Sol3
import GWMemoir.P1NGluArea
import GWMemoir.AreaQInj
import GWMemoir.NcMSphere

/-!
# The area of a map into `S²` under a uniformly small change

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4, 1.5
(pp. 3–5): the area `∫_C u*ω` of a map of class `(3, δ)` on a domain component `C`, and the
homology class of a stable map.  For the target `S²` this file proves that the area on a component
depends on the homotopy class only, in the following form.

Let `w, h : S → S²` be continuous with `w(y) ≠ -h(y)` on `C`, `h` of class `C¹` on `C`, `w` of
class `C¹` on `C` off a finite set `P` with power decay at the points of `P`.  Then

  `∫_C w*ω = ∫_C h*ω`,

and the same for `M ∘ w`, `M ∘ h` with `M : S² → S²` smooth and injective.

* `p1zfN a b t`: the point `((1 - t) a + t b) / |(1 - t) a + t b|` of the arc from `a` to `b`.
* `p1zf_hemi`: `M` maps the hemisphere `{⟨m, y⟩ > 0}` into a ball of one chart of `S²`.
* `p1zf_area_comp_eq_C1`: the case `P = ∅`, by a partition of unity: the maps
  `N(w, h, Σ_{i ∈ s} ρ_i)` have equal areas for all finite `s` (`p1na_area_eq_of_chart`).
* **`p1zf_area_comp_eq`**: the case of a finite set `P`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. The arc from `a` to `b` -/

/-- The point `((1 - t) a + t b) / |(1 - t) a + t b|` of `S²`. -/
def p1zfN (a b : S2) (t : ℝ) : S2 := retr ((1 - t) • (a : E3) + t • (b : E3))

/-- The segment from `a` to `b ≠ -a` does not meet `0`. -/
lemma p1zf_ne_zero {a b : S2} (h : a ≠ -b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • (a : E3) + t • (b : E3) ≠ 0 := by
  intro h0
  have h1 : (1 - t) • (a : E3) = -(t • (b : E3)) := eq_neg_of_add_eq_zero_left h0
  have h2 := congrArg norm h1
  rw [norm_neg, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
    mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]),
    abs_of_nonneg ht.1] at h2
  have ht2 : t = 1 / 2 := by linarith
  subst ht2
  apply h
  apply Subtype.ext
  rw [coe_neg_sphere]
  have h3 : (1 / 2 : ℝ) • (a : E3) = (1 / 2 : ℝ) • (-(b : E3)) := by
    rw [smul_neg, ← h1]; norm_num
  exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h3

@[simp] lemma p1zfN_zero (a b : S2) : p1zfN a b 0 = a := by
  simp [p1zfN, retr_coe]

@[simp] lemma p1zfN_one (a b : S2) : p1zfN a b 1 = b := by
  simp [p1zfN, retr_coe]

/-- The arc lies in every open hemisphere that contains its ends. -/
lemma p1zfN_inner {a b : S2} {m : E3} (ha : 0 < inner ℝ m (a : E3)) (hb : 0 < inner ℝ m (b : E3))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < inner ℝ m ((p1zfN a b t : S2) : E3) := by
  have hpos : 0 < inner ℝ m ((1 - t) • (a : E3) + t • (b : E3)) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; simpa using ha
    · have h1 := mul_pos h hb
      have h2 := mul_nonneg (sub_nonneg.2 ht.2) ha.le
      linarith
  have hne : (1 - t) • (a : E3) + t • (b : E3) ≠ 0 := fun h0 => by
    rw [h0, inner_zero_right] at hpos; exact lt_irrefl _ hpos
  rw [p1zfN, ncM_retr_coe hne, inner_smul_right]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) hpos

/-- The arc from `a` to `b ≠ -a` does not meet `-b`. -/
lemma p1zfN_ne {a b : S2} (h : a ≠ -b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p1zfN a b t ≠ -b := by
  have hm : 0 < 1 + inner ℝ (b : E3) (a : E3) := p1ngA_inner_pos h
  have hbb : inner ℝ (b : E3) (b : E3) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have haa : inner ℝ (a : E3) (a : E3) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have h1 := p1zfN_inner (a := a) (b := b) (m := (a : E3) + (b : E3))
    (by rw [inner_add_left, haa]; exact hm)
    (by rw [inner_add_left, hbb, real_inner_comm]; linarith) ht
  intro h2
  rw [h2, coe_neg_sphere, inner_neg_right, inner_add_left, hbb, real_inner_comm] at h1
  linarith

/-! ## 2. A hemisphere and one chart -/

/-- **A smooth injective `M : S² → S²` maps every open hemisphere into a ball of one chart.** -/
lemma p1zf_hemi {M : S2 → S2} (hM : Continuous M) (hMi : Injective M) {m : E3} (hm : m ≠ 0) :
    ∃ (q : S2) (R : ℝ), ∀ y : S2, 0 < inner ℝ m (y : E3) →
      M y ∈ (extChartAt 𝓘(ℝ, E2) q).source ∧ extChartAt 𝓘(ℝ, E2) q (M y) ∈ ball (0 : E2) R := by
  set n : S2 := retr m with hn
  have hncoe : (n : E3) = ‖m‖⁻¹ • m := ncM_retr_coe hm
  set q : S2 := -M (-n) with hq
  set K : Set S2 := {y | 0 ≤ inner ℝ m (y : E3)} with hK
  have hKc : IsCompact K :=
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).isCompact
  have hsrc : ∀ y ∈ K, M y ∈ (extChartAt 𝓘(ℝ, E2) q).source := fun y hy => by
    rw [p1ngA_source, hq, neg_neg]
    intro h
    have hyn : y = -n := hMi h
    have h1 : (0 : ℝ) ≤ inner ℝ m (y : E3) := hy
    rw [hyn, coe_neg_sphere, hncoe, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq] at h1
    have h2 : 0 < ‖m‖⁻¹ * ‖m‖ ^ 2 := by
      have := norm_pos_iff.2 hm
      positivity
    linarith
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => extChartAt 𝓘(ℝ, E2) q (M y))
    ((continuousOn_extChartAt q).comp hM.continuousOn hsrc)
  refine ⟨q, C + 1, fun y hy => ⟨hsrc y hy.le, ?_⟩⟩
  rw [mem_ball_zero_iff]
  exact (hC y hy.le).trans_lt (lt_add_one _)

/-! ## 3. The comparison of areas -/

section Area

variable {m : ℕ} (X : NodalSurface m)

/-- The interpolated map is `C¹` where both maps are. -/
lemma p1zfN_contMDiffAt {w h : X.S → S2} {σ : X.S → ℝ} {y : X.S}
    (hw : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w y) (hh : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 h y)
    (hσ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 σ y) (hσ1 : σ y ∈ Icc (0 : ℝ) 1) (hne : w y ≠ -h y) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => p1zfN (w z) (h z) (σ z)) y := by
  have hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) 1 (Subtype.val : S2 → E3) :=
    contMDiff_coe_sphere (n := 2)
  have hw' : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) 1 (fun z => ((w z : S2) : E3)) y :=
    hc.contMDiffAt.comp y hw
  have hh' : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) 1 (fun z => ((h z : S2) : E3)) y :=
    hc.contMDiffAt.comp y hh
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) 1
      (fun z => (1 - σ z) • ((w z : S2) : E3) + σ z • ((h z : S2) : E3)) y :=
    ((contMDiffAt_const.sub hσ).smul hw').add (hσ.smul hh')
  exact ((ncM_contMDiffAt_retr (p1zf_ne_zero hne hσ1)).of_le (by simp)).comp y h1

variable {X} {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M) (hMi : Injective M)
  {w h : X.S → S2}

include hM hMi in
/-- **One step**: two interpolations `N(w, h, σ)`, `N(w, h, σ')` which agree off a closed set `K`
have equal area, if `w` and `h` map an open set `U ⊇ K` into one open hemisphere. -/
lemma p1zf_area_step {x : X.S} {σ σ' : X.S → ℝ} {K U : Set X.S} (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K ⊆ U) {n : E3} (hn : n ≠ 0) (hwn : ∀ y ∈ U, 0 < inner ℝ n ((w y : S2) : E3))
    (hhn : ∀ y ∈ U, 0 < inner ℝ n ((h y : S2) : E3)) (hwU : ContinuousOn w U)
    (hhU : ContinuousOn h U) {P : Finset X.S} (hPU : ∀ p ∈ P, p ∈ U)
    (hσc : Continuous σ) (hσ : ∀ y, σ y ∈ Icc (0 : ℝ) 1) (hσ' : ∀ y, σ' y ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ y ∈ U, y ∉ P → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => p1zfN (w z) (h z) (σ z)) y)
    (hdec : ∀ p ∈ P, ∀ q : S2, M (p1zfN (w p) (h p) (σ p)) ∈ (extChartAt 𝓘(ℝ, E2) q).source →
      AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E2) q (M (p1zfN (w z) (h z) (σ z)))) ∘ X.areaPt p)
        (extChartAt 𝓘(ℝ, E2) p p))
    (h2 : ∀ y ∈ connectedComponent x,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => p1zfN (w z) (h z) (σ' z)) y)
    (heq : ∀ y ∈ connectedComponent x, y ∉ K → σ y = σ' y) :
    X.area omS2 (fun z => M (p1zfN (w z) (h z) (σ z))) x =
      X.area omS2 (fun z => M (p1zfN (w z) (h z) (σ' z))) x := by
  obtain ⟨q, R, hq⟩ := p1zf_hemi hM.continuous hMi hn
  have hin : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, 0 < inner ℝ n ((p1zfN (w y) (h y) t : S2) : E3) :=
    fun y hy t ht => p1zfN_inner (hwn y hy) (hhn y hy) ht
  have hcont : ContinuousOn (fun z => M (p1zfN (w z) (h z) (σ z))) U := by
    intro y hy
    have hne : (1 - σ y) • ((w y : S2) : E3) + σ y • ((h y : S2) : E3) ≠ 0 := by
      intro h0
      have := hin y hy (σ y) (hσ y)
      have h3 : 0 < inner ℝ n ((1 - σ y) • ((w y : S2) : E3) + σ y • ((h y : S2) : E3)) := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        rcases eq_or_lt_of_le (hσ y).1 with h | h
        · rw [← h]; simpa using hwn y hy
        · have e1 := mul_pos h (hhn y hy)
          have e2 := mul_nonneg (sub_nonneg.2 (hσ y).2) (hwn y hy).le
          linarith
      rw [h0, inner_zero_right] at h3
      exact lt_irrefl _ h3
    have hw' : ContinuousAt (fun z => ((w z : S2) : E3)) y :=
      continuous_subtype_val.continuousAt.comp (hwU.continuousAt (hU.mem_nhds hy))
    have hh' : ContinuousAt (fun z => ((h z : S2) : E3)) y :=
      continuous_subtype_val.continuousAt.comp (hhU.continuousAt (hU.mem_nhds hy))
    have h1 : ContinuousAt
        (fun z => (1 - σ z) • ((w z : S2) : E3) + σ z • ((h z : S2) : E3)) y :=
      ((continuousAt_const.sub hσc.continuousAt).smul hw').add (hσc.continuousAt.smul hh')
    exact (hM.continuous.continuousAt.comp
      (ContinuousAt.comp (g := retr)
        (f := fun z => (1 - σ z) • ((w z : S2) : E3) + σ z • ((h z : S2) : E3))
        (ncM_contMDiffAt_retr hne).continuousAt h1)).continuousWithinAt
  refine p1na_area_eq_of_chart X omS2 q (c := (0 : E2)) (R := R)
    (by rw [S2_target]; exact subset_univ _) x hK hU hKU hPU hcont
    (fun y hy hyP => ((hM.of_le (by simp)).contMDiffAt).comp y (h1 y hy hyP))
    (fun p hp => hdec p hp q (hq _ (hin p (hPU p hp) _ (hσ p))).1)
    (fun y hy => (hq _ (hin y hy _ (hσ y))).1) (fun y hy => (hq _ (hin y hy _ (hσ y))).2)
    (fun y hy => ((hM.of_le (by simp)).contMDiffAt).comp y (h2 y hy))
    (fun y hy => (hq _ (hin y hy _ (hσ' y))).1) (fun y hy => (hq _ (hin y hy _ (hσ' y))).2)
    (fun y hy hyK => by simp only [heq y hy hyK])

/-- Near a point where `w ≠ -h` both maps lie in one open hemisphere. -/
lemma p1zf_exists_hemi {y : X.S} (hw : ContinuousAt w y) (hh : ContinuousAt h y)
    (hne : w y ≠ -h y) : ∃ n : E3, n ≠ 0 ∧ ∀ᶠ z in 𝓝 y,
      0 < inner ℝ n ((w z : S2) : E3) ∧ 0 < inner ℝ n ((h z : S2) : E3) := by
  have hm : 0 < 1 + inner ℝ ((h y : S2) : E3) ((w y : S2) : E3) := p1ngA_inner_pos hne
  have hone : ∀ a : S2, inner ℝ (a : E3) (a : E3) = (1 : ℝ) := fun a => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  set n : E3 := ((w y : S2) : E3) + ((h y : S2) : E3) with hn
  have h1 : 0 < inner ℝ n ((w y : S2) : E3) := by rw [hn, inner_add_left, hone]; exact hm
  have h2 : 0 < inner ℝ n ((h y : S2) : E3) := by
    rw [hn, inner_add_left, hone, real_inner_comm]; linarith
  refine ⟨n, fun h0 => by rw [h0, inner_zero_left] at h1; exact lt_irrefl _ h1, ?_⟩
  have c1 : ContinuousAt (fun z => inner ℝ n ((w z : S2) : E3)) y :=
    continuousAt_const.inner (continuous_subtype_val.continuousAt.comp hw)
  have c2 : ContinuousAt (fun z => inner ℝ n ((h z : S2) : E3)) y :=
    continuousAt_const.inner (continuous_subtype_val.continuousAt.comp hh)
  exact (c1.eventually (lt_mem_nhds h1)).and (c2.eventually (lt_mem_nhds h2))

include hM hMi in
/-- **Homotopy invariance of the area, `C¹` maps**: if `w, h` are `C¹` on the component `C` and
`w(y) ≠ -h(y)` there, then `∫_C (M ∘ w)*ω = ∫_C (M ∘ h)*ω`. -/
theorem p1zf_area_comp_eq_C1 (x : X.S)
    (hw : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w y)
    (hh : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 h y)
    (hne : ∀ y ∈ connectedComponent x, w y ≠ -h y) :
    X.area omS2 (fun z => M (w z)) x = X.area omS2 (fun z => M (h z)) x := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hCc : IsClosed C := isClosed_connectedComponent
  -- the cover: hemispheres on `C`, and the complement of `C`
  have hex : ∀ y : X.S, ∃ U : Set X.S, IsOpen U ∧ y ∈ U ∧ ((U ∩ C = ∅) ∨ (U ⊆ C ∧
      ∃ n : E3, n ≠ 0 ∧ ∀ z ∈ U, 0 < inner ℝ n ((w z : S2) : E3) ∧
        0 < inner ℝ n ((h z : S2) : E3))) := by
    intro y
    by_cases hy : y ∈ C
    · obtain ⟨n, hn, hev⟩ := p1zf_exists_hemi (hw y hy).continuousAt (hh y hy).continuousAt
        (hne y hy)
      obtain ⟨V, hV, hVo, hyV⟩ := _root_.eventually_nhds_iff.1 hev
      exact ⟨V ∩ C, hVo.inter hCo, ⟨hyV, hy⟩, Or.inr ⟨inter_subset_right, n, hn,
        fun z hz => hV z hz.1⟩⟩
    · exact ⟨Cᶜ, hCc.isOpen_compl, hy, Or.inl (by simp)⟩
  choose U hUo hyU hU using hex
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) isClosed_univ U hUo
    (fun y _ => mem_iUnion.2 ⟨y, hyU y⟩)
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  set s₀ := hfin.toFinset with hs₀
  have hz : ∀ i ∉ s₀, ∀ z, ρ i z = 0 := by
    intro i hi z
    by_contra h'
    exact hi (hfin.mem_toFinset.2 ⟨z, h'⟩)
  have hsum1 : ∀ z, ∑ i ∈ s₀, ρ i z = 1 := fun z => by
    rw [← ρ.sum_eq_one (mem_univ z)]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro i hi
    exact hfin.mem_toFinset.2 ⟨z, hi⟩
  set σ : Finset X.S → X.S → ℝ := fun s z => ∑ i ∈ s, ρ i z with hσdef
  have hσs : ∀ s, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (σ s) := fun s =>
    ContMDiff.sum fun i _ => (ρ i).contMDiff
  have hσ01 : ∀ s ⊆ s₀, ∀ z, σ s z ∈ Icc (0 : ℝ) 1 := fun s hs z =>
    ⟨Finset.sum_nonneg fun i _ => ρ.nonneg i z, by
      rw [← hsum1 z]; exact Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => ρ.nonneg i z⟩
  have hC1 : ∀ s ⊆ s₀, ∀ y ∈ C,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => p1zfN (w z) (h z) (σ s z)) y := fun s hs y hy =>
    p1zfN_contMDiffAt X (hw y hy) (hh y hy) (((hσs s).of_le (by simp)).contMDiffAt)
      (hσ01 s hs y) (hne y hy)
  have key : ∀ s : Finset X.S, s ⊆ s₀ →
      X.area omS2 (fun z => M (w z)) x =
        X.area omS2 (fun z => M (p1zfN (w z) (h z) (σ s z))) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [hσdef]
    | insert i s hi ih =>
      intro hs
      have hss : s ⊆ s₀ := (Finset.subset_insert i s).trans hs
      rw [ih hss]
      have hins : ∀ z, σ (insert i s) z = ρ i z + σ s z := fun z => Finset.sum_insert hi
      rcases hU i with he | ⟨hUC, n, hn, hnU⟩
      · refine p1na_area_congr X omS2 x fun y hy => ?_
        have h0 : ρ i y = 0 := by
          by_contra h0
          have : y ∈ U i ∩ C := ⟨hρ i (subset_tsupport _ h0), hy⟩
          rw [he] at this
          exact this
        simp only [hins, h0, zero_add]
      · refine p1zf_area_step hM hMi (K := tsupport (ρ i)) (U := U i) (P := ∅)
          (isClosed_tsupport _) (hUo i) (hρ i) hn (fun y hy => (hnU y hy).1)
          (fun y hy => (hnU y hy).2)
          (fun y hy => (hw y (hUC hy)).continuousAt.continuousWithinAt)
          (fun y hy => (hh y (hUC hy)).continuousAt.continuousWithinAt)
          (fun p hp => absurd hp (Finset.notMem_empty p)) (hσs s).continuous (hσ01 s hss)
          (hσ01 _ hs) (fun y hy _ => hC1 s hss y (hUC hy))
          (fun p hp => absurd hp (Finset.notMem_empty p)) (hC1 _ hs) fun y _ hyK => ?_
        rw [hins, image_eq_zero_of_notMem_tsupport hyK, zero_add]
  rw [key s₀ (Finset.Subset.refl _)]
  refine p1na_area_congr X omS2 x fun y _ => ?_
  have : σ s₀ y = 1 := hsum1 y
  simp only [this, p1zfN_one]

include hM hMi in
/-- **Homotopy invariance of the area.**  Let `w, h : S → S²` be continuous with `w(y) ≠ -h(y)`
on the component `C`, `h` of class `C¹` on `C`, `w` of class `C¹` on `C` off the finite set `P`,
with power decay of the chart readings of `M ∘ w` at the points of `P`; let the values of `w` and
`h` on `P` lie in one open hemisphere.  Then `∫_C (M ∘ w)*ω = ∫_C (M ∘ h)*ω`. -/
theorem p1zf_area_comp_eq (x : X.S) (hwc : Continuous w) (hhc : Continuous h) {P : Finset X.S}
    (hPC : ∀ p ∈ P, p ∈ connectedComponent x)
    (hw : ∀ y ∈ connectedComponent x, y ∉ P → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w y)
    (hdec : ∀ p ∈ P, ∀ q : S2, M (w p) ∈ (extChartAt 𝓘(ℝ, E2) q).source →
      AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E2) q (M (w z))) ∘ X.areaPt p)
        (extChartAt 𝓘(ℝ, E2) p p))
    (hh : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 h y)
    (hne : ∀ y ∈ connectedComponent x, w y ≠ -h y) {n : E3} (hn : n ≠ 0)
    (hP : ∀ p ∈ P, 0 < inner ℝ n ((w p : S2) : E3) ∧ 0 < inner ℝ n ((h p : S2) : E3)) :
    X.area omS2 (fun z => M (w z)) x = X.area omS2 (fun z => M (h z)) x := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hCo : IsOpen (connectedComponent x) := isOpen_connectedComponent
  set U : Set X.S := {y | 0 < inner ℝ n ((w y : S2) : E3)} ∩ {y | 0 < inner ℝ n ((h y : S2) : E3)} ∩
    connectedComponent x with hUdef
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const (continuous_const.inner (continuous_subtype_val.comp hwc))).inter
      (isOpen_lt continuous_const (continuous_const.inner (continuous_subtype_val.comp hhc)))).inter
      hCo
  have hPU : ∀ p ∈ P, p ∈ U := fun p hp => ⟨hP p hp, hPC p hp⟩
  obtain ⟨θ, hθ, hθ1, hθU, hθ01⟩ := p1na_exists_cutoff X P.finite_toSet.isClosed hU
    (fun p hp => hPU p hp)
  have h1 : ∀ y ∈ connectedComponent x,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => p1zfN (w z) (h z) (θ z)) y := by
    intro y hy
    by_cases hyP : y ∈ P
    · refine (hh y hy).congr_of_eventuallyEq ?_
      filter_upwards [hθ1 y hyP] with z hz
      rw [hz, p1zfN_one]
    · exact p1zfN_contMDiffAt X (hw y hy hyP) (hh y hy) ((hθ.of_le (by simp)).contMDiffAt)
        (hθ01 y) (hne y hy)
  have e1 : X.area omS2 (fun z => M (w z)) x =
      X.area omS2 (fun z => M (p1zfN (w z) (h z) (θ z))) x := by
    have := p1zf_area_step hM hMi (x := x) (w := w) (h := h) (σ := fun _ => 0) (σ' := θ)
      (isClosed_tsupport θ) hU hθU hn (fun y hy => hy.1.1) (fun y hy => hy.1.2) hwc.continuousOn
      hhc.continuousOn hPU continuous_const (fun _ => ⟨le_rfl, zero_le_one⟩) hθ01
      (fun y hy hyP => by simpa only [p1zfN_zero] using hw y hy.2 hyP)
      (fun p hp q hq => by
        simp only [p1zfN_zero] at hq ⊢
        exact hdec p hp q hq) h1
      (fun y _ hy => (image_eq_zero_of_notMem_tsupport hy).symm)
    simpa only [p1zfN_zero] using this
  rw [e1]
  exact p1zf_area_comp_eq_C1 hM hMi x h1 hh fun y hy => p1zfN_ne (hne y hy) (hθ01 y)

end Area

end GWMemoir
