import GWMemoir.SaGoodLoc

/-!
# Local `H^k` gives the blocks of `H^{k,δ}(ℝ × S¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4) and the semi-norms of `H^{3,δ₀}_c(S, u*TQ)` (p. 66).

The class `SobInvAt` of `GWMemoir.SobInvChart` is local: at a point it asks for small cut-offs
in `H^{k,0}`.  The blocks of `H^{3,δ₀}_c` are global functions on the cylinder.  This file passes
from the first to the second for functions of compact support, by a partition of unity and the
change of charts `ChartChange.op` (Theorem 2.55):

* **`gwIsoIL_good`**: a function on the strip which vanishes off a compact `K` of the open strip
  `ℝ × (0, 1)` and is of class `SobInvAt k` at every point of `K` lies in `H^{k,δ}(ℝ × S¹)` for
  every weight `δ ≥ 0`.
* **`gwIsoIL_good_per`**: the same for a function which is `1`-periodic in `t` and vanishes for
  `s` off a compact interval; the part near `t = 0` is moved to the middle of the strip by the
  rotation `Neck.shH 0 (1/2)`.
* **`gwIsoIL_trH_eval`**: the circle average `[u]_σ` of an element of `H³` with a representative
  continuous near the circle `s = σ` is the integral of that representative over the circle.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Compact support in the open strip -/

section Compact

/-- The disc `|x - z| < ε/4` (euclidean) on which the cut-off of scale `ε` at `z` is `1`. -/
def gwIsoIL_U (z : ℝ × ℝ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {x | (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 < ε ^ 2 / 16}

/-- Its closure `|x - z| ≤ ε/4`. -/
def gwIsoIL_C (z : ℝ × ℝ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {x | (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 ≤ ε ^ 2 / 16}

lemma gwIsoIL_isOpen_U (z : ℝ × ℝ) (ε : ℝ) : IsOpen (gwIsoIL_U z ε) :=
  isOpen_lt (by fun_prop) continuous_const

lemma gwIsoIL_U_sub (z : ℝ × ℝ) (ε : ℝ) : gwIsoIL_U z ε ⊆ gwIsoIL_C z ε := fun _ hx => by
  simp only [gwIsoIL_U, gwIsoIL_C, mem_ofPred_eq] at hx ⊢
  exact hx.le

lemma gwIsoIL_mem_U (z : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) : z ∈ gwIsoIL_U z ε := by
  simp only [gwIsoIL_U, mem_ofPred_eq, sub_self]
  have : 0 < ε ^ 2 / 16 := by positivity
  simpa using this

lemma gwIsoIL_isCompact_C (z : ℝ × ℝ) (ε : ℝ) : IsCompact (gwIsoIL_C z ε) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := z) (r := |ε|)).subset fun x hx => ?_
  simp only [gwIsoIL_C, mem_ofPred_eq] at hx
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  have h1 : (x.1 - z.1) ^ 2 ≤ ε ^ 2 := by nlinarith [sq_nonneg (x.2 - z.2)]
  have h2 : (x.2 - z.2) ^ 2 ≤ ε ^ 2 := by nlinarith [sq_nonneg (x.1 - z.1)]
  exact ⟨sq_le_sq.1 h1, sq_le_sq.1 h2⟩

lemma gwIsoIL_abs_le {z x : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) (hx : x ∈ gwIsoIL_C z ε) :
    |x.1 - z.1| ≤ ε / 4 ∧ |x.2 - z.2| ≤ ε / 4 := by
  simp only [gwIsoIL_C, mem_ofPred_eq] at hx
  have h4 : 0 ≤ ε / 4 := by positivity
  have h1 : (x.1 - z.1) ^ 2 ≤ (ε / 4) ^ 2 := by nlinarith [sq_nonneg (x.2 - z.2)]
  have h2 : (x.2 - z.2) ^ 2 ≤ (ε / 4) ^ 2 := by nlinarith [sq_nonneg (x.1 - z.1)]
  exact ⟨abs_le.2 (abs_le_of_sq_le_sq' h1 h4), abs_le.2 (abs_le_of_sq_le_sq' h2 h4)⟩

/-- The inverse placement `x ↦ ε⁻¹ (x - z) + (0, 1/2)` maps `|x - z| ≤ ε/4` into the region where
the cut-off is `1`. -/
lemma gwIsoIL_plInv_mem {z x : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) (hx : x ∈ gwIsoIL_C z ε) :
    (sobInv_plInv saGL z ε x).1 ^ 2 + ((sobInv_plInv saGL z ε x).2 - 1 / 2) ^ 2 ≤ 1 / 16 := by
  simp only [gwIsoIL_C, mem_ofPred_eq] at hx
  simp only [sobInv_plInv, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
    Prod.smul_fst, Prod.smul_snd, add_zero, add_sub_cancel_right]
  have he : ε⁻¹ ^ 2 * ε ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
  have : (ε⁻¹ * (x.1 - z.1)) ^ 2 + (ε⁻¹ * (x.2 - z.2)) ^ 2 =
      ε⁻¹ ^ 2 * ((x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2) := by ring
  rw [this]
  calc ε⁻¹ ^ 2 * ((x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2) ≤ ε⁻¹ ^ 2 * (ε ^ 2 / 16) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 1 / 16 := by rw [mul_div_assoc', he]

lemma gwIsoIL_plInv_K {z x : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) (hx : x ∈ gwIsoIL_C z ε) :
    sobInv_plInv saGL z ε x ∈ sobInv_K := by
  have := gwIsoIL_plInv_mem hε hx
  simp only [sobInv_K, mem_ofPred_eq]
  linarith

lemma gwIsoIL_contDiff_plInv (z : ℝ × ℝ) (ε : ℝ) : ContDiff ℝ ∞ (sobInv_plInv saGL z ε) :=
  sobInv_contDiff_plInv saGL z ε

/-- The change of charts from `|x - z| ≤ ε/4` to the strip coordinates of the cut-off. -/
def gwIsoIL_D (z : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) (hC : gwIsoIL_C z ε ⊆ openStrip) :
    ChartChange where
  K := gwIsoIL_C z ε
  ψ := sobInv_plInv saGL z ε
  isCompact := gwIsoIL_isCompact_C z ε
  sub := hC
  smooth := gwIsoIL_contDiff_plInv z ε
  injOn := fun x _ y _ h => by
    have e := congrArg (sobInv_pl saGL z ε) h
    rwa [sobInv_pl_plInv saGL z hε.ne', sobInv_pl_plInv saGL z hε.ne'] at e
  det_ne := fun x _ => by
    refine det_ne_zero_of_injective' _ (sobInv_injective_fderiv (g := sobInv_pl saGL z ε)
      ((gwIsoIL_contDiff_plInv z ε).differentiable (by simp) x)
      ((sobInv_contDiff_pl saGL z ε).differentiable (by simp) _)
      (Eventually.of_forall fun y => sobInv_pl_plInv saGL z hε.ne' y))
  mapsTo := fun x hx => sobInv_K_sub (gwIsoIL_plInv_K hε hx)

/-- A small scale at a point of the open strip: the cut-off there is good and the disc
`|x - z| ≤ ε/4` lies in the open strip. -/
lemma gwIsoIL_exists_eps {k : ℕ} {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hz : z ∈ openStrip)
    (hF : SobInvAt saGL k F z) :
    ∃ ε > 0, gwIsoIL_C z ε ⊆ openStrip ∧
      SobInvGood k (sobInv_cut saGL F (ContinuousLinearMap.id ℝ ℝ) z ε) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_univ.prod isOpen_Ioo : IsOpen openStrip)) z hz
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r := nhdsWithin_le_nhds (gt_mem_nhds hr)
  obtain ⟨ε, ⟨hg, hεr⟩, hε⟩ := ((hF.2.and h1).and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun x hx => hball ?_, hg _⟩
  obtain ⟨h1, h2⟩ := gwIsoIL_abs_le hε hx
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by linarith, by linarith⟩

/-- On `|x - z| < ε/4` the cut-off at `z` of scale `ε`, read back, is `F`. -/
lemma gwIsoIL_cut_plInv {F : ℝ × ℝ → ℝ} {z x : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (hx : x ∈ gwIsoIL_C z ε) :
    sobInv_cut saGL F (ContinuousLinearMap.id ℝ ℝ) z ε (sobInv_plInv saGL z ε x) = F x := by
  simp only [sobInv_cut, sobInv_χ_eq_one (gwIsoIL_plInv_mem hε hx), one_mul,
    ContinuousLinearMap.id_apply, sobInv_pl_plInv saGL z hε.ne']

/-- **A function vanishing off a compact `K` of the open strip, of class `SobInvAt k` at every
point of `K`, lies in `H^{k,δ}(ℝ × S¹)` for every `δ ≥ 0`.** -/
theorem gwIsoIL_good {k : ℕ} {F : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ openStrip) (hF0 : ∀ x ∉ K, F x = 0) (hF : ∀ z ∈ K, SobInvAt saGL k F z)
    {δ : ℝ} (hδ : 0 ≤ δ) : ∃ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F := by
  classical
  choose! ε hε hC hgood using fun z (hz : z ∈ K) => gwIsoIL_exists_eps (hKs hz) (hF z hz)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K => gwIsoIL_U z.1 (ε z.1))
    (fun z => gwIsoIL_isOpen_U _ _)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, gwIsoIL_mem_U x (hε x hx)⟩)
  let ι := {z : K // z ∈ t}
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, ℝ × ℝ)) (ι := ι)
    hK.isClosed (fun i => gwIsoIL_U i.1.1 (ε i.1.1)) (fun i => gwIsoIL_isOpen_U _ _)
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (ht hx)
      obtain ⟨hit, hi'⟩ := mem_iUnion.1 hi
      exact mem_iUnion.2 ⟨⟨i, hit⟩, hi'⟩)
  have hfs : ∀ i, ContDiff ℝ ∞ (f i) := fun i => contMDiff_iff_contDiff.1 (f i).contMDiff
  have hfK : ∀ i : ι, tsupport (f i) ⊆ gwIsoIL_C i.1.1 (ε i.1.1) := fun i =>
    (hf i).trans (gwIsoIL_U_sub _ _)
  have hpiece : ∀ i : ι, ∃ v : H k hδ, (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => f i x * F x := by
    intro i
    have hz : i.1.1 ∈ K := i.1.2
    set z := i.1.1
    set D := gwIsoIL_D z (hε z hz) (hC z hz)
    obtain ⟨u, hu⟩ := hgood z hz
    refine ⟨ChartChange.op D k (le_refl (0 : ℝ)) (hfs i) (hfK i) hδ u, ?_⟩
    refine (ChartChange.coeFn_op (D := D) (hfs i) (hfK i) hδ u).trans
      ((ChartChange.comp_congr (D := D) (hfK i) hu).trans (Eventually.of_forall fun x => ?_))
    change f i x * sobInv_cut saGL F (ContinuousLinearMap.id ℝ ℝ) z (ε z)
      (sobInv_plInv saGL z (ε z) x) = f i x * F x
    by_cases hx : f i x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [gwIsoIL_cut_plInv (hε z hz) (hfK i (subset_tsupport _ hx))]
  choose v hv using hpiece
  refine ⟨∑ i ∈ Finset.univ, (1 : ℝ) • v i, (saG_val_sum hδ Finset.univ (fun _ => 1) v hv).trans
    (Eventually.of_forall fun x => ?_)⟩
  simp only [one_mul]
  by_cases hxK : x ∈ K
  · have h1 := f.sum_eq_one hxK
    rw [finsum_eq_sum_of_fintype] at h1
    rw [← Finset.sum_mul, h1, one_mul]
  · rw [hF0 x hxK]; simp

end Compact

/-! ## 2. Periodic functions of compact support in `s` -/

section Periodic

/-- **A function `1`-periodic in `t`, vanishing for `s ∉ [a, b]`, of class `SobInvAt k` at every
point, lies in `H^{k,δ}(ℝ × S¹)` for every `δ ≥ 0`.** -/
theorem gwIsoIL_good_per {k : ℕ} {F : ℝ × ℝ → ℝ} {a b : ℝ}
    (hper : ∀ s t (n : ℤ), F (s, t + n) = F (s, t)) (hF0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc a b → F x = 0)
    (hF : ∀ z, SobInvAt saGL k F z) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F := by
  obtain ⟨g, hg, hg0, hg1, -⟩ := exists_cutoff (a := 1 / 8) (c := 1 / 4) (d := 3 / 4) (b := 7 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g₂, hg₂, hg₂0, hg₂1, -⟩ := exists_cutoff (a := 1 / 16) (c := 1 / 8) (d := 7 / 8)
    (b := 15 / 16) (by norm_num) (by norm_num) (by norm_num)
  set h : ℝ → ℝ := fun t => 1 - g (t + 1 / 2) - g (t - 1 / 2) with hh
  have hhs : ContDiff ℝ ∞ h :=
    (contDiff_const.sub (hg.comp (contDiff_id.add contDiff_const))).sub
      (hg.comp (contDiff_id.sub contDiff_const))
  -- the middle part
  set F₁ : ℝ × ℝ → ℝ := fun x => g x.2 • F x with hF₁
  have hK₁ : IsCompact (Icc a b ×ˢ Icc (1 / 8 : ℝ) (7 / 8)) := isCompact_Icc.prod isCompact_Icc
  have hK₁s : Icc a b ×ˢ Icc (1 / 8 : ℝ) (7 / 8) ⊆ openStrip := fun x hx =>
    ⟨mem_univ _, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  obtain ⟨u₁, hu₁⟩ := gwIsoIL_good hK₁ hK₁s (F := F₁)
    (fun x hx => by
      simp only [mem_prod, not_and_or] at hx
      rcases hx with hx | hx
      · simp [hF₁, hF0 x hx]
      · have : g x.2 = 0 := by
          simp only [mem_Icc, not_and_or, not_le] at hx
          exact hg0 _ (hx.imp le_of_lt le_of_lt)
        simp [hF₁, this])
    (fun z _ => (hF z).smul (Eventually.of_forall fun y => (hg.comp contDiff_snd).contDiffAt)) hδ
  -- the part near `t = 0`, moved by `1/2`
  set F₂ : ℝ × ℝ → ℝ := fun x => (g₂ x.2 * h x.2) • F (x.1, x.2 + 1 / 2) with hF₂
  have hK₂ : IsCompact (Icc a b ×ˢ Icc (1 / 16 : ℝ) (15 / 16)) := isCompact_Icc.prod isCompact_Icc
  have hK₂s : Icc a b ×ˢ Icc (1 / 16 : ℝ) (15 / 16) ⊆ openStrip := fun x hx =>
    ⟨mem_univ _, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hsh : ∀ z, SobInvAt saGL k (fun x : ℝ × ℝ => F (x.1, x.2 + 1 / 2)) z := fun z => by
    have := (hF (z + (0, 1 / 2))).comp (L₁ := saGL) (ψ := fun x => x + (0, 1 / 2))
      (φ := fun x => x - (0, 1 / 2)) rfl (Eventually.of_forall fun y =>
        ⟨(contDiff_id.add contDiff_const).contDiffAt, by simp,
          differentiableAt_id.sub_const _⟩)
    refine this.congr (Eventually.of_forall fun x => ?_)
    change F (x + (0, 1 / 2)) = F (x.1, x.2 + 1 / 2)
    congr 1
    ext <;> simp
  obtain ⟨u₂, hu₂⟩ := gwIsoIL_good hK₂ hK₂s (F := F₂)
    (fun x hx => by
      simp only [mem_prod, not_and_or] at hx
      rcases hx with hx | hx
      · have : F (x.1, x.2 + 1 / 2) = 0 := hF0 (x.1, x.2 + 1 / 2) hx
        simp only [hF₂, this, smul_zero]
      · have : g₂ x.2 = 0 := by
          simp only [mem_Icc, not_and_or, not_le] at hx
          exact hg₂0 _ (hx.imp le_of_lt le_of_lt)
        simp [hF₂, this])
    (fun z _ => (hsh z).smul (Eventually.of_forall fun y =>
      ((hg₂.comp contDiff_snd).mul (hhs.comp contDiff_snd)).contDiffAt)) hδ
  refine ⟨u₁ + Neck.shH 0 (1 / 2) u₂, ?_⟩
  have hq := (Neck.measurePreserving_shT 0 (1 / 2)).quasiMeasurePreserving.ae_eq_comp hu₂
  filter_upwards [val_add_ae u₁ (Neck.shH 0 (1 / 2) u₂), hu₁, Neck.val_shH 0 (1 / 2) u₂, hq,
    Neck.ae_snd_mem] with x e1 e2 e3 e4 e5
  rw [e1, e2]
  change F₁ x + (valCLM k hδ (Neck.shH 0 (1 / 2) u₂) : ℝ × ℝ → ℝ) x = F x
  rw [e3]
  simp only [Function.comp_apply] at e4
  change F₁ x + (H.val u₂ : ℝ × ℝ → ℝ) (Neck.shT 0 (1 / 2) x) = F x
  rw [e4]
  obtain ⟨n, hn⟩ := Neck.rot_int (1 / 2) x.2
  have hr := Neck.rot_mem (1 / 2) x.2
  simp only [Neck.shT, sub_zero, hF₁, hF₂, smul_eq_mul]
  rw [hn]
  have e6 : F (x.1, x.2 - 1 / 2 + n + 1 / 2) = F x := by
    rw [show x.2 - 1 / 2 + n + 1 / 2 = x.2 + n by ring, hper]
  rw [e6]
  have hx2 := e5
  rw [hn] at hr
  simp only [mem_Ioc] at hx2 hr
  have hn' : n = 0 ∨ n = 1 := by
    have h1 : (-1 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 2 := by linarith
    have h1' : -1 < n := by exact_mod_cast h1
    have h2' : n < 2 := by exact_mod_cast h2
    omega
  suffices hsum : g x.2 + g₂ (x.2 - 1 / 2 + n) * h (x.2 - 1 / 2 + n) = 1 by
    linear_combination F x * hsum
  rcases hn' with rfl | rfl
  · -- `x.2 ∈ (1/2, 1]`
    simp only [Int.cast_zero, add_zero] at hr ⊢
    have hgm : g (x.2 - 1 / 2 - 1 / 2) = 0 := hg0 _ (Or.inl (by linarith))
    simp only [hh, sub_add_cancel, hgm, sub_zero]
    by_cases ht : 1 / 8 ≤ x.2 - 1 / 2
    · rw [(hg₂1 _ ⟨ht, by linarith⟩).1]; ring
    · rw [(hg1 x.2 ⟨by linarith, by linarith⟩).1]; ring
  · -- `x.2 ∈ (0, 1/2]`
    simp only [Int.cast_one] at hr ⊢
    have hgp : g (x.2 - 1 / 2 + 1 + 1 / 2) = 0 := hg0 _ (Or.inr (by linarith))
    have e7 : x.2 - 1 / 2 + 1 - 1 / 2 = x.2 := by ring
    simp only [hh, hgp, e7, sub_zero]
    by_cases ht : x.2 - 1 / 2 + 1 ≤ 7 / 8
    · rw [(hg₂1 _ ⟨by linarith, ht⟩).1]; ring
    · rw [(hg1 x.2 ⟨by linarith, by linarith⟩).1]; ring

end Periodic

/-! ## 3. The circle average of a continuous representative -/

section Trace

lemma gwIsoIL_eqOn_of_ae {f g : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOs : O ⊆ univ ×ˢ Ioc 0 1) (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (h : f =ᵐ[cyl] g) : EqOn f g O := by
  have h1 : f =ᵐ[(volume : Measure (ℝ × ℝ)).restrict O] g := by
    have : (volume : Measure (ℝ × ℝ)).restrict O ≤ cyl := by
      rw [cyl_eq_vol_restrict]
      exact Measure.restrict_mono hOs le_rfl
    exact Measure.AbsolutelyContinuous.ae_le (Measure.absolutelyContinuous_of_le this) h
  exact Measure.eqOn_open_of_ae_eq h1 hO hf hg

/-- **The circle average of an element of `H³` with a representative continuous near the
circle**: if `u` is represented by `f`, continuous on `(σ - 2, σ + 2) × (0, 1)`, then
`[u]_σ = ∫₀¹ f(σ, t) dt`. -/
theorem gwIsoIL_trH_eval {d : ℝ} {hd : 0 ≤ d} (hm : 1 ≤ 3) (σ : ℝ) (u : H 3 hd)
    {f : ℝ × ℝ → ℝ} (hu : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] f)
    (hf : ContinuousOn f (Ioo (σ - 2) (σ + 2) ×ˢ Ioo 0 1)) :
    Neck.trH hm σ u = ∫ t in Ioc (0 : ℝ) 1, f (σ, t) := by
  obtain ⟨g, gs, gt, hgc, hgsc, -, hg, hgs, -, hder⟩ := exists_C1_rep u
  have hds : (dvCLM 3 hd (Neck.p10 hm) u : ℝ × ℝ → ℝ) =ᵐ[cyl] gs := hgs
  simp only [Neck.trH, add_apply, ContinuousLinearMap.comp_apply,
    pairing_apply]
  set k1 := Neck.trK σ fun s => Neck.trCut (s - σ)
  set k2 := Neck.trK σ fun s => deriv Neck.trCut (s - σ)
  have hk1 : MemLp k1 2 cyl :=
    Neck.memLp_trK σ (Neck.contDiff_trCut.continuous.comp (continuous_sub_right σ))
  have hk2 : MemLp k2 2 cyl :=
    Neck.memLp_trK σ (Neck.continuous_deriv_trCut.comp (continuous_sub_right σ))
  have e1 : ∫ x, (dvCLM 3 hd (Neck.p10 hm) u : ℝ × ℝ → ℝ) x * k1 x ∂cyl =
      ∫ x, gs x * k1 x ∂cyl := integral_congr_ae (hds.mono fun x hx => by simp only [hx])
  have e2 : ∫ x, (valCLM 3 hd u : ℝ × ℝ → ℝ) x * k2 x ∂cyl = ∫ x, g x * k2 x ∂cyl :=
    integral_congr_ae (hg.mono fun x hx => by simp only [valCLM_apply]; rw [← hx]; rfl)
  rw [e1, e2]
  have i1 : Integrable (fun x => gs x * k1 x) cyl :=
    (((Lp.memLp (dvCLM 3 hd (Neck.p10 hm) u)).ae_eq hds).integrable_mul hk1)
  have i2 : Integrable (fun x => g x * k2 x) cyl :=
    (((Lp.memLp (H.val u)).ae_eq hg).integrable_mul hk2)
  set G' : ℝ → ℝ → ℝ := fun t s =>
    deriv Neck.trCut (s - σ) * g (s, t) + Neck.trCut (s - σ) * gs (s, t)
  have e3 : (fun x => gs x * k1 x + g x * k2 x) =
      fun x => (Icc (σ - 1) σ).indicator (G' x.2) x.1 := by
    funext x
    by_cases h : x.1 ∈ Icc (σ - 1) σ <;> simp [k1, k2, Neck.trK, h, G']
    ring
  rw [← integral_add i1 i2, e3]
  have hi : Integrable (fun x : ℝ × ℝ => (Icc (σ - 1) σ).indicator (G' x.2) x.1) cyl := by
    rw [← e3]; exact i1.add i2
  rw [cyl, integral_prod_symm _ hi]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    have h2 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ≠ 1 :=
      ae_restrict_of_ae (Measure.ae_ne volume 1)
    filter_upwards [h1, h2] with t ht ht'
    exact ⟨ht.1, lt_of_le_of_ne ht.2 ht'⟩
  filter_upwards [hae] with t ht
  have hder' : ∀ s, HasDerivAt (fun s => Neck.trCut (s - σ) * g (s, t)) (G' t s) s := by
    intro s
    have hp : HasDerivAt (fun s : ℝ => ((s, t) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    have hgd := (hder (s, t) ⟨mem_univ _, ht⟩).comp_hasDerivAt s hp
    have e : (gs (s, t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gt (s, t) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) = gs (s, t) := by
      simp
    rw [e] at hgd
    have := (HasDerivAt.comp_sub_const s σ
      ((Neck.contDiff_trCut.differentiable (by simp) _).hasDerivAt)).mul hgd
    exact this
  have hcont : Continuous (G' t) := by
    have h1 : Continuous fun s : ℝ => g (s, t) := hgc.comp (by fun_prop)
    have h2 : Continuous fun s : ℝ => gs (s, t) := hgsc.comp (by fun_prop)
    exact ((Neck.continuous_deriv_trCut.comp (continuous_sub_right σ)).mul h1).add
      ((Neck.contDiff_trCut.continuous.comp (continuous_sub_right σ)).mul h2)
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder' s)
      (hcont.intervalIntegrable _ _)]
  simp only [sub_self, Neck.trCut_zero, one_mul, sub_sub_cancel_left, Neck.trCut_neg_one,
    zero_mul, sub_zero]
  have hO : IsOpen (Ioo (σ - 2) (σ + 2) ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  have hOs : Ioo (σ - 2) (σ + 2) ×ˢ Ioo (0 : ℝ) 1 ⊆ univ ×ˢ Ioc 0 1 := fun x hx =>
    ⟨mem_univ _, hx.2.1, hx.2.2.le⟩
  have hmem : ((σ, t) : ℝ × ℝ) ∈ Ioo (σ - 2) (σ + 2) ×ˢ Ioo (0 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, ht⟩
  exact gwIsoIL_eqOn_of_ae hO hOs hgc.continuousOn hf (hg.symm.trans hu) hmem

end Trace

end GWMemoir
