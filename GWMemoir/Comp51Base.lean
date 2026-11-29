import GWMemoir.Reparam255Deriv

/-!
# Theorem 5.1, part 1: the change of variables for maps of the whole cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, Theorem 5.1
(p. 137) and its proof, estimates (5.15)–(5.16) (p. 140–141).

The library's functions on the cylinder `ℝ × S¹` are functions of `(s, t) ∈ ℝ²` read on the strip
`ℝ × (0, 1]` (the measure `cyl`).  A map of the cylinder is given by a lift
`ψ : ℝ² → ℝ²` with `ψ(s, t + 1) = ψ(s, t) + (0, 1)`, and it acts on the strip coordinates through
`ψ̄(x) = (ψ₁(x), rot₀ ψ₂(x))`, `rot₀ t ∈ (0, 1]` the representative of `t` mod `1`
(`c51_bar`).  This is the form `tr257_cylMap` of the maps of Theorem 2.57.

**The conditions** (`c51_Cond ψ`): `ψ` smooth, `1`-periodic as above, injective modulo `ℤ (0,1)`
(the map of the cylinder is injective), `|det Dψ| ≥ c > 0` everywhere, and `|ψ₁(x) - x₁| ≤ M`
everywhere.  For `φ = id + d + r` with `r` and `Dr` bounded and `φ` a diffeomorphism these are
the estimates (5.16a), (5.16b) of the memoir.

* `c51_vol_le`: on a measurable set `A` which meets every orbit `y + ℤ (0,1)` at most once, a
  periodic set `S` has `vol(A ∩ S) ≤ cyl(S)`;
* **`c51_map_le`**: `ψ̄_* cyl ≤ c⁻¹ · cyl`, by the change of variables on the strip;
* `c51_compMul ψ b`: for `b` continuous and bounded, `f ↦ b · (f ∘ ψ̄)` on `L²(ℝ × S¹)`, with the
  bound `‖b · (f ∘ ψ̄)‖ ≤ B κ(c) ‖f‖` (`c51_norm_compMul_le`), `κ(c) = (c⁻¹)^{1/2}`;
* `c51_wtRatio`: the weight `e^{δ|s|}` changes by at most `e^{δ M}` under `ψ̄`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.Comp51

open GWMemoir.Neck (rot rot_of_mem rot_int rot_rot measurePreserving_rot)

/-! ## 1. The map on the strip coordinates -/

/-- `t ↦ rot₀ t ∈ (0, 1]` in the second coordinate. -/
def c51_w (y : ℝ × ℝ) : ℝ × ℝ := (y.1, rot 0 y.2)

/-- The map `ψ̄ = (ψ₁, rot₀ ψ₂)` of the strip coordinates. -/
def c51_bar (ψ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ := c51_w (ψ x)

lemma measurable_rot0 : Measurable (rot 0) := (measurePreserving_rot 0).measurable

lemma measurable_c51_w : Measurable c51_w :=
  measurable_fst.prodMk (measurable_rot0.comp measurable_snd)

lemma measurable_c51_bar {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : Continuous ψ) : Measurable (c51_bar ψ) :=
  measurable_c51_w.comp hψ.measurable

lemma rot0_add_int (t : ℝ) (k : ℤ) : rot 0 (t + k) = rot 0 t := by
  simp only [GWMemoir.Neck.rot]
  congr 1
  rw [AddCircle.coe_add]
  simp

lemma rot0_rot0 (t : ℝ) : rot 0 (rot 0 t) = rot 0 t := by
  rw [rot_rot, add_zero]

lemma rot0_mem (t : ℝ) : rot 0 t ∈ Ioc (0 : ℝ) 1 := GWMemoir.Neck.rot_mem 0 t

lemma rot0_eq (t : ℝ) : ∃ k : ℤ, rot 0 t = t + k := by
  obtain ⟨k, hk⟩ := rot_int 0 t
  exact ⟨k, by rw [hk]; ring⟩

/-- The strip `ℝ × (0, 1]`. -/
abbrev strip : Set (ℝ × ℝ) := univ ×ˢ Ioc (0 : ℝ) 1

lemma c51_w_of_mem {y : ℝ × ℝ} (hy : y ∈ strip) : c51_w y = y := by
  simp only [c51_w, rot_of_mem hy.2]

lemma c51_w_mem (y : ℝ × ℝ) : c51_w y ∈ strip := ⟨mem_univ _, rot0_mem _⟩

lemma measurableSet_strip : MeasurableSet strip := MeasurableSet.univ.prod measurableSet_Ioc

/-! ## 2. The conditions -/

/-- `ψ` is injective modulo `ℤ (0, 1)`: the map of the cylinder it induces is injective. -/
def c51_InjMod (ψ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ x y : ℝ × ℝ, ∀ k : ℤ, ψ x = ψ y + (0, (k : ℝ)) → ∃ k' : ℤ, x = y + (0, (k' : ℝ))

/-- `ψ(s, t + 1) = ψ(s, t) + (0, 1)`. -/
def c51_Per (ψ : ℝ × ℝ → ℝ × ℝ) : Prop := ∀ s t : ℝ, ψ (s, t + 1) = ψ (s, t) + (0, 1)

/-- **The conditions on `ψ`** (`c51_Cond ψ c M`). -/
structure c51_Cond (ψ : ℝ × ℝ → ℝ × ℝ) (c M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  per : c51_Per ψ
  inj : c51_InjMod ψ
  c_pos : 0 < c
  det : ∀ x, c ≤ |(fderiv ℝ ψ x).det|
  disp : ∀ x, |(ψ x).1 - x.1| ≤ M

lemma c51_Per.int {ψ : ℝ × ℝ → ℝ × ℝ} (h : c51_Per ψ) (s t : ℝ) :
    ∀ k : ℤ, ψ (s, t + k) = ψ (s, t) + (0, (k : ℝ)) := by
  have hn : ∀ n : ℕ, ∀ t, ψ (s, t + n) = ψ (s, t) + (0, (n : ℝ)) := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have := h s (t + n)
      rw [ih t] at this
      rw [Nat.cast_succ, ← add_assoc, this, Prod.add_def, Prod.add_def, Prod.add_def]
      simp only [add_zero, Prod.mk.injEq, true_and]
      ring
  intro k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hn n t
  · have := hn n (t - n)
    simp only [sub_add_cancel] at this
    rw [show t + ((-(n : ℤ) : ℤ) : ℝ) = t - n by push_cast; ring, this]
    ext <;> simp

/-- Two points of the strip which differ by an integer multiple of `(0, 1)` agree. -/
lemma eq_of_strip {x y : ℝ × ℝ} (hx : x ∈ strip) (hy : y ∈ strip) {k : ℤ}
    (h : x = y + (0, (k : ℝ))) : x = y := by
  have h2 : x.2 = y.2 + k := by rw [h]; simp
  have hk : k = 0 := by
    have h1 := hx.2; have h3 := hy.2
    rw [mem_Ioc] at h1 h3
    have hlt : (k : ℝ) < 1 := by linarith [h1.2, h3.1]
    have hgt : (-1 : ℝ) < k := by linarith [h1.1, h3.2]
    have : k < 1 := by exact_mod_cast hlt
    have : -1 < k := by exact_mod_cast hgt
    omega
  rw [h, hk]; simp

lemma c51_injOn_strip {ψ : ℝ × ℝ → ℝ × ℝ} (h : c51_InjMod ψ) : InjOn ψ strip := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := h x y 0 (by simp [hxy])
  exact eq_of_strip hx hy hk

/-! ## 3. Volumes of sets meeting every orbit at most once -/

/-- The horizontal strip `ℝ × (k, k + 1]`. -/
def stripK (k : ℤ) : Set (ℝ × ℝ) := univ ×ˢ Ioc (k : ℝ) (k + 1)

lemma measurableSet_stripK (k : ℤ) : MeasurableSet (stripK k) :=
  MeasurableSet.univ.prod measurableSet_Ioc

lemma mem_stripK_floor (y : ℝ × ℝ) : ∃ k : ℤ, y ∈ stripK k := by
  refine ⟨⌈y.2⌉ - 1, mem_univ _, ?_, ?_⟩
  · push_cast; linarith [Int.ceil_lt_add_one y.2]
  · push_cast; linarith [Int.le_ceil y.2]

lemma stripK_disjoint {j k : ℤ} (hjk : j ≠ k) : Disjoint (stripK j) (stripK k) := by
  rw [Set.disjoint_left]
  rintro y ⟨-, hj⟩ ⟨-, hk⟩
  rw [mem_Ioc] at hj hk
  apply hjk
  have h1 : (j : ℝ) < k + 1 := by linarith
  have h2 : (k : ℝ) < j + 1 := by linarith
  have : j < k + 1 := by exact_mod_cast h1
  have : k < j + 1 := by exact_mod_cast h2
  omega

/-- A set `S` is periodic if it is invariant under `rot₀` in the second coordinate. -/
def c51_PerSet (S : Set (ℝ × ℝ)) : Prop := ∀ y, c51_w y ∈ S ↔ y ∈ S

lemma c51_perSet_add {S : Set (ℝ × ℝ)} (hS : c51_PerSet S) (y : ℝ × ℝ) (k : ℤ) :
    y + (0, (k : ℝ)) ∈ S ↔ y ∈ S := by
  rw [← hS (y + (0, (k : ℝ))), ← hS y]
  simp only [c51_w, Prod.fst_add, add_zero, Prod.snd_add, rot0_add_int]

/-- **`vol(A ∩ S) ≤ cyl(S)`** for a measurable `A` meeting every orbit of `ℤ (0, 1)` at most once
and a periodic measurable `S`. -/
theorem c51_vol_le {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, ∀ k : ℤ, x = y + (0, (k : ℝ)) → x = y)
    {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S) (hS : c51_PerSet S) :
    volume (A ∩ S) ≤ cyl S := by
  set E : ℤ → Set (ℝ × ℝ) := fun k => (fun y => y + (0, (k : ℝ))) ⁻¹' (A ∩ S ∩ stripK k)
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    (measurable_id.add_const _) ((hA.inter hSm).inter (measurableSet_stripK k))
  have hEv : ∀ k, volume (E k) = volume (A ∩ S ∩ stripK k) := fun k =>
    measure_preimage_add_right _ _ _
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro y hj hk
    apply hjk
    have hj' : y + (0, (j : ℝ)) ∈ A := hj.1.1
    have hk' : y + (0, (k : ℝ)) ∈ A := hk.1.1
    have e := hinj _ hj' _ hk' (j - k) (by ext <;> simp)
    have : (j : ℝ) = k := by have := congrArg Prod.snd e; simpa using this
    exact_mod_cast this
  have hsub : (⋃ k, E k) ⊆ strip ∩ S := by
    rintro y ⟨_, ⟨k, rfl⟩, hy⟩
    obtain ⟨⟨-, hyS⟩, -, hy2⟩ := hy
    refine ⟨⟨mem_univ _, ?_, ?_⟩, (c51_perSet_add hS y k).1 hyS⟩
    · have := hy2.1; simp at this; linarith
    · have := hy2.2; simp at this; linarith
  have hcov : A ∩ S = ⋃ k, A ∩ S ∩ stripK k := by
    ext y
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := mem_stripK_floor y
      exact ⟨k, ⟨h1, h2⟩, hk⟩
    · rintro ⟨k, ⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
  have hdisj2 : Pairwise (Function.onFun Disjoint fun k => A ∩ S ∩ stripK k) := by
    intro j k hjk
    exact (stripK_disjoint hjk).mono inter_subset_right inter_subset_right
  calc volume (A ∩ S) = ∑' k, volume (A ∩ S ∩ stripK k) := by
        conv_lhs => rw [hcov]
        exact measure_iUnion hdisj2 fun k => (hA.inter hSm).inter (measurableSet_stripK k)
    _ = ∑' k, volume (E k) := by congr 1; ext k; rw [hEv]
    _ = volume (⋃ k, E k) := (measure_iUnion hdisj hEm).symm
    _ ≤ volume (strip ∩ S) := measure_mono hsub
    _ = cyl S := by
        rw [GWMemoir.cyl_eq_vol_restrict, Measure.restrict_apply hSm, inter_comm]

/-! ## 4. The push-forward of `cyl` under `ψ̄` -/

lemma c51_bar_preimage (ψ : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    c51_bar ψ ⁻¹' S = ψ ⁻¹' (c51_w ⁻¹' S) := rfl

lemma c51_perSet_w (S : Set (ℝ × ℝ)) : c51_PerSet (c51_w ⁻¹' S) := by
  intro y
  simp only [mem_preimage, c51_w, rot0_rot0]

/-- **`ψ̄_* cyl ≤ c⁻¹ · cyl`** (the change of variables (5.15) with (5.16b)). -/
theorem c51_map_le {ψ : ℝ × ℝ → ℝ × ℝ} {c M : ℝ} (h : c51_Cond ψ c M) :
    cyl.map (c51_bar ψ) ≤ ENNReal.ofReal c⁻¹ • cyl := by
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.map_apply (measurable_c51_bar h.smooth.continuous) hS, Measure.smul_apply,
    smul_eq_mul, c51_bar_preimage]
  set Ŝ := c51_w ⁻¹' S
  have hŜ : MeasurableSet Ŝ := measurable_c51_w hS
  have hder : ∀ x ∈ strip, HasFDerivWithinAt ψ (fderiv ℝ ψ x) strip x := fun x _ =>
    ((h.smooth.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt
  have hinjF := c51_injOn_strip h.inj
  have h1 : cyl (ψ ⁻¹' Ŝ) = ∫⁻ x in strip, Ŝ.indicator 1 (ψ x) := by
    rw [GWMemoir.cyl_eq_vol_restrict, ← lintegral_indicator_one (h.smooth.continuous.measurable hŜ)]
    rfl
  have h2 : ∫⁻ x in strip, Ŝ.indicator 1 (ψ x) ≤
      ∫⁻ x in strip, ENNReal.ofReal c⁻¹ *
        (ENNReal.ofReal |(fderiv ℝ ψ x).det| * Ŝ.indicator 1 (ψ x)) := by
    refine setLIntegral_mono' measurableSet_strip fun x _ => ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (by simp) ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 h.c_pos.le)]
    refine ENNReal.one_le_ofReal.2 ?_
    rw [inv_mul_eq_div, le_div_iff₀ h.c_pos, one_mul]
    exact h.det x
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_strip hder hinjF] at h2
  have hA : MeasurableSet (ψ '' strip) :=
    measurable_image_of_fderivWithin measurableSet_strip hder hinjF
  have hAinj : ∀ x ∈ ψ '' strip, ∀ y ∈ ψ '' strip, ∀ k : ℤ, x = y + (0, (k : ℝ)) → x = y := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ k hk
    obtain ⟨k', hk'⟩ := h.inj x y k hk
    rw [eq_of_strip hx hy hk']
  have h3 : ∫⁻ y in ψ '' strip, Ŝ.indicator 1 y ≤ cyl Ŝ := by
    rw [lintegral_indicator_one hŜ, Measure.restrict_apply hŜ, inter_comm]
    exact c51_vol_le hA hAinj hŜ (c51_perSet_w S)
  have h4 : cyl Ŝ = cyl S := by
    rw [GWMemoir.cyl_eq_vol_restrict, Measure.restrict_apply hŜ, Measure.restrict_apply hS]
    congr 1
    ext y
    simp only [Ŝ, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩; rw [c51_w_of_mem h2] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [c51_w_of_mem h2]; exact ⟨h1, h2⟩
  rw [h1]
  refine h2.trans ?_
  rw [← h4]
  gcongr

lemma c51_map_ac {ψ : ℝ × ℝ → ℝ × ℝ} {c M : ℝ} (h : c51_Cond ψ c M) :
    cyl.map (c51_bar ψ) ≪ cyl :=
  Measure.absolutelyContinuous_of_le_smul (c51_map_le h)

/-- Almost everywhere equal functions agree almost everywhere after composing with `ψ̄`. -/
lemma c51_comp_ae {ψ : ℝ × ℝ → ℝ × ℝ} {c M : ℝ} (h : c51_Cond ψ c M) {f f' : ℝ × ℝ → ℝ}
    (hf : f =ᵐ[cyl] f') : ∀ᵐ x ∂cyl, f (c51_bar ψ x) = f' (c51_bar ψ x) :=
  ae_of_ae_map (measurable_c51_bar h.smooth.continuous).aemeasurable (c51_map_ac h hf)

lemma c51_quasi {ψ : ℝ × ℝ → ℝ × ℝ} {c M : ℝ} (h : c51_Cond ψ c M) :
    Measure.QuasiMeasurePreserving (c51_bar ψ) cyl cyl :=
  ⟨measurable_c51_bar h.smooth.continuous, c51_map_ac h⟩

/-! ## 5. The operators `f ↦ b · (f ∘ ψ̄)` on `L²` -/

/-- The constant `κ(c) = (c⁻¹)^{1/2}`. -/
abbrev κ (c : ℝ) : ℝ := GWMemoir.Reparam255.rp255_κ c

lemma κ_nonneg (c : ℝ) : 0 ≤ κ c := GWMemoir.Reparam255.rp255_κ_nonneg c

/-- `‖b · (f ∘ ψ̄)‖_{L²} ≤ B (c⁻¹)^{1/2} ‖f‖_{L²}` as `eLpNorm`s. -/
lemma c51_eLpNorm_comp_le {ψ : ℝ × ℝ → ℝ × ℝ} {c M : ℝ} (h : c51_Cond ψ c M)
    {b : ℝ × ℝ → ℝ} {B : ℝ} (hB : ∀ x, |b x| ≤ B) {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f cyl) :
    eLpNorm (fun x => b x * f (c51_bar ψ x)) 2 cyl ≤
      ENNReal.ofReal B * (ENNReal.ofReal c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 cyl) := by
  have h2 : eLpNorm (fun x => b x * f (c51_bar ψ x)) 2 cyl ≤
      ENNReal.ofReal B * eLpNorm (f ∘ c51_bar ψ) 2 cyl :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)) 2
  have h3 : eLpNorm (f ∘ c51_bar ψ) 2 cyl = eLpNorm f 2 (cyl.map (c51_bar ψ)) :=
    (eLpNorm_map_measure (hf.mono_ac (c51_map_ac h))
      (measurable_c51_bar h.smooth.continuous).aemeasurable).symm
  have h4 : eLpNorm f 2 (cyl.map (c51_bar ψ)) ≤ eLpNorm f 2 (ENNReal.ofReal c⁻¹ • cyl) :=
    eLpNorm_mono_measure _ (c51_map_le h)
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul] at h4
  calc _ ≤ _ := h2
    _ ≤ _ := by rw [h3]; gcongr

lemma c51_comp_congr {ψ : ℝ × ℝ → ℝ × ℝ} {c M : ℝ} (h : c51_Cond ψ c M) (b : ℝ × ℝ → ℝ)
    {f f' : ℝ × ℝ → ℝ} (hf : f =ᵐ[cyl] f') :
    (fun x => b x * f (c51_bar ψ x)) =ᵐ[cyl] fun x => b x * f' (c51_bar ψ x) := by
  filter_upwards [c51_comp_ae h hf] with x hx
  rw [hx]

lemma c51_aesm_comp {ψ : ℝ × ℝ → ℝ × ℝ} {c M : ℝ} (h : c51_Cond ψ c M) {b : ℝ × ℝ → ℝ}
    (hbc : Continuous b) {f : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f cyl) :
    AEStronglyMeasurable (fun x => b x * f (c51_bar ψ x)) cyl :=
  ⟨fun x => b x * hf.mk f (c51_bar ψ x), hbc.stronglyMeasurable.mul
    (hf.stronglyMeasurable_mk.comp_measurable (measurable_c51_bar h.smooth.continuous)),
    c51_comp_congr h b hf.ae_eq_mk⟩

lemma c51_memLp_comp {ψ : ℝ × ℝ → ℝ × ℝ} {c M : ℝ} (h : c51_Cond ψ c M) {b : ℝ × ℝ → ℝ}
    (hbc : Continuous b) {B : ℝ} (hB : ∀ x, |b x| ≤ B) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 cyl) :
    MemLp (fun x => b x * f (c51_bar ψ x)) 2 cyl := by
  refine ⟨c51_aesm_comp h hbc hf.1, (c51_eLpNorm_comp_le h hB hf.1).trans_lt ?_⟩
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ?_ hf.2)
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

/-- The good coefficients: continuous and bounded. -/
def c51_CB (b : ℝ × ℝ → ℝ) : Prop := Continuous b ∧ ∃ B, ∀ x, |b x| ≤ B

/-- The conditions of `c51_compMul`. -/
def c51_MOk (ψ : ℝ × ℝ → ℝ × ℝ) (b : ℝ × ℝ → ℝ) : Prop :=
  (∃ c M, c51_Cond ψ c M) ∧ c51_CB b

open Classical in
/-- **`f ↦ b · (f ∘ ψ̄)` on `L²(ℝ × S¹)`**, for `ψ` with `c51_Cond` and `b` continuous and bounded
(`0` otherwise). -/
def c51_compMul (ψ : ℝ × ℝ → ℝ × ℝ) (b : ℝ × ℝ → ℝ) : Lp ℝ 2 cyl →L[ℝ] Lp ℝ 2 cyl :=
  if h : c51_MOk ψ b then
    LinearMap.mkContinuous
      { toFun := fun f => (c51_memLp_comp h.1.choose_spec.choose_spec h.2.1
          h.2.2.choose_spec (Lp.memLp f)).toLp _
        map_add' := fun f g => by
          rw [← MemLp.toLp_add]
          apply (MemLp.toLp_eq_toLp_iff _ _).2
          filter_upwards [c51_comp_congr h.1.choose_spec.choose_spec b (Lp.coeFn_add f g)]
            with x hx
          simp only [hx, Pi.add_apply, mul_add]
        map_smul' := fun r f => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          apply (MemLp.toLp_eq_toLp_iff _ _).2
          filter_upwards [c51_comp_congr h.1.choose_spec.choose_spec b (Lp.coeFn_smul r f)]
            with x hx
          simp only [hx, Pi.smul_apply, smul_eq_mul]; ring }
      (max h.2.2.choose 0 * κ h.1.choose) (fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Lp.norm_toLp]
        have hB' : ∀ x, |b x| ≤ max h.2.2.choose 0 := fun x =>
          (h.2.2.choose_spec x).trans (le_max_left _ _)
        have := c51_eLpNorm_comp_le h.1.choose_spec.choose_spec hB' (Lp.aestronglyMeasurable f)
        have hne : ENNReal.ofReal (max h.2.2.choose 0) *
            (ENNReal.ofReal h.1.choose⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 cyl) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
            (Lp.eLpNorm_ne_top f))
        refine (ENNReal.toReal_mono hne this).trans_eq ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _),
          ← Lp.norm_def, κ, GWMemoir.Reparam255.rp255_κ]
        ring)
  else 0

lemma coeFn_c51_compMul {ψ : ℝ × ℝ → ℝ × ℝ} {b : ℝ × ℝ → ℝ} (h : c51_MOk ψ b) (f : Lp ℝ 2 cyl) :
    c51_compMul ψ b f =ᵐ[cyl] fun x => b x * f (c51_bar ψ x) := by
  rw [c51_compMul, dif_pos h]
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- **The explicit `L²` bound**: `‖b · (f ∘ ψ̄)‖ ≤ B κ(c) ‖f‖` for `|b| ≤ B`. -/
theorem c51_norm_compMul_le {ψ : ℝ × ℝ → ℝ × ℝ} {c M : ℝ} (hψ : c51_Cond ψ c M)
    {b : ℝ × ℝ → ℝ} (hbc : Continuous b) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |b x| ≤ B)
    (f : Lp ℝ 2 cyl) : ‖c51_compMul ψ b f‖ ≤ B * κ c * ‖f‖ := by
  have hok : c51_MOk ψ b := ⟨⟨c, M, hψ⟩, hbc, B, hB⟩
  have e : ‖c51_compMul ψ b f‖ = (eLpNorm (fun x => b x * f (c51_bar ψ x)) 2 cyl).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (coeFn_c51_compMul hok f))
  rw [e]
  have h := c51_eLpNorm_comp_le hψ hB (Lp.aestronglyMeasurable f)
  have hne : ENNReal.ofReal B * (ENNReal.ofReal c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal *
      eLpNorm f 2 cyl) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (Lp.eLpNorm_ne_top f))
  refine (ENNReal.toReal_mono hne h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0, ← Lp.norm_def, κ,
    GWMemoir.Reparam255.rp255_κ]
  ring

/-! ## 6. The weights -/

/-- The ratio of the weights `e^{δ|s|}` at `x` and at `ψ̄(x)`. -/
def c51_wtRatio (δ : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  wt δ x * wt (-δ) (c51_bar ψ x)

lemma continuous_c51_wtRatio (δ : ℝ) {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : Continuous ψ) :
    Continuous (c51_wtRatio δ ψ) := by
  have e : c51_wtRatio δ ψ = fun x => Real.exp (δ * |x.1|) * Real.exp (-δ * |(ψ x).1|) := rfl
  rw [e]
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp continuous_fst))).mul
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_abs.comp (continuous_fst.comp hψ))))

lemma c51_wtRatio_mul (δ : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    c51_wtRatio δ ψ x * wt δ (c51_bar ψ x) = wt δ x := by
  rw [c51_wtRatio, mul_assoc, wt_neg_mul, mul_one]

/-- **`e^{δ|s|} ≤ e^{δ M} e^{δ|ψ₁|}`** (estimate (5.16a) used for the weights). -/
lemma c51_wtRatio_le {δ M : ℝ} (hδ : 0 ≤ δ) {ψ : ℝ × ℝ → ℝ × ℝ}
    (hM : ∀ x, |(ψ x).1 - x.1| ≤ M) (x : ℝ × ℝ) :
    |c51_wtRatio δ ψ x| ≤ Real.exp (δ * M) := by
  rw [c51_wtRatio, abs_of_pos (mul_pos (wt_pos _ _) (wt_pos _ _)), wt, wt, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  simp only [c51_bar, c51_w]
  have h1 : |x.1| - |(ψ x).1| ≤ M := by
    have := abs_sub_abs_le_abs_sub x.1 (ψ x).1
    rw [abs_sub_comm] at this
    linarith [hM x]
  nlinarith

end GWMemoir.Comp51
