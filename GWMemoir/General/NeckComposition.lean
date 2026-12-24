import GWMemoir.General.JetCalculus
import GWMemoir.Comp51Base

/-!
# Composition with embeddings of a half-cylinder: uniform bounds and convergence

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, estimates
(5.12)–(5.20), in the form needed for Proposition 2.59: the map `ψ` is defined only on a part `D`
of the half-cylinder `{σ s > 0}`, and is multiplied by a function `h` which is zero outside `D`.

`HalfComp` lists the data: `ψ = (ψ₁, ψ₂)` smooth on the open, `t`-periodic set `D`, of degree one in
`t`, injective modulo `ℤ (0, 1)`, with `|det Dψ| ≥ c`, derivatives of orders `1, …, k + 1` bounded
by `B`; `h` smooth on `{σ s > 0}` with derivatives up to order `k` bounded by `A`, zero on the open
set `D'`, `D ∪ D' = {σ s > 0}`; and `|s| ≤ |ψ₁| + M` where `h ≠ 0`.

## Main results

* **`HalfComp.map_le`**: `ψ̄_* (cyl|_D) ≤ c⁻¹ cyl` (the change of variables).
* `HalfComp.op`: `f ↦ h · (f ∘ ψ̄)` on `L²`.
* **`HalfComp.exists_comp`**: for `V ∈ H^{k,δ}(ℝ × S¹)` the function `h · (V ∘ ψ̄)` on `{σ s > 0}` is
  the restriction of some `u ∈ H^{k,δ}(ℝ × S¹)`, and `‖u‖ ≤ C ‖V‖ + η` for every `η > 0`, where
  `C = C(k, δ, c, B, A, M)` does not depend on `ψ`, `h`, `D`.
* **`exists_comp_tendsto`**: convergence of `h_j · (V_j ∘ ψ_j)` for `V_j → V` in `H^{k,δ}` from the
  local convergence for test functions, for data with common constants.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51 (c51_w measurable_c51_w c51_w_mem c51_w_of_mem strip measurableSet_strip
  eq_of_strip c51_vol_le c51_perSet_w c51_PerSet rot0_eq)

noncomputable section

namespace GWMemoir.General

/-! ## 1. The data -/

/-- **A composition operator `V ↦ h · (V ∘ ψ)` on the half-cylinder `{σ s > 0}`**; see the header. -/
structure HalfComp (σ : ℝ) (k : ℕ) (c B A M : ℝ) (D D' : Set (ℝ × ℝ)) (ψ₁ ψ₂ h : ℝ × ℝ → ℝ) :
    Prop where
  hσ : σ ≠ 0
  c_pos : 0 < c
  B_nonneg : 0 ≤ B
  A_nonneg : 0 ≤ A
  isOpen_D : IsOpen D
  isOpen_D' : IsOpen D'
  sub : D ⊆ halfCyl σ
  cover : halfCyl σ ⊆ D ∪ D'
  per_D : ∀ s t, (s, t + 1) ∈ D ↔ (s, t) ∈ D
  smooth₁ : ContDiffOn ℝ ∞ ψ₁ D
  smooth₂ : ContDiffOn ℝ ∞ ψ₂ D
  smooth_h : ContDiffOn ℝ ∞ h (halfCyl σ)
  per₁ : ∀ s t, (s, t) ∈ D → ψ₁ (s, t + 1) = ψ₁ (s, t)
  per₂ : ∀ s t, (s, t) ∈ D → ψ₂ (s, t + 1) = ψ₂ (s, t) + 1
  per_h : ∀ s t, 0 < σ * s → h (s, t + 1) = h (s, t)
  inj : ∀ x ∈ D, ∀ y ∈ D, ∀ m : ℤ, ψ₁ x = ψ₁ y → ψ₂ x = ψ₂ y + m →
    ∃ m' : ℤ, x = y + (0, (m' : ℝ))
  det : ∀ x ∈ D, c ≤ |(fderiv ℝ (fun x => (ψ₁ x, ψ₂ x)) x).det|
  jet : MapJet D k B ψ₁ ψ₂
  jet_h : JetDom (halfCyl σ) k (fun _ => A) h
  h_zero : ∀ x ∈ D', h x = 0
  disp : ∀ x ∈ D, h x ≠ 0 → |x.1| ≤ |ψ₁ x| + M

/-- The function `h · (V ∘ ψ̄)` on `D`, zero elsewhere; `ψ̄ = (ψ₁, rot₀ ψ₂)`. -/
def compFn (D : Set (ℝ × ℝ)) (ψ₁ ψ₂ h V : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  D.indicator fun x => h x * V (c51_w (ψ₁ x, ψ₂ x))

lemma periodic_c51_w {V : ℝ × ℝ → ℝ} (hV : ∀ s t, V (s, t + 1) = V (s, t)) (y : ℝ × ℝ) :
    V (c51_w y) = V y := by
  obtain ⟨m, hm⟩ := rot0_eq y.2
  have hn : ∀ n : ℕ, ∀ s t, V (s, t + n) = V (s, t) := fun n => by
    induction n with
    | zero => intro s t; simp
    | succ n ih => intro s t; rw [Nat.cast_succ, ← add_assoc, hV, ih]
  have hz : ∀ s t, V (s, t + m) = V (s, t) := fun s t => by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · exact_mod_cast hn n s t
    · have := hn n s (t - n)
      rw [sub_add_cancel] at this
      rw [this]; congr 2; push_cast; ring
  have e : c51_w y = (y.1, y.2 + m) := by simp only [c51_w, hm]
  rw [e, hz]

namespace HalfComp

variable {σ : ℝ} {k : ℕ} {c B A M : ℝ} {D D' : Set (ℝ × ℝ)} {ψ₁ ψ₂ h : ℝ × ℝ → ℝ}

/-! ## 2. The change of variables -/

lemma smooth_pair (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) :
    ContDiffOn ℝ ∞ (fun x => (ψ₁ x, ψ₂ x)) D := X.smooth₁.prodMk X.smooth₂

lemma aemeasurable_bar (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) :
    AEMeasurable (fun x => c51_w (ψ₁ x, ψ₂ x)) (cyl.restrict D) :=
  measurable_c51_w.comp_aemeasurable
    (X.smooth_pair.continuousOn.aemeasurable X.isOpen_D.measurableSet)

/-- **The change of variables**: `ψ̄_* (cyl|_D) ≤ c⁻¹ · cyl`. -/
theorem map_le (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) :
    (cyl.restrict D).map (fun x => c51_w (ψ₁ x, ψ₂ x)) ≤ ENNReal.ofReal c⁻¹ • cyl := by
  rw [Measure.le_iff]
  intro S hS
  have hDm := X.isOpen_D.measurableSet
  set ψ : ℝ × ℝ → ℝ × ℝ := fun x => (ψ₁ x, ψ₂ x) with hψ
  set Ŝ := c51_w ⁻¹' S
  have hŜ : MeasurableSet Ŝ := measurable_c51_w hS
  have hE : MeasurableSet (D ∩ strip) := hDm.inter measurableSet_strip
  have hpre : MeasurableSet (D ∩ ψ ⁻¹' Ŝ) := by
    classical
    have h1 : Measurable (D.piecewise ψ fun _ => 0) :=
      X.smooth_pair.continuousOn.measurable_piecewise continuousOn_const hDm
    have h2 : D ∩ ψ ⁻¹' Ŝ = D ∩ (D.piecewise ψ fun _ => 0) ⁻¹' Ŝ := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      refine and_congr_right fun hx => ?_
      rw [piecewise_eq_of_mem _ _ _ hx]
    rw [h2]
    exact hDm.inter (h1 hŜ)
  rw [Measure.map_apply_of_aemeasurable X.aemeasurable_bar hS, Measure.smul_apply, smul_eq_mul]
  have e0 : (cyl.restrict D) ((fun x => c51_w (ψ₁ x, ψ₂ x)) ⁻¹' S) = cyl (D ∩ ψ ⁻¹' Ŝ) := by
    rw [Measure.restrict_apply' hDm, inter_comm]; rfl
  rw [e0]
  have hder : ∀ x ∈ D ∩ strip, HasFDerivWithinAt ψ (fderiv ℝ ψ x) (D ∩ strip) x := fun x hx =>
    ((X.smooth_pair.contDiffAt (X.isOpen_D.mem_nhds hx.1)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinjF : InjOn ψ (D ∩ strip) := by
    intro x hx y hy hxy
    obtain ⟨m, hm⟩ := X.inj x hx.1 y hy.1 0 (congrArg Prod.fst hxy)
      (by simpa using congrArg Prod.snd hxy)
    exact eq_of_strip hx.2 hy.2 hm
  have h1 : cyl (D ∩ ψ ⁻¹' Ŝ) = ∫⁻ x in D ∩ strip, Ŝ.indicator 1 (ψ x) := by
    rw [GWMemoir.cyl_eq_vol_restrict, Measure.restrict_apply hpre]
    have : ∫⁻ x in D ∩ strip, Ŝ.indicator 1 (ψ x) =
        ∫⁻ x in D ∩ strip, (D ∩ ψ ⁻¹' Ŝ).indicator 1 x := by
      refine setLIntegral_congr_fun hE fun x hx => ?_
      by_cases h' : ψ x ∈ Ŝ
      · simp [indicator_of_mem h', indicator_of_mem (show x ∈ D ∩ ψ ⁻¹' Ŝ from ⟨hx.1, h'⟩)]
      · simp [indicator_of_notMem h',
          indicator_of_notMem (show x ∉ D ∩ ψ ⁻¹' Ŝ from fun h'' => h' h''.2)]
    rw [this, lintegral_indicator_one hpre, Measure.restrict_apply hpre]
    congr 1
    ext x; simp only [mem_inter_iff]; tauto
  have h2 : ∫⁻ x in D ∩ strip, Ŝ.indicator 1 (ψ x) ≤
      ∫⁻ x in D ∩ strip, ENNReal.ofReal c⁻¹ *
        (ENNReal.ofReal |(fderiv ℝ ψ x).det| * Ŝ.indicator 1 (ψ x)) := by
    refine setLIntegral_mono' hE fun x hx => ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (by simp) ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 X.c_pos.le)]
    refine ENNReal.one_le_ofReal.2 ?_
    rw [inv_mul_eq_div, le_div_iff₀ X.c_pos, one_mul]
    exact X.det x hx.1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE hder hinjF] at h2
  have hAm : MeasurableSet (ψ '' (D ∩ strip)) :=
    measurable_image_of_fderivWithin hE hder hinjF
  have hAinj : ∀ x ∈ ψ '' (D ∩ strip), ∀ y ∈ ψ '' (D ∩ strip), ∀ k : ℤ,
      x = y + (0, (k : ℝ)) → x = y := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ k hk
    obtain ⟨k', hk'⟩ := X.inj x hx.1 y hy.1 k (by simpa using congrArg Prod.fst hk)
      (by simpa using congrArg Prod.snd hk)
    rw [eq_of_strip hx.2 hy.2 hk']
  have h3 : ∫⁻ y in ψ '' (D ∩ strip), Ŝ.indicator 1 y ≤ cyl Ŝ := by
    rw [lintegral_indicator_one hŜ, Measure.restrict_apply hŜ, inter_comm]
    exact c51_vol_le hAm hAinj hŜ (c51_perSet_w S)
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

lemma map_ac (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) :
    (cyl.restrict D).map (fun x => c51_w (ψ₁ x, ψ₂ x)) ≪ cyl :=
  Measure.absolutelyContinuous_of_le_smul X.map_le

/-- Almost everywhere equal functions have almost everywhere equal compositions. -/
lemma compFn_congr (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) {f f' : ℝ × ℝ → ℝ}
    (hf : f =ᵐ[cyl] f') : compFn D ψ₁ ψ₂ h f =ᵐ[cyl] compFn D ψ₁ ψ₂ h f' := by
  have h1 : ∀ᵐ x ∂(cyl.restrict D), f (c51_w (ψ₁ x, ψ₂ x)) = f' (c51_w (ψ₁ x, ψ₂ x)) :=
    ae_of_ae_map X.aemeasurable_bar (X.map_ac hf)
  rw [ae_restrict_iff' X.isOpen_D.measurableSet] at h1
  filter_upwards [h1] with x hx
  by_cases hxD : x ∈ D
  · rw [compFn, compFn, indicator_of_mem hxD, indicator_of_mem hxD, hx hxD]
  · rw [compFn, compFn, indicator_of_notMem hxD, indicator_of_notMem hxD]

/-- The constant `(c⁻¹)^{1/2}` of the change of variables in `L²`. -/
def jacConst (c : ℝ) : ℝ := (ENNReal.ofReal c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal).toReal

lemma jacConst_nonneg (c : ℝ) : 0 ≤ jacConst c := ENNReal.toReal_nonneg

lemma ofReal_jacConst (c : ℝ) :
    ENNReal.ofReal (jacConst c) = ENNReal.ofReal c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal :=
  ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

/-- `‖f ∘ ψ̄‖_{L²(D)} ≤ c^{-1/2} ‖f‖_{L²}`. -/
lemma eLpNorm_bar_le (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f cyl) :
    eLpNorm (fun x => f (c51_w (ψ₁ x, ψ₂ x))) 2 (cyl.restrict D) ≤
      ENNReal.ofReal (jacConst c) * eLpNorm f 2 cyl := by
  have h3 : eLpNorm (f ∘ fun x => c51_w (ψ₁ x, ψ₂ x)) 2 (cyl.restrict D) =
      eLpNorm f 2 ((cyl.restrict D).map fun x => c51_w (ψ₁ x, ψ₂ x)) :=
    (eLpNorm_map_measure (hf.mono_ac X.map_ac) X.aemeasurable_bar).symm
  have h4 := eLpNorm_mono_measure (p := 2) f X.map_le
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul] at h4
  rw [ofReal_jacConst]
  exact h3.le.trans h4

/-! ## 3. The operator on `L²` -/

lemma compFn_eLpNorm_le (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f cyl) : eLpNorm (compFn D ψ₁ ψ₂ h f) 2 cyl ≤
      ENNReal.ofReal A * (ENNReal.ofReal (jacConst c) * eLpNorm f 2 cyl) := by
  rw [compFn, eLpNorm_indicator_eq_eLpNorm_restrict X.isOpen_D.measurableSet]
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := A)
    (g := fun x => f (c51_w (ψ₁ x, ψ₂ x))) ?_ 2) (mul_le_mul' le_rfl (X.eLpNorm_bar_le hf))
  rw [ae_restrict_iff' X.isOpen_D.measurableSet]
  refine ae_of_all _ fun x hx => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (X.jet_h.le (X.sub hx)) (norm_nonneg _)

lemma compFn_memLp (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 cyl) : MemLp (compFn D ψ₁ ψ₂ h f) 2 cyl := by
  refine ⟨?_, (X.compFn_eLpNorm_le hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2))⟩
  rw [compFn, aestronglyMeasurable_indicator_iff X.isOpen_D.measurableSet]
  refine ((X.smooth_h.continuousOn.mono X.sub).aestronglyMeasurable
    X.isOpen_D.measurableSet).mul ?_
  exact (hf.1.mono_ac X.map_ac).comp_aemeasurable X.aemeasurable_bar

/-- **`f ↦ h · (f ∘ ψ̄)` on `L²(ℝ × S¹)`.** -/
def op (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) : Lp ℝ 2 cyl →L[ℝ] Lp ℝ 2 cyl :=
  LinearMap.mkContinuous
    { toFun := fun f => (X.compFn_memLp (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        apply (MemLp.toLp_eq_toLp_iff _ _).2
        filter_upwards [X.compFn_congr (Lp.coeFn_add f g)] with x hx
        rw [hx, Pi.add_apply]
        simp only [compFn, indicator]
        split_ifs <;> simp [mul_add]
      map_smul' := fun r f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply (MemLp.toLp_eq_toLp_iff _ _).2
        filter_upwards [X.compFn_congr (Lp.coeFn_smul r f)] with x hx
        rw [hx, Pi.smul_apply]
        simp only [compFn, indicator]
        split_ifs
        · simp only [Pi.smul_apply, smul_eq_mul]; ring
        · simp }
    (A * jacConst c) (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)))
        (X.compFn_eLpNorm_le (Lp.aestronglyMeasurable f))).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal X.A_nonneg,
        ENNReal.toReal_ofReal (jacConst_nonneg c), ← Lp.norm_def]
      ring)

lemma coeFn_op (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) (f : Lp ℝ 2 cyl) :
    X.op f =ᵐ[cyl] compFn D ψ₁ ψ₂ h f := MemLp.coeFn_toLp (X.compFn_memLp (Lp.memLp f))

/-! ## 4. Test functions -/

variable {V : ℝ × ℝ → ℝ}

lemma compFn_eq (hV : ∀ s t, V (s, t + 1) = V (s, t)) {x : ℝ × ℝ} (hx : x ∈ D) :
    compFn D ψ₁ ψ₂ h V x = h x * V (ψ₁ x, ψ₂ x) := by
  rw [compFn, indicator_of_mem hx, periodic_c51_w hV]

lemma compFn_zero (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) {x : ℝ × ℝ} (hx : x ∈ D') :
    compFn D ψ₁ ψ₂ h V x = 0 := by
  by_cases h' : x ∈ D
  · rw [compFn, indicator_of_mem h', X.h_zero x hx, zero_mul]
  · rw [compFn, indicator_of_notMem h']

lemma compFn_smooth (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) (hV : IsTest V) :
    ContDiffOn ℝ ∞ (compFn D ψ₁ ψ₂ h V) (halfCyl σ) := by
  intro x hx
  rcases X.cover hx with hD | hD'
  · have h1 : ContDiffOn ℝ ∞ (fun x => h x * V (ψ₁ x, ψ₂ x)) D :=
      (X.smooth_h.mono X.sub).mul (contDiffOn_comp_pair X.smooth₁ X.smooth₂ hV.smooth)
    have h2 := (h1.contDiffAt (X.isOpen_D.mem_nhds hD))
    refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [X.isOpen_D.mem_nhds hD] with y hy using compFn_eq hV.periodic hy
  · refine ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [X.isOpen_D'.mem_nhds hD'] with y hy using X.compFn_zero hy

lemma compFn_supp (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) {S : ℝ}
    (hS : ∀ s t, S < |s| → V (s, t) = 0) {x : ℝ × ℝ} (hx : S + M < |x.1|)
    (hV : ∀ s t, V (s, t + 1) = V (s, t)) : compFn D ψ₁ ψ₂ h V x = 0 := by
  by_cases hD : x ∈ D
  · rw [compFn_eq hV hD]
    by_cases h0 : h x = 0
    · rw [h0, zero_mul]
    · rw [hS _ _ (by linarith [X.disp x hD h0]), mul_zero]
  · rw [compFn, indicator_of_notMem hD]

lemma jetDom_compFn (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) (hV : IsTest V) :
    JetDom D k (fun x => compConst B k * (A * jetSum k V (ψ₁ x, ψ₂ x)))
      (compFn D ψ₁ ψ₂ h V) :=
  (JetDom.comp X.isOpen_D X.B_nonneg X.smooth₁ X.smooth₂ X.jet (fun _ _ => X.A_nonneg)
    (X.smooth_h.mono X.sub) hV.smooth (X.jet_h.subset X.sub)).congr X.isOpen_D
      fun _ hx => (compFn_eq hV.periodic hx).symm

lemma pD_compFn_zero (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) {x : ℝ × ℝ} (hx : x ∈ D')
    (a b : ℕ) : pD a b (compFn D ψ₁ ψ₂ h V) x = 0 := by
  have h1 : JetDom D' (a + b) (fun _ => 0) (compFn D ψ₁ ψ₂ h V) :=
    JetDom.of_zero X.isOpen_D' (fun _ _ => le_rfl) fun _ hy => X.compFn_zero hy
  exact abs_nonpos_iff.1 (h1.pD le_rfl hx)

lemma halfSmooth_compFn (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) (hV : IsTest V) :
    HalfSmooth σ k (compFn D ψ₁ ψ₂ h V) where
  smooth := X.compFn_smooth hV
  periodic s t hs := by
    by_cases hD : (s, t) ∈ D
    · rw [compFn_eq hV.periodic hD, compFn_eq hV.periodic ((X.per_D s t).2 hD), X.per_h s t hs,
        X.per₁ s t hD, X.per₂ s t hD, hV.periodic]
    · rw [compFn, indicator_of_notMem hD, indicator_of_notMem (fun h' => hD ((X.per_D s t).1 h'))]
  bddSupp := by
    obtain ⟨S, hS⟩ := hV.bddSupp
    exact ⟨S + M, fun x _ hx => X.compFn_supp hS hx hV.periodic⟩
  bdd a b hab := by
    obtain ⟨C, hC0, hC⟩ := (BddSmooth.of_test hV).jetSum_bdd k
    have hK := compConst_nonneg X.B_nonneg k
    have hA := X.A_nonneg
    refine ⟨compConst B k * (A * C), fun x hx => ?_⟩
    rcases X.cover hx with hD | hD'
    · refine ((X.jetDom_compFn hV).pD hab hD).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _) hA) hK
    · rw [X.pD_compFn_zero hD', abs_zero]; positivity

/-- **The pointwise weighted estimate** (5.12), (5.16a). -/
lemma wt_pD_le (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) (hV : IsTest V) {δ : ℝ} (hδ : 0 ≤ δ)
    {a b : ℕ} (hab : a + b ≤ k) {x : ℝ × ℝ} (hx : x ∈ D) :
    wt δ x * |pD a b (compFn D ψ₁ ψ₂ h V) x| ≤ Real.exp (δ * M) * compConst B k * A *
      (wt δ (c51_w (ψ₁ x, ψ₂ x)) * jetSum k V (c51_w (ψ₁ x, ψ₂ x))) := by
  have hK := compConst_nonneg X.B_nonneg k
  have hA := X.A_nonneg
  have hwt : wt δ (c51_w (ψ₁ x, ψ₂ x)) = wt δ (ψ₁ x, ψ₂ x) := rfl
  have hjper : ∀ n {V : ℝ × ℝ → ℝ}, IsTest V → ∀ s t, jetSum n V (s, t + 1) = jetSum n V (s, t) := by
    intro n
    induction n with
    | zero => intro V hV s t; simp only [jetSum]; rw [hV.periodic]
    | succ n ih =>
      intro V hV s t
      simp only [jetSum]; rw [hV.periodic, ih hV.ds, ih hV.dt]
  rw [hwt, periodic_c51_w (hjper k hV)]
  set J := jetSum k V (ψ₁ x, ψ₂ x)
  have hJ : 0 ≤ J := jetSum_nonneg _ _ _
  have hr : 0 ≤ Real.exp (δ * M) * compConst B k * A * (wt δ (ψ₁ x, ψ₂ x) * J) := by
    have := (wt_pos δ (ψ₁ x, ψ₂ x)).le
    have := (Real.exp_pos (δ * M)).le
    positivity
  by_cases hxM : |x.1| ≤ |ψ₁ x| + M
  · have h1 := (X.jetDom_compFn hV).pD hab hx
    have h2 : wt δ x ≤ Real.exp (δ * M) * wt δ (ψ₁ x, ψ₂ x) := by
      rw [wt, wt, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hxM hδ
      simp only at this ⊢
      linarith
    calc wt δ x * |pD a b (compFn D ψ₁ ψ₂ h V) x|
        ≤ (Real.exp (δ * M) * wt δ (ψ₁ x, ψ₂ x)) * (compConst B k * (A * J)) :=
          mul_le_mul h2 h1 (abs_nonneg _) ((wt_pos δ x).le.trans h2)
      _ = _ := by ring
  · -- `h = 0` near `x`
    have hE : IsOpen (D ∩ {y : ℝ × ℝ | |ψ₁ y| + M < |y.1|}) := by
      have h1 : ContinuousOn (fun y : ℝ × ℝ => |y.1| - (|ψ₁ y| + M)) D :=
        (continuous_fst.abs.continuousOn).sub (X.smooth₁.continuousOn.abs.add continuousOn_const)
      have := h1.isOpen_inter_preimage X.isOpen_D (isOpen_Ioi (a := (0 : ℝ)))
      convert this using 1
      ext y; simp [sub_pos]
    have h1 : JetDom (D ∩ {y : ℝ × ℝ | |ψ₁ y| + M < |y.1|}) (a + b) (fun _ => 0)
        (compFn D ψ₁ ψ₂ h V) := JetDom.of_zero hE (fun _ _ => le_rfl) fun y hy => by
      rw [compFn_eq hV.periodic hy.1]
      have : h y = 0 := by
        by_contra h0
        have h1 := X.disp y hy.1 h0
        have h2 : |ψ₁ y| + M < |y.1| := hy.2
        linarith
      rw [this, zero_mul]
    have h2 := h1.pD le_rfl (x := x) ⟨hx, not_le.1 hxM⟩
    rw [abs_nonpos_iff.1 h2, abs_zero, mul_zero]
    exact hr

/-! ## 5. The operator on `H^{k,δ}` -/

/-- The constant of `HalfComp.exists_comp`. -/
def normConst (k : ℕ) (δ c B A M : ℝ) : ℝ :=
  extConst k * (Fintype.card (CylinderSobolev.idx k) *
    (Real.exp (δ * M) * compConst B k * A * (jacConst c *
      (3 ^ k * Fintype.card (CylinderSobolev.idx k)))))

lemma normConst_nonneg (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) (δ : ℝ) :
    0 ≤ normConst k δ c B A M := by
  have := compConst_nonneg X.B_nonneg k
  have := X.A_nonneg
  have := extConst_nonneg k
  have := jacConst_nonneg c
  have := (Real.exp_pos (δ * M)).le
  unfold normConst; positivity

lemma continuous_jetSum : ∀ (n : ℕ) {V : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ V → Continuous (jetSum n V)
  | 0, _, hV => hV.continuous.abs
  | n + 1, _, hV => (hV.continuous.abs.add (continuous_jetSum n (contDiff_Ds hV))).add
      (continuous_jetSum n (contDiff_Dt hV))

/-- The weighted `L²` norms of the derivatives of a test function. -/
lemma eLpNorm_wt_pD_le (hV : IsTest V) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (p : CylinderSobolev.idx k) :
    eLpNorm (fun y => wt δ y * pD p.1.1 p.1.2 V y) 2 cyl ≤ ENNReal.ofReal ‖toH k hδ hV‖ := by
  have h1 := norm_wdv_le (toH k hδ hV) p
  have hwd : HasWeakDeriv p.1.1 p.1.2
      ((H.toSub (toH k hδ hV) : CylinderSobolev.Hsub k hδ) : Lp ℝ 2 cyl) (pD p.1.1 p.1.2 V) :=
    (hV.smPer.hasWeakDeriv p.1.1 p.1.2).congr_ae (hV.memLp 2).coeFn_toLp.symm (ae_eq_refl _)
  have e : (wdv (H.toSub (toH k hδ hV)) p : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => wt δ y * pD p.1.1 p.1.2 V y := by
    filter_upwards [coeFn_wdv (H.toSub (toH k hδ hV)) p,
      dv_unique (H.toSub (toH k hδ hV)) p hwd ((hV.pD p.1.1 p.1.2).memLp 2)] with x h1 h2
    rw [h1, h2]
  rw [← eLpNorm_congr_ae e, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal h1

lemma wt_jetSum_le_sum (hV : IsTest V) (k : ℕ) (δ : ℝ) (y : ℝ × ℝ) :
    ‖wt δ y * jetSum k V y‖ ≤ 3 ^ k *
      ‖∑ p : CylinderSobolev.idx k, |wt δ y * pD p.1.1 p.1.2 V y|‖ := by
  have hw := wt_pos δ y
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hw.le (jetSum_nonneg _ _ _)),
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  calc wt δ y * jetSum k V y ≤ wt δ y * (3 ^ k * ∑ p : CylinderSobolev.idx k,
        |pD p.1.1 p.1.2 V y|) := mul_le_mul_of_nonneg_left (jetSum_le k hV.smooth k le_rfl y) hw.le
    _ = 3 ^ k * ∑ p : CylinderSobolev.idx k, |wt δ y * pD p.1.1 p.1.2 V y| := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by rw [abs_mul, abs_of_pos hw]

/-- The weighted `L²` norm of the sum of the derivatives of a test function. -/
lemma eLpNorm_wt_jetSum_le (hV : IsTest V) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    eLpNorm (fun y => wt δ y * jetSum k V y) 2 cyl ≤
      ENNReal.ofReal (3 ^ k * Fintype.card (CylinderSobolev.idx k) * ‖toH k hδ hV‖) := by
  have hm : ∀ p : CylinderSobolev.idx k, AEStronglyMeasurable
      (fun y => |wt δ y * pD p.1.1 p.1.2 V y|) cyl := fun p =>
    ((continuous_wt δ).mul (contDiff_pD hV.smooth p.1.1 p.1.2).continuous).abs.aestronglyMeasurable
  have h1 : eLpNorm (fun y => wt δ y * jetSum k V y) 2 cyl ≤ ENNReal.ofReal (3 ^ k) *
      eLpNorm (fun y => ∑ p : CylinderSobolev.idx k, |wt δ y * pD p.1.1 p.1.2 V y|) 2 cyl :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun y => wt_jetSum_le_sum hV k δ y) 2
  refine h1.trans ?_
  have h2 : eLpNorm (fun y => ∑ p : CylinderSobolev.idx k, |wt δ y * pD p.1.1 p.1.2 V y|) 2 cyl ≤
      ∑ _p : CylinderSobolev.idx k, ENNReal.ofReal ‖toH k hδ hV‖ := by
    have h3 := eLpNorm_sum_le (μ := cyl) (p := 2) (s := Finset.univ)
      (f := fun (p : CylinderSobolev.idx k) y => |wt δ y * pD p.1.1 p.1.2 V y|)
      (fun p _ => hm p) (by norm_num)
    have e : (∑ p : CylinderSobolev.idx k, fun y => |wt δ y * pD p.1.1 p.1.2 V y|) =
        fun y => ∑ p : CylinderSobolev.idx k, |wt δ y * pD p.1.1 p.1.2 V y| := by
      funext y; rw [Finset.sum_apply]
    rw [e] at h3
    refine h3.trans (Finset.sum_le_sum fun p _ => ?_)
    refine le_trans (le_of_eq ?_) (eLpNorm_wt_pD_le hV k hδ p)
    exact eLpNorm_norm (fun y => wt δ y * pD p.1.1 p.1.2 V y)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  calc _ ≤ ENNReal.ofReal (3 ^ k) * ((Fintype.card (CylinderSobolev.idx k) : ℝ≥0∞) *
        ENNReal.ofReal ‖toH k hδ hV‖) := mul_le_mul' le_rfl h2
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, mul_assoc]

/-- **The bound for test functions**: `‖h · (V ∘ ψ̄)‖ ≤ C ‖V‖`. -/
theorem exists_comp_test (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) (hV : IsTest V) {δ : ℝ}
    (hδ : 0 ≤ δ) : ∃ u : H k hδ,
      (∀ᵐ x ∂cyl, 0 < σ * x.1 → valCLM k hδ u x = compFn D ψ₁ ψ₂ h V x) ∧
      ‖u‖ ≤ normConst k δ c B A M * ‖toH k hδ hV‖ := by
  obtain ⟨u, hu, hun⟩ := exists_extension (X.halfSmooth_compFn hV) X.hσ hδ
  refine ⟨u, hu, hun.trans ?_⟩
  have hK := compConst_nonneg X.B_nonneg k
  have hA := X.A_nonneg
  have hE := (Real.exp_pos (δ * M)).le
  set K := Real.exp (δ * M) * compConst B k * A with hKdef
  have hK0 : 0 ≤ K := by positivity
  set G : ℝ × ℝ → ℝ := fun y => wt δ y * jetSum k V y with hG
  have hGm : AEStronglyMeasurable G cyl :=
    ((continuous_wt δ).mul (continuous_jetSum k hV.smooth)).aestronglyMeasurable
  have hp : ∀ p : CylinderSobolev.idx k, halfNorm σ δ (compFn D ψ₁ ψ₂ h V) p.1.1 p.1.2 ≤
      K * (jacConst c * (3 ^ k * Fintype.card (CylinderSobolev.idx k))) * ‖toH k hδ hV‖ := by
    intro p
    have h1 : eLpNorm (fun x => wt δ x * cutD σ (compFn D ψ₁ ψ₂ h V) p.1.1 p.1.2 x) 2 cyl ≤
        ENNReal.ofReal K * eLpNorm (D.indicator fun x => G (c51_w (ψ₁ x, ψ₂ x))) 2 cyl := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx, cutD, indicator_of_mem (X.sub hx), norm_mul,
          Real.norm_of_nonneg (wt_pos δ x).le, Real.norm_eq_abs, Real.norm_of_nonneg
            (mul_nonneg (wt_pos δ _).le (jetSum_nonneg _ _ _))]
        exact X.wt_pD_le hV hδ (mem_idx.1 p.2) hx
      · rw [indicator_of_notMem hx, norm_zero, mul_zero]
        by_cases hxU : x ∈ halfCyl σ
        · rw [cutD, indicator_of_mem hxU,
            X.pD_compFn_zero ((X.cover hxU).resolve_left hx), mul_zero, norm_zero]
        · rw [cutD, indicator_of_notMem hxU, mul_zero, norm_zero]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict X.isOpen_D.measurableSet] at h1
    have h2 := (h1.trans (mul_le_mul' le_rfl (X.eLpNorm_bar_le hGm))).trans (mul_le_mul' le_rfl
      (mul_le_mul' le_rfl (eLpNorm_wt_jetSum_le hV k hδ)))
    rw [← ENNReal.ofReal_mul (jacConst_nonneg c), ← ENNReal.ofReal_mul hK0] at h2
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq ?_
    have := jacConst_nonneg c
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  have hs := Finset.sum_le_sum fun (p : CylinderSobolev.idx k) (_ : p ∈ Finset.univ) => hp p
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  refine (mul_le_mul_of_nonneg_left hs (extConst_nonneg k)).trans_eq ?_
  unfold normConst; ring

end HalfComp

/-- The test functions as an additive subgroup of `H^{k,δ}(ℝ × S¹)`. -/
def testSubgroup (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : AddSubgroup (H k hδ) where
  carrier := {u | ∃ φ, ∃ hφ : IsTest φ, u = toH k hδ hφ}
  zero_mem' := by
    have h0 : IsTest (fun _ : ℝ × ℝ => (0 : ℝ)) :=
      ⟨contDiff_const, fun _ _ => rfl, ⟨0, fun _ _ _ => rfl⟩⟩
    refine ⟨_, h0, ?_⟩
    apply valCLM_injective
    rw [map_zero]
    exact (Lp.eq_zero_iff_ae_eq_zero.2 (h0.memLp 2).coeFn_toLp).symm
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨φ', hφ', rfl⟩
    refine ⟨_, hφ.add hφ', ?_⟩
    apply valCLM_injective
    rw [map_add]
    exact (MemLp.toLp_add (hφ.memLp 2) (hφ'.memLp 2)).symm
  neg_mem' := by
    rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨_, hφ.const_mul (-1), ?_⟩
    apply valCLM_injective
    rw [map_neg, ← neg_one_smul ℝ]
    exact (MemLp.toLp_const_smul (-1 : ℝ) (hφ.memLp 2)).symm

namespace HalfComp

variable {σ : ℝ} {k : ℕ} {c B A M : ℝ} {D D' : Set (ℝ × ℝ)} {ψ₁ ψ₂ h : ℝ × ℝ → ℝ}

/-- **The composition operator on `H^{k,δ}`**: for every `V ∈ H^{k,δ}(ℝ × S¹)` the function
`h · (V ∘ ψ̄)` on `{σ s > 0}` is the restriction of an element of `H^{k,δ}(ℝ × S¹)` of norm at most
`C ‖V‖ + η`, with `C` depending on the constants of the data only. -/
theorem exists_comp (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) {δ : ℝ} (hδ : 0 ≤ δ) (V : H k hδ)
    {η : ℝ} (hη : 0 < η) : ∃ u : H k hδ,
      (∀ᵐ x ∂cyl, 0 < σ * x.1 → valCLM k hδ u x = compFn D ψ₁ ψ₂ h (valCLM k hδ V) x) ∧
      ‖u‖ ≤ normConst k δ c B A M * ‖V‖ + η := by
  set C := normConst k δ c B A M with hC
  have hC0 : 0 ≤ C := X.normConst_nonneg δ
  set η' := η / (3 * (C + 1)) with hη'
  have hη'p : 0 < η' := by positivity
  have hcl : V ∈ closure (testSubgroup k hδ : Set (H k hδ)) := by
    have : (testSubgroup k hδ : Set (H k hδ)) =
      {u : H k hδ | ∃ φ, ∃ hφ : IsTest φ, u = toH k hδ hφ} := rfl
    rw [this, (dense_test k hδ).closure_eq]; exact mem_univ _
  obtain ⟨v, hv, hvs, hv0, hvn⟩ := controlled_sum_of_mem_closure hcl
    (b := fun n => η' * (1 / 2) ^ n) (fun n => by positivity)
  have hex : ∀ n, ∃ u : H k hδ, (∀ᵐ x ∂cyl, 0 < σ * x.1 →
      valCLM k hδ u x = compFn D ψ₁ ψ₂ h (valCLM k hδ (v n)) x) ∧ ‖u‖ ≤ C * ‖v n‖ := by
    intro n
    obtain ⟨φ, hφ, e⟩ := hvs n
    obtain ⟨u, hu, hun⟩ := X.exists_comp_test hφ hδ
    refine ⟨u, ?_, by rw [e]; exact hun⟩
    have e2 : (valCLM k hδ (v n) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ := by
      rw [e]; exact (hφ.memLp 2).coeFn_toLp
    filter_upwards [hu, X.compFn_congr e2] with x h1 h2 hx
    rw [h1 hx, h2]
  choose u hu hun using hex
  have hv0' : ‖v 0‖ ≤ ‖V‖ + η' := by
    have h1 : ‖-v 0 + V‖ < η' := by simpa using hv0
    calc ‖v 0‖ = ‖V - (-v 0 + V)‖ := by congr 1; abel
      _ ≤ ‖V‖ + ‖-v 0 + V‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hbd : ∀ n, ‖u (n + 1)‖ ≤ C * η' * (1 / 2) ^ (n + 1) := fun n => by
    refine (hun _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hvn (n + 1) (Nat.succ_pos n)).le hC0
  have hgeo : HasSum (fun n : ℕ => C * η' * (1 / 2 : ℝ) ^ (n + 1)) (C * η') := by
    have h1 := (hasSum_geometric_two).mul_left (C * η' * (1 / 2))
    have e : C * η' * (1 / 2) * 2 = C * η' := by ring
    rw [e] at h1
    exact h1.congr_fun fun n => by simp only [pow_succ]; ring
  have hsum' : Summable fun n => u (n + 1) := Summable.of_norm_bounded hgeo.summable hbd
  have hsum : Summable u := (summable_nat_add_iff 1).1 hsum'
  refine ⟨∑' n, u n, ?_, ?_⟩
  · -- both sides are limits in `L²`
    have hI : MeasurableSet {s : ℝ | 0 < σ * s} := (isOpen_lt continuous_const
      (continuous_const.mul continuous_id)).measurableSet
    set P := GWMemoir.Neck.indOp {s : ℝ | 0 < σ * s} hI with hP
    have hPf : ∀ f : Lp ℝ 2 cyl, ∀ᵐ x ∂cyl, 0 < σ * x.1 → P f x = f x := fun f => by
      filter_upwards [coeFn_mulOp (fun x => {s : ℝ | 0 < σ * s}.indicator 1 x.1)
        ((measurable_one.indicator hI).comp measurable_fst).aestronglyMeasurable 1
        (fun x => by
          by_cases h : x.1 ∈ {s : ℝ | 0 < σ * s} <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]) f] with x hx hxs
      change GWMemoir.Neck.indOp _ hI f x = _
      rw [show GWMemoir.Neck.indOp _ hI f x = _ from hx,
        indicator_of_mem (show x.1 ∈ {s : ℝ | 0 < σ * s} from hxs)]
      simp
    have hPz : ∀ f g : Lp ℝ 2 cyl, (∀ᵐ x ∂cyl, 0 < σ * x.1 → f x = g x) → P f = P g := by
      intro f g hfg
      have : f - g ∈ GWMemoir.Neck.vanishLp {s : ℝ | 0 < σ * s} hI := by
        rw [GWMemoir.Neck.mem_vanishLp]
        filter_upwards [hfg, Lp.coeFn_sub f g] with x h1 h2 hx
        rw [h2, Pi.sub_apply, h1 hx, sub_self]
      have h0 : P (f - g) = 0 := this
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have hn : ∀ n, P (valCLM k hδ (u n)) = P (X.op (valCLM k hδ (v n))) := fun n => by
      refine hPz _ _ ?_
      filter_upwards [hu n, X.coeFn_op (valCLM k hδ (v n))] with x h1 h2 hx
      rw [h1 hx, h2]
    have t1 : Tendsto (fun n => P (valCLM k hδ (∑ i ∈ Finset.range (n + 1), u i))) atTop
        (𝓝 (P (valCLM k hδ (∑' n, u n)))) :=
      ((P.comp (valCLM k hδ)).continuous.tendsto _).comp
        ((tendsto_add_atTop_iff_nat 1).2 hsum.hasSum.tendsto_sum_nat)
    have t2 : Tendsto (fun n => P (X.op (valCLM k hδ (∑ i ∈ Finset.range (n + 1), v i)))) atTop
        (𝓝 (P (X.op (valCLM k hδ V)))) :=
      ((P.comp (X.op.comp (valCLM k hδ))).continuous.tendsto _).comp hv
    have e : ∀ n, P (valCLM k hδ (∑ i ∈ Finset.range (n + 1), u i)) =
        P (X.op (valCLM k hδ (∑ i ∈ Finset.range (n + 1), v i))) := fun n => by
      simp only [map_sum, hn]
    simp only [e] at t1
    have hfin := tendsto_nhds_unique t1 t2
    filter_upwards [hPf (valCLM k hδ (∑' n, u n)), hPf (X.op (valCLM k hδ V)),
      X.coeFn_op (valCLM k hδ V)] with x h1 h2 h3 hx
    rw [← h1 hx, hfin, h2 hx, h3]
  · have h1 : ∑' n, u n = u 0 + ∑' n, u (n + 1) := hsum.tsum_eq_zero_add
    have h2 : ‖∑' n, u (n + 1)‖ ≤ C * η' := tsum_of_norm_bounded hgeo hbd
    have h3 : C * η' + C * η' ≤ η := by
      have : η = 3 * (C + 1) * η' := by rw [hη']; field_simp
      nlinarith
    calc ‖∑' n, u n‖ ≤ ‖u 0‖ + ‖∑' n, u (n + 1)‖ := by rw [h1]; exact norm_add_le _ _
      _ ≤ C * (‖V‖ + η') + C * η' :=
        add_le_add ((hun 0).trans (mul_le_mul_of_nonneg_left hv0' hC0)) h2
      _ ≤ C * ‖V‖ + η := by linarith

end HalfComp

/-! ## 6. Convergence -/

/-- The mass of a function on the cylinder which is bounded by `ε` and supported in `|s| ≤ S`. -/
lemma halfNorm_le_of_bdd {σ δ ε S : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hS : 0 ≤ S)
    {w : ℝ × ℝ → ℝ} {a b : ℕ} (hw : ∀ x ∈ halfCyl σ, |pD a b w x| ≤ ε)
    (hs : ∀ x ∈ halfCyl σ, S < |x.1| → pD a b w x = 0) :
    halfNorm σ δ w a b ≤ Real.exp (δ * S) * (2 * S + 1) * ε := by
  have hE := (Real.exp_pos (δ * S)).le
  have hSm : MeasurableSet (Icc (-S) S ×ˢ (univ : Set ℝ)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have h1 : eLpNorm (fun x => wt δ x * cutD σ w a b x) 2 cyl ≤ ENNReal.ofReal (Real.exp (δ * S) * ε) *
      eLpNorm ((Icc (-S) S ×ˢ (univ : Set ℝ)).indicator fun _ => (1 : ℝ)) 2 cyl := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
    by_cases hx : |x.1| ≤ S
    · rw [indicator_of_mem (show x ∈ Icc (-S) S ×ˢ (univ : Set ℝ) from ⟨abs_le.1 hx, mem_univ _⟩),
        norm_one, mul_one, norm_mul, Real.norm_of_nonneg (wt_pos δ x).le, Real.norm_eq_abs]
      refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hδ)) ?_ (abs_nonneg _) hE
      by_cases hxU : x ∈ halfCyl σ
      · rw [cutD, indicator_of_mem hxU]; exact hw x hxU
      · rw [cutD, indicator_of_notMem hxU, abs_zero]; exact hε
    · have : cutD σ w a b x = 0 := by
        by_cases hxU : x ∈ halfCyl σ
        · rw [cutD, indicator_of_mem hxU]; exact hs x hxU (not_le.1 hx)
        · rw [cutD, indicator_of_notMem hxU]
      rw [this, mul_zero, norm_zero]; positivity
  have h2 : eLpNorm ((Icc (-S) S ×ˢ (univ : Set ℝ)).indicator fun _ => (1 : ℝ)) 2 cyl ≤
      ENNReal.ofReal (2 * S + 1) := by
    rw [eLpNorm_indicator_const hSm (by norm_num) (by norm_num), enorm_one, one_mul]
    have hm : cyl (Icc (-S) S ×ˢ (univ : Set ℝ)) = ENNReal.ofReal (2 * S) := by
      rw [cyl, Measure.prod_prod, Real.volume_Icc, Measure.restrict_apply_univ, Real.volume_Ioc]
      rw [sub_neg_eq_add, sub_zero, ENNReal.ofReal_one, mul_one]; congr 1; ring
    rw [hm]
    have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * S + 1) := ENNReal.one_le_ofReal.2 (by linarith)
    calc ENNReal.ofReal (2 * S) ^ (1 / (2 : ℝ≥0∞).toReal)
        ≤ ENNReal.ofReal (2 * S + 1) ^ (1 / (2 : ℝ≥0∞).toReal) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) (by norm_num)
      _ ≤ ENNReal.ofReal (2 * S + 1) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le h3 (by norm_num)
      _ = _ := ENNReal.rpow_one _
  have h3 := h1.trans (mul_le_mul' le_rfl h2)
  rw [← ENNReal.ofReal_mul (by positivity)] at h3
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h3).trans_eq ?_
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

section Limit

variable {σ : ℝ} {k : ℕ} {c B A M : ℝ} {D D' : ℕ → Set (ℝ × ℝ)} {ψ₁ ψ₂ h : ℕ → ℝ × ℝ → ℝ}
  {E E' : Set (ℝ × ℝ)} {χ₁ χ₂ g : ℝ × ℝ → ℝ} {δ : ℝ}

/-- Convergence for a fixed test function. -/
theorem exists_comp_tendsto_test (X : ∀ᶠ j in atTop,
      HalfComp σ k c B A M (D j) (D' j) (ψ₁ j) (ψ₂ j) (h j))
    (Y : HalfComp σ k c B A M E E' χ₁ χ₂ g) (hδ : 0 ≤ δ) {V : ℝ × ℝ → ℝ} (hV : IsTest V)
    (hloc : ∀ S, ∀ ε > 0, ∀ᶠ j in atTop, JetDom (halfCyl σ ∩ {x | |x.1| < S}) k (fun _ => ε)
      fun x => compFn (D j) (ψ₁ j) (ψ₂ j) (h j) V x - compFn E χ₁ χ₂ g V x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ u : H k hδ, (∀ᵐ x ∂cyl, 0 < σ * x.1 → valCLM k hδ u x =
      compFn (D j) (ψ₁ j) (ψ₂ j) (h j) V x - compFn E χ₁ χ₂ g V x) ∧ ‖u‖ ≤ ε := by
  obtain ⟨S₀, hS₀⟩ := hV.bddSupp
  set S := |S₀| + |M| with hS
  have hS0 : 0 ≤ S := by positivity
  have hS₀' : S₀ + M ≤ S := add_le_add (le_abs_self _) (le_abs_self _)
  set K := extConst k * (Fintype.card (CylinderSobolev.idx k) * (Real.exp (δ * S) * (2 * S + 1)))
    with hK
  have hK0 : 0 ≤ K := by have := extConst_nonneg k; positivity
  have hε' : 0 < ε / (K + 1) := by positivity
  filter_upwards [X, hloc (S + 1) _ hε'] with j Xj hj
  set w : ℝ × ℝ → ℝ := fun x => compFn (D j) (ψ₁ j) (ψ₂ j) (h j) V x - compFn E χ₁ χ₂ g V x with hw
  have h1 := Xj.halfSmooth_compFn hV
  have h2 := Y.halfSmooth_compFn hV
  have hws : ContDiffOn ℝ ∞ w (halfCyl σ) := h1.smooth.sub h2.smooth
  have hw0 : ∀ x : ℝ × ℝ, S < |x.1| → w x = 0 := fun x hx => by
    simp only [hw]
    rw [Xj.compFn_supp hS₀ (hS₀'.trans_lt hx) hV.periodic,
      Y.compFn_supp hS₀ (hS₀'.trans_lt hx) hV.periodic, sub_zero]
  have hout : IsOpen {x : ℝ × ℝ | S < |x.1|} := isOpen_lt continuous_const continuous_fst.abs
  have hz : ∀ a b, ∀ x : ℝ × ℝ, S < |x.1| → pD a b w x = 0 := fun a b x hx =>
    abs_nonpos_iff.1 ((JetDom.of_zero (n := a + b) (M := fun _ => 0) hout (fun _ _ => le_rfl)
      fun y hy => hw0 y hy).pD le_rfl hx)
  have hb : ∀ a b, a + b ≤ k → ∀ x ∈ halfCyl σ, |pD a b w x| ≤ ε / (K + 1) := by
    intro a b hab x hx
    by_cases hxS : |x.1| < S + 1
    · exact hj.pD hab ⟨hx, hxS⟩
    · rw [hz a b x (by linarith), abs_zero]; exact hε'.le
  have hwH : HalfSmooth σ k w :=
    ⟨hws, fun s t hs => by simp only [hw]; rw [h1.periodic s t hs, h2.periodic s t hs],
      ⟨S, fun x _ hx => hw0 x hx⟩, fun a b hab => ⟨_, hb a b hab⟩⟩
  obtain ⟨u, hu, hun⟩ := exists_extension hwH Y.hσ hδ
  refine ⟨u, hu, hun.trans ?_⟩
  have hp := Finset.sum_le_sum fun (p : CylinderSobolev.idx k) (_ : p ∈ Finset.univ) =>
    halfNorm_le_of_bdd (σ := σ) hδ hε'.le hS0 (hb p.1.1 p.1.2 (mem_idx.1 p.2))
      fun x _ hx => hz p.1.1 p.1.2 x hx
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  calc _ ≤ extConst k * _ := mul_le_mul_of_nonneg_left hp (extConst_nonneg k)
    _ = K * (ε / (K + 1)) := by rw [hK]; ring
    _ ≤ (K + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- **Convergence of `h_j · (V_j ∘ ψ_j)`** in `H^{k,δ}` of the half-cylinder: the data have common
constants, `V_j → V` in `H^{k,δ}(ℝ × S¹)`, and for every test function `W` the functions
`h_j · (W ∘ ψ_j)` converge to `g · (W ∘ χ)` with all derivatives up to order `k`, uniformly on
bounded parts of the half-cylinder. -/
theorem exists_comp_tendsto (X : ∀ᶠ j in atTop,
      HalfComp σ k c B A M (D j) (D' j) (ψ₁ j) (ψ₂ j) (h j))
    (Y : HalfComp σ k c B A M E E' χ₁ χ₂ g) (hδ : 0 ≤ δ)
    (hloc : ∀ W : ℝ × ℝ → ℝ, IsTest W → ∀ S, ∀ ε > 0, ∀ᶠ j in atTop,
      JetDom (halfCyl σ ∩ {x | |x.1| < S}) k (fun _ => ε)
        fun x => compFn (D j) (ψ₁ j) (ψ₂ j) (h j) W x - compFn E χ₁ χ₂ g W x)
    {V : ℕ → H k hδ} {V₀ : H k hδ} (hV : Tendsto V atTop (𝓝 V₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ u : H k hδ, (∀ᵐ x ∂cyl, 0 < σ * x.1 → valCLM k hδ u x =
      compFn (D j) (ψ₁ j) (ψ₂ j) (h j) (valCLM k hδ (V j)) x -
        compFn E χ₁ χ₂ g (valCLM k hδ V₀) x) ∧ ‖u‖ ≤ ε := by
  set C := HalfComp.normConst k δ c B A M with hC
  have hC0 : 0 ≤ C := Y.normConst_nonneg δ
  set η := ε / (5 * (C + 1)) with hη
  have hηp : 0 < η := by positivity
  have hηε : 5 * (C + 1) * η = ε := by rw [hη]; field_simp
  obtain ⟨_, hball, W, hW, rfl⟩ := Metric.dense_iff.1 (dense_test k hδ) V₀ η hηp
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have hVj : ∀ᶠ j in atTop, ‖V j - V₀‖ < η := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hV).eventually (gt_mem_nhds hηp)
    exact this
  filter_upwards [X, exists_comp_tendsto_test X Y hδ hW (hloc W hW) hηp, hVj] with j Xj h1 h2
  obtain ⟨u₁, hu₁, hn₁⟩ := h1
  -- `T_j (V_j - W)`
  obtain ⟨u₂, hu₂, hn₂⟩ := Xj.exists_comp hδ (V j - toH k hδ hW) hηp
  -- `T (W - V₀)`
  obtain ⟨u₃, hu₃, hn₃⟩ := Y.exists_comp hδ (toH k hδ hW - V₀) hηp
  have e : ∀ v : H k hδ, ((valCLM k hδ (v - toH k hδ hW) : Lp ℝ 2 cyl) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => valCLM k hδ v x - W x := fun v => by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (valCLM k hδ v) (valCLM k hδ (toH k hδ hW)),
      (hW.memLp 2).coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply]
    exact congrArg (fun r => valCLM k hδ v x - r) h2
  have e' : ((valCLM k hδ (toH k hδ hW - V₀) : Lp ℝ 2 cyl) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => W x - valCLM k hδ V₀ x := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (valCLM k hδ (toH k hδ hW)) (valCLM k hδ V₀),
      (hW.memLp 2).coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply]
    exact congrArg (fun r => r - valCLM k hδ V₀ x) h2
  refine ⟨u₁ + u₂ + u₃, ?_, ?_⟩
  · rw [map_add, map_add]
    filter_upwards [hu₁, hu₂, hu₃, Xj.compFn_congr (e (V j)), Y.compFn_congr e',
      Lp.coeFn_add (valCLM k hδ u₁ + valCLM k hδ u₂) (valCLM k hδ u₃),
      Lp.coeFn_add (valCLM k hδ u₁) (valCLM k hδ u₂)] with x h1 h2 h3 h4 h5 h6 h7 hx
    rw [h6, Pi.add_apply, h7, Pi.add_apply, h1 hx, h2 hx, h3 hx, h4, h5]
    simp only [compFn, indicator]
    split_ifs <;> ring
  · have h4 : ‖V j - toH k hδ hW‖ ≤ 2 * η := by
      calc ‖V j - toH k hδ hW‖ = ‖(V j - V₀) - (toH k hδ hW - V₀)‖ := by congr 1; abel
        _ ≤ ‖V j - V₀‖ + ‖toH k hδ hW - V₀‖ := norm_sub_le _ _
        _ ≤ 2 * η := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hC0
    have h6 := mul_le_mul_of_nonneg_left hball.le hC0
    calc ‖u₁ + u₂ + u₃‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ := norm_add₃_le
      _ ≤ η + (C * (2 * η) + η) + (C * η + η) := by linarith
      _ ≤ ε := by rw [← hηε]; nlinarith

end Limit

end GWMemoir.General
