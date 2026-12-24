import Polyfold.Chapter1.ScBanach
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The sc-Banach space `C^m(S¹)`

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, §3.3: the averaging
over the middle loop uses the space `C⁰(S¹)` with the filtration `C^m(S¹)`, `S¹ = ℝ/ℤ`.

* `loopLvl m`: the space `C^m(S¹, ℝ)`, as the closed subspace of the tuples `(g₀, …, g_m)` in
  `C(S¹, ℝ)^{m+1}` with `g_{i+1} = g_i'`; the relation is written as
  `g_i(t) - g_i(0) = ∫_0^t g_{i+1}` (`mem_loopLvl`, `loop_hasDerivAt`).  The norm is
  `max_i ‖g_i‖_{C⁰}`.
* `loopSc`: the sc-Banach space with these levels; the inclusions are compact by the theorem of
  Arzelà–Ascoli, and the smooth functions are dense in every level by the theorem of
  Stone–Weierstrass and integration.
* `loopOf hf m`: the element of level `m` given by a smooth `1`-periodic function.

The space of loops in `ℝ^ι` is the finite product `vecSc ι loopSc`.
-/

open Set Filter Topology MeasureTheory Polyfold
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

/-! ## 1. The levels -/

/-- The integral `g ↦ ∫_0^t g` on `C(S¹)`. -/
def loopInt (t : ℝ) : C(UnitAddCircle, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ u in (0 : ℝ)..t, g (u : UnitAddCircle)
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply]
        exact intervalIntegral.integral_add
          ((f.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable _ _)
          ((g.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable _ _)
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply, intervalIntegral.integral_smul, RingHom.id_apply] }
    |t| fun g => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ‖g‖)
        (f := fun u : ℝ => g (u : UnitAddCircle)) fun u _ => g.norm_coe_le_norm _
      simpa [mul_comm] using this

lemma loopInt_apply (t : ℝ) (g : C(UnitAddCircle, ℝ)) :
    loopInt t g = ∫ u in (0 : ℝ)..t, g (u : UnitAddCircle) := rfl

/-- `C^m(S¹)`: the tuples `(g₀, …, g_m)` of continuous functions with `g_{i+1} = g_i'`. -/
def loopLvl (m : ℕ) : Submodule ℝ (Fin (m + 1) → C(UnitAddCircle, ℝ)) where
  carrier := {g | ∀ (i : Fin m) (t : ℝ),
    g i.castSucc (t : UnitAddCircle) - g i.castSucc ((0 : ℝ) : UnitAddCircle) = loopInt t (g i.succ)}
  add_mem' := fun {f g} hf hg i t => by
    simp only [Pi.add_apply, ContinuousMap.add_apply, map_add, ← hf i t, ← hg i t]; ring
  zero_mem' := fun i t => by simp
  smul_mem' := fun c g hg i t => by
    simp only [Pi.smul_apply, ContinuousMap.smul_apply, map_smul, ← hg i t, smul_eq_mul]; ring

lemma mem_loopLvl {m : ℕ} {g : Fin (m + 1) → C(UnitAddCircle, ℝ)} :
    g ∈ loopLvl m ↔ ∀ (i : Fin m) (t : ℝ),
      g i.castSucc (t : UnitAddCircle) - g i.castSucc ((0 : ℝ) : UnitAddCircle) =
        ∫ u in (0 : ℝ)..t, g i.succ (u : UnitAddCircle) := Iff.rfl

lemma isClosed_loopLvl (m : ℕ) :
    IsClosed (loopLvl m : Set (Fin (m + 1) → C(UnitAddCircle, ℝ))) := by
  have : (loopLvl m : Set (Fin (m + 1) → C(UnitAddCircle, ℝ))) = ⋂ (i : Fin m) (t : ℝ),
      {g | g i.castSucc (t : UnitAddCircle) - g i.castSucc ((0 : ℝ) : UnitAddCircle) =
        loopInt t (g i.succ)} := by
    ext g; simp only [mem_iInter]; rfl
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun t => isClosed_eq ?_ ?_
  · exact ((continuous_eval_const _).comp (continuous_apply _)).sub
      ((continuous_eval_const _).comp (continuous_apply _))
  · exact (loopInt t).continuous.comp (continuous_apply _)

instance (m : ℕ) : CompleteSpace (loopLvl m) := (isClosed_loopLvl m).completeSpace_coe

/-- `g_{i+1}` is the derivative of `g_i`. -/
lemma loop_hasDerivAt {m : ℕ} (g : loopLvl m) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun u : ℝ => g.1 i.castSucc (u : UnitAddCircle)) (g.1 i.succ (t : UnitAddCircle)) t := by
  have hc : Continuous fun u : ℝ => g.1 i.succ (u : UnitAddCircle) :=
    (g.1 i.succ).continuous.comp (AddCircle.continuous_mk' 1)
  have h1 := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const (g.1 i.castSucc ((0 : ℝ) : UnitAddCircle))
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  have := mem_loopLvl.1 g.2 i u
  simp only; linarith

/-- The inclusion `C^{m+1}(S¹) → C^m(S¹)`. -/
def loopIncl (m : ℕ) : loopLvl (m + 1) →L[ℝ] loopLvl m :=
  ((ContinuousLinearMap.pi fun i : Fin (m + 1) =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => C(UnitAddCircle, ℝ)) i.castSucc).comp
      (loopLvl (m + 1)).subtypeL).codRestrict (loopLvl m) fun g => mem_loopLvl.2 fun i t => by
        have := mem_loopLvl.1 g.2 i.castSucc t
        simpa using this

lemma loopIncl_apply (m : ℕ) (g : loopLvl (m + 1)) (i : Fin (m + 1)) :
    (loopIncl m g).1 i = g.1 i.castSucc := rfl

lemma loopIncl_injective (m : ℕ) : Function.Injective (loopIncl m) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  have h1 : ∀ i : Fin (m + 1), g.1 i.castSucc = 0 := fun i => by
    rw [← loopIncl_apply, hg]; rfl
  refine Subtype.ext (funext fun j => ?_)
  refine Fin.lastCases ?_ (fun i => h1 i) j
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h2 := loop_hasDerivAt g (Fin.last m) t
  rw [h1] at h2
  have h3 := h2.unique (hasDerivAt_const t (0 : ℝ))
  rwa [Fin.succ_last] at h3

/-! ## 2. Compactness of the inclusions -/

lemma coe_add_int (t : ℝ) (n : ℤ) : ((t + n : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  have h : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
  rw [AddCircle.coe_add, h, add_zero]

/-- A function on `S¹` which is `1`-Lipschitz on `ℝ` is `1`-Lipschitz. -/
lemma lipschitz_circle {f : UnitAddCircle → ℝ}
    (h : ∀ s t : ℝ, |f (s : UnitAddCircle) - f (t : UnitAddCircle)| ≤ |s - t|) :
    LipschitzWith 1 f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h1 := h s (t + round (s - t))
  rw [coe_add_int] at h1
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  refine h1.trans (le_of_eq ?_)
  have h3 : ‖((s - t : ℝ) : UnitAddCircle)‖ = |s - t - round (s - t)| := UnitAddCircle.norm_eq
  rw [show s - (t + round (s - t)) = s - t - round (s - t) by ring, ← h3]
  rfl

/-- The `1`-bounded and `1`-Lipschitz functions on `S¹`. -/
def lipBall : Set C(UnitAddCircle, ℝ) := {f | (∀ x, f x ∈ Icc (-1 : ℝ) 1) ∧ LipschitzWith 1 f}

lemma isCompact_lipBall : IsCompact lipBall := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have e : ContinuousMap.toFun '' lipBall =
        {F : UnitAddCircle → ℝ | (∀ x, F x ∈ Icc (-1 : ℝ) 1) ∧ LipschitzWith 1 F} := by
      ext F
      constructor
      · rintro ⟨f, hf, rfl⟩; exact hf
      · rintro ⟨h1, h2⟩; exact ⟨⟨F, h2.continuous⟩, ⟨h1, h2⟩, rfl⟩
    rw [e]
    have hK : IsCompact (Set.pi univ fun _ : UnitAddCircle => Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine (hK.inter_right (isClosed_setOfPred_lipschitzWith 1)).of_isClosed_subset ?_ ?_
    · have e2 : {F : UnitAddCircle → ℝ | (∀ x, F x ∈ Icc (-1 : ℝ) 1) ∧ LipschitzWith 1 F} =
          (Set.pi univ fun _ => Icc (-1 : ℝ) 1) ∩ {F | LipschitzWith 1 F} := by
        ext F; exact ⟨fun h => ⟨fun x _ => h.1 x, h.2⟩, fun h => ⟨fun x => h.1 x trivial, h.2⟩⟩
      rw [e2]; exact hK.isClosed.inter (isClosed_setOfPred_lipschitzWith 1)
    · rintro F ⟨h1, h2⟩; exact ⟨fun x _ => h1 x, h2⟩
  · exact (LipschitzWith.uniformEquicontinuous _ 1 fun f => f.2.2).equicontinuous

lemma loop_lip {m : ℕ} (g : loopLvl (m + 1)) (hg : ‖g‖ ≤ 1) (i : Fin (m + 1)) :
    g.1 i.castSucc ∈ lipBall := by
  have hb : ∀ j x, |g.1 j x| ≤ 1 := fun j x =>
    ((g.1 j).norm_coe_le_norm x).trans ((norm_le_pi_norm g.1 j).trans hg)
  refine ⟨fun x => abs_le.1 (hb _ x), lipschitz_circle fun s t => ?_⟩
  have h1 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => g.1 i.castSucc (u : UnitAddCircle)) (C := 1) (x := t) (y := s)
    (fun u _ => (loop_hasDerivAt g i u).hasDerivWithinAt) (fun u _ => hb _ _) (mem_univ _)
    (mem_univ _)
  simpa using h1

lemma loopIncl_compact (m : ℕ) : IsCompactOperator (loopIncl m) := by
  have hemb : IsClosedEmbedding (Subtype.val : loopLvl m → Fin (m + 1) → C(UnitAddCircle, ℝ)) :=
    (isClosed_loopLvl m).isClosedEmbedding_subtypeVal
  refine ⟨Subtype.val ⁻¹' (Set.pi univ fun _ => lipBall),
    hemb.isCompact_preimage (isCompact_univ_pi fun _ => isCompact_lipBall), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : loopLvl (m + 1)) one_pos] with g hg i _
  exact loop_lip g (by simpa using hg) i

/-- The scale `C^m(S¹)`. -/
def loopScale : ScScale where
  lvl m := loopLvl m
  incl := loopIncl
  incl_injective := loopIncl_injective
  incl_isCompactOperator := loopIncl_compact

lemma loop_toBase : ∀ (m : ℕ) (g : loopScale m),
    (show loopLvl 0 from loopScale.toBase m g).1 0 = (show loopLvl m from g).1 0
  | 0, _ => rfl
  | m + 1, g => by
    rw [ScScale.toBase_succ]
    exact loop_toBase m (loopScale.incl m g)

lemma loopLvl_zero_ext {g h : loopLvl 0} (e : g.1 0 = h.1 0) : g = h :=
  Subtype.ext (funext fun i => by obtain rfl : i = 0 := Fin.fin_one_eq_zero i; exact e)

/-! ## 3. The elements given by smooth periodic functions -/

/-- A smooth `1`-periodic function. -/
structure IsLoop (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : Function.Periodic f 1

namespace IsLoop

variable {f g : ℝ → ℝ}

lemma deriv (hf : IsLoop f) : IsLoop (deriv f) where
  smooth := (contDiff_infty_iff_deriv.1 hf.smooth).2
  periodic t := by
    have h : (fun u => f (u + 1)) = f := funext hf.periodic
    rw [← deriv_comp_add_const, h]

lemma iter (hf : IsLoop f) : ∀ i, IsLoop (iteratedDeriv i f)
  | 0 => by simpa using hf
  | i + 1 => by rw [iteratedDeriv_succ]; exact (hf.iter i).deriv

/-- The continuous function on `S¹`. -/
def toMap (hf : IsLoop f) : C(UnitAddCircle, ℝ) where
  toFun := hf.periodic.lift
  continuous_toFun := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hf.smooth.continuous

@[simp] lemma toMap_coe (hf : IsLoop f) (t : ℝ) : hf.toMap (t : UnitAddCircle) = f t := rfl

lemma hasDerivAt_iter (hf : IsLoop f) (i : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (((hf.iter i).smooth.differentiable (by simp)) t).hasDerivAt

/-- An example: `t ↦ cos(2πt)`. -/
lemma cos_two_pi : IsLoop fun t => Real.cos (2 * Real.pi * t) where
  smooth := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  periodic t := by
    change Real.cos (2 * Real.pi * (t + 1)) = _
    rw [mul_add, mul_one, Real.cos_add_two_pi]

end IsLoop

/-- The element of `C^m(S¹)` given by a smooth `1`-periodic function. -/
def loopOf {f : ℝ → ℝ} (hf : IsLoop f) (m : ℕ) : loopLvl m :=
  ⟨fun i => (hf.iter i).toMap, mem_loopLvl.2 fun i t => by
    simp only [IsLoop.toMap_coe, Fin.val_castSucc, Fin.val_succ]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf.hasDerivAt_iter i u)
      ((hf.iter _).smooth.continuous.intervalIntegrable _ _)).symm⟩

lemma loopOf_coe {f : ℝ → ℝ} (hf : IsLoop f) (m : ℕ) (i : Fin (m + 1)) (t : ℝ) :
    (loopOf hf m).1 i (t : UnitAddCircle) = iteratedDeriv i f t := rfl

lemma loopOf_mem_smooth {f : ℝ → ℝ} (hf : IsLoop f) (m : ℕ) :
    (loopOf hf m : loopScale m) ∈ loopScale.smoothLvl m := by
  have h : ∀ j, loopScale.toBase j (loopOf hf j) = loopOf hf 0 := fun j =>
    loopLvl_zero_ext (loop_toBase j (loopOf hf j))
  exact loopScale.mem_smoothLvl_iff.2 fun j => ⟨loopOf hf j, by rw [h, h]⟩

/-! ## 4. Density -/

/-- The functions on `S¹` given by smooth periodic functions are dense in `C(S¹)`. -/
lemma dense_loops (g : C(UnitAddCircle, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, IsLoop f ∧ ∀ t, |f t - g (t : UnitAddCircle)| < ε := by
  let A : Subalgebra ℝ C(UnitAddCircle, ℝ) :=
    { carrier := {f | ContDiff ℝ ∞ fun t : ℝ => f (t : UnitAddCircle)}
      mul_mem' := fun {a b} (ha : ContDiff ℝ ∞ fun t : ℝ => a (t : UnitAddCircle))
        (hb : ContDiff ℝ ∞ fun t : ℝ => b (t : UnitAddCircle)) => ha.mul hb
      add_mem' := fun {a b} (ha : ContDiff ℝ ∞ fun t : ℝ => a (t : UnitAddCircle))
        (hb : ContDiff ℝ ∞ fun t : ℝ => b (t : UnitAddCircle)) => ha.add hb
      algebraMap_mem' := fun r =>
        (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => r) }
  have hsep : A.SeparatesPoints := by
    have hC : ContDiff ℝ ∞ fun t : ℝ => (AddCircle.toCircle (t : UnitAddCircle) : ℂ) := by
      simp only [AddCircle.toCircle_apply_mk, Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).cexp
    have hc : Continuous fun x : UnitAddCircle => (AddCircle.toCircle x : ℂ) :=
      continuous_subtype_val.comp AddCircle.continuous_toCircle
    intro x y hxy
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have h1 := hcon _ ⟨⟨fun x => (AddCircle.toCircle x : ℂ).re, Complex.continuous_re.comp hc⟩,
      Complex.reCLM.contDiff.comp hC, rfl⟩
    have h2 := hcon _ ⟨⟨fun x => (AddCircle.toCircle x : ℂ).im, Complex.continuous_im.comp hc⟩,
      Complex.imCLM.contDiff.comp hC, rfl⟩
    exact hxy (AddCircle.injective_toCircle one_ne_zero (Subtype.ext (Complex.ext h1 h2)))
  have hd := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hg : g ∈ A.topologicalClosure := by rw [hd]; trivial
  obtain ⟨f, hf, hfg⟩ := Metric.mem_closure_iff.1 (show g ∈ closure (A : Set _) from hg) ε hε
  refine ⟨fun t => f (t : UnitAddCircle), ⟨hf, fun t => ?_⟩, fun t => ?_⟩
  · simp only [AddCircle.coe_add_period]
  · have := (ContinuousMap.dist_apply_le_dist (f := g) (g := f) (t : UnitAddCircle)).trans_lt hfg
    rwa [dist_comm, Real.dist_eq] at this

/-- **Approximation in `C^m(S¹)`** by smooth functions. -/
lemma exists_loop_near : ∀ (m : ℕ) (g : loopLvl m) {ε : ℝ}, 0 < ε → ∃ f, IsLoop f ∧
    ∀ (i : Fin (m + 1)) (t : ℝ), |iteratedDeriv i f t - g.1 i (t : UnitAddCircle)| < ε
  | 0, g, ε, hε => by
    obtain ⟨f, hf, h⟩ := dense_loops (g.1 0) hε
    exact ⟨f, hf, fun i t => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simpa using h t⟩
  | m + 1, g, ε, hε => by
    let g' : loopLvl m := ⟨fun i => g.1 i.succ, mem_loopLvl.2 fun i t => by
      have := mem_loopLvl.1 g.2 i.succ t
      simpa using this⟩
    obtain ⟨f, hf, h⟩ := exists_loop_near m g' (half_pos hε)
    have hint : ∀ a b, IntervalIntegrable f volume a b := fun a b =>
      hf.smooth.continuous.intervalIntegrable a b
    have hg1 : Continuous fun u : ℝ => g.1 1 (u : UnitAddCircle) :=
      (g.1 1).continuous.comp (AddCircle.continuous_mk' 1)
    have hrel : ∀ t : ℝ, g.1 0 (t : UnitAddCircle) - g.1 0 ((0 : ℝ) : UnitAddCircle) =
        ∫ u in (0 : ℝ)..t, g.1 1 (u : UnitAddCircle) := fun t => mem_loopLvl.1 g.2 0 t
    -- the mean of `f` is small
    set c := ∫ u in (0 : ℝ)..1, f u with hc
    have hfg : ∀ u, |f u - g.1 1 (u : UnitAddCircle)| < ε / 2 := fun u => by
      have := h 0 u
      rwa [Fin.val_zero, iteratedDeriv_zero] at this
    have hc' : |c| ≤ ε / 2 := by
      have h0 := hrel 1
      have e1 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        simp
      rw [e1, sub_self] at h0
      have h1 : c = ∫ u in (0 : ℝ)..1, (f u - g.1 1 (u : UnitAddCircle)) := by
        rw [intervalIntegral.integral_sub (hint _ _) (hg1.intervalIntegrable _ _), ← h0, sub_zero]
      rw [h1]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε / 2)
        (f := fun u : ℝ => f u - g.1 1 (u : UnitAddCircle)) fun u _ => (hfg u).le
      simpa using this
    -- the primitive
    set a := g.1 0 ((0 : ℝ) : UnitAddCircle)
    set F : ℝ → ℝ := fun t => a + ∫ u in (0 : ℝ)..t, (f u - c) with hF
    have hcont : Continuous fun u => f u - c := hf.smooth.continuous.sub continuous_const
    have hder : ∀ t, HasDerivAt F (f t - c) t := fun t =>
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add a
    have hdF : deriv F = fun t => f t - c := funext fun t => (hder t).deriv
    have hFs : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.2
      ⟨fun t => (hder t).differentiableAt, by rw [hdF]; exact hf.smooth.sub contDiff_const⟩
    have hFp : Function.Periodic F 1 := fun t => by
      have hp : Function.Periodic (fun u => f u - c) 1 := fun u => by
        simp only [hf.periodic u]
      have h1 : ∫ u in t..t + 1, (f u - c) = 0 := by
        rw [hp.intervalIntegral_add_eq t 0, zero_add,
          intervalIntegral.integral_sub (hint _ _) (by simp), ← hc]; simp
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 t)
        (hcont.intervalIntegrable (μ := volume) t (t + 1))
      simp only [hF, ← h2, h1, add_zero]
    have hiter : ∀ (j : ℕ) (t : ℝ), iteratedDeriv (j + 1) F t =
        iteratedDeriv j f t - if j = 0 then c else 0 := fun j t => by
      rw [iteratedDeriv_succ', hdF]
      rcases j with _ | j
      · simp
      · rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have : deriv (fun t => f t - c) = deriv f := funext fun t => deriv_sub_const c
        simp [this]
    refine ⟨F, ⟨hFs, hFp⟩, fun i => Fin.cases (fun t => ?_) (fun j t => ?_) i⟩
    · -- the function itself, on one period
      have hsm : ∀ t ∈ Ico (0 : ℝ) 1, |F t - g.1 0 (t : UnitAddCircle)| < ε := fun t ht => by
        have e : F t - g.1 0 (t : UnitAddCircle) =
            ∫ u in (0 : ℝ)..t, (f u - c - g.1 1 (u : UnitAddCircle)) := by
          rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
            (hg1.intervalIntegrable _ _), ← hrel t]
          simp only [hF]; ring
        have hb : ∀ u, ‖f u - c - g.1 1 (u : UnitAddCircle)‖ ≤ ε := fun u => by
          rw [show f u - c - g.1 1 (u : UnitAddCircle) =
            (f u - g.1 1 (u : UnitAddCircle)) - c by ring]
          refine (norm_sub_le _ _).trans ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [hfg u]
        have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ε)
          (f := fun u : ℝ => f u - c - g.1 1 (u : UnitAddCircle)) fun u _ => hb u
        rw [e, ← Real.norm_eq_abs]
        refine h3.trans_lt ?_
        rw [sub_zero, abs_of_nonneg ht.1]
        nlinarith [ht.2]
      have h4 := hsm (Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      have e1 : F (Int.fract t) = F t := by
        have := hFp.sub_zsmul_eq (x := t) ⌊t⌋
        rw [zsmul_eq_mul, mul_one] at this
        exact this
      have e2 : ((Int.fract t : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
        have := coe_add_int (Int.fract t) ⌊t⌋
        rw [Int.fract_add_floor] at this
        exact this.symm
      rw [e1, e2] at h4
      simpa using h4
    · have h1 := h j t
      change |iteratedDeriv (j : ℕ) f t - g.1 j.succ (t : UnitAddCircle)| < ε / 2 at h1
      rw [Fin.val_succ, hiter]
      have h2 : |(if (j : ℕ) = 0 then c else 0)| ≤ ε / 2 := by
        split_ifs
        · exact hc'
        · simpa using (half_pos hε).le
      rw [show iteratedDeriv (j : ℕ) f t - (if (j : ℕ) = 0 then c else 0) -
        g.1 j.succ (t : UnitAddCircle) = (iteratedDeriv (j : ℕ) f t - g.1 j.succ (t : UnitAddCircle)) -
          (if (j : ℕ) = 0 then c else 0) by ring]
      exact (abs_sub _ _).trans_lt (by linarith)

/-- **The sc-Banach space `C(S¹, ℝ)` with the levels `C^m(S¹, ℝ)`.** -/
def loopSc : ScBanach where
  toScScale := loopScale
  dense_smooth m := by
    refine Metric.dense_iff.2 fun (g : loopLvl m) ε hε => ?_
    obtain ⟨f, hf, h⟩ := exists_loop_near m g (half_pos hε)
    refine ⟨loopOf hf m, ?_, loopOf_mem_smooth hf m⟩
    refine Metric.mem_ball.2 (lt_of_le_of_lt ?_ (half_lt_self hε))
    have e : dist (loopOf hf m) g = ‖(loopOf hf m - g : loopLvl m).1‖ :=
      dist_eq_norm _ _
    refine e.trans_le ?_
    refine (pi_norm_le_iff_of_nonneg (half_pos hε).le).2 fun i =>
      (ContinuousMap.norm_le _ (half_pos hε).le).2 fun x => ?_
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (h i t).le

lemma loopSc_lvl (m : ℕ) : loopSc m = loopLvl m := rfl

end SFT
