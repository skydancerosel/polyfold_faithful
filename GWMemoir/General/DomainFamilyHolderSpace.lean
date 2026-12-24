import GWMemoir.General.DeformationHolder
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The Hölder space of the disc and composition with smooth functions

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19: the function spaces for the implicit function theorem.

`HolderSpace V` is the Banach space `C^{0,1/2}(D, V)` of the closed unit disc `D ⊂ ℂ`.

## Main results

* `HolderSpace.norm_le_iff`: `‖u‖ ≤ b` iff `HolOn D u b`; completeness.
* `HolderSpace.const`, `HolderSpace.bilin`: constants, and the product given by a bilinear map.
* **`HolderSpace.contDiff_superpose`**: for a smooth function `M` on a finite-dimensional space `A` the map
  `u ↦ M ∘ u` from `C^{0,1/2}(D, A)` to `C^{0,1/2}(D, V)` is smooth.
* **`contDiffAt_of_isometry`**: a map into a complete subspace is smooth if it is smooth as a map into the
  whole space.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ContDiff Topology ENNReal
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

universe u

/-! ## 1. Maps into a closed subspace -/

/-- **A map into a complete subspace is smooth if it is smooth as a map into the whole space.** -/
theorem contDiffAt_of_isometry {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    ∀ {S F : Type u} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : S →L[ℝ] F) (_ : ∀ s, ‖ι s‖ = ‖s‖) (f : E → S)
      (x : E), ContDiffAt ℝ n (fun y => ι (f y)) x → ContDiffAt ℝ n f x := by
  induction n with
  | zero =>
    intro S F _ _ _ _ _ ι hι f x h
    have hι' : Topology.IsEmbedding ι := (AddMonoidHomClass.isometry_of_norm ι hι).isEmbedding
    rw [Nat.cast_zero, contDiffAt_zero] at h ⊢
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, hι'.continuousOn_iff.2 h⟩
  | succ n ih =>
    intro S F _ _ _ _ _ ι hι f x h
    have hiso := AddMonoidHomClass.isometry_of_norm ι hι
    have hcl : IsClosed (range ι) := hiso.isClosedEmbedding.isClosed_range
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt] at h ⊢
    obtain ⟨f', ⟨u, hu, hf'⟩, hc⟩ := h
    -- the derivative takes its values in the subspace
    have hmem : ∀ y ∈ interior u, ∀ v, f' y v ∈ range ι := fun y hy v => by
      have h1 := (hf' y (interior_subset hy)).hasLineDerivAt v
      have h2 := h1.tendsto_slope_zero
      refine hcl.mem_of_tendsto h2 (Eventually.of_forall fun t => ?_)
      exact ⟨t⁻¹ • (f (y + t • v) - f (y + (0 : ℝ) • v)), by simp⟩
    let R : S ≃ₗᵢ[ℝ] LinearMap.range (ι : S →ₗ[ℝ] F) :=
      LinearIsometry.equivRange ⟨(ι : S →ₗ[ℝ] F), hι⟩
    have hex : ∀ y, ∃ g : E →L[ℝ] S, y ∈ interior u → ι.comp g = f' y := fun y => by
      by_cases hy : y ∈ interior u
      · refine ⟨(R.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp ((f' y).codRestrict _ fun v => ?_), fun _ => ?_⟩
        · obtain ⟨s, hs⟩ := hmem y hy v
          exact ⟨s, hs⟩
        · ext v
          have := R.apply_symm_apply ((f' y).codRestrict (LinearMap.range (ι : S →ₗ[ℝ] F))
            (fun v => by obtain ⟨s, hs⟩ := hmem y hy v; exact ⟨s, hs⟩) v)
          exact congrArg Subtype.val this
      · exact ⟨0, fun h => absurd h hy⟩
    choose g hg using hex
    refine ⟨g, ⟨interior u, interior_mem_nhds.2 hu, fun y hy => ?_⟩, ?_⟩
    · have h1 : HasFDerivAt (fun y => ι (f y)) (ι.comp (g y)) y := by
        rw [hg y hy]; exact hf' y (interior_subset hy)
      exact HasFDerivAt.of_comp_of_isEmbedding (f := ι)
        (hiso.isEmbedding.continuousAt_iff.2 h1.continuousAt) ι.hasFDerivAt hiso.isEmbedding h1
        (Eventually.of_forall fun _ => rfl)
    · have hc' : ContDiffAt ℝ n (fun y => ContinuousLinearMap.compL ℝ E S F ι (g y)) x := by
        refine hc.congr_of_eventuallyEq ?_
        filter_upwards [interior_mem_nhds.2 hu] with y hy using hg y hy
      refine ih (ContinuousLinearMap.compL ℝ E S F ι) (fun T => ?_) g x hc'
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
      · change ‖ι (T v)‖ ≤ _
        rw [hι]; exact T.le_opNorm v
      · rw [← hι]; exact (ι.comp T).le_opNorm v

/-! ## 2. The Hölder space -/

/-- The closed unit disc. -/
abbrev Disc : Set ℂ := closedBall 0 1

/-- The pairs of a bounded function and of its bounded difference quotients. -/
def holderSub (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Submodule ℝ (lp (fun _ : Disc ⊕ Disc × Disc => V) ∞) where
  carrier := {F | ∀ z w, F (.inl z) - F (.inl w) = √‖(z : ℂ) - w‖ • F (.inr (z, w)) ∧
    F (.inr (z, z)) = 0}
  zero_mem' z w := by simp
  add_mem' {F G} hF hG z w := by
    refine ⟨?_, ?_⟩
    · simp only [lp.coeFn_add, Pi.add_apply]
      rw [add_sub_add_comm, (hF z w).1, (hG z w).1, smul_add]
    · simp only [lp.coeFn_add, Pi.add_apply]
      rw [(hF z w).2, (hG z w).2, add_zero]
  smul_mem' r F hF z w := by
    refine ⟨?_, ?_⟩
    · simp only [lp.coeFn_smul, Pi.smul_apply]
      rw [← smul_sub, (hF z w).1, smul_comm]
    · simp only [lp.coeFn_smul, Pi.smul_apply]
      rw [(hF z w).2, smul_zero]

/-- **The Banach space `C^{0,1/2}(D, V)`** of the closed unit disc. -/
def HolderSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ := holderSub V

instance (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : NormedAddCommGroup (HolderSpace V) :=
  inferInstanceAs (NormedAddCommGroup (holderSub V))

instance (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : NormedSpace ℝ (HolderSpace V) :=
  inferInstanceAs (NormedSpace ℝ (holderSub V))

namespace HolderSpace

variable {V V₁ V₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V₁]
  [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]

open Classical in
/-- The function on the disc, extended by `0`. -/
def fn (u : HolderSpace V) (z : ℂ) : V := if h : z ∈ Disc then u.1 (.inl ⟨z, h⟩) else 0

lemma fn_of_mem (u : HolderSpace V) {z : ℂ} (h : z ∈ Disc) : u.fn z = u.1 (.inl ⟨z, h⟩) := dif_pos h

lemma fn_of_not_mem (u : HolderSpace V) {z : ℂ} (h : z ∉ Disc) : u.fn z = 0 := dif_neg h

lemma holOn (u : HolderSpace V) : HolOn Disc u.fn ‖u‖ := by
  refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
  · rw [fn_of_mem u hz]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero u.1 _
  · rw [fn_of_mem u hz, fn_of_mem u hw, (u.2 ⟨z, hz⟩ ⟨w, hw⟩).1, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero u.1 _)
      (Real.sqrt_nonneg _)

lemma quot_eq (u : HolderSpace V) (z w : Disc) :
    u.1 (.inr (z, w)) = (√‖(z : ℂ) - w‖)⁻¹ • (u.fn z - u.fn w) := by
  by_cases h : z = w
  · subst h; rw [(u.2 z z).2, sub_self (u.fn z), smul_zero]
  · rw [fn_of_mem u z.2, fn_of_mem u w.2, (u.2 z w).1, smul_smul, inv_mul_cancel₀, one_smul]
    exact (Real.sqrt_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 fun e => h (Subtype.ext e)))).ne'

/-- **The norm is the Hölder norm.** -/
lemma norm_le_iff (u : HolderSpace V) {b : ℝ} (hb : 0 ≤ b) : ‖u‖ ≤ b ↔ HolOn Disc u.fn b := by
  refine ⟨fun h => u.holOn.mono h, fun h => lp.norm_le_of_forall_le hb ?_⟩
  rintro (z | ⟨z, w⟩)
  · have := h.1 z z.2
    rwa [fn_of_mem u z.2] at this
  · change ‖u.1 (.inr (z, w))‖ ≤ b
    rw [quot_eq, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hzw : √‖(z : ℂ) - w‖ = 0
    · rw [hzw, inv_zero, zero_mul]; exact hb
    · rw [inv_mul_le_iff₀ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzw)), mul_comm]
      exact h.2 z z.2 w w.2

lemma norm_fn_le (u : HolderSpace V) (z : ℂ) : ‖u.fn z‖ ≤ ‖u‖ := by
  by_cases h : z ∈ Disc
  · exact u.holOn.1 z h
  · rw [fn_of_not_mem u h, norm_zero]; exact norm_nonneg _

@[ext] lemma ext {u v : HolderSpace V} (h : ∀ z ∈ Disc, u.fn z = v.fn z) : u = v := by
  refine Subtype.ext (lp.ext (funext ?_))
  rintro (z | ⟨z, w⟩)
  · have := h z z.2
    rwa [fn_of_mem u z.2, fn_of_mem v z.2] at this
  · change u.1 (.inr (z, w)) = v.1 (.inr (z, w))
    rw [quot_eq, quot_eq, h z z.2, h w w.2]

@[simp] lemma fn_add (u v : HolderSpace V) (z : ℂ) : (u + v).fn z = u.fn z + v.fn z := by
  by_cases h : z ∈ Disc
  · rw [fn_of_mem _ h, fn_of_mem _ h, fn_of_mem _ h]; rfl
  · rw [fn_of_not_mem _ h, fn_of_not_mem _ h, fn_of_not_mem _ h, add_zero]

@[simp] lemma fn_smul (r : ℝ) (u : HolderSpace V) (z : ℂ) : (r • u).fn z = r • u.fn z := by
  by_cases h : z ∈ Disc
  · rw [fn_of_mem _ h, fn_of_mem _ h]; rfl
  · rw [fn_of_not_mem _ h, fn_of_not_mem _ h, smul_zero]

@[simp] lemma fn_zero (z : ℂ) : (0 : HolderSpace V).fn z = 0 := by
  have := fn_smul 0 (0 : HolderSpace V) z
  rwa [zero_smul, zero_smul] at this

@[simp] lemma fn_neg (u : HolderSpace V) (z : ℂ) : (-u).fn z = -u.fn z := by
  have := fn_smul (-1) u z
  rwa [neg_one_smul, neg_one_smul] at this

@[simp] lemma fn_sub (u v : HolderSpace V) (z : ℂ) : (u - v).fn z = u.fn z - v.fn z := by
  rw [sub_eq_add_neg, fn_add, fn_neg, ← sub_eq_add_neg]

/-- The element given by a Hölder continuous function. -/
def mk (f : ℂ → V) (hf : ∃ b, HolOn Disc f b) : HolderSpace V :=
  ⟨⟨fun | .inl z => f z | .inr (z, w) => (√‖(z : ℂ) - w‖)⁻¹ • (f z - f w), by
      obtain ⟨b, hb⟩ := hf
      refine memℓp_infty ⟨b, ?_⟩
      rintro - ⟨z | ⟨z, w⟩, rfl⟩
      · exact hb.1 z z.2
      · change ‖(√‖(z : ℂ) - w‖)⁻¹ • (f z - f w)‖ ≤ b
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        by_cases hzw : √‖(z : ℂ) - w‖ = 0
        · rw [hzw, inv_zero, zero_mul]; exact (norm_nonneg _).trans (hb.1 z z.2)
        · rw [inv_mul_le_iff₀ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzw)), mul_comm]
          exact hb.2 z z.2 w w.2⟩, fun z w => by
    refine ⟨?_, ?_⟩
    · change f z - f w = √‖(z : ℂ) - w‖ • ((√‖(z : ℂ) - w‖)⁻¹ • (f z - f w))
      by_cases h : z = w
      · subst h; simp
      · rw [smul_smul, mul_inv_cancel₀, one_smul]
        exact (Real.sqrt_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 fun e => h (Subtype.ext e)))).ne'
    · change (√‖(z : ℂ) - z‖)⁻¹ • (f z - f z) = 0
      rw [sub_self (f z), smul_zero]⟩

lemma fn_mk {f : ℂ → V} (hf : ∃ b, HolOn Disc f b) {z : ℂ} (hz : z ∈ Disc) : (mk f hf).fn z = f z :=
  fn_of_mem _ hz

lemma norm_mk_le {f : ℂ → V} (hf : ∃ b, HolOn Disc f b) {b : ℝ} (h : HolOn Disc f b) :
    ‖mk f hf‖ ≤ b :=
  (norm_le_iff _ ((norm_nonneg _).trans (h.1 0 (by simp)))).2 (h.congr fun _ hz => fn_mk hf hz)

lemma continuousOn_fn (u : HolderSpace V) : ContinuousOn u.fn Disc := by
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun w : ℂ => ‖u‖ * √‖w - z‖) (𝓝[Disc] z) (𝓝 0) := by
    have : Continuous fun w : ℂ => ‖u‖ * √‖w - z‖ := by fun_prop
    have h2 := this.tendsto z
    simp only [sub_self, norm_zero, Real.sqrt_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by filter_upwards [self_mem_nhdsWithin] with w hw using u.holOn.2 w hw z hz) h1

/-- **The space is complete.** -/
instance [CompleteSpace V] : CompleteSpace (HolderSpace V) := by
  have hc : IsClosed (holderSub V : Set (lp (fun _ : Disc ⊕ Disc × Disc => V) ∞)) := by
    have hev : ∀ i, Continuous fun F : lp (fun _ : Disc ⊕ Disc × Disc => V) ∞ => F i := fun i =>
      LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun F G => by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero (F - G) i)
    have : (holderSub V : Set (lp (fun _ : Disc ⊕ Disc × Disc => V) ∞)) =
        ⋂ z : Disc, ⋂ w : Disc, {F | F (.inl z) - F (.inl w) = √‖(z : ℂ) - w‖ • F (.inr (z, w))} ∩
          {F | F (.inr (z, z)) = 0} := by
      ext F; simp only [mem_iInter]; exact Iff.rfl
    rw [this]
    exact isClosed_iInter fun z => isClosed_iInter fun w =>
      (isClosed_eq ((hev _).sub (hev _)) ((hev _).const_smul _)).inter
        (isClosed_eq (hev _) continuous_const)
  exact hc.completeSpace_coe

/-- The evaluation at a point, a bounded linear map. -/
def eval (z : ℂ) : HolderSpace V →L[ℝ] V :=
  LinearMap.mkContinuous { toFun := fun u => u.fn z
                           map_add' := fun u v => fn_add u v z
                           map_smul' := fun r u => fn_smul r u z } 1
    fun u => by rw [one_mul]; exact norm_fn_le u z

@[simp] lemma eval_apply (z : ℂ) (u : HolderSpace V) : eval z u = u.fn z := rfl

/-- **The product** given by a bilinear map. -/
def bilin (B : V →L[ℝ] V₁ →L[ℝ] V₂) : HolderSpace V →L[ℝ] HolderSpace V₁ →L[ℝ] HolderSpace V₂ :=
  have key : ∀ (u : HolderSpace V) (v : HolderSpace V₁),
      HolOn Disc (fun z => B (u.fn z) (v.fn z)) (2 * (‖B‖ * ‖u‖ * ‖v‖)) := fun u v => by
    refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
    · refine (B.le_opNorm₂ _ _).trans ?_
      have h1 : ‖B‖ * ‖u.fn z‖ * ‖v.fn z‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
        gcongr <;> exact norm_fn_le _ _
      have h2 : 0 ≤ ‖B‖ * ‖u‖ * ‖v‖ := by positivity
      linarith
    · have e : B (u.fn z) (v.fn z) - B (u.fn w) (v.fn w) =
          B (u.fn z - u.fn w) (v.fn z) + B (u.fn w) (v.fn z - v.fn w) := by
        rw [map_sub, map_sub, _root_.sub_apply]; abel
      rw [e]
      have h1 : ‖B (u.fn z - u.fn w) (v.fn z)‖ ≤ ‖B‖ * (‖u‖ * √‖z - w‖) * ‖v‖ :=
        (B.le_opNorm₂ _ _).trans (by
          gcongr
          · exact u.holOn.2 z hz w hw
          · exact norm_fn_le _ _)
      have h2 : ‖B (u.fn w) (v.fn z - v.fn w)‖ ≤ ‖B‖ * ‖u‖ * (‖v‖ * √‖z - w‖) :=
        (B.le_opNorm₂ _ _).trans (by
          gcongr
          · exact norm_fn_le _ _
          · exact v.holOn.2 z hz w hw)
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v => mk (fun z => B (u.fn z) (v.fn z)) ⟨_, key u v⟩)
      (fun u u' v => ext fun z hz => by
        simp only [fn_mk _ hz, fn_add, map_add, _root_.add_apply])
      (fun r u v => ext fun z hz => by
        simp only [fn_mk _ hz, fn_smul, map_smul, _root_.smul_apply])
      (fun u v v' => ext fun z hz => by simp only [fn_mk _ hz, fn_add, map_add])
      (fun r u v => ext fun z hz => by simp only [fn_mk _ hz, fn_smul, map_smul]))
    (2 * ‖B‖) fun u v => (norm_mk_le ⟨_, key u v⟩ (key u v)).trans (le_of_eq (by ring))

lemma bilin_fn (B : V →L[ℝ] V₁ →L[ℝ] V₂) (u : HolderSpace V) (v : HolderSpace V₁) {z : ℂ}
    (hz : z ∈ Disc) : (bilin B u v).fn z = B (u.fn z) (v.fn z) :=
  fn_of_mem _ hz

/-- The constant functions. -/
def const : V →L[ℝ] HolderSpace V :=
  have key : ∀ v : V, HolOn Disc (fun _ => v) ‖v‖ := fun v =>
    ⟨fun _ _ => le_rfl, fun z _ w _ => by
      rw [sub_self, norm_zero]; positivity⟩
  LinearMap.mkContinuous
    { toFun := fun v => mk (fun _ => v) ⟨_, key v⟩
      map_add' := fun u v => ext fun z hz => by simp only [fn_mk _ hz, fn_add]
      map_smul' := fun r u => ext fun z hz => by simp only [fn_mk _ hz, fn_smul]; rfl } 1
    fun v => by rw [one_mul]; exact norm_mk_le ⟨_, key v⟩ (key v)

lemma const_fn (v : V) {z : ℂ} (hz : z ∈ Disc) : (const v).fn z = v := fn_of_mem _ hz

/-- The composition with a bounded linear map. -/
def map (L : V →L[ℝ] V₁) : HolderSpace V →L[ℝ] HolderSpace V₁ :=
  LinearMap.mkContinuous
    { toFun := fun u => mk (fun z => L (u.fn z)) ⟨_, u.holOn.clm L⟩
      map_add' := fun u v => ext fun z hz => by simp only [fn_mk _ hz, fn_add, map_add]
      map_smul' := fun r u => ext fun z hz => by
        simp only [fn_mk _ hz, fn_smul, map_smul]; rfl } ‖L‖
    fun u => norm_mk_le ⟨_, u.holOn.clm L⟩ (u.holOn.clm L)

lemma map_fn (L : V →L[ℝ] V₁) (u : HolderSpace V) {z : ℂ} (hz : z ∈ Disc) :
    (map L u).fn z = L (u.fn z) := fn_of_mem _ hz

/-- Pairs of functions. -/
def pair : HolderSpace V × HolderSpace V₁ →L[ℝ] HolderSpace (V × V₁) :=
  (map (ContinuousLinearMap.inl ℝ V V₁)).comp (ContinuousLinearMap.fst ℝ _ _) +
    (map (ContinuousLinearMap.inr ℝ V V₁)).comp (ContinuousLinearMap.snd ℝ _ _)

lemma pair_fn (u : HolderSpace V) (v : HolderSpace V₁) {z : ℂ} (hz : z ∈ Disc) :
    (pair (u, v)).fn z = (u.fn z, v.fn z) := by
  change (map _ u + map _ v).fn z = _
  rw [fn_add, map_fn _ _ hz, map_fn _ _ hz]
  simp

/-! ## 3. Composition with smooth functions -/

section Superpose

variable {A V : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The composition of a bounded set of Hölder functions with a `C¹` function is bounded. -/
lemma exists_holOn_comp {M : A → V} (hM : ContDiff ℝ 1 M) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : ℂ → A, HolOn Disc u R → HolOn Disc (fun z => M (u z)) C := by
  have := FiniteDimensional.proper_real A
  have hK := isCompact_closedBall (0 : A) R
  obtain ⟨b₁, h1⟩ := hK.exists_bound_of_continuousOn hM.continuous.continuousOn
  obtain ⟨b₂, h2⟩ := hK.exists_bound_of_continuousOn (hM.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨|b₁| + |b₂| * |R|, by positivity, fun u hu => ⟨fun z hz => ?_, fun z hz w hw => ?_⟩⟩
  · exact (h1 _ (mem_closedBall_zero_iff.2 (hu.1 z hz))).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
  · have h3 := (convex_closedBall (0 : A) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hM.differentiable one_ne_zero x) (fun x hx => (h2 x hx).trans (le_abs_self _))
      (mem_closedBall_zero_iff.2 (hu.1 w hw)) (mem_closedBall_zero_iff.2 (hu.1 z hz))
    refine h3.trans ?_
    have h4 := hu.2 z hz w hw
    have h5 : R * √‖z - w‖ ≤ |R| * √‖z - w‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self R) (Real.sqrt_nonneg _)
    calc |b₂| * ‖u z - u w‖ ≤ |b₂| * (|R| * √‖z - w‖) :=
          mul_le_mul_of_nonneg_left (h4.trans h5) (abs_nonneg _)
      _ = |b₂| * |R| * √‖z - w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
        (Real.sqrt_nonneg _)

/-- **The composition `M ∘ u`** with a `C¹` function. -/
def superpose (M : A → V) (hM : ContDiff ℝ 1 M) (u : HolderSpace A) : HolderSpace V :=
  mk (fun z => M (u.fn z)) (by
    obtain ⟨C, -, hC⟩ := exists_holOn_comp hM ‖u‖
    exact ⟨C, hC _ u.holOn⟩)

lemma superpose_fn (M : A → V) (hM : ContDiff ℝ 1 M) (u : HolderSpace A) {z : ℂ} (hz : z ∈ Disc) :
    (superpose M hM u).fn z = M (u.fn z) := fn_mk (f := fun z => M (u.fn z)) _ hz

/-- The mean value theorem for the Hölder norm. -/
lemma holOn_mean_value {M : A → V} (hM : Differentiable ℝ M) {u h : ℂ → A} {c : ℂ → V} {b : ℝ}
    (H : ∀ s ∈ Icc (0 : ℝ) 1, HolOn Disc (fun z => fderiv ℝ M (u z + s • h z) (h z) - c z) b) :
    HolOn Disc (fun z => M (u z + h z) - M (u z) - c z) b := by
  have hd : ∀ (z : ℂ) (s : ℝ), HasDerivAt (fun s : ℝ => M (u z + s • h z) - s • c z)
      (fderiv ℝ M (u z + s • h z) (h z) - c z) s := fun z s => by
    have h1 : HasDerivAt (fun s : ℝ => u z + s • h z) (h z) s := by
      simpa using ((hasDerivAt_id s).smul_const (h z)).const_add (u z)
    have h2 := (hM (u z + s • h z)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun s : ℝ => s • c z) (c z) s := by
      simpa using (hasDerivAt_id s).smul_const (c z)
    exact h2.sub h3
  refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
  · have := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => M (u z + s • h z) - s • c z) (fun s _ => (hd z s).hasDerivWithinAt)
      (fun s hs => (H s (Ico_subset_Icc_self hs)).1 z hz)
    simpa [sub_right_comm] using this
  · have := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => (M (u z + s • h z) - s • c z) - (M (u w + s • h w) - s • c w))
      (fun s _ => ((hd z s).sub (hd w s)).hasDerivWithinAt)
      (fun s hs => (H s (Ico_subset_Icc_self hs)).2 z hz w hw)
    refine (le_of_eq ?_).trans this
    congr 1
    simp only [one_smul, zero_smul, add_zero, sub_zero]
    abel

/-- The composition is Lipschitz continuous on bounded sets. -/
lemma exists_superpose_lipschitz {M : A → V} (hM : ContDiff ℝ 2 M) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u k : HolderSpace A, ‖u‖ ≤ R → ‖k‖ ≤ 1 →
      ‖superpose M (hM.of_le one_le_two) (u + k) - superpose M (hM.of_le one_le_two) u‖ ≤
        C * ‖k‖ := by
  have hD : ContDiff ℝ 1 (fderiv ℝ M) := hM.fderiv_right (m := 1) (by norm_num)
  obtain ⟨C, hC, hb⟩ := exists_holOn_comp hD (R + 1)
  refine ⟨2 * C, by positivity, fun u k hu hk => ?_⟩
  rw [norm_le_iff _ (by positivity)]
  have h1 := holOn_mean_value (hM.differentiable (by norm_num)) (u := u.fn) (h := k.fn)
    (c := fun _ => 0) (b := 2 * C * ‖k‖) (fun s hs => by
      have h2 : HolOn Disc (fun z => u.fn z + s • k.fn z) (R + 1) := by
        have h3 := (u + s • k).holOn
        refine (h3.congr fun z _ => by simp).mono ((norm_add_le _ _).trans (add_le_add hu ?_))
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_one₀ hs.2 (norm_nonneg _) hk
      have h4 := (hb _ h2).bilin (ContinuousLinearMap.id ℝ (A →L[ℝ] V))
        (fun L v => L.le_opNorm v) hC (norm_nonneg _) k.holOn
      exact (h4.congr fun z _ => by simp).mono (le_of_eq (by ring)))
  refine h1.congr fun z hz => ?_
  rw [fn_sub, superpose_fn _ _ _ hz, superpose_fn _ _ _ hz, fn_add, sub_zero]

/-- **The derivative of `u ↦ M ∘ u`** is `h ↦ (DM ∘ u) h`. -/
theorem hasFDerivAt_superpose {M : A → V} (hM : ContDiff ℝ ∞ M) (u : HolderSpace A) :
    HasFDerivAt (superpose M (hM.of_le (by simp)))
      (bilin (ContinuousLinearMap.id ℝ (A →L[ℝ] V))
        (superpose (fderiv ℝ M) ((hM.fderiv_right (m := ∞) (by simp)).of_le (by simp)) u)) u := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ M) := hM.fderiv_right (by simp)
  obtain ⟨C, hC, hL⟩ := exists_superpose_lipschitz (hD.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)) ‖u‖
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (2 * C) ?_).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  filter_upwards [closedBall_mem_nhds (0 : HolderSpace A) one_pos] with h hh
  rw [mem_closedBall_zero_iff] at hh
  rw [Real.norm_of_nonneg (by positivity), norm_le_iff _ (by positivity)]
  refine (holOn_mean_value (hM.differentiable (by simp)) (u := u.fn) (h := h.fn)
    (c := fun z => fderiv ℝ M (u.fn z) (h.fn z)) (fun s hs => ?_)).congr fun z hz => ?_
  · have h1 : ‖s • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have h2 := (hL u (s • h) le_rfl (h1.trans hh)).trans (mul_le_mul_of_nonneg_left h1 hC)
    rw [norm_le_iff _ (by positivity)] at h2
    have h3 := h2.bilin (ContinuousLinearMap.id ℝ (A →L[ℝ] V)) (fun L v => L.le_opNorm v)
      (by positivity) (norm_nonneg _) h.holOn
    refine (h3.congr fun z hz => ?_).mono (le_of_eq (by ring))
    rw [fn_sub, superpose_fn _ _ _ hz, superpose_fn _ _ _ hz, fn_add, fn_smul]
    simp
  · rw [fn_sub, fn_sub, superpose_fn _ _ _ hz, superpose_fn _ _ _ hz, fn_add, bilin_fn _ _ _ hz,
      superpose_fn _ _ _ hz]
    rfl

/-- **The map `u ↦ M ∘ u` is smooth** for a smooth function `M`. -/
theorem contDiff_superpose {M : A → V} (hM : ContDiff ℝ ∞ M) :
    ContDiff ℝ ∞ (superpose M (hM.of_le (by simp))) := by
  have key : ∀ (n : ℕ) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {M : A → V}
      (hM : ContDiff ℝ ∞ M), ContDiff ℝ n (superpose M (hM.of_le (by simp))) := by
    intro n
    induction n with
    | zero =>
      intro V _ _ M hM
      rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
      exact fun u => (hasFDerivAt_superpose hM u).continuousAt
    | succ n ih =>
      intro V _ _ M hM
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
      exact ⟨_, (bilin (ContinuousLinearMap.id ℝ (A →L[ℝ] V))).contDiff.comp
        (ih (hM.fderiv_right (m := ∞) (by simp))), hasFDerivAt_superpose hM⟩
  exact contDiff_infty.2 fun n => key n hM

end Superpose

end HolderSpace

end GWMemoir.General
