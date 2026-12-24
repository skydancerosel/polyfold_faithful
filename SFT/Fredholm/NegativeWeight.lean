import SFT.Fredholm.AsymptoticConstants
import GWMemoir.NegWeightProp

/-!
# `∂_s + J ∂_t + S(t)` on `ℝ × S¹` with the weight `e^{-δ|s - c|}`: the model of a long neck

The analogue, for a loop `S(t)`, of HWZ, *Applications of Polyfold Theory I*, Proposition 4.16 and (4.9) (p. 110), which
treat `S = 0`.  On a neck `[0, R] × S¹` the weight is, up to a constant factor, `e^{-δ|s - R/2|}`; so the estimate is needed
with a constant independent of the centre `c = R/2`.  `A = -J ∂_t - S(t)`; `δ > 0`, and `0` is the only possible point of
`σ(A)` in `[-δ, δ]`.  The space `H^{k,-δ}_c` is `NegW k δ c` of `GWMemoir.NegWeight`.

* **`dNeg`**: the operator `D = ∂_s + J ∂_t + S(t) : H^{k+1,-δ}_c → H^{k,-δ}_c`; `isWeakSol_dNeg`.
* **`dNeg_surjective`**: `D` is onto; **`dNeg_eq_zero_iff`**: its kernel is `ker A`, the loops `k(t)`, constant in `s`.
* **`dNeg_uniform`**: there is `C`, independent of the centre `c`, such that every `f` has a preimage of norm `≤ C ‖f‖`,
  and every `u` has distance `≤ C ‖D u‖` from the kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-- Maps with locally integrable weak derivatives are weak solutions for their image under `D`. -/
theorem isWeakSol_of_weakDeriv (hS : IsSymm S) (hs : IsLoopSmooth S) {u us ut : Fin n → ℝ × ℝ → ℝ}
    (hu : ∀ k, LocL (u k)) (hus : ∀ k, LocL (us k)) (hut : ∀ k, LocL (ut k))
    (h1 : ∀ k, HasWeakDeriv 1 0 (u k) (us k)) (h2 : ∀ k, HasWeakDeriv 0 1 (u k) (ut k)) :
    IsWeakSol (matJ b J) (matS b S) u
      fun k x => us k x + ∑ l, (matJ b J k l * ut l x + matS b S k l x * u l x) := fun r hr => by
  have hZ := isCoef_matS (b := b) hs
  simp only [HasWeakDeriv, pD, Function.iterate_one, Function.iterate_zero, id, zero_add, add_zero,
    pow_one, neg_one_mul] at h1 h2
  have e1 : ∀ k, ∫ x, (us k x + ∑ l, (matJ b J k l * ut l x + matS b S k l x * u l x)) * r k x ∂cyl =
      -∫ x, u k x * Ds (r k) x ∂cyl + ∑ l, (matJ b J k l * -∫ x, u l x * Dt (r k) x ∂cyl +
        ∫ x, u l x * (matS b S k l x * r k x) ∂cyl) := fun k => by
    have e : ∀ x, (us k x + ∑ l, (matJ b J k l * ut l x + matS b S k l x * u l x)) * r k x =
        us k x * r k x +
        ∑ l, (matJ b J k l * (ut l x * r k x) + u l x * (matS b S k l x * r k x)) := fun x => by
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    have i1 : ∀ l, Integrable (fun x => matJ b J k l * (ut l x * r k x) +
        u l x * (matS b S k l x * r k x)) cyl := fun l =>
      ((hut l _ (hr k)).const_mul _).add (hu l _ ((hr k).mul_smPer (hZ k l).smPer))
    simp only [e]
    rw [integral_add (hus k _ (hr k)) (integrable_finsetSum _ fun l _ => i1 l),
      integral_finsetSum _ fun l _ => i1 l, h1 k _ (hr k), neg_neg]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_add ((hut l _ (hr k)).const_mul _) (hu l _ ((hr k).mul_smPer (hZ k l).smPer)),
      integral_const_mul, h2 l _ (hr k), neg_neg]
  have e2 : ∀ k, ∫ x, u k x * ((-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) ∂cyl =
      -∫ x, u k x * Ds (r k) x ∂cyl + ∑ l, (matJ b J k l * ∫ x, u k x * Dt (r l) x ∂cyl +
        ∫ x, u k x * (matS b S k l x * r l x) ∂cyl) := fun k => by
    have e : ∀ x, u k x * ((-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) =
        -(u k x * Ds (r k) x) +
        ∑ l, (matJ b J k l * (u k x * Dt (r l) x) + u k x * (matS b S k l x * r l x)) := fun x => by
      rw [mul_add, tFun, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun l _ => by ring
    have i1 : ∀ l, Integrable (fun x => matJ b J k l * (u k x * Dt (r l) x) +
        u k x * (matS b S k l x * r l x)) cyl := fun l =>
      ((hu k _ (hr l).dt).const_mul _).add (hu k _ ((hr l).mul_smPer (hZ k l).smPer))
    simp only [e]
    rw [integral_add (f := fun x => -(u k x * Ds (r k) x)) (hu k _ (hr k).ds).neg
      (integrable_finsetSum _ fun l _ => i1 l), integral_neg, integral_finsetSum _ fun l _ => i1 l]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_add ((hu k _ (hr l).dt).const_mul _) (hu k _ ((hr l).mul_smPer (hZ k l).smPer)),
      integral_const_mul]
  simp only [e1, e2]
  simp only [Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [matJ_skew]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [matS_symm hS k l]

theorem coeFn_sumLp {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 cyl) :
    (∑ i ∈ s, f i : Lp ℝ 2 cyl) =ᵐ[cyl] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x h1
    rw [h1]; simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (f j) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert hj]

/-! ### The operator -/

variable {k : ℕ} {δ : ℝ} {β : ℝ → ℝ}

variable (δ k b) in
/-- `u ↦ S u` on `H^{k+1,-δ}_0`. -/
def zerN (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    (Fin n → NegW (k + 1) δ 0) →L[ℝ] (Fin n → NegW k δ 0) :=
  (negW_EE δ k n hβ).comp ((tOp k zle 0 (matS b S) (isCoef_matS hs)).comp (negW_PP δ (k + 1) n hβ))

theorem negW_fun_zerN (hs : IsLoopSmooth S) (hβ : IsCutoff β) (u : Fin n → NegW (k + 1) δ 0) (j : Fin n) :
    negW_fun (zerN b k δ hs hβ u j) =ᵐ[cyl] fun x => ∑ l, matS b S j l x * negW_fun (u l) x := by
  set v := negW_PP δ (k + 1) n hβ u
  have e0 : zerN b k δ hs hβ u j = negW_E δ k hβ (tOp k zle 0 (matS b S) (isCoef_matS hs) v j) := rfl
  have e1 : tOp k zle 0 (matS b S) (isCoef_matS hs) v j =
      ∑ l, mulF k zle (matS b S j l) (isCoef_matS hs j l) (lowH k zle (v l)) := by
    rw [tOp_apply]
    exact Finset.sum_congr rfl fun l _ => by simp
  rw [e0, e1]
  have e2 := coeFn_sumLp Finset.univ fun l => valCLM k zle
    (mulF k zle (matS b S j l) (isCoef_matS hs j l) (lowH k zle (v l)))
  filter_upwards [negW_fun_E hβ (∑ l, mulF k zle (matS b S j l) (isCoef_matS hs j l) (lowH k zle (v l))),
    e2, ae_all_iff.2 fun l => val_mulF (isCoef_matS (b := b) hs j l) (lowH k zle (v l)),
    ae_all_iff.2 fun l => val_negW_P hβ (u l)] with x h1 h2 h3 h4
  rw [h1, map_sum, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h5 : valCLM k zle (lowH k zle (v l)) x = Real.exp (-(δ * negH β x.1)) * negW_fun (u l) x := by
    rw [val_lowH]; exact h4 l
  rw [h3 l, h5]
  have h6 : Real.exp (δ * negH β x.1) * Real.exp (-(δ * negH β x.1)) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (matS b S j l x * negW_fun (u l) x) * h6

variable (δ k b J) in
/-- **`D = ∂_s + J ∂_t + S(t) : H^{k+1,-δ}_c → H^{k,-δ}_c`**, with the weight `e^{-δ|s - c|}`. -/
def dNeg (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hδ : 0 ≤ δ) (c : ℝ) :
    (Fin n → NegW (k + 1) δ c) →L[ℝ] (Fin n → NegW k δ c) :=
  (negW_shT δ k n c).comp ((negW_dbar δ k (matJ b J) hβ hδ + zerN b k δ hs hβ).comp
    (negW_shTi δ (k + 1) n c))

theorem negW_fun_dNeg (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hδ : 0 ≤ δ) (c : ℝ)
    (u : Fin n → NegW (k + 1) δ c) (j : Fin n) :
    negW_fun (dNeg b J k δ hs hβ hδ c u j) =ᵐ[cyl] fun x => negW_D (u j) (idxS k) x +
      ∑ l, (matJ b J j l * negW_D (u l) (idxT k) x + matS b S j l x * negW_fun (u l) x) := by
  set u0 := negW_shTi δ (k + 1) n c u
  have hq := (measurePreserving_shT c 0).quasiMeasurePreserving
  have e0 : dNeg b J k δ hs hβ hδ c u j = negW_dbarC δ k (matJ b J) hβ hδ c u j +
      negW_shift c (by ring : c = 0 + c) (zerN b k δ hs hβ u0 j) := by
    change negW_shift c (by ring : c = 0 + c) (negW_dbar δ k (matJ b J) hβ hδ u0 j + zerN b k δ hs hβ u0 j) = _
    rw [map_add]; rfl
  have h3 : ∀ l : Fin n, (fun x => negW_fun (u0 l) (Neck.shT c 0 x)) =ᵐ[cyl]
        fun x => negW_fun (u l) (Neck.shT (-c) 0 (Neck.shT c 0 x)) := fun l =>
    hq.ae_eq_comp (negW_fun_shift (-c) (by ring : (0 : ℝ) = c + -c) (u l))
  rw [e0]
  filter_upwards [Lp.coeFn_add ((negW_dbarC δ k (matJ b J) hβ hδ c u j : negW_Amb k) (idx0 k))
      ((negW_shift c (by ring : c = 0 + c) (zerN b k δ hs hβ u0 j) : negW_Amb k) (idx0 k)),
    negW_fun_dbarC (J := matJ b J) hβ hδ c u j,
    negW_fun_shift c (by ring : c = 0 + c) (zerN b k δ hs hβ u0 j),
    hq.ae_eq_comp (negW_fun_zerN (b := b) hs hβ u0 j), ae_all_iff.2 h3, ae_snd_mem]
    with x a0 a1 a2 a3 a4 a5
  have hx : Neck.shT (-c) 0 (Neck.shT c 0 x) = x := by
    have := shT_shT (R := c) (ϑ := 0) a5; rwa [neg_zero] at this
  have a6 : negW_fun (negW_dbarC δ k (matJ b J) hβ hδ c u j +
      negW_shift c (by ring : c = 0 + c) (zerN b k δ hs hβ u0 j)) x =
      negW_fun (negW_dbarC δ k (matJ b J) hβ hδ c u j) x +
        negW_fun (negW_shift c (by ring : c = 0 + c) (zerN b k δ hs hβ u0 j)) x := by
    simp only [negW_fun, negW_U]
    rw [← mul_add]; congr 1
  rw [a6, a1, a2]
  simp only [Function.comp] at a3
  rw [a3, Finset.sum_add_distrib, add_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [a4 l, hx]
  have : matS b S j l (Neck.shT c 0 x) = matS b S j l x := by
    simp only [matS, Neck.shT, rot_of_mem a5]
  rw [this]

theorem locL_negW_fun {c : ℝ} (u : NegW k δ c) : LocL (negW_fun u) := negW_locL _

/-- **`dNeg` is `∂_s + J ∂_t + S(t)`.** -/
theorem isWeakSol_dNeg (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hδ : 0 ≤ δ) (c : ℝ)
    (u : Fin n → NegW (k + 1) δ c) : IsWeakSol (matJ b J) (matS b S) (fun j => negW_fun (u j))
      fun j => negW_fun (dNeg b J k δ hs hβ hδ c u j) :=
  (isWeakSol_of_weakDeriv (b := b) (J := J) hS hs (fun j => locL_negW_fun (u j))
    (fun _ => negW_locL _) (fun _ => negW_locL _) (fun j => negW_hasWeakDeriv (u j) (idxS k))
    fun j => negW_hasWeakDeriv (u j) (idxT k)).congr_ae (fun _ => ae_eq_refl _)
    fun j => (negW_fun_dNeg hs hβ hδ c u j).symm

/-- A weak solution in the spaces is a solution. -/
theorem IsWeakSol.dNeg_eq (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hδ : 0 ≤ δ) {c : ℝ}
    {u : Fin n → NegW (k + 1) δ c} {f : Fin n → NegW k δ c}
    (h : IsWeakSol (matJ b J) (matS b S) (fun j => negW_fun (u j)) fun j => negW_fun (f j)) :
    dNeg b J k δ hs hβ hδ c u = f := by
  classical
  have h0 := isWeakSol_dNeg (b := b) (J := J) hS hs hβ hδ c u
  funext j
  refine negW_eq_of_zero ?_
  refine negW_hwd_unique (δ := δ) (c := c) (a := 0) (b := 0)
    (u := negW_fun (dNeg b J k δ hs hβ hδ c u j)) (hasWeakDeriv_zero _) fun φ hφ => ?_
  let r : Fin n → ℝ × ℝ → ℝ := fun i x => (if i = j then 1 else 0) * φ x
  have hr : ∀ i, IsTest (r i) := fun i => hφ.const_mul _
  have h2 := (h0 r hr).symm.trans (h r hr)
  have h3 : ∀ g : Fin n → ℝ × ℝ → ℝ, ∑ i, ∫ x, g i x * r i x ∂cyl = ∫ x, g j x * φ x ∂cyl := fun g => by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [r, hi]) (fun h => absurd (Finset.mem_univ j) h)]
    simp [r]
  rw [h3, h3] at h2
  simp only [pD, Function.iterate_zero, id, add_zero, pow_zero, one_mul]
  exact h2

theorem completeSpace_negW (k : ℕ) (δ : ℝ) : CompleteSpace (NegW k δ 0) :=
  (completeSpace_congr (e := (negW_equiv δ k isCutoff_stdCutoff).toEquiv)
    (negW_equiv δ k isCutoff_stdCutoff).isUniformEmbedding).1 inferInstance

/-! ### Kernel and range -/

/-- A function with weighted weak derivatives is an element of `H^{k,-δ}_0`. -/
theorem exists_negW {u : ℝ × ℝ → ℝ} (h0 : MemLp (fun x => wt (-δ) x * u x) 2 cyl)
    (h : ∀ p q, p + q ≤ k → ∃ g, HasWeakDeriv p q u g ∧ MemLp (fun x => wt (-δ) x * g x) 2 cyl) :
    ∃ v : NegW k δ 0, negW_fun v =ᵐ[cyl] u := by
  classical
  have h' : ∀ p : CylinderSobolev.idx k, ∃ g, (p = idx0 k → g = u) ∧ HasWeakDeriv p.1.1 p.1.2 u g ∧
      MemLp (fun x => wt (-δ) x * g x) 2 cyl := fun p => by
    by_cases hp : p = idx0 k
    · subst hp; exact ⟨u, fun _ => rfl, hasWeakDeriv_zero u, h0⟩
    · obtain ⟨g, h1, h2⟩ := h p.1.1 p.1.2 (mem_idx.1 p.2)
      exact ⟨g, fun h => absurd h hp, h1, h2⟩
  choose g hg0 hg1 hg2 using h'
  have e : g (idx0 k) = u := hg0 _ rfl
  have e2 : ∀ x : ℝ × ℝ, negW_wt δ 0 x = wt (-δ) x := fun x => by simp [negW_wt, wt]
  refine ⟨negW_mk g (fun p => by rw [e]; exact hg1 p) fun p => by simpa only [e2] using hg2 p, ?_⟩
  have := negW_fun_mk (c := 0) (δ := δ) g (fun p => by rw [e]; exact hg1 p)
    fun p => by simpa only [e2] using hg2 p
  exact this.trans (by rw [e])

/-- The two halves of an element of `H^{k,-δ}_0` have the weights `e^{δ s}` and `e^{-δ s}`. -/
theorem memW_cut_negW (hβ : IsCutoff β) (hδ : 0 ≤ δ) (f : NegW k δ 0) :
    MemW k δ (fun x => β x.1 * negW_fun f x) ∧ MemW k (-δ) (fun x => β (-x.1) * negW_fun f x) := by
  have hw : ∀ x : ℝ × ℝ, negW_wt δ 0 x = Real.exp (-δ * |x.1|) := fun x => by simp [negW_wt]
  have hw0 : MemLp (fun x => Real.exp (-δ * |x.1|) * negW_fun f x) 2 cyl := by
    have h := negW_memLp_D f (idx0 k)
    simp only [hw] at h
    exact h
  have key : ∀ {χ : ℝ → ℝ} {a : ℝ}, ContDiff ℝ ∞ χ →
      (∀ i, ∃ C, ∀ s, |Real.exp (a * s) * iteratedDeriv i χ s| ≤ C * Real.exp (-δ * |s|)) →
      MemW k a fun x => χ x.1 * negW_fun f x := fun {χ a} hχ hb => by
    have h1 := weighted_mul (m := k) (σ := fun s => Real.exp (-δ * |s|)) (ρ := fun s => Real.exp (a * s))
      (locL_negW_fun f) hw0 (fun p q hpq =>
        ⟨negW_D f ⟨(p, q), mem_idx.2 hpq⟩, negW_locL _, negW_hasWeakDeriv f ⟨(p, q), mem_idx.2 hpq⟩, by
          simpa only [hw] using negW_memLp_D f ⟨(p, q), mem_idx.2 hpq⟩⟩) hχ
      (contDiff_exp_mul a).continuous (by fun_prop) (fun s => Real.exp_pos _) hb
    refine ⟨?_, h1⟩
    obtain ⟨C, hC⟩ := hb 0
    simp only [iteratedDeriv_zero] at hC
    refine hw0.of_le_mul (c := C) ?_ (ae_of_all _ fun x => ?_)
    · refine ((contDiff_exp_mul a).continuous.comp continuous_fst).aestronglyMeasurable.mul
        ((hχ.continuous.comp continuous_fst).aestronglyMeasurable.mul (aesm_negW_U _))
    · rw [← mul_assoc, norm_mul, norm_mul (Real.exp (-δ * |x.1|)), ← mul_assoc, Real.norm_eq_abs,
        Real.norm_eq_abs (Real.exp (-δ * |x.1|)), abs_of_pos (Real.exp_pos (-δ * |x.1|))]
      exact mul_le_mul_of_nonneg_right (hC x.1) (norm_nonneg _)
  have conv : ∀ {a s y C : ℝ}, |Real.exp (δ * |s|) * y| ≤ C * Real.exp (-a * s) →
      |Real.exp (a * s) * y| ≤ C * Real.exp (-δ * |s|) := fun {a s y C} h => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h ⊢
    have h3 := mul_le_mul_of_nonneg_left h (mul_pos (Real.exp_pos (a * s)) (Real.exp_pos (-δ * |s|))).le
    have e1 : Real.exp (-δ * |s|) * Real.exp (δ * |s|) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (a * s) * Real.exp (-a * s) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (a * s) * |y| = Real.exp (a * s) * Real.exp (-δ * |s|) * (Real.exp (δ * |s|) * |y|) := by
          linear_combination (-(Real.exp (a * s) * |y|)) * e1
      _ ≤ _ := h3
      _ = _ := by linear_combination (C * Real.exp (-δ * |s|)) * e2
  refine ⟨key hβ.smooth fun i => ?_, key (χ := fun s => β (-s)) (hβ.smooth.comp contDiff_neg) fun i => ?_⟩
  · obtain ⟨C, hC⟩ := cut_bound hβ hδ i
    exact ⟨C, fun s => conv (hC s)⟩
  · obtain ⟨C, hC⟩ := cut_bound' hβ hδ i
    exact ⟨C, fun s => conv (by simpa only [neg_neg] using hC s)⟩

/-- The weights `e^{± δ s}` are stronger than `e^{-δ|s|}`. -/
theorem memLp_neg_of_exp {a : ℝ} (ha : |a| ≤ δ) {g : ℝ × ℝ → ℝ}
    (hg : MemLp (fun x => Real.exp (a * x.1) * g x) 2 cyl) : MemLp (fun x => wt (-δ) x * g x) 2 cyl := by
  have h1 := MemLp.of_bdd_cont hg (q := fun s => Real.exp (-δ * |s|) * Real.exp (-a * s)) (C := 1)
    (by fun_prop) fun s => by
      rw [← Real.exp_add, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have h2 := mul_le_mul_of_nonneg_right ha (abs_nonneg s)
      rw [← abs_mul] at h2
      linarith [neg_abs_le (a * s)]
  refine h1.ae_eq (ae_of_all _ fun x => ?_)
  have e : Real.exp (-a * x.1) * Real.exp (a * x.1) = 1 := by rw [← Real.exp_add]; simp
  simp only [wt]
  linear_combination (Real.exp (-δ * |x.1|) * g x) * e

variable (hδ0 : 0 < δ) (h0 : ∀ μ ∈ specSet (asymOp J S), |μ| ≤ δ → μ = 0)

include hδ0 h0 in
theorem dNeg_surjective_zero (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    Surjective (dNeg b J k δ hs hβ hδ0.le 0) := fun f => by
  have a1 : |δ| ≤ δ := (abs_of_pos hδ0).le
  have a2 : |-δ| ≤ δ := by rw [abs_neg]; exact a1
  obtain ⟨u, hu, hu1, -⟩ := exists_unique_weakSol (b := b) (J := J) (a := δ) hS hs
    (fun h => hδ0.ne' (neg_eq_zero.1 (h0 _ h a2))) fun j => (memW_cut_negW hβ hδ0.le (f j)).1
  obtain ⟨u', hu', hu1', -⟩ := exists_unique_weakSol (b := b) (J := J) (a := -δ) hS hs
    (fun h => hδ0.ne' (by rw [neg_neg] at h; exact h0 _ h a1))
    fun j => (memW_cut_negW hβ hδ0.le (f j)).2
  have hl : ∀ {l : ℕ} {c : ℝ} {g : ℝ × ℝ → ℝ}, MemW l c g → LocL g := fun h => locL_of_exp h.1
  have h1 := hu1.add (isCoef_matS hs) hu1' (fun j => hl (hu j)) (fun j => hl (hu' j))
    (fun j => hl (memW_cut_negW hβ hδ0.le (f j)).1) fun j => hl (memW_cut_negW hβ hδ0.le (f j)).2
  have hex : ∀ j, ∃ w : NegW (k + 1) δ 0, negW_fun w =ᵐ[cyl] fun x => u j x + u' j x := fun j => by
    refine exists_negW ?_ fun p q hpq => ?_
    · exact ((memLp_neg_of_exp a1 (hu j).1).add (memLp_neg_of_exp a2 (hu' j).1)).ae_eq
        (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
    · obtain ⟨g, c1, c2⟩ := (hu j).2 p q hpq
      obtain ⟨g', c1', c2'⟩ := (hu' j).2 p q hpq
      exact ⟨_, c1.add' c1' (hl (hu j)) (hl (hu' j)) (locL_of_exp c2) (locL_of_exp c2'),
        ((memLp_neg_of_exp a1 c2).add (memLp_neg_of_exp a2 c2')).ae_eq
          (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)⟩
  choose w hw using hex
  refine ⟨w, IsWeakSol.dNeg_eq hS hs hβ hδ0.le (h1.congr_ae (fun j => (hw j).symm) fun j =>
    ae_of_all _ fun x => ?_)⟩
  simp only
  linear_combination (negW_fun (f j) x) * hβ.symm x.1

theorem dNeg_shift (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hδ : 0 ≤ δ) (c : ℝ)
    (u : Fin n → NegW (k + 1) δ 0) : dNeg b J k δ hs hβ hδ c (negW_shT δ (k + 1) n c u) =
      negW_shT δ k n c (dNeg b J k δ hs hβ hδ 0 u) := by
  have e : ∀ (l : ℕ) (v : Fin n → NegW l δ 0), negW_shTi δ l n 0 v = v ∧ negW_shT δ l n 0 v = v := by
    intro l v
    have key : ∀ {r : ℝ} (hr : r = 0) (hc : (0 : ℝ) = 0 + r) (w : NegW l δ 0),
        negW_shift r hc w = w := fun {r} hr hc w => by
      subst hr
      refine negW_eq_of_fun ?_
      filter_upwards [negW_fun_shift 0 hc w, ae_snd_mem] with x h1 h2
      rw [h1]
      simp only [Neck.shT, rot_of_mem h2, sub_zero]
    exact ⟨funext fun j => key (by simp) (by ring) (v j), funext fun j => key rfl (by ring) (v j)⟩
  simp only [dNeg, ContinuousLinearMap.comp_apply]
  rw [negW_shTi_shT, (e _ _).1, (e _ _).2]

include hδ0 h0 in
/-- **`D` is onto** on the spaces with the weight `e^{-δ|s - c|}`. -/
theorem dNeg_surjective (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (c : ℝ) :
    Surjective (dNeg b J k δ hs hβ hδ0.le c) := fun f => by
  obtain ⟨u, hu⟩ := dNeg_surjective_zero (b := b) hδ0 h0 hS hs hβ (negW_shTi δ k n c f)
  exact ⟨negW_shT δ (k + 1) n c u, by rw [dNeg_shift, hu, negW_shT_shTi]⟩

include hδ0 h0 in
/-- **The kernel of `D`** is `ker A`: the maps `k(t)`, constant in `s`. -/
theorem dNeg_eq_zero_iff (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (c : ℝ)
    (u : Fin n → NegW (k + 1) δ c) : dNeg b J k δ hs hβ hδ0.le c u = 0 ↔
      ∃ q ∈ kerLoops J S, ∀ j, negW_fun (u j) =ᵐ[cyl] fun x => ⟪b j, q (x.2 : S¹)⟫ := by
  have hz : ∀ j, negW_fun ((0 : Fin n → NegW k δ c) j) =ᵐ[cyl] fun _ => 0 := fun j => by
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x hx
    change negW_iwt δ c x * (0 : Lp ℝ 2 cyl) x = 0
    rw [hx]; simp
  constructor
  · intro h
    have h1 := isWeakSol_dNeg (b := b) (J := J) hS hs hβ hδ0.le c u
    rw [h] at h1
    refine weak_modes hS hs hδ0.le (fun μ hμ hlt => h0 μ hμ hlt.le) (fun j => ?_)
      (h1.congr_ae (fun _ => ae_eq_refl _) hz)
    -- `e^{-δ|s-c|}` against `1 / cosh(δ s)`
    have h2 : MemLp (fun x => negW_wt δ c x * negW_fun (u j) x) 2 cyl := negW_memLp_D (u j) (idx0 (k + 1))
    have h3 := MemLp.of_bdd_cont h2 (q := fun s => (Real.cosh (δ * s))⁻¹ * Real.exp (δ * |s - c|))
      (C := 2 * Real.exp (δ * |c|))
      (((contDiff_cosh δ).continuous.inv₀ fun _ => (Real.cosh_pos _).ne').mul (by fun_prop)) fun s => by
        have h4 : Real.exp (δ * |s - c|) ≤ Real.exp (δ * |s|) * Real.exp (δ * |c|) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_sub s c) hδ0.le
        have h5 : (Real.cosh (δ * s))⁻¹ * Real.exp (δ * |s|) ≤ 2 := by
          have := abs_exp_div_cosh_le (δ := δ) (c := δ) (abs_of_pos hδ0).le |s|
          rw [← Real.cosh_abs (δ * s), abs_mul, abs_of_pos hδ0]
          exact (le_abs_self _).trans this
        rw [abs_of_pos (mul_pos (inv_pos.2 (Real.cosh_pos _)) (Real.exp_pos _))]
        calc _ ≤ (Real.cosh (δ * s))⁻¹ * (Real.exp (δ * |s|) * Real.exp (δ * |c|)) :=
              mul_le_mul_of_nonneg_left h4 (inv_pos.2 (Real.cosh_pos _)).le
          _ = (Real.cosh (δ * s))⁻¹ * Real.exp (δ * |s|) * Real.exp (δ * |c|) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    refine h3.ae_eq (ae_of_all _ fun x => ?_)
    have e : Real.exp (δ * |x.1 - c|) * negW_wt δ c x = 1 := by
      rw [negW_wt, ← Real.exp_add]; simp
    simp only
    linear_combination ((Real.cosh (δ * x.1))⁻¹ * negW_fun (u j) x) * e
  · rintro ⟨q, hq, hu⟩
    refine IsWeakSol.dNeg_eq hS hs hβ hδ0.le ?_
    refine (isWeakSol_cut (b := b) hS hs (χ := fun _ => 1) contDiff_const hq).congr_ae (fun j => ?_)
      fun j => ?_
    · filter_upwards [hu j] with x hx
      rw [hx, cutK, one_mul]
    · filter_upwards [hz j] with x hx
      rw [hx]; simp [cutK]

include hδ0 h0 in
/-- **The estimate which is uniform in the centre of the weight**, hence in the length of a neck: with one `C` for
all `c`, every `f` has a preimage of norm `≤ C ‖f‖`, and every `u` differs from a kernel element by at most `C ‖D u‖`. -/
theorem dNeg_uniform (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) : ∃ C, 0 < C ∧ ∀ c : ℝ,
    (∀ f, ∃ u, dNeg b J k δ hs hβ hδ0.le c u = f ∧ ‖u‖ ≤ C * ‖f‖) ∧
    ∀ u, ∃ q, dNeg b J k δ hs hβ hδ0.le c q = 0 ∧ ‖u - q‖ ≤ C * ‖dNeg b J k δ hs hβ hδ0.le c u‖ := by
  have := completeSpace_negW k δ
  have := completeSpace_negW (k + 1) δ
  obtain ⟨C, hC, h⟩ := ContinuousLinearMap.exists_preimage_norm_le (dNeg b J k δ hs hβ hδ0.le 0)
    (dNeg_surjective hδ0 h0 hS hs hβ 0)
  have h1 : ∀ c f, ∃ u, dNeg b J k δ hs hβ hδ0.le c u = f ∧ ‖u‖ ≤ C * ‖f‖ := fun c f => by
    obtain ⟨u, hu, hu'⟩ := h (negW_shTi δ k n c f)
    refine ⟨negW_shT δ (k + 1) n c u, by rw [dNeg_shift, hu, negW_shT_shTi], ?_⟩
    rwa [norm_negW_shT, ← norm_negW_shTi c f]
  refine ⟨C, hC, fun c => ⟨h1 c, fun u => ?_⟩⟩
  obtain ⟨w, hw, hw'⟩ := h1 c (dNeg b J k δ hs hβ hδ0.le c u)
  exact ⟨u - w, by rw [map_sub, hw, sub_self], by rwa [sub_sub_cancel]⟩

end SFT.Fredholm
