import SFT.Fredholm.CylinderIso

/-!
# `∂_s + J ∂_t + S(t)` on `ℝ × S¹` with the one-sided weight `e^{a s}`

Fish–Hofer, *Polyfold and SFT Notes II*, Theorem G.4 (stated there without proof); *Lectures on Polyfolds and Symplectic
Field Theory*, §18.3.2.  `A = -J ∂_t - S(t)`.

* `IsWeakSol J S u f`: `∂_s u + J ∂_t u + S u = f` in the sense of distributions, for maps given by components.
* `MemW m a u`: the weak derivatives of `u` of order `≤ m`, weighted by `e^{a s}`, are in `L²(ℝ × S¹)`.
* **`HW m a`**: the space `H^{m,a}` of these functions; `u` is stored as `e^{a s} u ∈ H^m`, with the norm of `H^m`.
  `HW.memW`, `HW.exists_of_memW`: its functions are exactly those with `MemW m a`.
* `IsWeakSol.exp`: multiplication by `e^{-a s}` turns `D_{S-a}` into `D_S`; `mem_specSet_shiftS`: `σ(A_{S-a}) = σ(A) + a`.
* **`dIsoW`**: if `-a ∉ σ(A)`, then `∂_s + J ∂_t + S(t) : H^{m+1,a} → H^{m,a}` is an isomorphism, for every `m`, with
  bounded inverse; `isWeakSol_dIsoW`.
* **`exists_unique_weakSol`**: the same as a statement on functions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### Products with functions of `s`, in general weights -/

/-- `ρ · ∂^p(χ u) ∈ L²` when `σ · ∂^q u ∈ L²` for all `q ≤ p` and `|ρ χ^{(i)}| ≤ C σ`. -/
theorem weighted_mul {m : ℕ} {u : ℝ × ℝ → ℝ} {σ ρ χ : ℝ → ℝ} (hu : LocL u)
    (huσ : MemLp (fun x => σ x.1 * u x) 2 cyl)
    (h : ∀ p q, p + q ≤ m → ∃ g, LocL g ∧ HasWeakDeriv p q u g ∧ MemLp (fun x => σ x.1 * g x) 2 cyl)
    (hχ : ContDiff ℝ ∞ χ) (hρ : Continuous ρ) (hσ : Continuous σ) (hσ0 : ∀ s, 0 < σ s)
    (hb : ∀ i, ∃ C, ∀ s, |ρ s * iteratedDeriv i χ s| ≤ C * σ s) :
    ∀ a b, a + b ≤ m → ∃ g, HasWeakDeriv a b (fun x => χ x.1 * u x) g ∧
      MemLp (fun x => ρ x.1 * g x) 2 cyl := by
  classical
  have h' : ∀ p q, ∃ g, (p = 0 → q = 0 → g = u) ∧ (p + q ≤ m → LocL g ∧ HasWeakDeriv p q u g ∧
      MemLp (fun x => σ x.1 * g x) 2 cyl) := fun p q => by
    by_cases h0 : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := h0
      exact ⟨u, fun _ _ => rfl, fun _ => ⟨hu, hasWeakDeriv_zero u, huσ⟩⟩
    · by_cases hpq : p + q ≤ m
      · obtain ⟨g, hg⟩ := h p q hpq
        exact ⟨g, fun h1 h2 => absurd ⟨h1, h2⟩ h0, fun _ => hg⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h0, fun h1 => absurd h1 hpq⟩
  choose G hG0 hG using h'
  have hG00 : G 0 0 = u := hG0 0 0 rfl rfl
  have hl := leibniz hχ (G := G) (m := m) (fun a b hab => (hG a b hab).1)
    (fun a b hab => (hG a b (by omega)).2.1.of_succ_s (hG (a + 1) b (by omega)).2.1)
    (fun b hb => (hG 0 b (by omega)).2.1.of_succ_t (hG 0 (b + 1) (by omega)).2.1)
  rw [hG00] at hl
  intro a b hab
  refine ⟨_, hl a b hab, ?_⟩
  have h1 : MemLp (fun x : ℝ × ℝ => ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) *
      (ρ x.1 * iteratedDeriv i χ x.1 * G (a - i) b x)) 2 cyl := by
    refine memLp_finsetSum _ fun i hi => MemLp.const_mul ?_ _
    have hi' := Finset.mem_range.1 hi
    have h2 := (hG (a - i) b (by omega)).2.2
    obtain ⟨C, hC⟩ := hb i
    refine h2.of_le_mul (c := C) ?_ (ae_of_all _ fun x => ?_)
    · have h3 : (fun x : ℝ × ℝ => ρ x.1 * iteratedDeriv i χ x.1 * G (a - i) b x) =
          fun x => (ρ x.1 * iteratedDeriv i χ x.1 * (σ x.1)⁻¹) * (σ x.1 * G (a - i) b x) := by
        funext x
        rw [mul_assoc _ (σ x.1)⁻¹, inv_mul_cancel_left₀ (hσ0 x.1).ne']
      rw [h3]
      refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_) h2.1
      exact ((hρ.mul (contDiff_iteratedDeriv hχ i).continuous).mul
        (hσ.inv₀ fun s => (hσ0 s).ne')).comp continuous_fst
    · rw [norm_mul, norm_mul (σ x.1), ← mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs (σ x.1),
        abs_of_pos (hσ0 x.1)]
      exact mul_le_mul_of_nonneg_right (hC x.1) (norm_nonneg _)
  refine h1.ae_eq (ae_of_all _ fun x => ?_)
  simp only [leib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem iteratedDeriv_exp_mul (c : ℝ) (i : ℕ) :
    iteratedDeriv i (fun s : ℝ => Real.exp (c * s)) = fun s => c ^ i * Real.exp (c * s) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have h1 := (((hasDerivAt_id s).const_mul c).exp).const_mul (c ^ i)
    simp only [id, mul_one] at h1
    rw [h1.deriv]; ring

theorem contDiff_exp_mul (c : ℝ) : ContDiff ℝ ∞ fun s : ℝ => Real.exp (c * s) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

/-- Functions in `L²` with the weight `e^{a s}` are locally integrable. -/
theorem locL_of_exp {a : ℝ} {g : ℝ × ℝ → ℝ} (h : MemLp (fun x => Real.exp (a * x.1) * g x) 2 cyl) :
    LocL g := fun φ hφ => by
  refine ((hφ.mul_s (contDiff_exp_mul (-a))).integrable_mul h).congr (ae_of_all _ fun x => ?_)
  simp only
  have : Real.exp (a * x.1) * Real.exp (-a * x.1) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (g x * φ x) * this

/-! ### The spaces `H^{m,a}` with the weight `e^{a s}` -/

/-- The weak derivatives of order `≤ m`, weighted by `e^{a s}`, are in `L²(ℝ × S¹)`. -/
def MemW (m : ℕ) (a : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  MemLp (fun x => Real.exp (a * x.1) * u x) 2 cyl ∧ ∀ p q, p + q ≤ m → ∃ g, HasWeakDeriv p q u g ∧
    MemLp (fun x => Real.exp (a * x.1) * g x) 2 cyl

/-- Multiplication by `e^{c s}`. -/
theorem MemW.exp {m : ℕ} {a : ℝ} {u : ℝ × ℝ → ℝ} (h : MemW m a u) (c : ℝ) :
    MemW m (a - c) fun x => Real.exp (c * x.1) * u x := by
  have e : ∀ s : ℝ, Real.exp ((a - c) * s) * Real.exp (c * s) = Real.exp (a * s) := fun s => by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨h.1.ae_eq (ae_of_all _ fun x => ?_), ?_⟩
  · simp only; rw [← mul_assoc, e]
  · refine weighted_mul (σ := fun s => Real.exp (a * s)) (ρ := fun s => Real.exp ((a - c) * s))
      (locL_of_exp h.1) h.1 (fun p q hpq => ?_) (contDiff_exp_mul c) (contDiff_exp_mul _).continuous
      (contDiff_exp_mul _).continuous (fun s => Real.exp_pos _) fun i => ⟨|c ^ i|, fun s => ?_⟩
    · obtain ⟨g, h1, h2⟩ := h.2 p q hpq
      exact ⟨g, locL_of_exp h2, h1, h2⟩
    · rw [iteratedDeriv_exp_mul]
      simp only
      rw [mul_left_comm, e, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- **The space `H^{m,a}(ℝ × S¹)`** with the weight `e^{a s}`; `u` is stored as `e^{a s} u`. -/
def HW (m : ℕ) (_a : ℝ) : Type := H m zle

namespace HW

variable {m : ℕ} {a : ℝ}

instance : NormedAddCommGroup (HW m a) := inferInstanceAs (NormedAddCommGroup (H m zle))
instance : NormedSpace ℝ (HW m a) := inferInstanceAs (NormedSpace ℝ (H m zle))
instance : CompleteSpace (HW m a) := inferInstanceAs (CompleteSpace (H m zle))

/-- `e^{a s} u`, as an element of `H^m`. -/
def toH (u : HW m a) : H m zle := u

/-- The function `u`. -/
def fn (u : HW m a) (x : ℝ × ℝ) : ℝ := Real.exp (-a * x.1) * valCLM m zle u.toH x

theorem memW (u : HW m a) : MemW m a u.fn := by
  have h1 : MemW m 0 (valCLM m zle u.toH) := by
    refine ⟨(Lp.memLp (valCLM m zle u.toH)).ae_eq (ae_of_all _ fun x => by simp), fun p q hpq => ?_⟩
    obtain ⟨g, h1, h2⟩ := memH_val u.toH p q hpq
    exact ⟨g, h1, h2.ae_eq (ae_of_all _ fun x => by simp [wt])⟩
  have := h1.exp (-a)
  rwa [zero_sub, neg_neg] at this

theorem exists_of_memW {u : ℝ × ℝ → ℝ} (h : MemW m a u) : ∃ v : HW m a, v.fn =ᵐ[cyl] u := by
  have h1 := h.exp a
  rw [sub_self] at h1
  have h2 : MemLp (fun x => Real.exp (a * x.1) * u x) 2 cyl := h.1
  have h3 : MemH m 0 h2.toLp := fun p q hpq => by
    obtain ⟨g, h4, h5⟩ := h1.2 p q hpq
    exact ⟨g, h4.congr_ae h2.coeFn_toLp.symm (ae_eq_refl _),
      h5.ae_eq (ae_of_all _ fun x => by simp [wt])⟩
  refine ⟨((⟨h2.toLp, h3⟩ : Hsub m zle) : H m zle), ?_⟩
  filter_upwards [h2.coeFn_toLp] with x hx
  change Real.exp (-a * x.1) * (h2.toLp : Lp ℝ 2 cyl) x = u x
  rw [hx, ← mul_assoc, ← Real.exp_add]; simp

theorem ext {u v : HW m a} (h : u.fn =ᵐ[cyl] v.fn) : u = v := by
  refine H.ext_ae ?_
  filter_upwards [h] with x hx
  exact mul_left_cancel₀ (Real.exp_pos _).ne' hx

end HW

/-! ### Weak solutions -/

variable {n : ℕ}

/-- **`∂_s u + J ∂_t u + Z u = f`** in the sense of distributions (`J` skew, `Z` symmetric). -/
def IsWeakSol (J' : Fin n → Fin n → ℝ) (Z : Fin n → Fin n → ℝ × ℝ → ℝ) (u f : Fin n → ℝ × ℝ → ℝ) : Prop :=
  ∀ r : Fin n → ℝ × ℝ → ℝ, (∀ k, IsTest (r k)) →
    ∑ k, ∫ x, u k x * ((-1) * Ds (r k) x + tFun J' Z r k x) ∂cyl = ∑ k, ∫ x, f k x * r k x ∂cyl

theorem IsWeakSol.congr_ae {J' : Fin n → Fin n → ℝ} {Z : Fin n → Fin n → ℝ × ℝ → ℝ}
    {u f u' f' : Fin n → ℝ × ℝ → ℝ} (h : IsWeakSol J' Z u f) (hu : ∀ k, u k =ᵐ[cyl] u' k)
    (hf : ∀ k, f k =ᵐ[cyl] f' k) : IsWeakSol J' Z u' f' := fun r hr => by
  have e1 : ∀ k, ∫ x, u' k x * ((-1) * Ds (r k) x + tFun J' Z r k x) ∂cyl =
      ∫ x, u k x * ((-1) * Ds (r k) x + tFun J' Z r k x) ∂cyl := fun k =>
    integral_congr_ae ((hu k).mono fun x hx => by simp only [hx])
  have e2 : ∀ k, ∫ x, f' k x * r k x ∂cyl = ∫ x, f k x * r k x ∂cyl := fun k =>
    integral_congr_ae ((hf k).mono fun x hx => by simp only [hx])
  simp only [e1, e2]
  exact h r hr

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

theorem isWeakSol_dOp {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hS : IsSymm S) (hs : IsLoopSmooth S)
    (v : Fin n → H (m + 1) hδ) : IsWeakSol (matJ b J) (matS b S) (fun k => valCLM (m + 1) hδ (v k))
      fun k => valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k) := fun _ hr =>
  (weak_dOp hS hs v hr).symm

/-- A weak solution in the spaces is a solution. -/
theorem IsWeakSol.dOp_eq {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hS : IsSymm S) (hs : IsLoopSmooth S)
    {v : Fin n → H (m + 1) hδ} {f : Fin n → H m hδ}
    (h : IsWeakSol (matJ b J) (matS b S) (fun k => valCLM (m + 1) hδ (v k)) fun k => valCLM m hδ (f k)) :
    dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v = f := by
  classical
  funext k
  refine H.ext_ae ?_
  have h1 : ∀ φ, IsTest φ →
      pr (valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)) φ =
        pr (valCLM m hδ (f k)) φ := fun φ hφ => by
    let r : Fin n → ℝ × ℝ → ℝ := fun j x => (if j = k then 1 else 0) * φ x
    have hr : ∀ j, IsTest (r j) := fun j => hφ.const_mul _
    have h2 := (isWeakSol_dOp (b := b) (J := J) hS hs v r hr).symm.trans (h r hr)
    have h3 : ∀ g : Fin n → Lp ℝ 2 cyl, ∑ j, ∫ x, g j x * r j x ∂cyl = pr (g k) φ := fun g => by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [r, hj]) (fun h => absurd (Finset.mem_univ k) h)]
      simp [r, pr]
    rwa [h3 fun j => valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v j),
      h3 fun j => valCLM m hδ (f j)] at h2
  have h4 := ae_eq_zero_of_forall_test ((Lp.memLp _).sub (Lp.memLp _)) fun φ hφ => by
    have h5 := pr_sub (valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k))
      (valCLM m hδ (f k)) hφ
    rw [h1 φ hφ, sub_self] at h5
    rw [← h5]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k))
      (valCLM m hδ (f k))] with x hx
    rw [hx]
  filter_upwards [h4] with x hx
  exact sub_eq_zero.1 hx

/-! ### Shifting the loop -/

/-- The loop `S - a`. -/
def shiftS (S : C(S¹, V →L[ℝ] V)) (a : ℝ) : C(S¹, V →L[ℝ] V) :=
  S - ContinuousMap.const _ (a • ContinuousLinearMap.id ℝ V)

theorem shiftS_apply (a : ℝ) (x : S¹) (v : V) : shiftS S a x v = S x v - a • v := rfl

theorem IsSymm.shift (hS : IsSymm S) (a : ℝ) : IsSymm (shiftS S a) := fun x u v => by
  rw [shiftS_apply, shiftS_apply, inner_sub_left, inner_sub_right, hS, real_inner_smul_left,
    real_inner_smul_right]

theorem IsLoopSmooth.shift (hs : IsLoopSmooth S) (a : ℝ) : IsLoopSmooth (shiftS S a) :=
  ContDiff.sub hs contDiff_const

theorem shiftS_shiftS (a : ℝ) : shiftS (shiftS S a) (-a) = S := by
  ext x v
  simp only [shiftS_apply]
  module

/-- **The spectrum through the equation `J u' + S u = -μ u`.** -/
theorem mem_specSet_iff_loop {μ : ℝ} : μ ∈ specSet (asymOp J S) ↔ ∃ u : C(S¹, V), u ≠ 0 ∧
    IsEigenLoop J S μ u := by
  refine mem_specSet_iff.trans ?_
  refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun t => ?_
  have : jLoop J S t (u (t : S¹)) + μ • J.J (u (t : S¹)) = J.J (S t (u (t : S¹)) + μ • u (t : S¹)) := by
    rw [map_add, map_smul]; rfl
  rw [this]

/-- `σ(A_{S-a}) = σ(A_S) + a`. -/
theorem mem_specSet_shiftS {μ a : ℝ} : μ ∈ specSet (asymOp J (shiftS S a)) ↔
    μ - a ∈ specSet (asymOp J S) := by
  rw [mem_specSet_iff_loop, mem_specSet_iff_loop]
  refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun t => ?_
  have : shiftS S a t (u (t : S¹)) + μ • u (t : S¹) = S t (u (t : S¹)) + (μ - a) • u (t : S¹) := by
    rw [shiftS_apply, sub_smul]; abel
  rw [this]

theorem tFun_shiftS (a : ℝ) (r : Fin n → ℝ × ℝ → ℝ) (k : Fin n) (x : ℝ × ℝ) :
    tFun (matJ b J) (matS b (shiftS S a)) r k x = tFun (matJ b J) (matS b S) r k x - a * r k x := by
  rw [tFun_eq, tFun_eq, shiftS_apply, ← add_sub_assoc, inner_sub_right, real_inner_smul_right, inner_vec]

/-- **Multiplication by `e^{-a s}`** turns solutions for `S - a` into solutions for `S`. -/
theorem IsWeakSol.exp {a : ℝ} {u f : Fin n → ℝ × ℝ → ℝ}
    (h : IsWeakSol (matJ b J) (matS b (shiftS S a)) u f) :
    IsWeakSol (matJ b J) (matS b S) (fun k x => Real.exp (-a * x.1) * u k x)
      fun k x => Real.exp (-a * x.1) * f k x := fun r hr => by
  have hE := contDiff_exp_mul (-a)
  have hEd : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (-a * s)) (-a * Real.exp (-a * s)) s := fun s => by
    have h1 := ((hasDerivAt_id s).const_mul (-a)).exp
    simp only [id, mul_one] at h1
    exact h1.congr_deriv (mul_comm _ _)
  have hr' : ∀ k, IsTest fun x => Real.exp (-a * x.1) * r k x := fun k => (hr k).mul_s hE
  have h1 := h _ hr'
  have hd : ∀ {φ : ℝ × ℝ → ℝ}, IsTest φ → Differentiable ℝ φ := fun h => h.smooth.differentiable (by simp)
  have d1 : ∀ k x, Ds (fun x => Real.exp (-a * x.1) * r k x) x =
      -a * Real.exp (-a * x.1) * r k x + Real.exp (-a * x.1) * Ds (r k) x := fun k x =>
    (hasDerivAt_s (hd (hr' k)) x.1 x.2).unique ((hEd x.1).mul (hasDerivAt_s (hd (hr k)) x.1 x.2))
  have d2 : ∀ k x, Dt (fun x => Real.exp (-a * x.1) * r k x) x = Real.exp (-a * x.1) * Dt (r k) x :=
    fun k x => (hasDerivAt_t (hd (hr' k)) x.1 x.2).unique
      ((hasDerivAt_t (hd (hr k)) x.1 x.2).const_mul (Real.exp (-a * x.1)))
  have d3 : ∀ k x, tFun (matJ b J) (matS b S) (fun k x => Real.exp (-a * x.1) * r k x) k x =
      Real.exp (-a * x.1) * tFun (matJ b J) (matS b S) r k x := fun k x => by
    simp only [tFun, d2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e1 : ∀ k x, u k x * ((-1) * Ds (fun x => Real.exp (-a * x.1) * r k x) x +
      tFun (matJ b J) (matS b (shiftS S a)) (fun k x => Real.exp (-a * x.1) * r k x) k x) =
      Real.exp (-a * x.1) * u k x * ((-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) :=
    fun k x => by rw [tFun_shiftS, d1, d3]; ring
  have e2 : ∀ k x, f k x * (Real.exp (-a * x.1) * r k x) = Real.exp (-a * x.1) * f k x * r k x :=
    fun k x => by ring
  simp only [e1, e2] at h1
  exact h1

/-- The converse: multiplication by `e^{a s}`. -/
theorem IsWeakSol.exp' {a : ℝ} {u f : Fin n → ℝ × ℝ → ℝ} (h : IsWeakSol (matJ b J) (matS b S) u f) :
    IsWeakSol (matJ b J) (matS b (shiftS S a)) (fun k x => Real.exp (a * x.1) * u k x)
      fun k x => Real.exp (a * x.1) * f k x := by
  have h1 : IsWeakSol (matJ b J) (matS b (shiftS (shiftS S a) (-a))) u f := by rwa [shiftS_shiftS]
  have := h1.exp
  simpa only [neg_neg] using this

/-! ### The isomorphism with one-sided weight -/

variable {m : ℕ} {a : ℝ}

theorem zero_notMem_shiftS (ha : -a ∉ specSet (asymOp J S)) :
    (0 : ℝ) ∉ specSet (asymOp J (shiftS S a)) := by
  rwa [mem_specSet_shiftS, zero_sub]

variable (m b) in
/-- **`∂_s + J ∂_t + S(t) : H^{m+1,a}(ℝ × S¹, V) ≃ H^{m,a}(ℝ × S¹, V)`**, with the weight `e^{a s}`, if
`-a ∉ σ(A)`. -/
def dIsoW (hS : IsSymm S) (hs : IsLoopSmooth S) (ha : -a ∉ specSet (asymOp J S)) :
    (Fin n → HW (m + 1) a) ≃L[ℝ] (Fin n → HW m a) :=
  dIso m b (hS.shift a) (hs.shift a) (zero_notMem_shiftS ha)

/-- The operator `dIsoW` is `∂_s + J ∂_t + S(t)`. -/
theorem isWeakSol_dIsoW (hS : IsSymm S) (hs : IsLoopSmooth S) (ha : -a ∉ specSet (asymOp J S))
    (u : Fin n → HW (m + 1) a) :
    IsWeakSol (matJ b J) (matS b S) (fun k => (u k).fn) fun k => (dIsoW b m hS hs ha u k).fn :=
  (isWeakSol_dOp (b := b) (J := J) (hS.shift a) (hs.shift a) fun k => (u k).toH).exp

/-- **Existence and uniqueness**: if `-a ∉ σ(A)`, then for every `f` of class `H^{m,a}` the equation
`∂_s u + J ∂_t u + S u = f` has a solution of class `H^{m+1,a}`, and only one of class `H^{1,a}`. -/
theorem exists_unique_weakSol (hS : IsSymm S) (hs : IsLoopSmooth S) (ha : -a ∉ specSet (asymOp J S))
    {f : Fin n → ℝ × ℝ → ℝ} (hf : ∀ k, MemW m a (f k)) :
    ∃ u : Fin n → ℝ × ℝ → ℝ, (∀ k, MemW (m + 1) a (u k)) ∧ IsWeakSol (matJ b J) (matS b S) u f ∧
      ∀ u' : Fin n → ℝ × ℝ → ℝ, (∀ k, MemW 1 a (u' k)) → IsWeakSol (matJ b J) (matS b S) u' f →
        ∀ k, u' k =ᵐ[cyl] u k := by
  choose F hF using fun k => HW.exists_of_memW (hf k)
  set U := (dIsoW b m hS hs ha).symm F with hU
  have h1 : IsWeakSol (matJ b J) (matS b S) (fun k => (U k).fn) f := by
    have := isWeakSol_dIsoW (b := b) (m := m) hS hs ha U
    rw [hU, ContinuousLinearEquiv.apply_symm_apply] at this
    exact this.congr_ae (fun k => ae_eq_refl _) hF
  refine ⟨fun k => (U k).fn, fun k => (U k).memW, h1, fun u' hu' h' k => ?_⟩
  choose U' hU' using fun k => HW.exists_of_memW (hu' k)
  have h2 := (h'.congr_ae (fun k => (hU' k).symm) fun k => ae_eq_refl _)
  -- both are solutions in `L²` with the weight
  have key : ∀ k, valCLM 1 zle (U' k).toH - valCLM (m + 1) zle (U k).toH = 0 := by
    refine weak_unique' (b := b) (J := J) (hS.shift a) (hs.shift a) _ fun r hr => ?_
    have ht : ∀ k, IsTest fun x => (-1) * Ds (r k) x + tFun (matJ b J) (matS b (shiftS S a)) r k x :=
      fun k => ((hr k).ds.const_mul (-1)).add (isTest_tFun (isCoef_matS (hs.shift a)) hr k)
    have g1 := h1.exp' (a := a) r hr
    have g2 := h2.exp' (a := a) r hr
    have e : ∀ {l : ℕ} (w : HW l a) (x : ℝ × ℝ), Real.exp (a * x.1) * w.fn x = valCLM l zle w.toH x :=
      fun w x => by
        rw [HW.fn, ← mul_assoc, ← Real.exp_add]; simp
    simp only [e] at g1 g2
    simp only [pr_sub _ _ (ht _), Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (g2.trans g1.symm)
  have h3 := sub_eq_zero.1 (key k)
  filter_upwards [hU' k] with x hx
  rw [← hx, HW.fn, h3]; rfl

end SFT.Fredholm
