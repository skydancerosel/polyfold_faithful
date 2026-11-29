import GWMemoir.NegWeightSpace

/-!
# The identification `H^k ≅ H^{k,-δ}`, `v ↦ e^{δ h} v`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.16 (p. 110)
and Appendix 5.8 (p. 170). For a cut-off `β` (`IsCutoff`) let `h = negH β = ∫₀^s (1 - 2β)`, so
`h(s) = |s| + const` for `|s| ≥ 1`, and `χ = e^{δh} = negPsi (-δ) β`, `ψ = e^{-δh} = negPsi δ β`.
Their derivatives satisfy `|χ^{(i)}| ≤ M e^{δ|s|}`, `|ψ^{(i)}| ≤ M e^{-δ|s|}` (`negW_psi_bound`),
so by the Leibniz rule

* `negW_E : H^k → H^{k,-δ}_0`, `v ↦ χ v`, is a bounded operator (`negW_fun_E`);
* `negW_P : H^{k,-δ}_0 → H^k`, `u ↦ ψ u`, is a bounded operator (`val_negW_P`);
* they are inverse to each other (`negW_P_E`, `negW_E_P`), and `negW_equiv` is the resulting
  isomorphism of Banach spaces; `negW_identification` states the two-sided norm bound.

`H^k = H^{k,0}` is the unweighted space `H k zle` of `Polyfold.CylinderSobolev`; the centre of the
weight is `0` here, and `negW_shift` moves it.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.NeckNeg

noncomputable section

namespace GWMemoir.NegWeight

variable {β : ℝ → ℝ} {δ : ℝ} {k : ℕ}

/-! ## 1. The two multipliers -/

lemma negW_chi_eq (δ : ℝ) (β : ℝ → ℝ) (s : ℝ) :
    negPsi (-δ) β s = Real.exp (δ * negH β s) := by
  simp [negPsi]

lemma negW_psi_mul_chi (δ : ℝ) (β : ℝ → ℝ) (s : ℝ) : negPsi δ β s * negPsi (-δ) β s = 1 := by
  rw [negPsi, negPsi, ← Real.exp_add]; simp

/-- `e^{-δ|s|} χ^{(i)}(s)`. -/
def negW_thE (δ : ℝ) (β : ℝ → ℝ) (i : ℕ) (x : ℝ × ℝ) : ℝ :=
  negW_wt δ 0 x * iteratedDeriv i (negPsi (-δ) β) x.1

/-- `e^{δ|s|} ψ^{(i)}(s)`. -/
def negW_thP (δ : ℝ) (β : ℝ → ℝ) (i : ℕ) (x : ℝ × ℝ) : ℝ :=
  negW_iwt δ 0 x * iteratedDeriv i (negPsi δ β) x.1

lemma aesm_negW_thE (hβ : IsCutoff β) (i : ℕ) : AEStronglyMeasurable (negW_thE δ β i) cyl :=
  ((continuous_negW_wt δ 0).mul (((contDiff_negPsi (δ := -δ) hβ).continuous_iteratedDeriv i
    (by exact_mod_cast le_top)).comp continuous_fst)).aestronglyMeasurable

lemma aesm_negW_thP (hβ : IsCutoff β) (i : ℕ) : AEStronglyMeasurable (negW_thP δ β i) cyl :=
  ((continuous_negW_iwt δ 0).mul (((contDiff_negPsi (δ := δ) hβ).continuous_iteratedDeriv i
    (by exact_mod_cast le_top)).comp continuous_fst)).aestronglyMeasurable

lemma negW_thE_bound (hβ : IsCutoff β) (δ : ℝ) (i : ℕ) : ∃ M, ∀ x, |negW_thE δ β i x| ≤ M := by
  obtain ⟨M, -, hM⟩ := negW_psi_bound hβ (-δ) i
  refine ⟨M, fun x => ?_⟩
  rw [negW_thE, abs_mul, abs_of_pos (negW_wt_pos _ _ _), negW_wt, sub_zero]
  calc Real.exp (-(δ * |x.1|)) * |iteratedDeriv i (negPsi (-δ) β) x.1|
      ≤ Real.exp (-(δ * |x.1|)) * (M * Real.exp (- -δ * |x.1|)) :=
        mul_le_mul_of_nonneg_left (hM x.1) (Real.exp_pos _).le
    _ = M := by rw [mul_left_comm, ← Real.exp_add]; simp

lemma negW_thP_bound (hβ : IsCutoff β) (δ : ℝ) (i : ℕ) : ∃ M, ∀ x, |negW_thP δ β i x| ≤ M := by
  obtain ⟨M, -, hM⟩ := negW_psi_bound hβ δ i
  refine ⟨M, fun x => ?_⟩
  rw [negW_thP, abs_mul, abs_of_pos (negW_iwt_pos _ _ _), negW_iwt, sub_zero]
  calc Real.exp (δ * |x.1|) * |iteratedDeriv i (negPsi δ β) x.1|
      ≤ Real.exp (δ * |x.1|) * (M * Real.exp (-δ * |x.1|)) :=
        mul_le_mul_of_nonneg_left (hM x.1) (Real.exp_pos _).le
    _ = M := by rw [mul_left_comm, ← Real.exp_add]; simp

/-- Multiplication by `e^{-δ|s|} χ^{(i)}` on `L²`. -/
def negW_mE (hβ : IsCutoff β) (δ : ℝ) (i : ℕ) : Lp ℝ 2 cyl →L[ℝ] Lp ℝ 2 cyl :=
  mulOp (negW_thE δ β i) (aesm_negW_thE hβ i) (negW_thE_bound hβ δ i).choose
    (negW_thE_bound hβ δ i).choose_spec

/-- Multiplication by `e^{δ|s|} ψ^{(i)}` on `L²`. -/
def negW_mP (hβ : IsCutoff β) (δ : ℝ) (i : ℕ) : Lp ℝ 2 cyl →L[ℝ] Lp ℝ 2 cyl :=
  mulOp (negW_thP δ β i) (aesm_negW_thP hβ i) (negW_thP_bound hβ δ i).choose
    (negW_thP_bound hβ δ i).choose_spec

lemma coeFn_negW_mE (hβ : IsCutoff β) (i : ℕ) (f : Lp ℝ 2 cyl) :
    negW_mE hβ δ i f =ᵐ[cyl] fun x => negW_thE δ β i x * f x := coeFn_mulOp _ _ _ _ f

lemma coeFn_negW_mP (hβ : IsCutoff β) (i : ℕ) (f : Lp ℝ 2 cyl) :
    negW_mP hβ δ i f =ᵐ[cyl] fun x => negW_thP δ β i x * f x := coeFn_mulOp _ _ _ _ f

/-- The index `(a - i, b)` for `p = (a, b)`. -/
def negW_subIdx (p : CylinderSobolev.idx k) (i : ℕ) : CylinderSobolev.idx k :=
  ⟨(p.1.1 - i, p.1.2), mem_idx.2 (by have := mem_idx.1 p.2; simp only; omega)⟩

/-! ## 2. `E : v ↦ e^{δh} v` -/

/-- `E` into the ambient product: `(E v)_p = e^{-δ|s|} ∂^p (χ v)`, written by Leibniz. -/
def negW_EA (hβ : IsCutoff β) (δ : ℝ) (k : ℕ) : H k zle →L[ℝ] negW_Amb k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : CylinderSobolev.idx k => Lp ℝ 2 cyl)).symm
    |>.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => ∑ i ∈ Finset.range (p.1.1 + 1),
      (p.1.1.choose i : ℝ) • (negW_mE hβ δ i).comp (dvCLM k zle (negW_subIdx p i)))

lemma negW_EA_ae (hβ : IsCutoff β) (v : H k zle) (p : CylinderSobolev.idx k) :
    (negW_EA hβ δ k v p : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => negW_wt δ 0 x * leib (negPsi (-δ) β) (Gu (H.toSub v)) p.1.1 p.1.2 x := by
  have e0 : negW_EA hβ δ k v p = ∑ i ∈ Finset.range (p.1.1 + 1),
      (p.1.1.choose i : ℝ) • negW_mE hβ δ i (dvCLM k zle (negW_subIdx p i) v) := by
    simp [negW_EA]
  have h1 : ∀ i : ℕ, (negW_mE hβ δ i (dvCLM k zle (negW_subIdx p i) v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => negW_thE δ β i x * Gu (H.toSub v) (p.1.1 - i) p.1.2 x := fun i => by
    have hq : (p.1.1 - i) + p.1.2 ≤ k := by have := mem_idx.1 p.2; omega
    filter_upwards [coeFn_negW_mE hβ i (dvCLM k zle (negW_subIdx p i) v),
      coeFn_dvCLM (negW_subIdx p i) v] with x hx hy
    rw [hx, hy, Gu_of _ hq]
    rfl
  have h2 : ∀ i : ℕ, (((p.1.1.choose i : ℝ) • negW_mE hβ δ i (dvCLM k zle (negW_subIdx p i) v) :
      Lp ℝ 2 cyl) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => (p.1.1.choose i : ℝ) *
        (negW_thE δ β i x * Gu (H.toSub v) (p.1.1 - i) p.1.2 x) := fun i => by
    filter_upwards [Lp.coeFn_smul (p.1.1.choose i : ℝ)
      (negW_mE hβ δ i (dvCLM k zle (negW_subIdx p i) v)), h1 i] with x hx hy
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
  rw [e0]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (p.1.1 + 1)) (fun i =>
      ((p.1.1.choose i : ℝ) • negW_mE hβ δ i (dvCLM k zle (negW_subIdx p i) v) : Lp ℝ 2 cyl)),
    ae_all_iff.2 h2] with x hx hy
  rw [hx, leib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy i, negW_thE]; ring

lemma negW_U_EA (hβ : IsCutoff β) (v : H k zle) (p : CylinderSobolev.idx k) :
    negW_U δ 0 (negW_EA hβ δ k v p) =ᵐ[cyl] leib (negPsi (-δ) β) (Gu (H.toSub v)) p.1.1 p.1.2 := by
  filter_upwards [negW_EA_ae hβ v p] with x hx
  rw [negW_U, hx, ← mul_assoc, mul_comm (negW_iwt δ 0 x), negW_wt_mul_iwt, one_mul]

lemma negW_U_EA_zero (hβ : IsCutoff β) (v : H k zle) :
    negW_U δ 0 (negW_EA hβ δ k v (idx0 k)) =ᵐ[cyl]
      fun x => negPsi (-δ) β x.1 * Gu (H.toSub v) 0 0 x := by
  filter_upwards [negW_U_EA hβ v (idx0 k)] with x hx
  rw [hx]; exact leib_zero _ _ _ x

lemma negW_EA_mem (hβ : IsCutoff β) (v : H k zle) : negW_EA hβ δ k v ∈ negW_sub k δ 0 := by
  intro p
  have hl := leibniz (contDiff_negPsi (δ := -δ) hβ)
    (fun a b _ => locL_of_memLp (Gu_memLp (H.toSub v) a b)) (fun a b h => Gu_s (H.toSub v) h)
    (fun b h => Gu_t (H.toSub v) h) p.1.1 p.1.2 (mem_idx.1 p.2)
  exact hl.congr_ae (negW_U_EA_zero hβ v).symm (negW_U_EA hβ v p).symm

variable (δ k) in
/-- **`E : H^k → H^{k,-δ}_0`, `v ↦ e^{δh} v`.** -/
def negW_E (hβ : IsCutoff β) : H k zle →L[ℝ] NegW k δ 0 :=
  (negW_EA hβ δ k).codRestrict (negW_sub k δ 0) (negW_EA_mem hβ)

lemma negW_E_coe (hβ : IsCutoff β) (v : H k zle) :
    (negW_E δ k hβ v : negW_Amb k) = negW_EA hβ δ k v := rfl

/-- **`E v` is the function `e^{δ h(s)} v`.** -/
theorem negW_fun_E (hβ : IsCutoff β) (v : H k zle) :
    negW_fun (negW_E δ k hβ v) =ᵐ[cyl] fun x => Real.exp (δ * negH β x.1) * valCLM k zle v x := by
  filter_upwards [negW_U_EA_zero hβ v, Gu_zero (H.toSub v)] with x hx hy
  rw [negW_fun, negW_E_coe, hx, hy, negW_chi_eq]; rfl

/-- The derivatives of `E v` are the Leibniz expressions `∂^p (χ v)`. -/
theorem negW_D_E (hβ : IsCutoff β) (v : H k zle) (p : CylinderSobolev.idx k) :
    negW_D (negW_E δ k hβ v) p =ᵐ[cyl] leib (negPsi (-δ) β) (Gu (H.toSub v)) p.1.1 p.1.2 :=
  negW_U_EA hβ v p

/-! ## 3. `P : u ↦ e^{-δh} u` -/

/-- The derivatives `∂_s^a ∂_t^b u` of `u ∈ H^{k,-δ}`, and `0` for `a + b > k`. -/
def negW_G (u : NegW k δ c) (a b : ℕ) : ℝ × ℝ → ℝ :=
  if h : a + b ≤ k then negW_D u ⟨(a, b), mem_idx.2 h⟩ else 0

lemma negW_G_of (u : NegW k δ c) {a b : ℕ} (h : a + b ≤ k) :
    negW_G u a b = negW_D u ⟨(a, b), mem_idx.2 h⟩ := dif_pos h

lemma negW_G_locL (u : NegW k δ c) (a b : ℕ) : LocL (negW_G u a b) := by
  by_cases h : a + b ≤ k
  · rw [negW_G_of u h]; exact negW_locL _
  · simp only [negW_G, h, dite_false]; exact LocL.zero

lemma negW_G_hwd (u : NegW k δ c) {a b : ℕ} (h : a + b ≤ k) :
    HasWeakDeriv a b (negW_fun u) (negW_G u a b) := by
  rw [negW_G_of u h]; exact negW_hasWeakDeriv u ⟨(a, b), mem_idx.2 h⟩

lemma negW_G_s (u : NegW k δ c) {a b : ℕ} (h : a + 1 + b ≤ k) :
    HasWeakDeriv 1 0 (negW_G u a b) (negW_G u (a + 1) b) :=
  (negW_G_hwd u (by omega)).of_succ_s (negW_G_hwd u h)

lemma negW_G_t (u : NegW k δ c) {b : ℕ} (h : b + 1 ≤ k) :
    HasWeakDeriv 0 1 (negW_G u 0 b) (negW_G u 0 (b + 1)) :=
  (negW_G_hwd u (by omega)).of_succ_t (negW_G_hwd u (by omega))

lemma negW_G_zero (u : NegW k δ c) : negW_G u 0 0 = negW_fun u := by
  rw [negW_G_of u (by omega)]; rfl

/-- The Leibniz expressions for `ψ u`, in the ambient product of `H^k`. -/
def negW_QA (hβ : IsCutoff β) (δ : ℝ) (k : ℕ) : NegW k δ 0 →L[ℝ] negW_Amb k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : CylinderSobolev.idx k => Lp ℝ 2 cyl)).symm
    |>.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => ∑ i ∈ Finset.range (p.1.1 + 1),
      (p.1.1.choose i : ℝ) • (negW_mP hβ δ i).comp
        ((PiLp.proj 2 (fun _ : CylinderSobolev.idx k => Lp ℝ 2 cyl) (negW_subIdx p i)).comp
          (negW_sub k δ 0).subtypeL))

lemma negW_QA_ae (hβ : IsCutoff β) (u : NegW k δ 0) (p : CylinderSobolev.idx k) :
    (negW_QA hβ δ k u p : ℝ × ℝ → ℝ) =ᵐ[cyl] leib (negPsi δ β) (negW_G u) p.1.1 p.1.2 := by
  have e0 : negW_QA hβ δ k u p = ∑ i ∈ Finset.range (p.1.1 + 1),
      (p.1.1.choose i : ℝ) • negW_mP hβ δ i ((u : negW_Amb k) (negW_subIdx p i)) := by
    simp [negW_QA]
  have h2 : ∀ i : ℕ, (((p.1.1.choose i : ℝ) • negW_mP hβ δ i ((u : negW_Amb k)
      (negW_subIdx p i)) : Lp ℝ 2 cyl) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => (p.1.1.choose i : ℝ) *
        (iteratedDeriv i (negPsi δ β) x.1 * negW_G u (p.1.1 - i) p.1.2 x) := fun i => by
    have hq : (p.1.1 - i) + p.1.2 ≤ k := by have := mem_idx.1 p.2; omega
    filter_upwards [Lp.coeFn_smul (p.1.1.choose i : ℝ)
      (negW_mP hβ δ i ((u : negW_Amb k) (negW_subIdx p i))),
      coeFn_negW_mP hβ i ((u : negW_Amb k) (negW_subIdx p i))] with x hx hy
    rw [hx, Pi.smul_apply, hy, smul_eq_mul, negW_G_of u hq, negW_thP, negW_D, negW_U]
    simp only [negW_subIdx]
    ring
  rw [e0]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (p.1.1 + 1)) (fun i =>
      ((p.1.1.choose i : ℝ) • negW_mP hβ δ i ((u : negW_Amb k) (negW_subIdx p i)) :
        Lp ℝ 2 cyl)), ae_all_iff.2 h2] with x hx hy
  rw [hx, leib]
  exact Finset.sum_congr rfl fun i _ => hy i

lemma negW_P_val_ae (hβ : IsCutoff β) (u : NegW k δ 0) :
    (negW_mP hβ δ 0 ((u : negW_Amb k) (idx0 k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => negPsi δ β x.1 * negW_fun u x := by
  filter_upwards [coeFn_negW_mP hβ 0 ((u : negW_Amb k) (idx0 k))] with x hx
  rw [hx, negW_thP, negW_fun, negW_U, iteratedDeriv_zero]; ring

lemma negW_P_hwd (hβ : IsCutoff β) (u : NegW k δ 0) {a b : ℕ} (hab : a + b ≤ k) :
    HasWeakDeriv a b (negW_mP hβ δ 0 ((u : negW_Amb k) (idx0 k)) : Lp ℝ 2 cyl)
      (leib (negPsi δ β) (negW_G u) a b) := by
  have hl := leibniz (contDiff_negPsi (δ := δ) hβ) (fun a b _ => negW_G_locL u a b)
    (fun a b h => negW_G_s u h) (fun b h => negW_G_t u h) a b hab
  refine hl.congr_ae ?_ (ae_eq_refl _)
  filter_upwards [negW_P_val_ae hβ u] with x hx
  rw [hx, negW_G_zero]

lemma negW_P_memLp (hβ : IsCutoff β) (u : NegW k δ 0) {a b : ℕ} (hab : a + b ≤ k) :
    MemLp (leib (negPsi δ β) (negW_G u) a b) 2 cyl :=
  (Lp.memLp (negW_QA hβ δ k u ⟨(a, b), mem_idx.2 hab⟩)).ae_eq
    (negW_QA_ae hβ u ⟨(a, b), mem_idx.2 hab⟩)

lemma negW_P_mem (hβ : IsCutoff β) (u : NegW k δ 0) :
    negW_mP hβ δ 0 ((u : negW_Amb k) (idx0 k)) ∈ Hsub k zle := fun a b hab =>
  ⟨_, negW_P_hwd hβ u hab, (negW_P_memLp hβ u hab).ae_eq
    (ae_of_all _ fun x => by simp [wt])⟩

/-- `P` as a linear map. -/
def negW_PL (hβ : IsCutoff β) (δ : ℝ) (k : ℕ) : NegW k δ 0 →ₗ[ℝ] H k zle where
  toFun u := (⟨negW_mP hβ δ 0 ((u : negW_Amb k) (idx0 k)), negW_P_mem hβ u⟩ : Hsub k zle)
  map_add' u v := valCLM_injective (by
    change negW_mP hβ δ 0 (((u + v : NegW k δ 0) : negW_Amb k) (idx0 k)) =
      negW_mP hβ δ 0 ((u : negW_Amb k) (idx0 k)) + negW_mP hβ δ 0 ((v : negW_Amb k) (idx0 k))
    rw [Submodule.coe_add, PiLp.add_apply, map_add])
  map_smul' r u := valCLM_injective (by
    change negW_mP hβ δ 0 (((r • u : NegW k δ 0) : negW_Amb k) (idx0 k)) =
      r • negW_mP hβ δ 0 ((u : negW_Amb k) (idx0 k))
    rw [Submodule.coe_smul, PiLp.smul_apply, map_smul])

lemma val_negW_PL (hβ : IsCutoff β) (u : NegW k δ 0) :
    valCLM k zle (negW_PL hβ δ k u) = negW_mP hβ δ 0 ((u : negW_Amb k) (idx0 k)) := rfl

lemma negW_dv_PL (hβ : IsCutoff β) (u : NegW k δ 0) (p : CylinderSobolev.idx k) :
    dv (H.toSub (negW_PL hβ δ k u)) p =ᵐ[cyl] leib (negPsi δ β) (negW_G u) p.1.1 p.1.2 :=
  dv_unique _ p (negW_P_hwd hβ u (mem_idx.1 p.2)) (negW_P_memLp hβ u (mem_idx.1 p.2))

lemma negW_Φ_PL (hβ : IsCutoff β) (u : NegW k δ 0) :
    ΦH k zle (negW_PL hβ δ k u) = negW_QA hβ δ k u := by
  ext1 p
  apply Lp.ext
  filter_upwards [coeFn_wdv (H.toSub (negW_PL hβ δ k u)) p, negW_dv_PL hβ u p,
    negW_QA_ae hβ u p] with x h1 h2 h3
  change (wdv (H.toSub (negW_PL hβ δ k u)) p : ℝ × ℝ → ℝ) x = _
  rw [h1, h2, h3]; simp [wt]

variable (δ k) in
/-- **`P : H^{k,-δ}_0 → H^k`, `u ↦ e^{-δh} u`.** -/
def negW_P (hβ : IsCutoff β) : NegW k δ 0 →L[ℝ] H k zle :=
  LinearMap.mkContinuous (negW_PL hβ δ k) ‖negW_QA hβ δ k‖ fun u => by
    rw [norm_H, negW_Φ_PL]; exact (negW_QA hβ δ k).le_opNorm u

lemma negW_P_apply (hβ : IsCutoff β) (u : NegW k δ 0) : negW_P δ k hβ u = negW_PL hβ δ k u := rfl

/-- **`P u` is the function `e^{-δ h(s)} u`.** -/
theorem val_negW_P (hβ : IsCutoff β) (u : NegW k δ 0) :
    (valCLM k zle (negW_P δ k hβ u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => Real.exp (-(δ * negH β x.1)) * negW_fun u x :=
  negW_P_val_ae hβ u

/-- The derivatives of `P u` are the Leibniz expressions `∂^p (ψ u)`. -/
theorem negW_dv_P (hβ : IsCutoff β) (u : NegW k δ 0) (p : CylinderSobolev.idx k) :
    dv (H.toSub (negW_P δ k hβ u)) p =ᵐ[cyl] leib (negPsi δ β) (negW_G u) p.1.1 p.1.2 :=
  negW_dv_PL hβ u p

/-! ## 4. `E` and `P` are inverse -/

theorem negW_P_E (hβ : IsCutoff β) (v : H k zle) : negW_P δ k hβ (negW_E δ k hβ v) = v := by
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [val_negW_P hβ (negW_E δ k hβ v), negW_fun_E hβ v] with x h1 h2
  rw [h1, h2, ← mul_assoc, ← negW_chi_eq, ← negPsi, negW_psi_mul_chi, one_mul]

theorem negW_E_P (hβ : IsCutoff β) (u : NegW k δ 0) : negW_E δ k hβ (negW_P δ k hβ u) = u := by
  apply negW_eq_of_fun
  filter_upwards [negW_fun_E hβ (negW_P δ k hβ u), val_negW_P hβ u] with x h1 h2
  rw [h1, h2, ← mul_assoc, ← negW_chi_eq, ← negPsi, mul_comm (negPsi (-δ) β x.1),
    negW_psi_mul_chi, one_mul]

variable (δ k) in
/-- **`H^k ≅ H^{k,-δ}_0`, `v ↦ e^{δh} v`**, an isomorphism of normed spaces. -/
def negW_equiv (hβ : IsCutoff β) : H k zle ≃L[ℝ] NegW k δ 0 :=
  ContinuousLinearEquiv.equivOfInverse (negW_E δ k hβ) (negW_P δ k hβ) (negW_P_E hβ) (negW_E_P hβ)

lemma negW_equiv_apply (hβ : IsCutoff β) (v : H k zle) :
    negW_equiv δ k hβ v = negW_E δ k hβ v := rfl

lemma negW_equiv_symm_apply (hβ : IsCutoff β) (u : NegW k δ 0) :
    (negW_equiv δ k hβ).symm u = negW_P δ k hβ u := rfl

/-- **The identification `v ↦ e^{δh} v` of `H^k` with `H^{k,-δ}`** (Memoir p. 170): for a cut-off
`β` and every `δ`, `k`, the map `E v = e^{δ h(s)} v` is a bijection `H^k → H^{k,-δ}` with inverse
`u ↦ e^{-δ h(s)} u`, and `(1/C) ‖v‖_{H^k} ≤ ‖E v‖*_{k,-δ} ≤ C ‖v‖_{H^k}`. -/
theorem negW_identification (hβ : IsCutoff β) (δ : ℝ) (k : ℕ) :
    (∀ v : H k zle, negW_fun (negW_E δ k hβ v) =ᵐ[cyl]
        fun x => Real.exp (δ * negH β x.1) * valCLM k zle v x) ∧
    (∀ u : NegW k δ 0, (valCLM k zle (negW_P δ k hβ u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun x => Real.exp (-(δ * negH β x.1)) * negW_fun u x) ∧
    (∀ v, negW_P δ k hβ (negW_E δ k hβ v) = v) ∧ (∀ u, negW_E δ k hβ (negW_P δ k hβ u) = u) ∧
    ∃ C, 0 < C ∧ ∀ v : H k zle,
      1 / C * ‖v‖ ≤ ‖negW_E δ k hβ v‖ ∧ ‖negW_E δ k hβ v‖ ≤ C * ‖v‖ := by
  refine ⟨negW_fun_E hβ, val_negW_P hβ, negW_P_E hβ, negW_E_P hβ, ?_⟩
  set A := ‖negW_E δ k hβ‖
  set B := ‖negW_P δ k hβ‖
  refine ⟨A + B + 1, by positivity, fun v => ⟨?_, ?_⟩⟩
  · have h := (negW_P δ k hβ).le_opNorm (negW_E δ k hβ v)
    rw [negW_P_E] at h
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have hA : 0 ≤ A := norm_nonneg _
    nlinarith [norm_nonneg (negW_E δ k hβ v), norm_nonneg v]
  · exact ((negW_E δ k hβ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (negW_P δ k hβ)]) (norm_nonneg _))

end GWMemoir.NegWeight
