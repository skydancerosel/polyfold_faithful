import GWMemoir.NegWeightIdent

/-!
# Memoir Proposition 4.16 and (4.9) on `H^{3+m,-δ_m}`, on `ℝ × S¹` and on `Z_a^*`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.16 and (4.9)
(p. 110), Appendix 5.8 (p. 170).

`Z_a^*` is realized as `ℝ × S¹` with the weight `e^{-δ_m |s - R/2|}`, `R = φ(|a|)`
(`glLength a`), and `[u]_a = ∫_{S¹} u(R/2, t) dt`. Here the centre `c` is any real number:

* `negW_dbar`: `∂̄₀ = ∂_s + J ∂_t : (H^{k+1,-δ}_0)ⁿ → (H^{k,-δ}_0)ⁿ`, built as `E L P` from the
  operator `L = ∂_s + J ∂_t + δ (1 - 2β)` of `NeckNegFull` and the identification `E = e^{δh}`
  of `NegWeightIdent`; `negW_fun_dbar` shows it is `∂_s u + J ∂_t u` on the weak derivatives;
* `negW_avg`: `[u]_0`, with `negW_avg_test` (`= ∫_{S¹} u(0, t) dt` for smooth `u` of bounded
  support) and `negW_avg_cst`; `negW_cst c` is the constant map `c` (`negW_fun_cst`);
* **`memoir_proposition_4_16_negW`**: Proposition 4.16 on `ℝ × S¹`, the weight centred at `0`;
* `negW_dbarC`, `negW_avgC`, `negW_cstC`: the same objects for the weight centred at `c`,
  transported by the isometry `negW_shift` (`negW_fun_dbarC`, `negW_avgC_test`, `negW_fun_cstC`);
* **`memoir_proposition_4_16_Za`**: Proposition 4.16 on `Z_a^*`, the constant in (4.9) the same
  for every `a`; **`memoir_equation_4_9`**: (4.9) at level `m`, on `H^{3+m,-δ_m}(Z_a^*)`;
  `memoir_equation_4_9_euclid`: the same with the norm `(∑_j ‖u_j‖²)^{1/2}` of `ℝⁿ`-valued maps;
* `memoir_proposition_4_16_Za_hyps`: witnesses for the hypotheses.

`ℝⁿ` with `J² = -1` stands for `ℝ^{2n}` with `J(0)`, so the kernel has real dimension `n`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.NeckNeg

noncomputable section

namespace GWMemoir.NegWeight

/-! ## 1. Tuples, `∂̄₀`, `[u]_0` and the constants, centre `0` -/

section Centre0

variable {δ : ℝ} {k n : ℕ} {β : ℝ → ℝ} {J : Fin n → Fin n → ℝ}

variable (δ k n) in
/-- `E` on `n`-tuples. -/
def negW_EE (hβ : IsCutoff β) : (Fin n → H k zle) →L[ℝ] (Fin n → NegW k δ 0) :=
  ContinuousLinearMap.pi fun j => (negW_E δ k hβ).comp (ContinuousLinearMap.proj j)

variable (δ k n) in
/-- `P` on `n`-tuples. -/
def negW_PP (hβ : IsCutoff β) : (Fin n → NegW k δ 0) →L[ℝ] (Fin n → H k zle) :=
  ContinuousLinearMap.pi fun j => (negW_P δ k hβ).comp (ContinuousLinearMap.proj j)

lemma negW_PP_EE (hβ : IsCutoff β) (v : Fin n → H k zle) :
    negW_PP δ k n hβ (negW_EE δ k n hβ v) = v := funext fun j => negW_P_E hβ (v j)

lemma negW_EE_PP (hβ : IsCutoff β) (u : Fin n → NegW k δ 0) :
    negW_EE δ k n hβ (negW_PP δ k n hβ u) = u := funext fun j => negW_E_P hβ (u j)

variable (δ k J) in
/-- **`∂̄₀ = ∂_s + J ∂_t : (H^{k+1,-δ})ⁿ → (H^{k,-δ})ⁿ`**, the weight centred at `0`: the operator
`E L P`, `L = ∂_s + J ∂_t + δ (1 - 2β)`. By `negW_fun_dbar` it maps `u` to
`∂_s u + J ∂_t u`. -/
def negW_dbar (hβ : IsCutoff β) (hδ : 0 ≤ δ) :
    (Fin n → NegW (k + 1) δ 0) →L[ℝ] (Fin n → NegW k δ 0) :=
  (negW_EE δ k n hβ).comp ((Lop k J hβ hδ).comp (negW_PP δ (k + 1) n hβ))

variable (δ k n) in
/-- **`[u]_0 = ∫_{S¹} u(0, t) dt`** on `(H^{k+1,-δ})ⁿ`: the average of `ψ u` at `0`, `ψ(0) = 1`
(`negW_avg_test`). -/
def negW_avg (hβ : IsCutoff β) : (Fin n → NegW (k + 1) δ 0) →L[ℝ] (Fin n → ℝ) :=
  (trT k).comp (negW_PP δ (k + 1) n hβ)

variable (δ k n) in
/-- **The constant maps** `c ∈ ℝⁿ` in `(H^{k+1,-δ})ⁿ`, `δ > 0` (`negW_fun_cst`). -/
def negW_cst (hβ : IsCutoff β) (hδ : 0 < δ) : (Fin n → ℝ) →L[ℝ] (Fin n → NegW (k + 1) δ 0) :=
  (negW_EE δ (k + 1) n hβ).comp (psiL k hβ hδ)

/-- `u - [u]_0`. -/
def negW_ctr (hβ : IsCutoff β) (hδ : 0 < δ) (u : Fin n → NegW (k + 1) δ 0) :
    Fin n → NegW (k + 1) δ 0 :=
  u - negW_cst δ k n hβ hδ (negW_avg δ k n hβ u)

lemma negW_PP_cst (hβ : IsCutoff β) (hδ : 0 < δ) (a : Fin n → ℝ) :
    negW_PP δ (k + 1) n hβ (negW_cst δ k n hβ hδ a) = psiL k hβ hδ a := negW_PP_EE hβ _

lemma negW_avg_cst (hβ : IsCutoff β) (hδ : 0 < δ) (a : Fin n → ℝ) :
    negW_avg δ k n hβ (negW_cst δ k n hβ hδ a) = a := by
  rw [negW_avg, ContinuousLinearMap.comp_apply, negW_PP_cst, trT_psiL]

lemma negW_cst_injective (hβ : IsCutoff β) (hδ : 0 < δ) :
    Injective (negW_cst δ k n hβ hδ) := fun a a' h => by
  have := congrArg (negW_avg δ k n hβ) h
  rwa [negW_avg_cst, negW_avg_cst] at this

lemma negW_PP_ctr (hβ : IsCutoff β) (hδ : 0 < δ) (u : Fin n → NegW (k + 1) δ 0) :
    negW_PP δ (k + 1) n hβ (negW_ctr hβ hδ u) = negW_PP δ (k + 1) n hβ u -
      psiL k hβ hδ (trT k (negW_PP δ (k + 1) n hβ u)) := by
  rw [negW_ctr, map_sub, negW_PP_cst]; rfl

lemma negW_avg_ctr (hβ : IsCutoff β) (hδ : 0 < δ) (u : Fin n → NegW (k + 1) δ 0) :
    negW_avg δ k n hβ (negW_ctr hβ hδ u) = 0 := by
  rw [negW_ctr, map_sub, negW_avg_cst, sub_self]

/-- **The constants**: `negW_cst a` has the underlying function `a`. -/
theorem negW_fun_cst (hβ : IsCutoff β) (hδ : 0 < δ) (a : Fin n → ℝ) (j : Fin n) :
    negW_fun (negW_cst δ k n hβ hδ a j) =ᵐ[cyl] fun _ => a j := by
  have e : negW_cst δ k n hβ hδ a j = negW_E δ (k + 1) hβ (a j • negPsiH (k + 1) hβ hδ) := rfl
  rw [e]
  filter_upwards [negW_fun_E hβ (a j • negPsiH (k + 1) hβ hδ),
    Lp.coeFn_smul (a j) (valCLM (k + 1) zle (negPsiH (k + 1) hβ hδ)),
    val_negPsiH (m := k + 1) (hβ := hβ) (hδ := hδ)] with x h1 h2 h3
  rw [h1, map_smul, h2, Pi.smul_apply, h3, smul_eq_mul, ← negW_chi_eq, mul_left_comm,
    mul_comm (negPsi (-δ) β x.1), negW_psi_mul_chi, mul_one]

/-- **`[u]_0 = ∫_{S¹} u(0, t) dt`** for `u` a.e. equal to a smooth `t`-periodic `φ` of bounded
support. -/
theorem negW_avg_test (hβ : IsCutoff β) (u : Fin n → NegW (k + 1) δ 0) (j : Fin n)
    {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hu : negW_fun (u j) =ᵐ[cyl] φ) :
    negW_avg δ k n hβ u j = ∫ t in Ioc (0 : ℝ) 1, φ (0, t) := by
  have hT : IsTest fun x => negPsi δ β x.1 * φ x := hφ.mul_s (contDiff_negPsi hβ)
  have hP : negW_P δ (k + 1) hβ (u j) = toH (k + 1) zle hT := by
    apply valCLM_injective
    apply Lp.ext
    filter_upwards [negW_P_val_ae hβ (u j), hu, val_toH (m := k + 1) (hδ := zle) hT]
      with x h1 h2 h3
    change (negW_mP hβ δ 0 (((u j : NegW (k + 1) δ 0) : negW_Amb (k + 1)) (idx0 (k + 1))) :
      ℝ × ℝ → ℝ) x = _
    rw [h1, h2]; exact h3.symm
  change trH (Nat.le_add_left 1 k) 0 (negW_P δ (k + 1) hβ (u j)) = _
  rw [hP, trH_toH]
  simp [negPsi_zero]

/-- **`∂̄₀ u = ∂_s u + J ∂_t u`** on the weak derivatives. -/
theorem negW_fun_dbar (hβ : IsCutoff β) (hδ : 0 ≤ δ) (u : Fin n → NegW (k + 1) δ 0)
    (j : Fin n) :
    negW_fun (negW_dbar δ k J hβ hδ u j) =ᵐ[cyl] fun x =>
      negW_D (u j) (idxS k) x + ∑ l, J j l * negW_D (u l) (idxT k) x := by
  set v := negW_PP δ (k + 1) n hβ u
  have hv : ∀ l, v l = negW_P δ (k + 1) hβ (u l) := fun l => rfl
  have e0 : negW_dbar δ k J hβ hδ u j = negW_E δ k hβ (Lop k J hβ hδ v j) := rfl
  have eL : valCLM k zle (Lop k J hβ hδ v j) = valCLM k zle (dsH k zle (v j)) +
      ∑ l, J j l • valCLM k zle (dtH k zle (v l)) +
      valCLM k zle (mulHL (negA δ β) (mult_negA hβ hδ k) (lowH k zle (v j))) := by
    rw [Lop_apply, crOpW, map_add, map_add, map_sum]
    simp only [map_smul]
  -- the derivatives of `v = ψ u`
  have hS : ∀ l, (valCLM k zle (dsH k zle (v l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      negPsi δ β x.1 * negW_D (u l) (idxS k) x +
        -(negA δ β x.1) * negPsi δ β x.1 * negW_fun (u l) x := fun l => by
    filter_upwards [coeFn_dsH (v l), negW_dv_P hβ (u l) (idxS k)] with x h1 h2
    change (H.val (dsH k zle (v l)) : ℝ × ℝ → ℝ) x = _
    rw [h1, hv, h2]
    simp only [idxS, leib, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero,
      iteratedDeriv_one, deriv_negPsi hβ, Nat.sub_zero, Nat.sub_self]
    rw [negW_G_of _ (by omega), negW_G_zero]
  have hT : ∀ l, (valCLM k zle (dtH k zle (v l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      negPsi δ β x.1 * negW_D (u l) (idxT k) x := fun l => by
    filter_upwards [coeFn_dtH (v l), negW_dv_P hβ (u l) (idxT k)] with x h1 h2
    change (H.val (dtH k zle (v l)) : ℝ × ℝ → ℝ) x = _
    rw [h1, hv, h2]
    simp only [idxT, leib_zero]
    rw [negW_G_of _ (by omega)]
  have hA : (valCLM k zle (mulHL (negA δ β) (mult_negA hβ hδ k) (lowH k zle (v j))) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => negA δ β x.1 * (negPsi δ β x.1 * negW_fun (u j) x) := by
    filter_upwards [val_mulHL (negA δ β) (mult_negA hβ hδ k) (lowH k zle (v j)),
      negW_P_val_ae hβ (u j)] with x h1 h2
    rw [h1, val_lowH, hv]
    change negA δ β x.1 * (negW_mP hβ δ 0 (((u j : NegW (k + 1) δ 0) : negW_Amb (k + 1))
      (idx0 (k + 1))) : ℝ × ℝ → ℝ) x = _
    rw [h2]
  rw [e0]
  filter_upwards [negW_fun_E hβ (Lop k J hβ hδ v j),
    Lp.coeFn_add (valCLM k zle (dsH k zle (v j)) + ∑ l, J j l • valCLM k zle (dtH k zle (v l)))
      (valCLM k zle (mulHL (negA δ β) (mult_negA hβ hδ k) (lowH k zle (v j)))),
    Lp.coeFn_add (valCLM k zle (dsH k zle (v j))) (∑ l, J j l • valCLM k zle (dtH k zle (v l))),
    Lp.coeFn_fun_finsetSum Finset.univ (fun l => J j l • valCLM k zle (dtH k zle (v l))),
    ae_all_iff.2 fun l => Lp.coeFn_smul (J j l) (valCLM k zle (dtH k zle (v l))),
    ae_all_iff.2 hS, ae_all_iff.2 hT, hA] with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, eL, h2, Pi.add_apply, h3, Pi.add_apply, h4, h8, h6 j]
  simp only [h5, Pi.smul_apply, smul_eq_mul, h7]
  rw [← negW_chi_eq]
  have hψ := negW_psi_mul_chi δ β x.1
  have hs : ∑ l, J j l * (negPsi δ β x.1 * negW_D (u l) (idxT k) x) =
      negPsi δ β x.1 * ∑ l, J j l * negW_D (u l) (idxT k) x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [hs]
  linear_combination (negW_D (u j) (idxS k) x + ∑ l, J j l * negW_D (u l) (idxT k) x) * hψ

/-- Two-sided bounds survive conjugation by bounded inverse pairs. -/
lemma negW_real_bound {x y p q A1 A0 B1 B0 C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA1 : 0 ≤ A1) (hA0 : 0 ≤ A0) (hB1 : 0 ≤ B1) (hB0 : 0 ≤ B0) (hC : 0 < C)
    (h1 : x ≤ A1 * p) (h2 : p ≤ B1 * x) (h3 : y ≤ A0 * q) (h4 : q ≤ B0 * y)
    (h5 : p ≤ C * q) (h6 : q ≤ C * p) :
    1 / ((A1 + A0 + 1) * (B1 + B0 + 1) * C) * x ≤ y ∧
      y ≤ (A1 + A0 + 1) * (B1 + B0 + 1) * C * x := by
  have hK : A1 * B0 * C ≤ (A1 + A0 + 1) * (B1 + B0 + 1) * C := by
    gcongr <;> linarith
  have hK' : A0 * B1 * C ≤ (A1 + A0 + 1) * (B1 + B0 + 1) * C := by
    gcongr <;> linarith
  have hKpos : 0 < (A1 + A0 + 1) * (B1 + B0 + 1) * C := by positivity
  constructor
  · have : x ≤ A1 * B0 * C * y :=
      calc x ≤ A1 * p := h1
        _ ≤ A1 * (C * q) := mul_le_mul_of_nonneg_left h5 hA1
        _ ≤ A1 * (C * (B0 * y)) := by gcongr
        _ = A1 * B0 * C * y := by ring
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hKpos]
    nlinarith
  · calc y ≤ A0 * q := h3
      _ ≤ A0 * (C * p) := mul_le_mul_of_nonneg_left h6 hA0
      _ ≤ A0 * (C * (B1 * x)) := by gcongr
      _ = A0 * B1 * C * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK' hx

/-- The kernel of `∂̄₀` is the constants. -/
theorem negW_dbar_eq_zero_iff (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (u : Fin n → NegW (k + 1) δ 0) :
    negW_dbar δ k J hβ hδ.le u = 0 ↔ ∃ a : Fin n → ℝ, u = negW_cst δ k n hβ hδ a := by
  constructor
  · intro h
    have h' : Lop k J hβ hδ.le (negW_PP δ (k + 1) n hβ u) = 0 := by
      have := congrArg (negW_PP δ k n hβ) h
      rwa [negW_dbar, ContinuousLinearMap.comp_apply, negW_PP_EE, map_zero] at this
    refine ⟨trT k (negW_PP δ (k + 1) n hβ u), ?_⟩
    exact (negW_EE_PP hβ u).symm.trans
      (congrArg (negW_EE δ (k + 1) n hβ) ((Lop_eq_zero_iff_full hJ hβ hδ h2π k _).1 h'))
  · rintro ⟨a, rfl⟩
    rw [negW_dbar, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      negW_PP_cst, Lop_psiL, map_zero]

/-- **Memoir Proposition 4.16 on `ℝ × S¹`** (the weight `e^{-δ|s|}` centred at `0`), on the
spaces `H^{k,-δ}` themselves, for `0 < δ < 2π`, `J² = -1` and every `k`:
`∂̄₀ : (H^{k+1,-δ})ⁿ → (H^{k,-δ})ⁿ` is onto, its kernel is the constants and has dimension `n`,
and (4.9) holds: `(1/C) ‖u - [u]_0‖* ≤ ‖∂̄₀ (u - [u]_0)‖* ≤ C ‖u - [u]_0‖*`. -/
theorem memoir_proposition_4_16_negW (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (k : ℕ) :
    Surjective (negW_dbar (n := n) δ k J hβ hδ.le) ∧
    (∀ u, negW_dbar δ k J hβ hδ.le u = 0 ↔ ∃ a : Fin n → ℝ, u = negW_cst δ k n hβ hδ a) ∧
    Module.finrank ℝ (LinearMap.ker (negW_dbar δ k J hβ hδ.le :
      (Fin n → NegW (k + 1) δ 0) →ₗ[ℝ] (Fin n → NegW k δ 0))) = n ∧
    FiniteDimensional ℝ (LinearMap.ker (negW_dbar δ k J hβ hδ.le :
      (Fin n → NegW (k + 1) δ 0) →ₗ[ℝ] (Fin n → NegW k δ 0))) ∧
    ∃ C, 0 < C ∧ ∀ u : Fin n → NegW (k + 1) δ 0,
      negW_avg δ k n hβ (negW_ctr hβ hδ u) = 0 ∧
      1 / C * ‖negW_ctr hβ hδ u‖ ≤ ‖negW_dbar δ k J hβ hδ.le (negW_ctr hβ hδ u)‖ ∧
      ‖negW_dbar δ k J hβ hδ.le (negW_ctr hβ hδ u)‖ ≤ C * ‖negW_ctr hβ hδ u‖ := by
  have hker : LinearMap.ker (negW_dbar δ k J hβ hδ.le :
      (Fin n → NegW (k + 1) δ 0) →ₗ[ℝ] (Fin n → NegW k δ 0)) =
      LinearMap.range (negW_cst δ k n hβ hδ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → NegW (k + 1) δ 0)) := by
    ext u
    simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    rw [negW_dbar_eq_zero_iff hJ hβ hδ h2π]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  refine ⟨fun y => ?_, negW_dbar_eq_zero_iff hJ hβ hδ h2π, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Lop_surjective_full (n := n) hJ hβ hδ h2π k (negW_PP δ k n hβ y)
    refine ⟨negW_EE δ (k + 1) n hβ v, ?_⟩
    rw [negW_dbar, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, negW_PP_EE,
      hv, negW_EE_PP]
  · rw [hker, LinearMap.finrank_range_of_inj (by exact negW_cst_injective hβ hδ),
      Module.finrank_fin_fun]
  · rw [hker]; infer_instance
  · obtain ⟨-, -, C, hC, hCv⟩ := memoir_proposition_4_16_full (n := n) hJ hβ hδ h2π k
    set A1 := ‖negW_EE δ (k + 1) n hβ‖
    set A0 := ‖negW_EE δ k n hβ‖
    set B1 := ‖negW_PP δ (k + 1) n hβ‖
    set B0 := ‖negW_PP δ k n hβ‖
    refine ⟨(A1 + A0 + 1) * (B1 + B0 + 1) * C, by positivity, fun u => ?_⟩
    set w := negW_ctr hβ hδ u
    set wv := negW_PP δ (k + 1) n hβ w
    have hwv : wv = negW_PP δ (k + 1) n hβ u - psiL k hβ hδ (trT k (negW_PP δ (k + 1) n hβ u)) :=
      negW_PP_ctr hβ hδ u
    obtain ⟨-, h5, h6⟩ := hCv (negW_PP δ (k + 1) n hβ u)
    rw [← hwv] at h5 h6
    have hw : w = negW_EE δ (k + 1) n hβ wv := (negW_EE_PP hβ w).symm
    have hd : negW_dbar δ k J hβ hδ.le w = negW_EE δ k n hβ (Lop k J hβ hδ.le wv) := rfl
    have hL : Lop k J hβ hδ.le wv = negW_PP δ k n hβ (negW_dbar δ k J hβ hδ.le w) := by
      rw [hd, negW_PP_EE]
    refine ⟨negW_avg_ctr hβ hδ u, ?_⟩
    have h5' : ‖wv‖ ≤ C * ‖Lop k J hβ hδ.le wv‖ := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC] at h5; linarith
    refine negW_real_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) hC ?_ ?_ ?_ ?_ h5' h6
    · rw [hw]; exact (negW_EE δ (k + 1) n hβ).le_opNorm wv
    · exact (negW_PP δ (k + 1) n hβ).le_opNorm w
    · rw [hd]; exact (negW_EE δ k n hβ).le_opNorm _
    · rw [hL]; exact (negW_PP δ k n hβ).le_opNorm _

end Centre0

/-! ## 2. The weight centred at `c`: `Z_a^*` -/

section Centre

variable {δ : ℝ} {k n : ℕ} {β : ℝ → ℝ} {J : Fin n → Fin n → ℝ}

lemma negW_shift_congr {c c' r r' : ℝ} (h : r = r') (hc : c' = c + r) (hc' : c' = c + r') :
    negW_shift (k := k) (δ := δ) r hc = negW_shift r' hc' := by subst h; rfl

variable (δ k n) in
/-- `u ↦ u(s - c, t)` on `n`-tuples, `H^{k,-δ}_0 → H^{k,-δ}_c`. -/
def negW_shT (c : ℝ) : (Fin n → NegW k δ 0) →L[ℝ] (Fin n → NegW k δ c) :=
  ContinuousLinearMap.pi fun j =>
    (negW_shift c (by ring : c = 0 + c)).comp (ContinuousLinearMap.proj j)

variable (δ k n) in
/-- `u ↦ u(s + c, t)` on `n`-tuples, `H^{k,-δ}_c → H^{k,-δ}_0`. -/
def negW_shTi (c : ℝ) : (Fin n → NegW k δ c) →L[ℝ] (Fin n → NegW k δ 0) :=
  ContinuousLinearMap.pi fun j =>
    (negW_shift (-c) (by ring : (0 : ℝ) = c + -c)).comp (ContinuousLinearMap.proj j)

lemma negW_shTi_shT (c : ℝ) (u : Fin n → NegW k δ 0) :
    negW_shTi δ k n c (negW_shT δ k n c u) = u :=
  funext fun j => negW_shift_shift c (by ring : c = 0 + c) (by ring : (0 : ℝ) = c + -c) (u j)

lemma negW_shT_shTi (c : ℝ) (u : Fin n → NegW k δ c) :
    negW_shT δ k n c (negW_shTi δ k n c u) = u := funext fun j => by
  have := negW_shift_shift (-c) (by ring : (0 : ℝ) = c + -c) (by ring : c = 0 + - -c) (u j)
  rwa [negW_shift_congr (neg_neg c) (by ring : c = 0 + - -c) (by ring : c = 0 + c)] at this

lemma norm_negW_shT (c : ℝ) (u : Fin n → NegW k δ 0) : ‖negW_shT δ k n c u‖ = ‖u‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
  · change ‖negW_shift c (by ring : c = 0 + c) (u j)‖ ≤ _
    rw [norm_negW_shift]; exact norm_le_pi_norm u j
  · have := norm_le_pi_norm (negW_shT δ k n c u) j
    change ‖negW_shift c (by ring : c = 0 + c) (u j)‖ ≤ _ at this
    rwa [norm_negW_shift] at this

lemma norm_negW_shTi (c : ℝ) (u : Fin n → NegW k δ c) : ‖negW_shTi δ k n c u‖ = ‖u‖ := by
  conv_rhs => rw [← negW_shT_shTi c u]
  rw [norm_negW_shT]

variable (δ k J) in
/-- **`∂̄₀` on `(H^{k+1,-δ}_c)ⁿ`**, the weight `e^{-δ|s - c|}`: `∂_s + J ∂_t`
(`negW_fun_dbarC`). -/
def negW_dbarC (hβ : IsCutoff β) (hδ : 0 ≤ δ) (c : ℝ) :
    (Fin n → NegW (k + 1) δ c) →L[ℝ] (Fin n → NegW k δ c) :=
  (negW_shT δ k n c).comp ((negW_dbar δ k J hβ hδ).comp (negW_shTi δ (k + 1) n c))

variable (δ k n) in
/-- **`[u]_c = ∫_{S¹} u(c, t) dt`** (`negW_avgC_test`); for `c = R/2` this is `[u]_a`. -/
def negW_avgC (hβ : IsCutoff β) (c : ℝ) : (Fin n → NegW (k + 1) δ c) →L[ℝ] (Fin n → ℝ) :=
  (negW_avg δ k n hβ).comp (negW_shTi δ (k + 1) n c)

variable (δ k n) in
/-- The constant maps in `(H^{k+1,-δ}_c)ⁿ` (`negW_fun_cstC`). -/
def negW_cstC (hβ : IsCutoff β) (hδ : 0 < δ) (c : ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → NegW (k + 1) δ c) :=
  (negW_shT δ (k + 1) n c).comp (negW_cst δ k n hβ hδ)

/-- `u - [u]_c`; for `c = R/2` this is `u - [u]_a`. -/
def negW_ctrC (hβ : IsCutoff β) (hδ : 0 < δ) (c : ℝ) (u : Fin n → NegW (k + 1) δ c) :
    Fin n → NegW (k + 1) δ c :=
  u - negW_cstC δ k n hβ hδ c (negW_avgC δ k n hβ c u)

lemma negW_shTi_cstC (hβ : IsCutoff β) (hδ : 0 < δ) (c : ℝ) (a : Fin n → ℝ) :
    negW_shTi δ (k + 1) n c (negW_cstC δ k n hβ hδ c a) = negW_cst δ k n hβ hδ a :=
  negW_shTi_shT c _

lemma negW_avgC_cstC (hβ : IsCutoff β) (hδ : 0 < δ) (c : ℝ) (a : Fin n → ℝ) :
    negW_avgC δ k n hβ c (negW_cstC δ k n hβ hδ c a) = a := by
  rw [negW_avgC, ContinuousLinearMap.comp_apply, negW_shTi_cstC, negW_avg_cst]

lemma negW_shTi_ctrC (hβ : IsCutoff β) (hδ : 0 < δ) (c : ℝ) (u : Fin n → NegW (k + 1) δ c) :
    negW_shTi δ (k + 1) n c (negW_ctrC hβ hδ c u) = negW_ctr hβ hδ (negW_shTi δ (k + 1) n c u) := by
  rw [negW_ctrC, map_sub, negW_shTi_cstC]; rfl

lemma negW_avgC_ctrC (hβ : IsCutoff β) (hδ : 0 < δ) (c : ℝ) (u : Fin n → NegW (k + 1) δ c) :
    negW_avgC δ k n hβ c (negW_ctrC hβ hδ c u) = 0 := by
  rw [negW_ctrC, map_sub, negW_avgC_cstC, sub_self]

/-- **The constants** at centre `c`. -/
theorem negW_fun_cstC (hβ : IsCutoff β) (hδ : 0 < δ) (c : ℝ) (a : Fin n → ℝ) (j : Fin n) :
    negW_fun (negW_cstC δ k n hβ hδ c a j) =ᵐ[cyl] fun _ => a j := by
  have h := (measurePreserving_shT c 0).quasiMeasurePreserving.ae_eq_comp
    (negW_fun_cst (k := k) hβ hδ a j)
  filter_upwards [negW_fun_shift c (by ring : c = 0 + c) (negW_cst δ k n hβ hδ a j), h]
    with x h1 h2
  change negW_fun (negW_shift c (by ring : c = 0 + c) (negW_cst δ k n hβ hδ a j)) x = _
  rw [h1]; exact h2

/-- **`[u]_c = ∫_{S¹} u(c, t) dt`** for `u` a.e. equal to a smooth `t`-periodic `φ` of bounded
support. -/
theorem negW_avgC_test (hβ : IsCutoff β) (c : ℝ) (u : Fin n → NegW (k + 1) δ c) (j : Fin n)
    {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hu : negW_fun (u j) =ᵐ[cyl] φ) :
    negW_avgC δ k n hβ c u j = ∫ t in Ioc (0 : ℝ) 1, φ (c, t) := by
  have hT : IsTest fun x => φ (x + (c, 0)) := hφ.add_const (c, 0)
  have h := (measurePreserving_shT (-c) 0).quasiMeasurePreserving.ae_eq_comp hu
  have hv : negW_fun (negW_shTi δ (k + 1) n c u j) =ᵐ[cyl] fun x => φ (x + (c, 0)) := by
    filter_upwards [negW_fun_shift (-c) (by ring : (0 : ℝ) = c + -c) (u j), h] with x h1 h2
    change negW_fun (negW_shift (-c) (by ring : (0 : ℝ) = c + -c) (u j)) x = _
    rw [h1]
    simp only [Function.comp] at h2
    rw [h2, hφ.eq_shT_sub, neg_neg, neg_zero]
  rw [negW_avgC, ContinuousLinearMap.comp_apply, negW_avg_test hβ _ j hT hv]
  simp

/-- **`∂̄₀ u = ∂_s u + J ∂_t u`** at centre `c`. -/
theorem negW_fun_dbarC (hβ : IsCutoff β) (hδ : 0 ≤ δ) (c : ℝ) (u : Fin n → NegW (k + 1) δ c)
    (j : Fin n) :
    negW_fun (negW_dbarC δ k J hβ hδ c u j) =ᵐ[cyl] fun x =>
      negW_D (u j) (idxS k) x + ∑ l, J j l * negW_D (u l) (idxT k) x := by
  set u0 := negW_shTi δ (k + 1) n c u
  have hq := (measurePreserving_shT c 0).quasiMeasurePreserving
  have h2 := hq.ae_eq_comp (negW_fun_dbar (J := J) hβ hδ u0 j)
  have h3 : ∀ (l : Fin n) (p : CylinderSobolev.idx (k + 1)),
      (fun x => negW_D (u0 l) p (Neck.shT c 0 x)) =ᵐ[cyl]
        fun x => negW_D (u l) p (Neck.shT (-c) 0 (Neck.shT c 0 x)) := fun l p =>
    hq.ae_eq_comp (negW_D_shift (-c) (by ring : (0 : ℝ) = c + -c) (u l) p)
  filter_upwards [negW_fun_shift c (by ring : c = 0 + c) (negW_dbar δ k J hβ hδ u0 j), h2,
    ae_all_iff.2 fun l => h3 l (idxT k), h3 j (idxS k), ae_snd_mem] with x h1 h2 h4 h5 h6
  have hx : Neck.shT (-c) 0 (Neck.shT c 0 x) = x := by
    have := shT_shT (R := c) (ϑ := 0) h6; rwa [neg_zero] at this
  change negW_fun (negW_shift c (by ring : c = 0 + c) (negW_dbar δ k J hβ hδ u0 j)) x = _
  rw [h1]
  simp only [Function.comp] at h2
  rw [h2, h5, hx]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h4 l, hx]

theorem negW_dbarC_eq_zero_iff (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (c : ℝ) (u : Fin n → NegW (k + 1) δ c) :
    negW_dbarC δ k J hβ hδ.le c u = 0 ↔ ∃ a : Fin n → ℝ, u = negW_cstC δ k n hβ hδ c a := by
  constructor
  · intro h
    have h' : negW_dbar δ k J hβ hδ.le (negW_shTi δ (k + 1) n c u) = 0 := by
      have := congrArg (negW_shTi δ k n c) h
      rwa [negW_dbarC, ContinuousLinearMap.comp_apply, negW_shTi_shT, map_zero] at this
    obtain ⟨a, ha⟩ := (negW_dbar_eq_zero_iff hJ hβ hδ h2π _).1 h'
    refine ⟨a, ?_⟩
    rw [← negW_shT_shTi c u, ha]; rfl
  · rintro ⟨a, rfl⟩
    rw [negW_dbarC, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      negW_shTi_cstC, (negW_dbar_eq_zero_iff hJ hβ hδ h2π _).2 ⟨a, rfl⟩, map_zero]

/-- **Memoir Proposition 4.16 for the weight centred at any `c`**, with one constant in (4.9)
for all `c`. -/
theorem negW_prop_4_16_centre (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (k : ℕ) :
    (∀ c, Surjective (negW_dbarC (n := n) δ k J hβ hδ.le c)) ∧
    (∀ c u, negW_dbarC δ k J hβ hδ.le c u = 0 ↔
      ∃ a : Fin n → ℝ, u = negW_cstC δ k n hβ hδ c a) ∧
    (∀ c, Module.finrank ℝ (LinearMap.ker (negW_dbarC δ k J hβ hδ.le c :
      (Fin n → NegW (k + 1) δ c) →ₗ[ℝ] (Fin n → NegW k δ c))) = n) ∧
    (∀ c, FiniteDimensional ℝ (LinearMap.ker (negW_dbarC δ k J hβ hδ.le c :
      (Fin n → NegW (k + 1) δ c) →ₗ[ℝ] (Fin n → NegW k δ c)))) ∧
    ∃ C, 0 < C ∧ ∀ (c : ℝ) (u : Fin n → NegW (k + 1) δ c),
      negW_avgC δ k n hβ c (negW_ctrC hβ hδ c u) = 0 ∧
      1 / C * ‖negW_ctrC hβ hδ c u‖ ≤ ‖negW_dbarC δ k J hβ hδ.le c (negW_ctrC hβ hδ c u)‖ ∧
      ‖negW_dbarC δ k J hβ hδ.le c (negW_ctrC hβ hδ c u)‖ ≤ C * ‖negW_ctrC hβ hδ c u‖ := by
  obtain ⟨hsurj, -, -, -, C, hC, hCv⟩ :=
    memoir_proposition_4_16_negW (n := n) hJ hβ hδ h2π k
  have hker : ∀ c, LinearMap.ker (negW_dbarC δ k J hβ hδ.le c :
      (Fin n → NegW (k + 1) δ c) →ₗ[ℝ] (Fin n → NegW k δ c)) =
      LinearMap.range (negW_cstC δ k n hβ hδ c :
        (Fin n → ℝ) →ₗ[ℝ] (Fin n → NegW (k + 1) δ c)) := fun c => by
    ext u
    simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    rw [negW_dbarC_eq_zero_iff hJ hβ hδ h2π]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  have hinj : ∀ c, Injective (negW_cstC δ k n hβ hδ c) := fun c a a' h => by
    have := congrArg (negW_avgC δ k n hβ c) h
    rwa [negW_avgC_cstC, negW_avgC_cstC] at this
  refine ⟨fun c y => ?_, negW_dbarC_eq_zero_iff hJ hβ hδ h2π, fun c => ?_, fun c => ?_,
    C, hC, fun c u => ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (negW_shTi δ k n c y)
    refine ⟨negW_shT δ (k + 1) n c x, ?_⟩
    rw [negW_dbarC, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      negW_shTi_shT, hx, negW_shT_shTi]
  · rw [hker, LinearMap.finrank_range_of_inj (by exact hinj c), Module.finrank_fin_fun]
  · rw [hker]; infer_instance
  · obtain ⟨-, h1, h2⟩ := hCv (negW_shTi δ (k + 1) n c u)
    have e1 : ‖negW_ctrC hβ hδ c u‖ = ‖negW_ctr hβ hδ (negW_shTi δ (k + 1) n c u)‖ := by
      rw [← negW_shTi_ctrC, norm_negW_shTi]
    have e2 : ‖negW_dbarC δ k J hβ hδ.le c (negW_ctrC hβ hδ c u)‖ =
        ‖negW_dbar δ k J hβ hδ.le (negW_ctr hβ hδ (negW_shTi δ (k + 1) n c u))‖ := by
      rw [negW_dbarC, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        norm_negW_shT, negW_shTi_ctrC]
    exact ⟨negW_avgC_ctrC hβ hδ c u, by rw [e1, e2]; exact h1, by rw [e1, e2]; exact h2⟩

/-- **Memoir Proposition 4.16, p. 110, on `Z_a^*`.** `Z_a^*` is `ℝ × S¹` with the weight
`e^{-δ|s - R/2|}`, `R = φ(|a|)` the gluing length of `a` (`glLength`, exponential gluing profile),
and `[u]_a = ∫_{S¹} u(R/2, t) dt`. For `0 < δ < 2π`, `J² = -1` and every `k`,
`∂̄₀ : (H^{k+1,-δ}(Z_a^*))ⁿ → (H^{k,-δ}(Z_a^*))ⁿ` is onto, its kernel is the constants, of
dimension `n`, and (4.9) holds with a constant `C` that is the same for every `a`; the operator is
`∂_s u + J ∂_t u` on the weak derivatives, and the constants are the constant maps. (The Memoir
takes `0 < |a| < 1/2`; the statement holds for every `a : ℂ`.) -/
theorem memoir_proposition_4_16_Za (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (k : ℕ) :
    (∀ a : ℂ, Surjective (negW_dbarC (n := n) δ k J hβ hδ.le (glLength a / 2))) ∧
    (∀ (a : ℂ) u, negW_dbarC δ k J hβ hδ.le (glLength a / 2) u = 0 ↔
      ∃ c : Fin n → ℝ, u = negW_cstC δ k n hβ hδ (glLength a / 2) c) ∧
    (∀ a : ℂ, Module.finrank ℝ (LinearMap.ker (negW_dbarC δ k J hβ hδ.le (glLength a / 2) :
      (Fin n → NegW (k + 1) δ (glLength a / 2)) →ₗ[ℝ] (Fin n → NegW k δ (glLength a / 2)))) = n) ∧
    (∀ a : ℂ, FiniteDimensional ℝ (LinearMap.ker (negW_dbarC δ k J hβ hδ.le (glLength a / 2) :
      (Fin n → NegW (k + 1) δ (glLength a / 2)) →ₗ[ℝ] (Fin n → NegW k δ (glLength a / 2))))) ∧
    (∀ (a : ℂ) (u : Fin n → NegW (k + 1) δ (glLength a / 2)) (j : Fin n),
      negW_fun (negW_dbarC δ k J hβ hδ.le (glLength a / 2) u j) =ᵐ[cyl] fun x =>
        negW_D (u j) (idxS k) x + ∑ l, J j l * negW_D (u l) (idxT k) x) ∧
    (∀ (a : ℂ) (c : Fin n → ℝ) (j : Fin n),
      negW_fun (negW_cstC δ k n hβ hδ (glLength a / 2) c j) =ᵐ[cyl] fun _ => c j) ∧
    ∃ C, 0 < C ∧ ∀ (a : ℂ) (u : Fin n → NegW (k + 1) δ (glLength a / 2)),
      negW_avgC δ k n hβ (glLength a / 2) (negW_ctrC hβ hδ (glLength a / 2) u) = 0 ∧
      1 / C * ‖negW_ctrC hβ hδ (glLength a / 2) u‖ ≤
        ‖negW_dbarC δ k J hβ hδ.le (glLength a / 2) (negW_ctrC hβ hδ (glLength a / 2) u)‖ ∧
      ‖negW_dbarC δ k J hβ hδ.le (glLength a / 2) (negW_ctrC hβ hδ (glLength a / 2) u)‖ ≤
        C * ‖negW_ctrC hβ hδ (glLength a / 2) u‖ := by
  obtain ⟨h1, h2, h3, h4, C, hC, h5⟩ := negW_prop_4_16_centre (n := n) hJ hβ hδ h2π k
  exact ⟨fun a => h1 _, fun a => h2 _, fun a => h3 _, fun a => h4 _,
    fun a u j => negW_fun_dbarC hβ hδ.le _ u j, fun a c j => negW_fun_cstC hβ hδ _ c j,
    C, hC, fun a => h5 _⟩

/-- **Memoir (4.9), p. 110.** For weights `0 < δ_m < 2π` and every level `m` there is `C_m > 0`
such that for every gluing parameter `a` and every `u ∈ H^{3+m,-δ_m}(Z_a^*, ℝⁿ)`,
`(1/C_m) ‖u - [u]_a‖*_{m+3,-δ_m} ≤ ‖∂̄₀ (u - [u]_a)‖*_{m+2,-δ_m} ≤ C_m ‖u - [u]_a‖*_{m+3,-δ_m}`.
The norm of an `n`-tuple is the largest norm of its entries; `memoir_equation_4_9_euclid` has the
Euclidean one. -/
theorem memoir_equation_4_9 (hJ : IsCxMat J) (hβ : IsCutoff β) (δ : ℕ → ℝ)
    (hδ : ∀ m, 0 < δ m) (h2π : ∀ m, δ m < 2 * π) (m : ℕ) :
    ∃ C, 0 < C ∧ ∀ (a : ℂ) (u : Fin n → NegW (m + 3) (δ m) (glLength a / 2)),
      1 / C * ‖negW_ctrC hβ (hδ m) (glLength a / 2) u‖ ≤
        ‖negW_dbarC (δ m) (m + 2) J hβ (hδ m).le (glLength a / 2)
          (negW_ctrC hβ (hδ m) (glLength a / 2) u)‖ ∧
      ‖negW_dbarC (δ m) (m + 2) J hβ (hδ m).le (glLength a / 2)
          (negW_ctrC hβ (hδ m) (glLength a / 2) u)‖ ≤
        C * ‖negW_ctrC hβ (hδ m) (glLength a / 2) u‖ := by
  obtain ⟨-, -, -, -, -, -, C, hC, h⟩ :=
    memoir_proposition_4_16_Za (n := n) hJ hβ (hδ m) (h2π m) (m + 2)
  exact ⟨C, hC, fun a u => ⟨(h a u).2.1, (h a u).2.2⟩⟩

/-- The Euclidean norm `(∑_j ‖u_j‖²)^{1/2}` of an `n`-tuple, the Memoir's norm of an
`ℝⁿ`-valued map. -/
def negW_l2 {E : Type*} [NormedAddCommGroup E] (u : Fin n → E) : ℝ :=
  Real.sqrt (∑ j, ‖u j‖ ^ 2)

lemma negW_norm_le_l2 {E : Type*} [NormedAddCommGroup E] (u : Fin n → E) :
    ‖u‖ ≤ negW_l2 u := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun l => ‖u l‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ j)

lemma negW_l2_le {E : Type*} [NormedAddCommGroup E] (u : Fin n → E) :
    negW_l2 u ≤ Real.sqrt n * ‖u‖ := by
  rw [negW_l2, ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j, ‖u j‖ ^ 2 ≤ ∑ _j : Fin n, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u j) 2
    _ = n * ‖u‖ ^ 2 := by simp

/-- **Memoir (4.9) with the Euclidean norm** `(∑_j ‖u_j‖*²)^{1/2}` on `ℝⁿ`-valued maps, which is
the Memoir's `(∑_{|α|} ∫ |D^α u|² e^{-2δ_m|s - R/2|})^{1/2}`. -/
theorem memoir_equation_4_9_euclid (hJ : IsCxMat J) (hβ : IsCutoff β) (δ : ℕ → ℝ)
    (hδ : ∀ m, 0 < δ m) (h2π : ∀ m, δ m < 2 * π) (m : ℕ) :
    ∃ C, 0 < C ∧ ∀ (a : ℂ) (u : Fin n → NegW (m + 3) (δ m) (glLength a / 2)),
      1 / C * negW_l2 (negW_ctrC hβ (hδ m) (glLength a / 2) u) ≤
        negW_l2 (negW_dbarC (δ m) (m + 2) J hβ (hδ m).le (glLength a / 2)
          (negW_ctrC hβ (hδ m) (glLength a / 2) u)) ∧
      negW_l2 (negW_dbarC (δ m) (m + 2) J hβ (hδ m).le (glLength a / 2)
          (negW_ctrC hβ (hδ m) (glLength a / 2) u)) ≤
        C * negW_l2 (negW_ctrC hβ (hδ m) (glLength a / 2) u) := by
  obtain ⟨C, hC, h⟩ := memoir_equation_4_9 (n := n) hJ hβ δ hδ h2π m
  have hn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  refine ⟨(Real.sqrt n + 1) * C, by positivity, fun a u => ?_⟩
  set w := negW_ctrC hβ (hδ m) (glLength a / 2) u
  set y := negW_dbarC (δ m) (m + 2) J hβ (hδ m).le (glLength a / 2) w
  obtain ⟨h1, h2⟩ := h a u
  have h1' : ‖w‖ ≤ C * ‖y‖ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC] at h1; linarith
  have a1 := negW_norm_le_l2 w
  have a2 := negW_l2_le w
  have a3 := negW_norm_le_l2 y
  have a4 := negW_l2_le y
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
  have b1 : 0 ≤ negW_l2 w := Real.sqrt_nonneg _
  have b2 : 0 ≤ negW_l2 y := Real.sqrt_nonneg _
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    calc negW_l2 w ≤ Real.sqrt n * ‖w‖ := a2
      _ ≤ Real.sqrt n * (C * ‖y‖) := mul_le_mul_of_nonneg_left h1' hn
      _ ≤ Real.sqrt n * (C * negW_l2 y) := by gcongr
      _ ≤ negW_l2 y * ((Real.sqrt n + 1) * C) := by nlinarith [mul_nonneg b2 hC.le]
  · calc negW_l2 y ≤ Real.sqrt n * ‖y‖ := a4
      _ ≤ Real.sqrt n * (C * ‖w‖) := mul_le_mul_of_nonneg_left h2 hn
      _ ≤ Real.sqrt n * (C * negW_l2 w) := by gcongr
      _ ≤ (Real.sqrt n + 1) * C * negW_l2 w := by nlinarith [mul_nonneg b1 hC.le]

/-- **Witnesses for the hypotheses**: `J = Jstd` on `ℝ²`, `β = stdCutoff`, the strictly increasing
weights `δ_m = 2π - 1/(m+1)` in `(0, 2π)`, a gluing parameter `a = 1/4` with `0 < |a| < 1/2`,
and the spaces are not zero: the constant `1` is a nonzero element of `(H^{k+1,-δ}(Z_a^*))²`. -/
theorem memoir_proposition_4_16_Za_hyps :
    IsCxMat Jstd ∧ IsCutoff stdCutoff ∧
    (∃ δ : ℕ → ℝ, StrictMono δ ∧ ∀ m, 0 < δ m ∧ δ m < 2 * π) ∧
    (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < 1 / 2) ∧
    ∀ (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (a : ℂ),
      negW_cstC δ k 2 isCutoff_stdCutoff hδ (glLength a / 2) (fun _ => 1) ≠ 0 := by
  refine ⟨isCxMat_Jstd, isCutoff_stdCutoff, ⟨fun m => 2 * π - 1 / ((m : ℝ) + 1), ?_, ?_⟩,
    ⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩
  · intro m m' h
    have h' : (m : ℝ) + 1 < (m' : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right h 1
    have := one_div_lt_one_div_of_lt (by positivity) h'
    simp only; linarith
  · intro m
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : 0 < 1 / ((m : ℝ) + 1) := by positivity
    constructor <;> linarith [Real.pi_gt_three]
  · intro k δ hδ a h
    have := congrArg (negW_avgC δ k 2 isCutoff_stdCutoff (glLength a / 2)) h
    rw [negW_avgC_cstC, map_zero] at this
    have := congrFun this 0
    simp at this

end Centre

end GWMemoir.NegWeight
