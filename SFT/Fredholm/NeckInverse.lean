import SFT.Fredholm.EndDecay

/-!
# The inverse on long necks, uniform in the length, the twist and the asymptotic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 11.3 (stated there without proof), near a building
which breaks along a periodic orbit; the analogue for `S = 0` is HWZ, *Applications of Polyfold Theory I*, §4.3,
Propositions 4.13–4.16.  `A = -J ∂_t - S(t)`, `D = ∂_s - A`.

Gluing of length `R` replaces the maps on the two half-cylinders by a map `q` on the neck, for which the weight is, up to the factor
`e^{δR/2}`, `e^{-δ|s - c|}` with `c = R/2`, and a map `w + (1 - 2β) κ` on the infinite cylinder `C_a`, `w` with the weight
`e^{δ|s|}` in the coordinate centred at `c`; the asymptotic constant `κ ∈ ker A` is the average of `q` over the middle loop.
These are the norms of `GWMemoir.GluingUniformEst`, where the factor `e^{δR/2}` is common to both parts.

* `NeckPert n ρ`: the coefficients `N = N^t ∂_t + N⁰` on the neck and on `C_a`; `NeckPert.Small k ε`.
* **`neckOp c P (q, w) = ((D + N) q, (D + N')(w + (1 - 2β) κ))`**, `κ = midAvg c q`.
* **`neck_inverse`**: there are `ε > 0` and `C`, independent of `c`, such that `neckOp c P` is invertible with inverse of
  norm `≤ C` for all `c` and all coefficients which are `ε`-small in `C^k`.
* **`neck_inverse_family`**: for a family of necks with coefficients which decay from the ends, cut off far from the ends.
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

/-! ### Small perturbations of an isomorphism -/

/-- `E₀ + B` is invertible if `‖E₀⁻¹‖ ‖B‖ ≤ 1/2`, and the inverse has norm `≤ 2 ‖E₀⁻¹‖`. -/
theorem exists_inverse_of_small {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (E₀ : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (h : ‖(E₀.symm : Y →L[ℝ] X)‖ * ‖B‖ ≤ 1 / 2) : ∃ G : Y →L[ℝ] X, ‖G‖ ≤ 2 * ‖(E₀.symm : Y →L[ℝ] X)‖ ∧
      (∀ x, G (E₀ x + B x) = x) ∧ ∀ y, E₀ (G y) + B (G y) = y := by
  set K : X →L[ℝ] X := -((E₀.symm : Y →L[ℝ] X).comp B) with hK
  have hKn : ‖K‖ ≤ 1 / 2 := by
    rw [hK, norm_neg]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans h
  have hK1 : ‖K‖ < 1 := by linarith
  set U := Units.oneSub K hK1
  have e1 : ∀ x, (U : X →L[ℝ] X) x = x + E₀.symm (B x) := fun x => by
    rw [Units.val_oneSub, hK]
    simp only [sub_neg_eq_add, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply]; rfl
  have u1 : ∀ x, (↑U⁻¹ : X →L[ℝ] X) ((U : X →L[ℝ] X) x) = x := fun x => by
    rw [← mul_apply_eq_comp, Units.inv_mul]; rfl
  have u2 : ∀ x, (U : X →L[ℝ] X) ((↑U⁻¹ : X →L[ℝ] X) x) = x := fun x => by
    rw [← mul_apply_eq_comp, Units.mul_inv]; rfl
  have r : ∀ y, E₀ ((↑U⁻¹ : X →L[ℝ] X) (E₀.symm y)) + B ((↑U⁻¹ : X →L[ℝ] X) (E₀.symm y)) = y := fun y => by
    have h1 := congrArg E₀ ((e1 _).symm.trans (u2 (E₀.symm y)))
    rwa [map_add, E₀.apply_symm_apply, E₀.apply_symm_apply] at h1
  refine ⟨(↑U⁻¹ : X →L[ℝ] X).comp (E₀.symm : Y →L[ℝ] X), ?_, fun x => ?_, r⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    set x := ((↑U⁻¹ : X →L[ℝ] X).comp (E₀.symm : Y →L[ℝ] X)) y
    have h2 : x = E₀.symm y - E₀.symm (B x) := by
      rw [← map_sub, E₀.eq_symm_apply]
      exact eq_sub_of_add_eq (r y)
    have h3 : ‖x‖ ≤ ‖(E₀.symm : Y →L[ℝ] X)‖ * ‖y‖ + 1 / 2 * ‖x‖ := by
      calc ‖x‖ = ‖E₀.symm y - E₀.symm (B x)‖ := by rw [← h2]
        _ ≤ ‖(E₀.symm : Y →L[ℝ] X) y‖ + ‖(E₀.symm : Y →L[ℝ] X) (B x)‖ := norm_sub_le _ _
        _ ≤ ‖(E₀.symm : Y →L[ℝ] X)‖ * ‖y‖ + ‖(E₀.symm : Y →L[ℝ] X)‖ * (‖B‖ * ‖x‖) :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (B.le_opNorm x) (norm_nonneg _)))
        _ ≤ _ := by
          rw [← mul_assoc]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    linarith
  · change (↑U⁻¹ : X →L[ℝ] X) (E₀.symm (E₀ x + B x)) = x
    rw [map_add, E₀.symm_apply_apply, ← e1, u1]

/-! ### The coefficients -/

/-- **The coefficients on a neck**: `N = N^t ∂_t + N⁰` for the maps on the neck, in the coordinate `s ∈ [0, R]` (extended to
`ℝ × S¹`), and `N' = M^t ∂_t + M⁰` for the maps on `C_a`, in the coordinate centred at `R/2`; `N'` decays like `e^{-ρ|s|}`. -/
structure NeckPert (n : ℕ) (ρ : ℝ) where
  /-- The coefficient of `∂_t` on the neck. -/
  Nt : Fin n → Fin n → ℝ × ℝ → ℝ
  /-- The term of order zero on the neck. -/
  N0 : Fin n → Fin n → ℝ × ℝ → ℝ
  /-- The coefficient of `∂_t` on `C_a`. -/
  Mt : Fin n → Fin n → ℝ × ℝ → ℝ
  /-- The term of order zero on `C_a`. -/
  M0 : Fin n → Fin n → ℝ × ℝ → ℝ
  isCoef_Nt : IsCoefMat Nt
  isCoef_N0 : IsCoefMat N0
  decay_Mt : ∀ i j, IsEndDecaying ρ (Mt i j)
  decay_M0 : ∀ i j, IsEndDecaying ρ (M0 i j)

/-- The coefficients are `ε`-small in `C^k`, with the weight `e^{ρ|s|}` on `C_a`. -/
structure NeckPert.Small {n : ℕ} {ρ : ℝ} (P : NeckPert n ρ) (k : ℕ) (ε : ℝ) : Prop where
  Nt : ∀ i j, CkLe k ε (P.Nt i j)
  N0 : ∀ i j, CkLe k ε (P.N0 i j)
  Mt : ∀ i j, ExpLe k ε ρ (P.Mt i j)
  M0 : ∀ i j, ExpLe k ε ρ (P.M0 i j)

theorem isEndDecaying_zero (ρ : ℝ) : IsEndDecaying ρ fun _ => 0 :=
  ⟨(IsCoef.const 0).smPer, fun a b => ⟨0, fun x => by
    have e : pD a b (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
      change Ds^[a] (Dt^[b] _) = _
      rw [iterate_zero_fun Dt Dt_zero_fun, iterate_zero_fun Ds Ds_zero_fun]
    rw [e]; simp⟩⟩

/-- The model without perturbation. -/
instance (n : ℕ) (ρ : ℝ) : Zero (NeckPert n ρ) :=
  ⟨⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ => IsCoef.const 0, fun _ _ => IsCoef.const 0,
    fun _ _ => isEndDecaying_zero ρ, fun _ _ => isEndDecaying_zero ρ⟩⟩

/-- Translation of a coefficient. -/
def shC (c : ℝ) (N : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := N (x + (c, 0))

theorem IsCoef.shC {N : ℝ × ℝ → ℝ} (h : IsCoef N) (c : ℝ) : IsCoef (shC c N) :=
  ⟨⟨h.smPer.1.comp (contDiff_id.add contDiff_const), fun s t => by
    have := h.smPer.2 (s + c) t
    simpa only [Fredholm.shC, Prod.mk_add_mk, add_zero] using this⟩, fun a b => by
    obtain ⟨C, hC⟩ := h.bdd a b
    exact ⟨C, fun x => by rw [show SFT.Fredholm.shC c N = fun y => N (y + (c, 0)) from rfl, Neck.pD_add]; exact hC _⟩⟩

theorem CkLe.shC {N : ℝ × ℝ → ℝ} {k : ℕ} {M : ℝ} (h : CkLe k M N) (c : ℝ) : CkLe k M (shC c N) := fun a b hab x => by
  rw [show SFT.Fredholm.shC c N = fun y => N (y + (c, 0)) from rfl, Neck.pD_add]; exact h a b hab _

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}
variable {k : ℕ} {δ ρ : ℝ} {β : ℝ → ℝ}

/-! ### The perturbation on the neck -/

variable (k δ) in
/-- `N^t ∂_t + N⁰ : H^{k+1,-δ}_c → H^{k,-δ}_c`. -/
def negP (hβ : IsCutoff β) (c : ℝ) {Nt N0 : Fin n → Fin n → ℝ × ℝ → ℝ} (ht : IsCoefMat Nt) (h0 : IsCoefMat N0) :
    (Fin n → NegW (k + 1) δ c) →L[ℝ] (Fin n → NegW k δ c) :=
  (negW_shT δ k n c).comp (((negW_EE δ k n hβ).comp ((pOp zle k (fun i j => shC c (Nt i j)) (fun i j => shC c (N0 i j))
    (fun i j => (ht i j).shC c) (fun i j => (h0 i j).shC c)).comp (negW_PP δ (k + 1) n hβ))).comp
    (negW_shTi δ (k + 1) n c))

/-- **The function of `negP u`** is `N^t ∂_t u + N⁰ u`. -/
theorem negW_fun_negP (hβ : IsCutoff β) (c : ℝ) {Nt N0 : Fin n → Fin n → ℝ × ℝ → ℝ} (ht : IsCoefMat Nt)
    (h0 : IsCoefMat N0) (u : Fin n → NegW (k + 1) δ c) (i : Fin n) : negW_fun (negP k δ hβ c ht h0 u i) =ᵐ[cyl]
      fun x => ∑ j, (Nt i j x * negW_D (u j) (idxT k) x + N0 i j x * negW_fun (u j) x) := by
  set u0 := negW_shTi δ (k + 1) n c u
  set v := negW_PP δ (k + 1) n hβ u0
  have ht' := fun i j => (ht i j).shC c
  have h0' := fun i j => (h0 i j).shC c
  set f := pOp zle k (fun i j => shC c (Nt i j)) (fun i j => shC c (N0 i j)) ht' h0' v i with hf
  have hT : ∀ l, (valCLM k zle (dtH k zle (v l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      negPsi δ β x.1 * negW_D (u0 l) (idxT k) x := fun l => by
    filter_upwards [coeFn_dtH (v l), negW_dv_P hβ (u0 l) (idxT k)] with x h1 h2
    change (H.val (dtH k zle (v l)) : ℝ × ℝ → ℝ) x = _
    rw [h1, show v l = negW_P δ (k + 1) hβ (u0 l) from rfl, h2]
    simp only [idxT, leib_zero]
    rw [negW_G_of _ (by omega)]
  have hL : ∀ l, (valCLM k zle (lowH k zle (v l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      negPsi δ β x.1 * negW_fun (u0 l) x := fun l => by
    rw [val_lowH]; exact val_negW_P hβ (u0 l)
  have hv : (valCLM k zle f : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => negPsi δ β x.1 *
      ∑ j, (shC c (Nt i j) x * negW_D (u0 j) (idxT k) x + shC c (N0 i j) x * negW_fun (u0 j) x) := by
    rw [hf, pOp_apply, map_sum]
    have e2 := coeFn_sumLp Finset.univ fun j => valCLM k zle
      (mulF k zle (shC c (Nt i j)) (ht' i j) (dtH k zle (v j)) + mulF k zle (shC c (N0 i j)) (h0' i j) (lowH k zle (v j)))
    filter_upwards [e2, ae_all_iff.2 fun j => val_mulF (ht' i j) (dtH k zle (v j)),
      ae_all_iff.2 fun j => val_mulF (h0' i j) (lowH k zle (v j)), ae_all_iff.2 hT, ae_all_iff.2 hL,
      ae_all_iff.2 fun j => Lp.coeFn_add (valCLM k zle (mulF k zle (shC c (Nt i j)) (ht' i j) (dtH k zle (v j))))
        (valCLM k zle (mulF k zle (shC c (N0 i j)) (h0' i j) (lowH k zle (v j))))] with x a1 a2 a3 a4 a5 a6
    rw [a1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, a6 j, Pi.add_apply, a2 j, a3 j, a4 j, a5 j]; ring
  have hE : negW_fun (negW_E δ k hβ f) =ᵐ[cyl] fun x =>
      ∑ j, (shC c (Nt i j) x * negW_D (u0 j) (idxT k) x + shC c (N0 i j) x * negW_fun (u0 j) x) := by
    filter_upwards [negW_fun_E (δ := δ) hβ f, hv] with x h1 h2
    rw [h1, h2, negPsi, ← mul_assoc, ← Real.exp_add]; simp
  have hq := (measurePreserving_shT c 0).quasiMeasurePreserving
  have e0 : negP k δ hβ c ht h0 u i = negW_shift c (by ring : c = 0 + c) (negW_E δ k hβ f) := rfl
  have h3 : ∀ l : Fin n, (fun x => negW_fun (u0 l) (Neck.shT c 0 x)) =ᵐ[cyl]
      fun x => negW_fun (u l) (Neck.shT (-c) 0 (Neck.shT c 0 x)) := fun l =>
    hq.ae_eq_comp (negW_fun_shift (-c) (by ring : (0 : ℝ) = c + -c) (u l))
  have h4 : ∀ l : Fin n, (fun x => negW_D (u0 l) (idxT k) (Neck.shT c 0 x)) =ᵐ[cyl]
      fun x => negW_D (u l) (idxT k) (Neck.shT (-c) 0 (Neck.shT c 0 x)) := fun l =>
    hq.ae_eq_comp (negW_D_shift (-c) (by ring : (0 : ℝ) = c + -c) (u l) (idxT k))
  rw [e0]
  filter_upwards [negW_fun_shift c (by ring : c = 0 + c) (negW_E δ k hβ f), hq.ae_eq_comp hE, ae_all_iff.2 h3,
    ae_all_iff.2 h4, ae_snd_mem] with x a1 a2 a3 a4 a5
  have hx : Neck.shT (-c) 0 (Neck.shT c 0 x) = x := by
    have := shT_shT (R := c) (ϑ := 0) a5; rwa [neg_zero] at this
  have hx' : Neck.shT c 0 x + (c, 0) = x := by
    refine Prod.ext ?_ ?_
    · simp [Neck.shT]
    · simp [Neck.shT, rot_of_mem a5]
  rw [a1]
  refine a2.trans ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [a3 l, a4 l, hx]
  simp only [shC, hx']

theorem negP_shift (hβ : IsCutoff β) (c : ℝ) {Nt N0 : Fin n → Fin n → ℝ × ℝ → ℝ} (ht : IsCoefMat Nt)
    (h0 : IsCoefMat N0) (u : Fin n → NegW (k + 1) δ 0) : negP k δ hβ c ht h0 (negW_shT δ (k + 1) n c u) =
      negW_shT δ k n c (negW_EE δ k n hβ (pOp zle k (fun i j => shC c (Nt i j)) (fun i j => shC c (N0 i j))
        (fun i j => (ht i j).shC c) (fun i j => (h0 i j).shC c) (negW_PP δ (k + 1) n hβ u))) := by
  simp only [negP, ContinuousLinearMap.comp_apply, negW_shTi_shT]

/-! ### The operator on the neck -/

variable (hδ0 : 0 < δ) (h0 : ∀ μ ∈ specSet (asymOp J S), |μ| ≤ δ → μ = 0)

variable (b J k) in
/-- **The operator on a neck with the middle loop `s = c`**: `(q, w) ↦ ((D + N) q, (D + N')(w + (1 - 2β) κ))`, where
`κ ∈ ker A` is the average of `q` over the middle loop.  `q` has the weight `e^{-δ|s - c|}`, `w` the weight `e^{δ|s|}`. -/
def neckOp (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) (c : ℝ) (P : NeckPert n ρ) :
    ((Fin n → NegW (k + 1) δ c) × (Fin n → H (k + 1) hδ0.le)) →L[ℝ] ((Fin n → NegW k δ c) × (Fin n → H k hδ0.le)) :=
  ((dNeg b J k δ hs hβ hδ0.le c + negP k δ hβ c P.isCoef_Nt P.isCoef_N0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((dAnti b J k hδ0.le hS hs hβ).comp ((ContinuousLinearMap.snd ℝ _ _).prod
        ((midAvg b J k δ hS hs hβ c).comp (ContinuousLinearMap.fst ℝ _ _))) +
      (pOp hδ0.le k P.Mt P.M0 (fun i j => (P.decay_Mt i j).isCoef (hδ0.le.trans hρ.le))
        fun i j => (P.decay_M0 i j).isCoef (hδ0.le.trans hρ.le)).comp (ContinuousLinearMap.snd ℝ _ _) +
      (antiP b J k hδ0.le hS hs hβ hρ P.decay_Mt P.decay_M0).comp
        ((midAvg b J k δ hS hs hβ c).comp (ContinuousLinearMap.fst ℝ _ _)))

theorem neckOp_apply (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) (c : ℝ) (P : NeckPert n ρ)
    (q : Fin n → NegW (k + 1) δ c) (w : Fin n → H (k + 1) hδ0.le) : neckOp b J k hδ0 hS hs hβ hρ c P (q, w) =
      (dNeg b J k δ hs hβ hδ0.le c q + negP k δ hβ c P.isCoef_Nt P.isCoef_N0 q,
        dAnti b J k hδ0.le hS hs hβ (w, midAvg b J k δ hS hs hβ c q) +
          pOp hδ0.le k P.Mt P.M0 (fun i j => (P.decay_Mt i j).isCoef (hδ0.le.trans hρ.le))
            (fun i j => (P.decay_M0 i j).isCoef (hδ0.le.trans hρ.le)) w +
          antiP b J k hδ0.le hS hs hβ hρ P.decay_Mt P.decay_M0 (midAvg b J k δ hS hs hβ c q)) := rfl

theorem negW_shT_zero (l : ℕ) (u : Fin n → NegW l δ 0) : negW_shT δ l n 0 u = u := funext fun j => by
  refine negW_eq_of_fun ?_
  filter_upwards [negW_fun_shift 0 (by ring : (0 : ℝ) = 0 + 0) (u j), ae_snd_mem] with x h1 h2
  refine h1.trans ?_
  simp only [Neck.shT, rot_of_mem h2, sub_zero]

variable (b J k) in
/-- The operator without perturbation, at the centre `0`. -/
def neckOp₀ (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    ((Fin n → NegW (k + 1) δ 0) × (Fin n → H (k + 1) hδ0.le)) →L[ℝ] ((Fin n → NegW k δ 0) × (Fin n → H k hδ0.le)) :=
  ((dNeg b J k δ hs hβ hδ0.le 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((dAnti b J k hδ0.le hS hs hβ).comp ((ContinuousLinearMap.snd ℝ _ _).prod
        ((midAvg b J k δ hS hs hβ 0).comp (ContinuousLinearMap.fst ℝ _ _))))

theorem midAvg_cst_zero (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (κ : kerLoops J S) :
    midAvg b J k δ hS hs hβ 0 (cstL b k δ hs hβ hδ0 κ) = κ := by
  have h := midAvg_cst (b := b) (J := J) (k := k) hS hs hβ hδ0 0 κ
  rwa [negW_shT_zero] at h

include h0 in
theorem dNeg_cstL (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (κ : kerLoops J S) :
    dNeg b J k δ hs hβ hδ0.le 0 (cstL b k δ hs hβ hδ0 κ) = 0 :=
  (dNeg_eq_zero_iff hδ0 h0 hS hs hβ 0 _).2 ⟨κ, κ.2, fun j => negW_fun_cstL hs hβ hδ0 κ j⟩

include h0 in
/-- **`(q, w) ↦ (D q, D(w + (1 - 2β) κ))` is bijective.** -/
theorem neckOp₀_bijective (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    Bijective (neckOp₀ b J k hδ0 hS hs hβ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => ?_, fun y => ?_⟩
  · have e1 : dNeg b J k δ hs hβ hδ0.le 0 p.1 = 0 := congrArg Prod.fst hp
    have e2 : dAnti b J k hδ0.le hS hs hβ (p.2, midAvg b J k δ hS hs hβ 0 p.1) = 0 := congrArg Prod.snd hp
    obtain ⟨κ, hκ, h1⟩ := (dNeg_eq_zero_iff hδ0 h0 hS hs hβ 0 _).1 e1
    have e3 : p.1 = cstL b k δ hs hβ hδ0 ⟨κ, hκ⟩ := funext fun j =>
      negW_eq_of_fun ((h1 j).trans (negW_fun_cstL hs hβ hδ0 ⟨κ, hκ⟩ j).symm)
    have e4 := (dAnti_bijective (b := b) (m := k) hδ0 h0 hS hs hβ).1 (e2.trans (map_zero _).symm)
    have e5 : midAvg b J k δ hS hs hβ 0 p.1 = 0 := congrArg Prod.snd e4
    rw [e3, midAvg_cst_zero] at e5
    refine Prod.ext ?_ (congrArg Prod.fst e4)
    rw [e3, e5, map_zero]; rfl
  · obtain ⟨⟨w, κ⟩, h1⟩ := (dAnti_bijective (b := b) (m := k) hδ0 h0 hS hs hβ).2 y.2
    obtain ⟨q, h2⟩ := dNeg_surjective (b := b) hδ0 h0 hS hs hβ 0 y.1
    refine ⟨(q + cstL b k δ hs hβ hδ0 (κ - midAvg b J k δ hS hs hβ 0 q), w), Prod.ext ?_ ?_⟩
    · change dNeg b J k δ hs hβ hδ0.le 0 (q + cstL b k δ hs hβ hδ0 (κ - midAvg b J k δ hS hs hβ 0 q)) = _
      rw [map_add, dNeg_cstL hδ0 h0 hS hs hβ, add_zero, h2]
    · change dAnti b J k hδ0.le hS hs hβ (w, midAvg b J k δ hS hs hβ 0
        (q + cstL b k δ hs hβ hδ0 (κ - midAvg b J k δ hS hs hβ 0 q))) = _
      rw [map_add, midAvg_cst_zero, add_sub_cancel, h1]

variable (b k) in
/-- `neckOp₀` as an isomorphism. -/
def neckIso₀ (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    ((Fin n → NegW (k + 1) δ 0) × (Fin n → H (k + 1) hδ0.le)) ≃L[ℝ] ((Fin n → NegW k δ 0) × (Fin n → H k hδ0.le)) :=
  haveI := completeSpace_negW k δ
  haveI := completeSpace_negW (k + 1) δ
  ContinuousLinearEquiv.ofBijective (neckOp₀ b J k hδ0 hS hs hβ)
    (LinearMap.ker_eq_bot.2 (neckOp₀_bijective hδ0 h0 hS hs hβ).1)
    (LinearMap.range_eq_top.2 (neckOp₀_bijective hδ0 h0 hS hs hβ).2)

theorem neckIso₀_apply (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β)
    (p : (Fin n → NegW (k + 1) δ 0) × (Fin n → H (k + 1) hδ0.le)) :
    neckIso₀ b k hδ0 h0 hS hs hβ p = neckOp₀ b J k hδ0 hS hs hβ p := rfl

variable (b J k) in
/-- The perturbation, translated to the centre `0`. -/
def neckB (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) (c : ℝ) (P : NeckPert n ρ) :
    ((Fin n → NegW (k + 1) δ 0) × (Fin n → H (k + 1) hδ0.le)) →L[ℝ] ((Fin n → NegW k δ 0) × (Fin n → H k hδ0.le)) :=
  (((negW_EE δ k n hβ).comp ((pOp zle k (fun i j => shC c (P.Nt i j)) (fun i j => shC c (P.N0 i j))
      (fun i j => (P.isCoef_Nt i j).shC c) (fun i j => (P.isCoef_N0 i j).shC c)).comp (negW_PP δ (k + 1) n hβ))).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
    ((pOp hδ0.le k P.Mt P.M0 (fun i j => (P.decay_Mt i j).isCoef (hδ0.le.trans hρ.le))
        fun i j => (P.decay_M0 i j).isCoef (hδ0.le.trans hρ.le)).comp (ContinuousLinearMap.snd ℝ _ _) +
      (antiP b J k hδ0.le hS hs hβ hρ P.decay_Mt P.decay_M0).comp
        ((midAvg b J k δ hS hs hβ 0).comp (ContinuousLinearMap.fst ℝ _ _)))

/-- `neckOp c` is a translate of `neckOp₀ + neckB`. -/
theorem neckOp_shift (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) (c : ℝ) (P : NeckPert n ρ)
    (u : Fin n → NegW (k + 1) δ 0) (w : Fin n → H (k + 1) hδ0.le) :
    neckOp b J k hδ0 hS hs hβ hρ c P (negW_shT δ (k + 1) n c u, w) =
      (negW_shT δ k n c (neckOp₀ b J k hδ0 hS hs hβ (u, w) + neckB b J k hδ0 hS hs hβ hρ c P (u, w)).1,
        (neckOp₀ b J k hδ0 hS hs hβ (u, w) + neckB b J k hδ0 hS hs hβ hρ c P (u, w)).2) := by
  have m1 : midAvg b J k δ hS hs hβ c (negW_shT δ (k + 1) n c u) = midAvg b J k δ hS hs hβ 0 u := by
    rw [midAvg_shift, negW_shT_zero]
  rw [neckOp_apply, m1, dNeg_shift, negP_shift, ← map_add, add_assoc]
  rfl

variable (b J k) in
theorem exists_norm_neckB_le (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) :
    ∃ Q, 0 ≤ Q ∧ ∀ (c : ℝ) (P : NeckPert n ρ) {ε : ℝ}, 0 ≤ ε → P.Small k ε →
      ‖neckB b J k hδ0 hS hs hβ hρ c P‖ ≤ Q * ε := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_antiP_le (n := n) b J k hδ0.le hS hs hβ hρ
  have hρ0 := hδ0.le.trans hρ.le
  refine ⟨‖negW_EE δ k n hβ‖ * (2 * n * 4 ^ k) * ‖negW_PP δ (k + 1) n hβ‖ +
    (2 * n * 4 ^ k + C₁ * ‖midAvg b J k δ hS hs hβ 0‖), by positivity, fun c P ε hε hP => ?_⟩
  have n1 : ‖(negW_EE δ k n hβ).comp ((pOp zle k (fun i j => shC c (P.Nt i j)) (fun i j => shC c (P.N0 i j))
      (fun i j => (P.isCoef_Nt i j).shC c) (fun i j => (P.isCoef_N0 i j).shC c)).comp (negW_PP δ (k + 1) n hβ))‖ ≤
      ‖negW_EE δ k n hβ‖ * (2 * n * 4 ^ k) * ‖negW_PP δ (k + 1) n hβ‖ * ε := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_pOp_le hε (fun i j => (hP.Nt i j).shC c) fun i j => (hP.N0 i j).shC c) (norm_nonneg _)))
      (norm_nonneg _)).trans (le_of_eq (by ring))
  have n2 : ‖pOp hδ0.le k P.Mt P.M0 (fun i j => (P.decay_Mt i j).isCoef hρ0) fun i j => (P.decay_M0 i j).isCoef hρ0‖ ≤
      2 * n * 4 ^ k * ε := norm_pOp_le hε (fun i j => (hP.Mt i j).ckLe hρ0) fun i j => (hP.M0 i j).ckLe hρ0
  have n3 := h1 P.decay_Mt P.decay_M0 hε hP.Mt hP.M0
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  have a1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have a2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have t1 := (ContinuousLinearMap.le_opNorm _ p.1).trans (mul_le_mul n1 a1 (norm_nonneg _) (by positivity))
  have t2 := (ContinuousLinearMap.le_opNorm _ p.2).trans (mul_le_mul n2 a2 (norm_nonneg _) (by positivity))
  have t3 := (ContinuousLinearMap.le_opNorm _ (midAvg b J k δ hS hs hβ 0 p.1)).trans (mul_le_mul n3
    (((midAvg b J k δ hS hs hβ 0).le_opNorm _).trans (mul_le_mul_of_nonneg_left a1 (norm_nonneg _)))
    (norm_nonneg _) (by positivity))
  have z1 : 0 ≤ ‖negW_EE δ k n hβ‖ * (2 * n * 4 ^ k) * ‖negW_PP δ (k + 1) n hβ‖ * ε * ‖p‖ := by positivity
  have z2 : 0 ≤ (2 * n * 4 ^ k + C₁ * ‖midAvg b J k δ hS hs hβ 0‖) * ε * ‖p‖ := by positivity
  refine max_le (t1.trans ?_) (((norm_add_le _ _).trans (add_le_add t2 t3)).trans ?_)
  · linarith
  · linarith

include h0 in
variable (b k) in
/-- **The inverse on long necks.**  There are `ε > 0` and `C`, which depend on `J`, `S`, `δ`, `ρ`, `k` only, such that for every
position `c` of the middle loop (`c = R/2`, any length `R`) and all coefficients which are `ε`-small in `C^k`, the
operator `(q, w) ↦ ((D + N) q, (D + N')(w + (1 - 2β) κ))`, `κ` the average of `q` over the middle loop, has an inverse
of norm at most `C`. -/
theorem neck_inverse (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (c : ℝ) (P : NeckPert n ρ), P.Small k ε →
      ∃ G : ((Fin n → NegW k δ c) × (Fin n → H k hδ0.le)) →L[ℝ] ((Fin n → NegW (k + 1) δ c) × (Fin n → H (k + 1) hδ0.le)),
        ‖G‖ ≤ C ∧ (∀ x, G (neckOp b J k hδ0 hS hs hβ hρ c P x) = x) ∧ ∀ y, neckOp b J k hδ0 hS hs hβ hρ c P (G y) = y := by
  have := completeSpace_negW (k + 1) δ
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_neckB_le (n := n) b J k hδ0 hS hs hβ hρ
  set E₀ := neckIso₀ b k hδ0 h0 hS hs hβ with hE₀
  set K := ‖(E₀.symm : ((Fin n → NegW k δ 0) × (Fin n → H k hδ0.le)) →L[ℝ]
    ((Fin n → NegW (k + 1) δ 0) × (Fin n → H (k + 1) hδ0.le)))‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  refine ⟨1 / (2 * (K * Q + 1)), 2 * K + 1, by positivity, by positivity, fun c P hP => ?_⟩
  have hε : 0 ≤ 1 / (2 * (K * Q + 1)) := by positivity
  have hsm : K * ‖neckB b J k hδ0 hS hs hβ hρ c P‖ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (hQ c P hε hP) hK0).trans ?_
    have h2 : 1 / (2 * (K * Q + 1)) * (2 * (K * Q + 1)) = 1 := one_div_mul_cancel (by positivity)
    nlinarith
  obtain ⟨G, hG, hG1, hG2⟩ := exists_inverse_of_small E₀ (neckB b J k hδ0 hS hs hβ hρ c P) hsm
  have key := fun u w => neckOp_shift (b := b) (J := J) (k := k) hδ0 hS hs hβ hρ c P u w
  refine ⟨(((negW_shT δ (k + 1) n c).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)).comp
    (G.comp (((negW_shTi δ k n c).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))),
    ?_, fun x => ?_, fun y => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    set z := G (negW_shTi δ k n c y.1, y.2) with hz
    have b1 : ‖((negW_shTi δ k n c y.1, y.2) : (Fin n → NegW k δ 0) × (Fin n → H k hδ0.le))‖ = ‖y‖ := by
      rw [Prod.norm_def, Prod.norm_def, norm_negW_shTi]
    have b2 : ‖((negW_shT δ (k + 1) n c z.1, z.2) : (Fin n → NegW (k + 1) δ c) × (Fin n → H (k + 1) hδ0.le))‖ = ‖z‖ := by
      rw [Prod.norm_def, Prod.norm_def, norm_negW_shT]
    refine (le_of_eq b2).trans ((G.le_opNorm _).trans ?_)
    rw [b1]
    exact mul_le_mul_of_nonneg_right (hG.trans (by linarith)) (norm_nonneg _)
  · obtain ⟨q, w⟩ := x
    obtain ⟨u, rfl⟩ : ∃ u, q = negW_shT δ (k + 1) n c u := ⟨_, (negW_shT_shTi c q).symm⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', key, negW_shTi_shT, Prod.mk.eta]
    have h3 := hG1 (u, w)
    rw [hE₀, neckIso₀_apply] at h3
    rw [h3]
  · have h4 := hG2 (negW_shTi δ k n c y.1, y.2)
    rw [hE₀, neckIso₀_apply] at h4
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', key, Prod.mk.eta]
    rw [h4, negW_shT_shTi]

/-! ### Families of necks -/

section Family

variable {ι : Type*}

/-- **A family of necks** `[0, R_i] × S¹` with the coefficients of the linearized operators: they decay from the ends of
the necks, and on `C_a` they are bounded by `ε_i e^{-ρ|s|}`, `ε_i → 0` when `R_i → ∞`; the constants are independent of
`i`.  The index `i` stands for the length, the twist, the point of the orbit and the map. -/
structure NeckPertFamily (n : ℕ) (ρ : ℝ) (R : ι → ℝ) where
  /-- The coefficient of `∂_t`. -/
  Nt : Fin n → Fin n → ι → ℝ × ℝ → ℝ
  /-- The term of order zero. -/
  N0 : Fin n → Fin n → ι → ℝ × ℝ → ℝ
  /-- The coefficient of `∂_t` on `C_a`. -/
  Mt : Fin n → Fin n → ι → ℝ × ℝ → ℝ
  /-- The term of order zero on `C_a`. -/
  M0 : Fin n → Fin n → ι → ℝ × ℝ → ℝ
  decay_Nt : ∀ i j, IsNeckDecaying ρ R (Nt i j)
  decay_N0 : ∀ i j, IsNeckDecaying ρ R (N0 i j)
  decay_Mt : ∀ i j a, IsEndDecaying ρ (Mt i j a)
  decay_M0 : ∀ i j a, IsEndDecaying ρ (M0 i j a)
  small_Mt : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ R₀, ∀ i j a, R₀ ≤ R a → ExpLe k ε ρ (Mt i j a)
  small_M0 : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ R₀, ∀ i j a, R₀ ≤ R a → ExpLe k ε ρ (M0 i j a)

variable {R : ι → ℝ}

/-- The coefficients cut off at distance `s₀` from the ends of the neck. -/
def NeckPertFamily.cut (F : NeckPertFamily n ρ R) (hβ : IsCutoff β) (hρ : 0 ≤ ρ) {s₀ : ℝ} (hs : 1 ≤ s₀) (a : ι) :
    NeckPert n ρ where
  Nt i j x := neckCut β s₀ (R a) x.1 * F.Nt i j a x
  N0 i j x := neckCut β s₀ (R a) x.1 * F.N0 i j a x
  Mt i j := F.Mt i j a
  M0 i j := F.M0 i j a
  isCoef_Nt i j := (F.decay_Nt i j).isCoef hρ hβ hs a
  isCoef_N0 i j := (F.decay_N0 i j).isCoef hρ hβ hs a
  decay_Mt i j := F.decay_Mt i j a
  decay_M0 i j := F.decay_M0 i j a

/-- For `s₀` and `R` large the coefficients are small. -/
theorem NeckPertFamily.exists_small (F : NeckPertFamily n ρ R) (hβ : IsCutoff β) (hρ : 0 < ρ) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ s₁, 1 ≤ s₁ ∧ ∀ s₀ (hs : 1 ≤ s₀), s₁ ≤ s₀ → ∃ R₀, ∀ a, R₀ ≤ R a →
      (F.cut hβ hρ.le hs a).Small k ε := by
  choose s hs1 hs using fun i j => (F.decay_Nt i j).small hρ hβ k hε
  choose s' hs1' hs' using fun i j => (F.decay_N0 i j).small hρ hβ k hε
  obtain ⟨R₀, hR₀⟩ := F.small_Mt k ε hε
  obtain ⟨R₁, hR₁⟩ := F.small_M0 k ε hε
  have b1 : ∀ i j, s i j ≤ ∑ i, ∑ j, |s i j| := fun i j => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |s i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |s i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)))
  have b2 : ∀ i j, s' i j ≤ ∑ i, ∑ j, |s' i j| := fun i j => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |s' i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |s' i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)))
  refine ⟨max 1 (max (∑ i, ∑ j, |s i j|) (∑ i, ∑ j, |s' i j|)), le_max_left _ _, fun s₀ h1 h2 =>
    ⟨max R₀ R₁, fun a ha => ⟨fun i j => ?_, fun i j => ?_, fun i j => hR₀ i j a ((le_max_left _ _).trans ha),
      fun i j => hR₁ i j a ((le_max_right _ _).trans ha)⟩⟩⟩
  · exact hs i j s₀ ((b1 i j).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h2))) a
  · exact hs' i j s₀ ((b2 i j).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h2))) a

include h0 in
variable (b k) in
/-- **The inverse on a family of long necks**: after a cut-off at a fixed distance `s₀` from the ends, the operators have
inverses which are bounded uniformly in the family, for all lengths `R_a ≥ R₀`. -/
theorem neck_inverse_family (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) (hρ : δ < ρ)
    (F : NeckPertFamily n ρ R) : ∃ C s₁, 1 ≤ s₁ ∧ ∀ s₀ (hs₀ : 1 ≤ s₀), s₁ ≤ s₀ → ∃ R₀, ∀ a, R₀ ≤ R a →
      ∃ G : ((Fin n → NegW k δ (R a / 2)) × (Fin n → H k hδ0.le)) →L[ℝ]
          ((Fin n → NegW (k + 1) δ (R a / 2)) × (Fin n → H (k + 1) hδ0.le)),
        ‖G‖ ≤ C ∧
        (∀ x, G (neckOp b J k hδ0 hS hs hβ hρ (R a / 2) (F.cut hβ (hδ0.le.trans hρ.le) hs₀ a) x) = x) ∧
        ∀ y, neckOp b J k hδ0 hS hs hβ hρ (R a / 2) (F.cut hβ (hδ0.le.trans hρ.le) hs₀ a) (G y) = y := by
  obtain ⟨ε, C, hε, -, h⟩ := neck_inverse b k hδ0 h0 hS hs hβ hρ
  obtain ⟨s₁, h1, h2⟩ := F.exists_small hβ (hδ0.trans hρ) k hε
  refine ⟨C, s₁, h1, fun s₀ hs₀ hs' => ?_⟩
  obtain ⟨R₀, hR₀⟩ := h2 s₀ hs₀ hs'
  exact ⟨R₀, fun a ha => h _ _ (hR₀ a ha)⟩

theorem ckLe_const (k : ℕ) (c : ℝ) : CkLe k |c| fun _ : ℝ × ℝ => c := fun a a' _ x => by
  rw [pD_fun_s (χ := fun _ => c) contDiff_const]
  split_ifs
  · simp only [iteratedDeriv_const]; split_ifs <;> simp
  · simp

/-- **Such families exist**, for all lengths `R_a`. -/
theorem NeckPertFamily.example (n : ℕ) (hρ : 0 ≤ ρ) (R : ι → ℝ) (hβ : IsCutoff β) : ∃ F : NeckPertFamily n ρ R,
    ∀ i j a x, F.N0 i j a x = Real.exp (-ρ * x.1) * Real.cos (2 * Real.pi * x.2) ∧
      F.M0 i j a x = Real.exp (-R a) * negPsi ρ β x.1 := by
  have h1 := isEndDecaying_negPsi hβ hρ
  have hd : ∀ a, IsEndDecaying ρ fun x : ℝ × ℝ => Real.exp (-R a) * negPsi ρ β x.1 := fun a =>
    (IsCoef.const (Real.exp (-R a))).mul_end h1
  have hs : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ R₀, ∀ (_ _ : Fin n) a, R₀ ≤ R a →
      ExpLe k ε ρ fun x : ℝ × ℝ => Real.exp (-R a) * negPsi ρ β x.1 := fun k ε hε => by
    obtain ⟨C, hC⟩ := h1.exists_expLe k
    set Q := 2 ^ k * |C| + 1 with hQ
    have hQ0 : 0 < Q := by positivity
    refine ⟨-Real.log (ε / Q), fun _ _ a ha p q hpq x => ?_⟩
    have e1 : Real.exp (-R a) ≤ ε / Q := by
      rw [← Real.exp_log (div_pos hε hQ0)]; exact Real.exp_le_exp.2 (by linarith)
    have e2 := ckLe_const k (Real.exp (-R a))
    rw [abs_of_pos (Real.exp_pos _)] at e2
    have e3 := pD_mul_le k (IsCoef.const (Real.exp (-R a))).smPer.1 h1.smPer.1 x e2.nonneg
      (Q := |C| * Real.exp (-ρ * |x.1|)) (by positivity) (fun p q h => e2 p q h x)
      (fun p q h => (hC p q h x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)) p q hpq
    refine e3.trans ?_
    have e4 : 2 ^ k * Real.exp (-R a) * (|C| * Real.exp (-ρ * |x.1|)) =
        (Real.exp (-R a) * (2 ^ k * |C|)) * Real.exp (-ρ * |x.1|) := by ring
    rw [e4]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc _ ≤ ε / Q * Q := mul_le_mul e1 (by rw [hQ]; linarith) (by positivity) (by positivity)
      _ = ε := div_mul_cancel₀ _ hQ0.ne'
  exact ⟨⟨fun _ _ _ x => Real.exp (-ρ * x.1) * Real.cos (2 * Real.pi * x.2),
    fun _ _ _ x => Real.exp (-ρ * x.1) * Real.cos (2 * Real.pi * x.2), fun _ _ a x => Real.exp (-R a) * negPsi ρ β x.1,
    fun _ _ a x => Real.exp (-R a) * negPsi ρ β x.1, fun _ _ => isNeckDecaying_example hρ R,
    fun _ _ => isNeckDecaying_example hρ R, fun _ _ a => hd a, fun _ _ a => hd a, hs, hs⟩, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

end Family

end SFT.Fredholm
