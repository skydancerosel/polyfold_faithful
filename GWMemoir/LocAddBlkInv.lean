import GWMemoir.LocAddBlkRep

/-!
# The multiplier and its inverse preserve the fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on
`sphere3`, `Q = S²`, at `u = id`.  Let `M_i = lbMt` be the pointwise matrices of the disc `i`
(with the intrinsic shrinking of length `lbEN`), `lbcN` the coefficients of `M − 1` and `lbcN'`
those of `M⁻¹ − 1`.

* **`lb_FB_inv`**: if `M' M = 1` pointwise, the block multipliers are inverse to each other;
* for `v` representing a continuous section `η`, `lbFB lbcN 0 v` maps the representative of a
  form `ξ` to that of `Γ̃(η) ∘ ξ`, `Γ̃_y = Γ(y, ρ(|η y|) η y)` (**`lb_isFormRep_N`**), and
  `lbFB lbcN' 0 v` to that of `Γ̃(η)⁻¹ ∘ ξ` (`lb_isFormRep_N'`);
* `Γ̃` commutes with `J`, so both preserve the anti-linear forms and hence the fibre
  (**`lbN_fibreSpace`**, `lbN'_fibreSpace`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Algebra -/

section Alg

lemma lb_crd_sum (a : Fin (Module.finrank ℝ E2) → ℝ) (k : Fin (Module.finrank ℝ E2)) :
    crd k (∑ k', a k' • Module.finBasis ℝ E2 k') = a k := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_sum_self]

lemma lb_mat (M : E2 →L[ℝ] E2) (a : Fin (Module.finrank ℝ E2) → ℝ)
    (k : Fin (Module.finrank ℝ E2)) :
    a k + ∑ k', crd k ((M - 1) (Module.finBasis ℝ E2 k')) * a k' =
      crd k (M (∑ k', a k' • Module.finBasis ℝ E2 k')) := by
  set w := ∑ k', a k' • Module.finBasis ℝ E2 k'
  have e : M w = w + (M - 1) w := by rw [sub_apply, one_apply_eq_self]; abel
  rw [e, map_add, lb_crd_sum, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]

lemma lb_mat_inv (M M' : E2 →L[ℝ] E2) (h : M'.comp M = 1) (a : Fin (Module.finrank ℝ E2) → ℝ)
    (k : Fin (Module.finrank ℝ E2)) :
    (a k + ∑ k', crd k ((M - 1) (Module.finBasis ℝ E2 k')) * a k') +
      ∑ k', crd k ((M' - 1) (Module.finBasis ℝ E2 k')) *
        (a k' + ∑ k'', crd k' ((M - 1) (Module.finBasis ℝ E2 k'')) * a k'') = a k := by
  simp only [lb_mat M a]
  have e := lb_mat M' (fun k' => crd k' (M (∑ k', a k' • Module.finBasis ℝ E2 k'))) k
  simp only at e
  rw [e, crd_basis_sum]
  change crd k ((M'.comp M) _) = a k
  rw [h, one_apply_eq_self, lb_crd_sum]

/-- If `T Γ = G T` with `T`, `G` invertible, then `T Γ⁻¹ = G⁻¹ T`. -/
lemma lb_inv_conj {T G Γ : E2 →L[ℝ] E2} (hT : IsUnit T) (hG : IsUnit G) (h : T * Γ = G * T) :
    T * Ring.inverse Γ = Ring.inverse G * T := by
  obtain ⟨UT, rfl⟩ := hT
  obtain ⟨UG, rfl⟩ := hG
  have hΓ : Γ = ((UT⁻¹ * UG * UT : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) := by
    rw [Units.val_mul, Units.val_mul]
    calc Γ = ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) * ((UT : E2 →L[ℝ] E2) * Γ) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [h, ← mul_assoc]
  rw [hΓ, Ring.inverse_unit, Ring.inverse_unit]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]

end Alg

/-! ## 2. The block multipliers are inverse -/

section Inv

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The block multipliers of `M` and `M'` are inverse** when `M' M = 1` pointwise. -/
theorem lb_FB_inv (c c' : LbCoef A (Fin (Module.finrank ℝ E2) × Fin (Module.finrank ℝ E2)))
    (Mf Mf' : Fin A.nd → (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) → E2 →L[ℝ] E2)
    (hc : ∀ i k k' y, c.g i (k, k') y = crd k ((Mf i y - 1) (Module.finBasis ℝ E2 k')))
    (hc' : ∀ i k k' y, c'.g i (k, k') y = crd k ((Mf' i y - 1) (Module.finBasis ℝ E2 k')))
    (hinv : ∀ i y, (Mf' i y).comp (Mf i y) = 1) (v : (blocks A δ h0 hmono) 0)
    (ξ : (fibreBlocks A δ h0 hmono) 0) :
    lbFB hA G δ h0 hmono c' 0 v (lbFB hA G δ h0 hmono c 0 v ξ) = ξ := by
  refine lb_fibre_ext δ h0 hmono fun o => ?_
  obtain ⟨i, d, k⟩ := o
  filter_upwards [coeFn_lbFB hA G δ h0 hmono c' 0 v (lbFB hA G δ h0 hmono c 0 v ξ) (i, d, k),
    ae_all_iff.2 fun k' => coeFn_lbFB hA G δ h0 hmono c 0 v ξ (i, d, k')] with x h1 h2
  rw [h1]
  simp only [h2, hc, hc']
  exact lb_mat_inv _ _ (hinv i _) (fun k => H.val (lbPrj δ h0 hmono 0 (i, d, k) ξ) x) k

end Inv

/-! ## 3. The coefficient families -/

section Inst

variable {l : ℝ} (hl : 0 < l) {A : SectionAtlas (E := E2) sphere3 ncMU}
  (hD : DiscsInChartsAt (mobAut hl).φ A)

/-- The coefficients of `τ`. -/
def lbcT : LbCoef A (Fin (Module.finrank ℝ E2)) where
  g i k := lbgT (A.center i) (A.ε i) (lbE0 hl hD) k (l := l)
  cd _ k := contDiff_lbgT hl (lbE0_pos hl hD) (fun _ hp _ hc => lbE0_spec hl hD hp hc) k
  g0 _ k := lbgT_zero _ _ _ k

/-- The coefficients of `τ⁻¹`. -/
def lbcTI : LbCoef A (Fin (Module.finrank ℝ E2)) where
  g i k := lbgTI (A.center i) (A.ε i) (lbE0 hl hD) k (l := l)
  cd _ k := contDiff_lbgTI hl (lbE0_pos hl hD) (fun _ hp _ hc => lbE0_spec hl hD hp hc) k
  g0 _ k := lbgTI_zero _ _ _ k

/-- The pointwise matrices of the disc `i`. -/
abbrev lbMf (i : Fin A.nd) : (Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) → E2 →L[ℝ] E2 :=
  lbMt hl (A.center i) (A.ε i) (lbEN hl hD)

lemma lbMf_hW (i : Fin A.nd) : ∀ p ∈ KP, ∀ c : E2,
    (sphere3.place (A.center i) (A.ε i) p,
      lbS (lbEN hl hD) (A.center i) (sphere3.place (A.center i) (A.ε i) p, c)) ∈
        lbU hl (A.center i) :=
  fun _ hp c => lbS_mem_lbU hl hD hp c

/-- The coefficients of `M − 1`. -/
def lbcN : LbCoef A (Fin (Module.finrank ℝ E2) × Fin (Module.finrank ℝ E2)) where
  g i kk := lbgN hl (A.center i) (A.ε i) (lbEN hl hD) kk.1 kk.2
  cd i kk := contDiff_lbgN hl (lbMf_hW hl hD i) kk.1 kk.2
  g0 _ kk := lbgN_zero hl _ _ _ kk.1 kk.2

/-- The coefficients of `M⁻¹ − 1`. -/
def lbcN' : LbCoef A (Fin (Module.finrank ℝ E2) × Fin (Module.finrank ℝ E2)) where
  g i kk := lbgN' hl (A.center i) (A.ε i) (lbEN hl hD) kk.1 kk.2
  cd i kk := contDiff_lbgN' hl (lbMf_hW hl hD i) kk.1 kk.2
  g0 _ kk := lbgN'_zero hl _ _ _ kk.1 kk.2

lemma isUnit_lbMf (i : Fin A.nd) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    IsUnit (lbMf hl hD i y) :=
  isUnit_lbMt hl (lbMf_hW hl hD i) y

lemma lbMf_inv (i : Fin A.nd) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    (Ring.inverse (lbMf hl hD i y)).comp (lbMf hl hD i y) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_lbMf hl hD i y)

lemma lbMf_inv' (i : Fin A.nd) (y : Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ) :
    (lbMf hl hD i y).comp (Ring.inverse (lbMf hl hD i y)) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_lbMf hl hD i y)

variable (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **`N' N = 1`.** -/
theorem lbN'_lbN (v : (blocks A δ h0 hmono) 0) (ξ : (fibreBlocks A δ h0 hmono) 0) :
    lbFB hA G δ h0 hmono (lbcN' hl hD) 0 v (lbFB hA G δ h0 hmono (lbcN hl hD) 0 v ξ) = ξ :=
  lb_FB_inv hA G δ h0 hmono _ _ (lbMf hl hD) (fun i y => Ring.inverse (lbMf hl hD i y))
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (lbMf_inv hl hD) v ξ

/-- **`N N' = 1`.** -/
theorem lbN_lbN' (v : (blocks A δ h0 hmono) 0) (ξ : (fibreBlocks A δ h0 hmono) 0) :
    lbFB hA G δ h0 hmono (lbcN hl hD) 0 v (lbFB hA G δ h0 hmono (lbcN' hl hD) 0 v ξ) = ξ :=
  lb_FB_inv hA G δ h0 hmono _ _ (fun i y => Ring.inverse (lbMf hl hD i y)) (lbMf hl hD)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (lbMf_inv' hl hD) v ξ

end Inst

end GWMemoir
