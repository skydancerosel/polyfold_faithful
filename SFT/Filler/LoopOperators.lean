import SFT.Orbit.CylinderDerivative
import SFT.Orbit.ParamComposition
import SFT.Orbit.FamilyTools
import GWMemoir.Torus4GlobN1

/-!
# Multiplication by smooth families of loops of matrices, as families of sc-operators

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, Lemma 3.50: for `B(p, t)`, smooth in
`(p, t) ∈ P × S¹`, with values in the matrices, the multiplication `h ↦ B(p, t) h(s, t)`.

* `LoopMat P κ ι`: the smooth families `B(p, t)` of `κ × ι`-matrices.
* `LoopMat.op M hk B p`: the multiplication on the scale `E^ι → E^κ`, `E_m = H^{k_m,δ_m}(I × S¹)`, `k_m ≥ 2`.
* **`LoopMat.isScFam_op`**: this family of sc-operators is in the class `IsScFam n` for every `n`, so it can be composed
  with the families of the gluing (`GWMemoir.Neck.IsScFam.comp`).
* `dsOp`, `dtOp`, `inOp`: the operators `∂_s`, `∂_t` and the inclusion `H^{ℓ+1,δ} → H^{ℓ,δ}` as sc-operators.
* `mulT`: the multiplication on `H^{k,δ}(ℝ × S¹)`; it commutes with the multiplication by `χ(s)` and with the shift, if the
  two families agree up to the rotation (`mulT_shH`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **A smooth family of loops of matrices** `B(p, t)`, `1`-periodic in `t`. -/
structure LoopMat (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (κ ι : Type) where
  /-- The entries. -/
  B : κ → ι → P × ℝ → ℝ
  smooth : ∀ j i, ContDiff ℝ ∞ (B j i)
  periodic : ∀ j i p t, B j i (p, t + 1) = B j i (p, t)

namespace LoopMat

variable (B : LoopMat P κ ι)

/-- A row defines a function of the class of blueprint 3.11. -/
lemma nem (j : κ) : Nem fun x : P × ℝ × (ι → ℝ) => ∑ i, B.B j i (x.1, x.2.1) * x.2.2 i :=
  nem_mul (B.smooth j) (B.periodic j)

lemma add_int (j : κ) (i : ι) (p : P) (t : ℝ) (n : ℤ) : B.B j i (p, t + n) = B.B j i (p, t) := by
  have h : Function.Periodic (fun t => B.B j i (p, t)) 1 := B.periodic j i p
  simpa using h.int_mul n t

/-- The derivative in the parameter: `(p, q) ↦ ∂_p B(p, t) q`. -/
def dParam : LoopMat (P × P) κ ι where
  B j i x := fderiv ℝ (B.B j i) (x.1.1, x.2) (x.1.2, 0)
  smooth j i := ((B.smooth j i).fderiv_right (m := ∞) (by simp)).comp (by fun_prop) |>.clm_apply (by fun_prop)
  periodic j i p t := by
    have h : B.B j i = fun x => B.B j i (x + (0, 1)) := by
      funext x; simp only [Prod.add_def, add_zero]; exact (B.periodic j i x.1 x.2).symm
    have h2 := congrArg (fun f => fderiv ℝ f (p.1, t)) h
    simp only [fderiv_comp_add_right, Prod.mk_add_mk, add_zero] at h2
    simp only [h2]

variable {I : Set ℝ} {E : ScBanach} (M : SobModel I E) (hk : ∀ m, 2 ≤ M.k m)

/-- The multiplication on one level. -/
def lvl (p : P) (m : ℕ) (h : ι → E m) (j : κ) : E m := M.comp (B.nem j) (hk m) (p, h)

lemma fn_lvl (p : P) (m : ℕ) (h : ι → E m) (j : κ) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    M.fn (B.lvl M hk p m h j) y = ∑ i, B.B j i (p, y.2) * M.fn (h i) y :=
  M.fn_comp (B.nem j) (hk m) (p, h)

lemma lvl_add (p : P) (m : ℕ) (h h' : ι → E m) :
    B.lvl M hk p m (h + h') = B.lvl M hk p m h + B.lvl M hk p m h' := funext fun j => by
  refine (M.ext_iff _ _).2 ?_
  have e : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → M.fn ((h + h') i) y = M.fn (h i) y + M.fn (h' i) y :=
    ae_all_iff.2 fun i => M.fn_add _ _
  filter_upwards [B.fn_lvl M hk p m (h + h') j, B.fn_lvl M hk p m h j, B.fn_lvl M hk p m h' j, e,
    M.fn_add (B.lvl M hk p m h j) (B.lvl M hk p m h' j)] with y e1 e2 e3 e4 e5 hy
  refine (e1 hy).trans (((e5 hy).trans ?_).symm)
  rw [e2 hy, e3 hy, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [e4 i hy, mul_add]

lemma lvl_smul (p : P) (m : ℕ) (c : ℝ) (h : ι → E m) :
    B.lvl M hk p m (c • h) = c • B.lvl M hk p m h := funext fun j => by
  refine (M.ext_iff _ _).2 ?_
  have e : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → M.fn ((c • h) i) y = c * M.fn (h i) y :=
    ae_all_iff.2 fun i => M.fn_smul _ _
  filter_upwards [B.fn_lvl M hk p m (c • h) j, B.fn_lvl M hk p m h j, e,
    M.fn_smul c (B.lvl M hk p m h j)] with y e1 e2 e4 e5 hy
  refine (e1 hy).trans (((e5 hy).trans ?_).symm)
  rw [e2 hy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [e4 i hy]; ring

lemma contDiff_lvl (m : ℕ) : ContDiff ℝ ∞ fun x : P × (ι → E m) => B.lvl M hk x.1 m x.2 :=
  contDiff_pi.2 fun j => M.contDiff_comp (B.nem j) (hk m)

lemma continuous_lvl_right (p : P) (m : ℕ) : Continuous (B.lvl M hk p m) :=
  continuous_pi fun j => (M.contDiff_comp (B.nem j) (hk m)).continuous.comp (Continuous.prodMk_right p)

lemma contDiff_lvl_left (m : ℕ) (h : ι → E m) : ContDiff ℝ ∞ fun p => B.lvl M hk p m h :=
  contDiff_pi.2 fun j => (M.contDiff_comp (B.nem j) (hk m)).comp (contDiff_prodMk_left h)

lemma fn_incl' (M : SobModel I E) {m : ℕ} (w : E (m + 1)) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    M.fn (E.incl m w) y = M.fn w y := by
  have h1 := M.fn_toBase (m := m) (E.incl m w)
  filter_upwards [h1, M.fn_toBase w] with y e1 e2 hy
  exact (e1 hy).symm.trans (e2 hy)

lemma incl_lvl (p : P) (m : ℕ) (h : ι → E (m + 1)) (j : κ) :
    E.incl m (B.lvl M hk p (m + 1) h j) = B.lvl M hk p m (fun i => E.incl m (h i)) j := by
  refine (M.ext_iff _ _).2 ?_
  have e : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → M.fn (E.incl m (h i)) y = M.fn (h i) y := ae_all_iff.2 fun i => fn_incl' M _
  filter_upwards [fn_incl' M (B.lvl M hk p (m + 1) h j), B.fn_lvl M hk p (m + 1) h j,
    B.fn_lvl M hk p m (fun i => E.incl m (h i)) j, e] with y e1 e2 e3 e4 hy
  rw [e1 hy, e2 hy, e3 hy]
  exact Finset.sum_congr rfl fun i _ => by rw [e4 i hy]

/-- The multiplication on one level, as a continuous linear map. -/
def lvlL (p : P) (m : ℕ) : (ι → E m) →L[ℝ] (κ → E m) where
  toFun := B.lvl M hk p m
  map_add' := B.lvl_add M hk p m
  map_smul' := B.lvl_smul M hk p m
  cont := B.continuous_lvl_right M hk p m

/-- **The multiplication by `B(p, t)`** as an sc-operator `E^ι → E^κ`. -/
def op (p : P) : ScOperator (vecSc ι E) (vecSc κ E) where
  lvl m := B.lvlL M hk p m
  incl_comm m h := funext fun j => B.incl_lvl M hk p m h j

lemma op_apply (p : P) (m : ℕ) (h : (vecSc ι E) m) : B.op M hk p m h = B.lvl M hk p m h := rfl

/-- The derivative in the parameter, on one level. -/
lemma hasFDerivAt_lvl (m : ℕ) (h : ι → E m) (p : P) : ∃ L : P →L[ℝ] (κ → E m),
    HasFDerivAt (fun p' => B.lvl M hk p' m h) L p ∧ ∀ q, L q = B.dParam.lvl M hk (p, q) m h := by
  have h1 : ContDiff ℝ ∞ fun p' => B.lvl M hk p' m h := B.contDiff_lvl_left M hk m h
  have h2 : DifferentiableAt ℝ (fun p' => B.lvl M hk p' m h) p := h1.differentiable (by simp) p
  refine ⟨_, h2.hasFDerivAt, fun q => funext fun j => (M.ext_iff _ _).2 ?_⟩
  have h3 : DifferentiableAt ℝ (fun p' => B.lvl M hk p' m h j) p := (differentiableAt_pi.1 h2) j
  have e : fderiv ℝ (fun p' => B.lvl M hk p' m h) p q j = fderiv ℝ (fun p' => B.lvl M hk p' m h j) p q := by
    rw [fderiv_pi fun j => (differentiableAt_pi.1 h2) j]; rfl
  rw [e]
  have h4 := M.fn_fderiv_of_hasDerivAt (hk m) (v := q) h3
    (G := fun ε y => ∑ i, B.B j i (p + ε • q, y.2) * M.fn (h i) y)
    (G' := fun y => ∑ i, B.dParam.B j i ((p, q), y.2) * M.fn (h i) y)
    (fun ε => B.fn_lvl M hk (p + ε • q) m h j) (ae_of_all _ fun y _ => ?_)
  · filter_upwards [h4, B.dParam.fn_lvl M hk (p, q) m h j] with y e1 e2 hy
    exact (e1 hy).trans (e2 hy).symm
  · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.mul_const ?_ _
    have h5 : HasDerivAt (fun ε : ℝ => ((p + ε • q, y.2) : P × ℝ)) (q, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
    have h6 : HasFDerivAt (B.B j i) (fderiv ℝ (B.B j i) (p, y.2)) (p + (0 : ℝ) • q, y.2) := by
      rw [zero_smul, add_zero]; exact ((B.smooth j i).differentiable (by simp) _).hasFDerivAt
    exact h6.comp_hasDerivAt (0 : ℝ) h5

end LoopMat

/-- **The multiplications by a smooth family of loops are in the class for every `n`.** -/
theorem LoopMat.isScFam_op (n : ℕ) : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (B : LoopMat P κ ι) {I : Set ℝ} {E : ScBanach} (M : SobModel I E)
    (hk : ∀ m, 2 ≤ M.k m) (D : Set P), IsScFam n P (vecSc ι E) (vecSc κ E) D (B.op M hk) := by
  induction n with
  | zero => intro P _ _ _ B I E M hk D m; exact (B.contDiff_lvl M hk m).continuous.continuousOn
  | succ n ih =>
    intro P _ _ _ B I E M hk D
    refine ⟨fun m => (B.contDiff_lvl M hk m).continuous.continuousOn,
      fun x => (B.dParam.op M hk x).comp (inclSc _), fun m ξ p _ => ?_, ?_⟩
    · exact B.hasFDerivAt_lvl M hk m ((vecSc ι E).incl m ξ) p
    · exact (ih B.dParam M hk (D ×ˢ univ)).sandwich (ScOperator.id _) (inclSc _)

/-! ## 2. The derivatives as sc-operators -/

section Deriv

variable {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {N : SobModel I F} (h : DerivPair M N)

include h in
lemma fn_deriv_incl {m : ℕ} (w : E (m + 1)) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    N.fn (h.ds m (E.incl m w)) y = N.fn (h.ds (m + 1) w) y ∧
      N.fn (h.dt m (E.incl m w)) y = N.fn (h.dt (m + 1) w) y := by
  have h1 := h.fn_toBase_deriv (m := m) (E.incl m w)
  filter_upwards [h1, h.fn_toBase_deriv w] with y e1 e2 hy
  exact ⟨(e1 hy).1.symm.trans (e2 hy).1, (e1 hy).2.symm.trans (e2 hy).2⟩

/-- `∂_s` as an sc-operator `E → F`. -/
def dsOp : ScOperator E F where
  lvl m := h.ds m
  incl_comm m w := (N.ext_iff _ _).2 (by
    filter_upwards [LoopMat.fn_incl' N (h.ds (m + 1) w), fn_deriv_incl h w] with y e1 e2 hy
    exact (e1 hy).trans (e2 hy).1.symm)

/-- `∂_t` as an sc-operator `E → F`. -/
def dtOp : ScOperator E F where
  lvl m := h.dt m
  incl_comm m w := (N.ext_iff _ _).2 (by
    filter_upwards [LoopMat.fn_incl' N (h.dt (m + 1) w), fn_deriv_incl h w] with y e1 e2 hy
    exact (e1 hy).trans (e2 hy).2.symm)

/-- The inclusion `E → F` as an sc-operator. -/
def inOp : ScOperator E F where
  lvl m := h.incl m
  incl_comm m w := (N.ext_iff _ _).2 (by
    filter_upwards [LoopMat.fn_incl' N (h.incl (m + 1) w), h.fn_incl w, h.fn_incl (E.incl m w), LoopMat.fn_incl' M w]
      with y e1 e2 e3 e4 hy
    exact (e1 hy).trans ((e2 hy).trans ((e4 hy).symm.trans (e3 hy).symm)))

lemma descOp_π {m : ℕ} (T : H (M.k m) (M.δ_nonneg m) →L[ℝ] H (N.k m) (N.δ_nonneg m))
    (hT : ∀ u v, (∀ᵐ y ∂cyl, y.1 ∈ I → H.val u y = H.val v y) →
      ∀ᵐ y ∂cyl, y.1 ∈ I → H.val (T u) y = H.val (T v) y) (u) :
    M.descOp N T hT (M.π m u) = N.π m (T u) :=
  (N.π_eq_iff _ _).2 (hT _ _ ((M.π_eq_iff _ _).1 (M.π_lift _)))

lemma dsOp_π (m : ℕ) (u : H (M.k m) (M.δ_nonneg m)) : dsOp h m (M.π m u) = N.π m (h.dsT m u) :=
  descOp_π _ (fun _ _ huv => (h.local_T _ _ huv).mono fun _ e hy => (e hy).1) u
lemma dtOp_π (m : ℕ) (u : H (M.k m) (M.δ_nonneg m)) : dtOp h m (M.π m u) = N.π m (h.dtT m u) :=
  descOp_π _ (fun _ _ huv => (h.local_T _ _ huv).mono fun _ e hy => (e hy).2) u
lemma inOp_π (m : ℕ) (u : H (M.k m) (M.δ_nonneg m)) : inOp h m (M.π m u) = N.π m (h.inclT m u) :=
  descOp_π _ (fun _ _ huv => huv) u

end Deriv

/-! ## 3. The multiplication on the full cylinder -/

section Full

variable {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- **The multiplication by `B(p, t)` on `H^{k,δ}(ℝ × S¹)`.** -/
def mulT (hk : 2 ≤ k) (B : LoopMat P κ ι) (p : P) (u : ι → H k hδ) (j : κ) : H k hδ := SFT.Orbit.nem hk hδ (B.nem j) (p, u)

variable (hk : 2 ≤ k) (B : LoopMat P κ ι) (p : P)

lemma val_mulT (u : ι → H k hδ) (j : κ) : (H.val (mulT hk B p u j) : ℝ × ℝ → ℝ) =ᵐ[cyl]
    fun y => ∑ i, B.B j i (p, y.2) * H.val (u i) y := val_nem hk hδ (B.nem j) (p, u)

lemma mulT_add (u v : ι → H k hδ) : mulT hk B p (u + v) = mulT hk B p u + mulT hk B p v := funext fun j => H_ext (by
  have e : ∀ᵐ y ∂cyl, ∀ i, H.val ((u + v) i) y = H.val (u i) y + H.val (v i) y := ae_all_iff.2 fun i => val_add_ae _ _
  filter_upwards [val_mulT hk B p (u + v) j, val_mulT hk B p u j, val_mulT hk B p v j, e,
    val_add_ae (mulT hk B p u j) (mulT hk B p v j)] with y e1 e2 e3 e4 e5
  refine e1.trans (e5.trans ?_).symm
  rw [e2, e3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [e4 i, mul_add])

lemma mulT_smul (c : ℝ) (u : ι → H k hδ) : mulT hk B p (c • u) = c • mulT hk B p u := funext fun j => H_ext (by
  have e : ∀ᵐ y ∂cyl, ∀ i, H.val ((c • u) i) y = c • H.val (u i) y := ae_all_iff.2 fun i => val_smul_ae _ _
  filter_upwards [val_mulT hk B p (c • u) j, val_mulT hk B p u j, e, val_smul_ae c (mulT hk B p u j)] with y e1 e2 e4 e5
  refine e1.trans (e5.trans ?_).symm
  rw [e2, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [e4 i, smul_eq_mul]; ring)

/-- It commutes with the multiplication by `χ(s)`. -/
lemma mulT_mulHL {χ : ℝ → ℝ} (hχ : Mult k χ) (u : ι → H k hδ) :
    (mulT hk B p fun i => mulHL χ hχ (u i)) = fun j => mulHL χ hχ (mulT hk B p u j) := funext fun j => H_ext (by
  have e : ∀ᵐ y ∂cyl, ∀ i, H.val (mulHL χ hχ (u i)) y = χ y.1 * H.val (u i) y := ae_all_iff.2 fun i => val_mulHL χ hχ (u i)
  have e' : (H.val (mulHL χ hχ (mulT hk B p u j)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ := val_mulHL χ hχ (mulT hk B p u j)
  filter_upwards [val_mulT hk B p (fun i => mulHL χ hχ (u i)) j, val_mulT hk B p u j, e, e'] with y e1 e2 e4 e5
  refine e1.trans (e5.trans ?_).symm
  change χ y.1 * H.val (mulT hk B p u j) y = _
  rw [e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [e4 i]; ring)

/-- **It commutes with the shift** if `B^x(t) = B^y(t - ϑ)`. -/
lemma mulT_shH {B' : LoopMat P κ ι} {ϑ : ℝ} (hB : ∀ j i t, B.B j i (p, t) = B'.B j i (p, t - ϑ)) (R : ℝ) (u : ι → H k hδ) :
    (mulT hk B p fun i => shH R ϑ (u i)) = fun j => shH R ϑ (mulT hk B' p u j) := funext fun j => H_ext (by
  have e : ∀ᵐ y ∂cyl, ∀ i, H.val (shH R ϑ (u i)) y = H.val (u i) (Neck.shT R ϑ y) := ae_all_iff.2 fun i => val_shH R ϑ (u i)
  have e' : (H.val (shH R ϑ (mulT hk B' p u j)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ := val_shH R ϑ (mulT hk B' p u j)
  have hq := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  filter_upwards [val_mulT hk B p (fun i => shH R ϑ (u i)) j, hq.ae (val_mulT hk B' p u j), e, e'] with y e1 e2 e4 e5
  refine e1.trans (e5.trans ?_).symm
  change H.val (mulT hk B' p u j) (Neck.shT R ϑ y) = _
  rw [e2]
  obtain ⟨n, hn⟩ := rot_int ϑ y.2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e4 i, hB j i, show (Neck.shT R ϑ y).2 = y.2 - ϑ + n from hn, B'.add_int])

/-- The multiplication on `I × S¹` on representatives. -/
lemma LoopMat.op_π {I : Set ℝ} {E : ScBanach} (M : SobModel I E) (hk : ∀ m, 2 ≤ M.k m) (m : ℕ)
    (u : ι → H (M.k m) (M.δ_nonneg m)) : B.op M hk p m (fun i => M.π m (u i)) = fun j => M.π m (mulT (hk m) B p u j) :=
  funext fun j => M.comp_π (B.nem j) (hk m) p u

end Full

end SFT.Filler
