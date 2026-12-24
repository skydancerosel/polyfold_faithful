import SFT.Fredholm.TwoEnds
import SFT.Fredholm.AsymptoticConstants
import Polyfold.Chapter6.DirectSumDet

/-!
# The Fredholm index of `∂_s + J ∂_t + Z` on `ℝ × S¹`: homotopies and concatenation

`Z(s,t) → S_±(t)` for `s → ±∞`; `A_± = -J ∂_t - S_±`; weights `e^{δ|s|}`, `0 < δ < Δ`, where `A_+` has no eigenvalue in `(-Δ, 0)` and `A_-`
none in `(0, Δ)`.  This file prepares the formula of `SFT.Fredholm.IndexFormula`.

* `HasEnds`, `GapEnds`: these conditions.  **`HasEnds.fredholm`**: the operator is Fredholm, with an index which does not depend on the
  weight `δ ∈ (0, Δ)` nor on the number of derivatives.
* **`index_homotopy`**: the index does not change along `Z_τ = (1 - τ) Z_0 + τ Z_1` if all `Z_τ` satisfy the conditions with the same `Δ`.
* **`index_concat`**: if `Z_1 = S_1` for `s ≥ -1` and `Z_2 = S_1` for `s ≤ 1`, then
  `ind D_{Z_1} + ind D_{Z_2} = ind D_{Z_1 + Z_2 - S_1} + ind D_{S_1}`.  The proof rotates the two summands of `E ⊕ E` into each other in the
  region where the two operators agree.
* **`index_const`**: `ind D_S = - dim ker A_S` for a loop `S` and the weight `δ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight GWMemoir.General

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### The index of Fredholm operators -/

section Algebra

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace F']

theorem eventually_index_eq {T : E →L[ℝ] F} (hT : T.IsFredholm) : ∀ᶠ S in 𝓝 T, fredholmIndex S = fredholmIndex T := by
  obtain ⟨v, hv⟩ := hT.exists_isQuasiInverse
  have hopen : IsOpen {S : E →L[ℝ] F | ‖v‖ * ‖S - T‖ < 1} :=
    isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm) continuous_const
  filter_upwards [hopen.mem_nhds (by simp)] with S hS
  have h := (fredholmIndex_add_of_norm_lt hv (s := S - T) hS).2
  rwa [add_sub_cancel] at h

/-- The index is constant on connected families. -/
theorem index_eq_of_family {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {T : X → E →L[ℝ] F} (hc : Continuous T)
    (hT : ∀ x, (T x).IsFredholm) (x y : X) : fredholmIndex (T x) = fredholmIndex (T y) := by
  have : IsLocallyConstant fun x => fredholmIndex (T x) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => hc.continuousAt.eventually (eventually_index_eq (hT x))
  exact this.apply_eq_of_preconnectedSpace x y

theorem index_equiv_comp (e : F ≃L[ℝ] F') {T : E →L[ℝ] F} (hT : T.IsFredholm) :
    fredholmIndex ((e : F →L[ℝ] F').comp T) = fredholmIndex T := by
  have h := linIndex_comp (IsFredholm.hasFiniteIndex hT) (HasFiniteIndex.equiv e.toLinearEquiv)
  rw [linIndex_equiv, add_zero] at h
  exact h

theorem index_comp_equiv (e : E' ≃L[ℝ] E) {T : E →L[ℝ] F} (hT : T.IsFredholm) :
    fredholmIndex (T.comp (e : E' →L[ℝ] E)) = fredholmIndex T := by
  have h := linIndex_comp (HasFiniteIndex.equiv e.toLinearEquiv) (IsFredholm.hasFiniteIndex hT)
  rw [linIndex_equiv, zero_add] at h
  exact h

theorem index_prodMap {T : E →L[ℝ] F} {S : E' →L[ℝ] F'} (hT : T.IsFredholm) (hS : S.IsFredholm) :
    fredholmIndex (T.prodMap S) = fredholmIndex T + fredholmIndex S := by
  have h1 := finrank_ker_prodMap T S hT hS
  have h2 := finrank_coker_prodMap T S hT hS
  unfold fredholmIndex linIndex
  rw [← h1, ← h2]; push_cast; ring

/-- Two operators which are intertwined by isomorphisms up to a compact operator have the same index. -/
theorem index_intertwine (e : E' ≃L[ℝ] E) (e' : F' ≃L[ℝ] F) {T : E →L[ℝ] F} {T' : E' →L[ℝ] F'} (hT : T.IsFredholm)
    (hT' : T'.IsFredholm) {K : E' →L[ℝ] F} (hK : IsCompactOperator K) (h : ∀ x, T (e x) = e' (T' x) + K x) :
    fredholmIndex T = fredholmIndex T' := by
  have hF : ((e' : F' →L[ℝ] F).comp T').IsFredholm := by
    have h1 := (IsFredholm.hasFiniteIndex hT').comp (HasFiniteIndex.equiv e'.toLinearEquiv)
    refine isFredholm_of_banach _ h1.finite_ker ?_ h1.finite_coker
    have : (((e' : F' →L[ℝ] F).comp T').range : Set F) = e' '' (T'.range : Set F') := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    rw [this]; exact e'.toHomeomorph.isClosedMap _ hT'.isClosed_range
  have e1 : T.comp (e : E' →L[ℝ] E) = (e' : F' →L[ℝ] F).comp T' + K := ContinuousLinearMap.ext h
  rw [← index_comp_equiv e hT, e1, fredholmIndex_add_isCompactOperator hF hK, index_equiv_comp e' hT']

end Algebra

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-! ### Operators with two ends -/

/-- **`Z(s,t) → S_±(t)` for `s → ±∞`**, together with all derivatives. -/
structure HasEnds (b : OrthonormalBasis (Fin n) ℝ V) (Sm Sp : C(S¹, V →L[ℝ] V)) (Z : Fin n → Fin n → ℝ × ℝ → ℝ) : Prop where
  coef : IsCoefMat Z
  end_p : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ r, ∀ i l (x : ℝ × ℝ), r ≤ x.1 → ∀ a a', a + a' ≤ k →
    |pD a a' (fun y => Z i l y + -1 * matS b Sp i l y) x| ≤ ε
  end_m : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ r, ∀ i l (x : ℝ × ℝ), x.1 ≤ -r → ∀ a a', a + a' ≤ k →
    |pD a a' (fun y => Z i l y + -1 * matS b Sm i l y) x| ≤ ε

/-- **The gap**: `A_+` has no eigenvalue in `(-Δ, 0)` and `A_-` none in `(0, Δ)`. -/
structure GapEnds (J : ComplexStr V) (Δ : ℝ) (Sm Sp : C(S¹, V →L[ℝ] V)) : Prop where
  symm_m : IsSymm Sm
  symm_p : IsSymm Sp
  smooth_m : IsLoopSmooth Sm
  smooth_p : IsLoopSmooth Sp
  gap_m : ∀ μ ∈ specSet (asymOp J Sm), μ ∉ Ioo 0 Δ
  gap_p : ∀ μ ∈ specSet (asymOp J Sp), μ ∉ Ioo (-Δ) 0

variable {Sm Sp Sm' Sp' : C(S¹, V →L[ℝ] V)} {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} {Δ : ℝ}

theorem GapEnds.mono (h : GapEnds J Δ Sm Sp) {Δ' : ℝ} (hΔ : Δ' ≤ Δ) : GapEnds J Δ' Sm Sp :=
  ⟨h.symm_m, h.symm_p, h.smooth_m, h.smooth_p, fun μ hμ hm => h.gap_m μ hμ ⟨hm.1, hm.2.trans_le hΔ⟩,
    fun μ hμ hm => h.gap_p μ hμ ⟨by linarith [hm.1], hm.2⟩⟩

theorem TwoEnds.hasEnds {P : Type*} {δ : ℕ → ℝ} (D : TwoEnds J b P δ) (p : P) : HasEnds b D.Sm D.Sp (D.Z p) :=
  ⟨D.isCoef p, fun k ε hε => (D.end_p k ε hε).imp fun _ h i l => h p i l, fun k ε hε => (D.end_m k ε hε).imp fun _ h i l => h p i l⟩

theorem TwoEnds.gapEnds {P : Type*} {δ : ℕ → ℝ} (D : TwoEnds J b P δ) : GapEnds J D.Δ D.Sm D.Sp :=
  ⟨D.symm_m, D.symm_p, D.smooth_m, D.smooth_p, D.gap_m, D.gap_p⟩

/-- The data `TwoEnds` of one operator. -/
def HasEnds.twoEnds (h : HasEnds b Sm Sp Z) (hg : GapEnds J Δ Sm Sp) {δ : ℕ → ℝ} (h0 : ∀ m, 0 < δ m) (h1 : ∀ m, δ m < Δ) :
    TwoEnds J b Unit δ where
  Sp := Sp
  Sm := Sm
  symm_p := hg.symm_p
  symm_m := hg.symm_m
  smooth_p := hg.smooth_p
  smooth_m := hg.smooth_m
  Δ := Δ
  pos := h0
  lt := h1
  gap_p := hg.gap_p
  gap_m := hg.gap_m
  Z _ := Z
  isCoef _ := h.coef
  bdd k := (IsCoefMat.exists_ckLe h.coef k).imp fun _ hC _ => hC.2
  end_p k ε hε := (h.end_p k ε hε).imp fun _ h _ => h
  end_m k ε hε := (h.end_m k ε hε).imp fun _ h _ => h

/-- An increasing sequence of weights which begins with `δ < δ'`. -/
def wtSeq (Δ δ δ' : ℝ) : ℕ → ℝ
  | 0 => δ
  | m + 1 => Δ - (Δ - δ') / (m + 1)

theorem wtSeq_spec {Δ δ δ' : ℝ} (h0 : 0 < δ) (h1 : δ < δ') (h2 : δ' < Δ) : StrictMono (wtSeq Δ δ δ') ∧ (∀ m, 0 < wtSeq Δ δ δ' m) ∧
    (∀ m, wtSeq Δ δ δ' m < Δ) ∧ wtSeq Δ δ δ' 1 = δ' := by
  have e1 : wtSeq Δ δ δ' 1 = δ' := by simp [wtSeq]
  have hm : StrictMono (wtSeq Δ δ δ') := strictMono_nat_of_lt_succ fun m => by
    rcases m with _ | m
    · rw [show (0 : ℕ) + 1 = 1 from rfl, e1]; exact h1
    · have : (Δ - δ') / (((m + 1 : ℕ) : ℝ) + 1) < (Δ - δ') / ((m : ℝ) + 1) :=
        div_lt_div_of_pos_left (by linarith) (by positivity) (by push_cast; linarith)
      simp only [wtSeq]; linarith
  refine ⟨hm, fun m => lt_of_lt_of_le (show 0 < wtSeq Δ δ δ' 0 from h0) (hm.monotone (Nat.zero_le m)), fun m => ?_, e1⟩
  rcases m with _ | m
  · exact h1.trans h2
  · have : 0 < (Δ - δ') / ((m : ℝ) + 1) := div_pos (by linarith) (by positivity)
    simp only [wtSeq]; linarith

/-- One more derivative and a larger weight do not change the index. -/
theorem HasEnds.step (h : HasEnds b Sm Sp Z) (hg : GapEnds J Δ Sm Sp) (ℓ : ℕ) {δ δ' : ℝ} (h0 : 0 < δ) (h1 : δ < δ') (h2 : δ' < Δ) :
    (dOp ℓ h0.le (matJ b J) Z h.coef).IsFredholm ∧ fredholmIndex (dOp (ℓ + 1) (h0.trans h1).le (matJ b J) Z h.coef) =
      fredholmIndex (dOp ℓ h0.le (matJ b J) Z h.coef) := by
  obtain ⟨a1, a2, a3, a4⟩ := wtSeq_spec h0 h1 h2
  have h3 := ((h.twoEnds hg a2 a3).isScFredholm ℓ a1 ()).2
  refine ⟨(h3 0).1, ?_⟩
  have h4 := (h3 1).2
  have key : ∀ {d : ℝ} (hd : 0 ≤ d) (e : d = δ'), fredholmIndex (dOp (ℓ + 1) hd (matJ b J) Z h.coef) =
      fredholmIndex (dOp (ℓ + 1) (h0.trans h1).le (matJ b J) Z h.coef) := fun hd e => by subst e; rfl
  exact (key _ a4).symm.trans h4

/-- **The operator is Fredholm, with an index independent of `δ ∈ (0, Δ)` and of `ℓ`.** -/
theorem HasEnds.fredholm (h : HasEnds b Sm Sp Z) (hg : GapEnds J Δ Sm Sp) (ℓ ℓ' : ℕ) {δ δ' : ℝ} (h0 : 0 < δ) (h1 : δ < Δ)
    (h0' : 0 < δ') (h1' : δ' < Δ) : (dOp ℓ h0.le (matJ b J) Z h.coef).IsFredholm ∧
      fredholmIndex (dOp ℓ h0.le (matJ b J) Z h.coef) = fredholmIndex (dOp ℓ' h0'.le (matJ b J) Z h.coef) := by
  have key : ∀ (k ℓ : ℕ) {δ δ' : ℝ} (h0 : 0 < δ) (h1 : δ < δ') (_ : δ' < Δ),
      fredholmIndex (dOp (ℓ + (k + 1)) (h0.trans h1).le (matJ b J) Z h.coef) = fredholmIndex (dOp ℓ h0.le (matJ b J) Z h.coef) := by
    intro k
    induction k with
    | zero => exact fun ℓ δ δ' h0 h1 h2 => (h.step hg ℓ h0 h1 h2).2
    | succ k ih =>
      intro ℓ δ δ' h0 h1 h2
      obtain ⟨d, d1, d2⟩ := exists_between h1
      have e1 := ih (ℓ + 1) (h0.trans d1) d2 h2
      have e2 := (h.step hg ℓ h0 d1 (d2.trans h2)).2
      have e3 : ∀ {q q' : ℕ} (_ : q = q'), fredholmIndex (dOp q (h0.trans h1).le (matJ b J) Z h.coef) =
        fredholmIndex (dOp q' (h0.trans h1).le (matJ b J) Z h.coef) := fun e => by subst e; rfl
      exact (e3 (by ring)).trans (e1.trans e2)
  obtain ⟨d, d1, d2⟩ := exists_between h1
  refine ⟨(h.step hg ℓ h0 d1 d2).1, ?_⟩
  obtain ⟨d, d1, d2⟩ := exists_between (max_lt h1 h1')
  have e1 := key ℓ' ℓ h0 ((le_max_left _ _).trans_lt d1) d2
  have e2 := key ℓ ℓ' h0' ((le_max_right _ _).trans_lt d1) d2
  have e3 : ∀ {q q' : ℕ} (_ : q = q'), fredholmIndex (dOp q (h0.trans ((le_max_left _ _).trans_lt d1)).le (matJ b J) Z h.coef) =
    fredholmIndex (dOp q' (h0.trans ((le_max_left _ _).trans_lt d1)).le (matJ b J) Z h.coef) := fun e => by subst e; rfl
  exact e1.symm.trans ((e3 (by ring)).trans e2)

/-! ### Homotopies -/

/-- `(1 - τ) Z + τ Z'`. -/
def mixZ (τ : ℝ) (Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ) (i l : Fin n) (x : ℝ × ℝ) : ℝ := (1 - τ) * Z i l x + τ * Z' i l x

theorem isCoef_mixZ (hZ : IsCoefMat Z) (hZ' : IsCoefMat Z') (τ : ℝ) : IsCoefMat (mixZ τ Z Z') := fun i l =>
  ((IsCoef.const _).mul (hZ i l)).add ((IsCoef.const _).mul (hZ' i l))

theorem pD_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a a' : ℕ) (x : ℝ × ℝ) :
    pD a a' (fun y => c * f y) x = c * pD a a' f x := by
  have hD : ∀ (v : ℝ × ℝ) {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → (fun y => fderiv ℝ (fun y => c * f y) y v) = fun y => c * fderiv ℝ f y v :=
    fun v f hf => funext fun y => by
      rw [fderiv_const_mul (hf.differentiable (by simp) y)]; rfl
  have hs : ∀ (v : ℝ × ℝ) {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun y => fderiv ℝ f y v := fun v f hf =>
    (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hit : ∀ (v : ℝ × ℝ) (j : ℕ) {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f →
      (fun g : ℝ × ℝ → ℝ => fun z => fderiv ℝ g z v)^[j] (fun y => c * f y) =
        (fun y => c * (fun g : ℝ × ℝ → ℝ => fun z => fderiv ℝ g z v)^[j] f y) ∧
          ContDiff ℝ ∞ ((fun g : ℝ × ℝ → ℝ => fun z => fderiv ℝ g z v)^[j] f) := fun v j => by
    induction j with
    | zero => exact fun hf => ⟨rfl, hf⟩
    | succ j ih =>
      intro f hf
      obtain ⟨h1, h2⟩ := ih hf
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
      exact ⟨hD v h2, hs v h2⟩
  obtain ⟨h1, h2⟩ := hit (0, 1) a' hf
  have h3 := (hit (1, 0) a h2).1
  change (fun g : ℝ × ℝ → ℝ => fun z => fderiv ℝ g z (1, 0))^[a] ((fun g : ℝ × ℝ → ℝ => fun z => fderiv ℝ g z (0, 1))^[a'] _) x = _
  rw [h1, h3]; rfl

/-- `(1 - τ) S + τ S'`. -/
def mixS (τ : ℝ) (S S' : C(S¹, V →L[ℝ] V)) : C(S¹, V →L[ℝ] V) := (1 - τ) • S + τ • S'

theorem mixS_apply (τ : ℝ) (S S' : C(S¹, V →L[ℝ] V)) (x : S¹) (v : V) : mixS τ S S' x v = (1 - τ) • S x v + τ • S' x v := rfl

theorem mixS_zero (S S' : C(S¹, V →L[ℝ] V)) : mixS 0 S S' = S := by rw [mixS]; simp

theorem mixS_one (S S' : C(S¹, V →L[ℝ] V)) : mixS 1 S S' = S' := by rw [mixS]; simp

theorem mixS_self (τ : ℝ) (S : C(S¹, V →L[ℝ] V)) : mixS τ S S = S := by rw [mixS, ← add_smul]; simp

theorem matS_mixS (τ : ℝ) (S S' : C(S¹, V →L[ℝ] V)) : matS b (mixS τ S S') = mixZ τ (matS b S) (matS b S') := by
  funext i l x
  rw [matS, mixS_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right]; rfl

theorem IsSymm.mix {S S' : C(S¹, V →L[ℝ] V)} (h : IsSymm S) (h' : IsSymm S') (τ : ℝ) : IsSymm (mixS τ S S') := fun x u v => by
  rw [mixS_apply, mixS_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, h, h']

theorem IsLoopSmooth.mix {S S' : C(S¹, V →L[ℝ] V)} (h : IsLoopSmooth S) (h' : IsLoopSmooth S') (τ : ℝ) : IsLoopSmooth (mixS τ S S') :=
  (contDiff_const.smul h).add (contDiff_const.smul h')

/-- Convex combinations converge to the convex combinations of the ends. -/
theorem HasEnds.mix (h : HasEnds b Sm Sp Z) (h' : HasEnds b Sm' Sp' Z') (hs : IsLoopSmooth Sm ∧ IsLoopSmooth Sp)
    (hs' : IsLoopSmooth Sm' ∧ IsLoopSmooth Sp') (τ : ℝ) : HasEnds b (mixS τ Sm Sm') (mixS τ Sp Sp') (mixZ τ Z Z') := by
  have key : ∀ {S S' : C(S¹, V →L[ℝ] V)}, IsLoopSmooth S → IsLoopSmooth S' → ∀ {x : ℝ × ℝ} {ε : ℝ} (i l : Fin n) (a a' : ℕ), 0 < ε →
      |pD a a' (fun y => Z i l y + -1 * matS b S i l y) x| ≤ ε / (|1 - τ| + |τ| + 1) →
      |pD a a' (fun y => Z' i l y + -1 * matS b S' i l y) x| ≤ ε / (|1 - τ| + |τ| + 1) →
      |pD a a' (fun y => mixZ τ Z Z' i l y + -1 * matS b (mixS τ S S') i l y) x| ≤ ε := fun {S S'} hS hS' x ε i l a a' hε k1 k2 => by
    have c1 : IsCoef fun y => Z i l y + -1 * matS b S i l y := (h.coef i l).add ((IsCoef.const _).mul (isCoef_matS hS i l))
    have c2 : IsCoef fun y => Z' i l y + -1 * matS b S' i l y := (h'.coef i l).add ((IsCoef.const _).mul (isCoef_matS hS' i l))
    have e : (fun y => mixZ τ Z Z' i l y + -1 * matS b (mixS τ S S') i l y) = fun y =>
        (1 - τ) * (Z i l y + -1 * matS b S i l y) + τ * (Z' i l y + -1 * matS b S' i l y) := by
      funext y; rw [matS_mixS]; simp only [mixZ]; ring
    have e2 := congrFun (pD_add_fun ((IsCoef.const (1 - τ)).mul c1).smPer.1 ((IsCoef.const τ).mul c2).smPer.1 a a') x
    rw [e]
    refine (congrArg abs e2).trans_le ?_
    rw [Pi.add_apply, pD_const_mul _ c1.smPer.1, pD_const_mul _ c2.smPer.1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    set q := |1 - τ| + |τ| + 1
    have hq : 0 < q := by positivity
    have e3 := mul_le_mul_of_nonneg_left k1 (abs_nonneg (1 - τ))
    have e4 := mul_le_mul_of_nonneg_left k2 (abs_nonneg τ)
    have e5 : (|1 - τ| + |τ|) * (ε / q) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hq]
      have : ε * q = ε * (|1 - τ| + |τ|) + ε := by ring
      linarith
    linarith
  have hq : 0 < |1 - τ| + |τ| + 1 := by positivity
  refine ⟨isCoef_mixZ h.coef h'.coef τ, fun k ε hε => ?_, fun k ε hε => ?_⟩
  · obtain ⟨r, hr⟩ := h.end_p k _ (div_pos hε hq)
    obtain ⟨r', hr'⟩ := h'.end_p k _ (div_pos hε hq)
    exact ⟨max r r', fun i l x hx a a' ha => key hs.2 hs'.2 i l a a' hε (hr i l x ((le_max_left _ _).trans hx) a a' ha)
      (hr' i l x ((le_max_right _ _).trans hx) a a' ha)⟩
  · obtain ⟨r, hr⟩ := h.end_m k _ (div_pos hε hq)
    obtain ⟨r', hr'⟩ := h'.end_m k _ (div_pos hε hq)
    exact ⟨max r r', fun i l x hx a a' ha => key hs.1 hs'.1 i l a a' hε (hr i l x (hx.trans (neg_le_neg (le_max_left _ _))) a a' ha)
      (hr' i l x (hx.trans (neg_le_neg (le_max_right _ _))) a a' ha)⟩

theorem dOp_mixZ {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (J' : Fin n → Fin n → ℝ) (hZ : IsCoefMat Z) (hZ' : IsCoefMat Z') (τ : ℝ) :
    dOp m hδ J' (mixZ τ Z Z') (isCoef_mixZ hZ hZ' τ) = (1 - τ) • dOp m hδ J' Z hZ + τ • dOp m hδ J' Z' hZ' := by
  refine ContinuousLinearMap.ext fun u => funext fun k => ?_
  have e : ∀ l, mulF m hδ (mixZ τ Z Z' k l) (isCoef_mixZ hZ hZ' τ k l) (lowH m hδ (u l)) =
      (1 - τ) • mulF m hδ (Z k l) (hZ k l) (lowH m hδ (u l)) + τ • mulF m hδ (Z' k l) (hZ' k l) (lowH m hδ (u l)) := fun l => by
    rw [mulF_add_coef ((IsCoef.const (1 - τ)).mul (hZ k l)) ((IsCoef.const τ).mul (hZ' k l)) (isCoef_mixZ hZ hZ' τ k l) fun x => rfl,
      mulF_smul_coef (1 - τ) (hZ k l) _ fun x => rfl, mulF_smul_coef τ (hZ' k l) _ fun x => rfl]
  change _ = (1 - τ) • dOp m hδ J' Z hZ u k + τ • dOp m hδ J' Z' hZ' u k
  simp only [dOp_apply, tOp_apply, e, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  have e1 : ∀ w : H m hδ, w = (1 - τ) • w + τ • w := fun w => by rw [← add_smul]; simp
  conv_lhs => rw [e1 (dsH m hδ (u k)), e1 (∑ l, J' k l • dtH m hδ (u l))]
  simp only [Finset.smul_sum]
  abel

/-- **Homotopy invariance**: the index along `(1 - τ) Z + τ Z'`. -/
theorem index_homotopy (h : HasEnds b Sm Sp Z) (h' : HasEnds b Sm' Sp' Z')
    (hg : ∀ τ ∈ Icc (0 : ℝ) 1, GapEnds J Δ (mixS τ Sm Sm') (mixS τ Sp Sp')) (ℓ : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Δ) :
    fredholmIndex (dOp ℓ h0.le (matJ b J) Z h.coef) = fredholmIndex (dOp ℓ h0.le (matJ b J) Z' h'.coef) := by
  have g0 := hg 0 ⟨le_rfl, zero_le_one⟩
  have g1 := hg 1 ⟨zero_le_one, le_rfl⟩
  rw [mixS_zero, mixS_zero] at g0
  rw [mixS_one, mixS_one] at g1
  set T : Icc (0 : ℝ) 1 → (Fin n → H (ℓ + 1) h0.le) →L[ℝ] (Fin n → H ℓ h0.le) := fun τ =>
    (1 - (τ : ℝ)) • dOp ℓ h0.le (matJ b J) Z h.coef + (τ : ℝ) • dOp ℓ h0.le (matJ b J) Z' h'.coef with hT
  have hc : Continuous T := by
    have h2 : Continuous fun τ : Icc (0 : ℝ) 1 => (1 - (τ : ℝ)) := continuous_const.sub continuous_subtype_val
    exact (h2.smul continuous_const).add (continuous_subtype_val.smul continuous_const)
  have hF : ∀ τ, (T τ).IsFredholm := fun τ => by
    have := ((h.mix h' ⟨g0.smooth_m, g0.smooth_p⟩ ⟨g1.smooth_m, g1.smooth_p⟩ τ).fredholm (hg τ τ.2) ℓ ℓ h0 h1 h0 h1).1
    rwa [dOp_mixZ] at this
  have key := index_eq_of_family hc hF ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩
  simpa [hT] using key

/-! ### Concatenation -/

/-- A matrix which is equal to `S_±` for large `|s|`. -/
theorem hasEnds_of_eq (hZ : IsCoefMat Z) {L : ℝ} (hm : ∀ i l x, x.1 < -L → Z i l x = matS b Sm i l x)
    (hp : ∀ i l x, L < x.1 → Z i l x = matS b Sp i l x) : HasEnds b Sm Sp Z := by
  refine ⟨hZ, fun k ε hε => ⟨L + 1, fun i l x hx a a' _ => ?_⟩, fun k ε hε => ⟨L + 1, fun i l x hx a a' _ => ?_⟩⟩
  · rw [pD_eq_zero_of_isOpen (U := {y : ℝ × ℝ | L < y.1}) (isOpen_lt continuous_const continuous_fst)
      (fun y hy => by rw [hp i l y hy]; ring) a a' (show L < x.1 by linarith), abs_zero]
    exact hε.le
  · rw [pD_eq_zero_of_isOpen (U := {y : ℝ × ℝ | y.1 < -L}) (isOpen_lt continuous_fst continuous_const)
      (fun y hy => by rw [hm i l y hy]; ring) a a' (show x.1 < -L by linarith), abs_zero]
    exact hε.le

theorem hasEnds_const (hs : IsLoopSmooth S) : HasEnds b S S (matS b S) :=
  hasEnds_of_eq (L := 0) (isCoef_matS hs) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

/-- A matrix which vanishes for `|s| > L` gives a compact operator `H^{k+1,δ} → H^{k,δ}`. -/
theorem isCompactOperator_mulMat_lowH {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {B : Fin n → Fin n → ℝ × ℝ → ℝ} (hB : IsCoefMat B) {L : ℝ}
    (h0 : ∀ i l x, L < |x.1| → B i l x = 0) :
    IsCompactOperator ((mulMat k hδ B hB).comp
      (ContinuousLinearMap.pi fun l => (lowH k hδ).comp (ContinuousLinearMap.proj l) : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ))) := by
  have hδ' : 0 ≤ δ + 1 := by linarith
  have h1 : ∀ i, IsCompactOperator ((inclH hδ hδ' (Nat.le_succ k) (by linarith)).comp ((ContinuousLinearMap.proj i).comp
      ((mulMat (k + 1) hδ' B hB).comp (raiseN isCutoff_stdCutoff L (k + 1) hδ hδ' n)))) := fun i =>
    (isCompactOperator_inclH hδ hδ' (by linarith)).comp_clm _
  have h2 : IsCompactOperator (fun u => fun i => (inclH hδ hδ' (Nat.le_succ k) (by linarith)).comp ((ContinuousLinearMap.proj i).comp
      ((mulMat (k + 1) hδ' B hB).comp (raiseN isCutoff_stdCutoff L (k + 1) hδ hδ' n))) u : (Fin n → H (k + 1) hδ) → (Fin n → H k hδ)) := by
    choose K hK hK' using h1
    exact ⟨Set.univ.pi K, isCompact_univ_pi hK, by
      have : ⋂ i, (fun u => (inclH hδ hδ' (Nat.le_succ k) (by linarith)).comp ((ContinuousLinearMap.proj i).comp
        ((mulMat (k + 1) hδ' B hB).comp (raiseN isCutoff_stdCutoff L (k + 1) hδ hδ' n))) u) ⁻¹' K i ∈
          𝓝 (0 : Fin n → H (k + 1) hδ) := (iInter_mem).2 hK'
      refine mem_of_superset this fun u hu i _ => mem_iInter.1 hu i⟩
  convert! h2 using 1
  funext u i
  have h3 := inclH_mulMat_raise isCutoff_stdCutoff L hδ hδ' hB h0 (Nat.le_succ k) (by linarith) u i
  refine Eq.trans ?_ h3.symm
  change mulMat k hδ B hB (fun l => lowH k hδ (u l)) i = _
  simp only [lowH_eq_inclH]

/-- The angle of the rotation: `0` for `s ≤ -1`, `π/2` for `s ≥ 1`. -/
def rotAng (s : ℝ) : ℝ := Real.pi / 2 * stdCutoff (-s)

theorem contDiff_rotAng : ContDiff ℝ ∞ rotAng := contDiff_const.mul (isCutoff_stdCutoff.smooth.comp contDiff_neg)

theorem rotAng_left {s : ℝ} (hs : s ≤ -1) : rotAng s = 0 := by
  rw [rotAng, isCutoff_stdCutoff.zero_of_ge (by linarith), mul_zero]

theorem rotAng_right {s : ℝ} (hs : 1 ≤ s) : rotAng s = Real.pi / 2 := by
  rw [rotAng, isCutoff_stdCutoff.one_of_le _ (by linarith), mul_one]

theorem expEnds_cosA : ExpEnds (fun s => Real.cos (rotAng s)) 1 0 0 0 where
  smooth := Real.contDiff_cos.comp contDiff_rotAng
  right s hs := by rw [rotAng_right hs.le]; simp
  left s hs := by rw [rotAng_left hs.le]; simp

theorem expEnds_sinA : ExpEnds (fun s => Real.sin (rotAng s)) 0 0 1 0 where
  smooth := Real.contDiff_sin.comp contDiff_rotAng
  right s hs := by rw [rotAng_right hs.le]; simp
  left s hs := by rw [rotAng_left hs.le]; simp

theorem mult_cosA (l : ℕ) : Mult l fun s => Real.cos (rotAng s) := expEnds_cosA.mult l

theorem mult_sinA (l : ℕ) : Mult l fun s => Real.sin (rotAng s) := expEnds_sinA.mult l

section Rot

variable {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)

theorem cut_sq (u : Fin n → H k hδ) : cutN n k hδ _ mult_cosA (cutN n k hδ _ mult_cosA u) +
    cutN n k hδ _ mult_sinA (cutN n k hδ _ mult_sinA u) = u := funext fun i => H.ext_ae (by
  rw [Pi.add_apply, map_add]
  simp only [cutN_apply]
  filter_upwards [val_mulF (isCoef_of_s mult_cosA) (mulF k hδ _ (isCoef_of_s mult_cosA) (u i)), val_mulF (isCoef_of_s mult_cosA) (u i),
    val_mulF (isCoef_of_s mult_sinA) (mulF k hδ _ (isCoef_of_s mult_sinA) (u i)), val_mulF (isCoef_of_s mult_sinA) (u i),
    Lp.coeFn_add (valCLM k hδ (mulF k hδ _ (isCoef_of_s mult_cosA) (mulF k hδ _ (isCoef_of_s mult_cosA) (u i))))
      (valCLM k hδ (mulF k hδ _ (isCoef_of_s mult_sinA) (mulF k hδ _ (isCoef_of_s mult_sinA) (u i))))] with x h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h1, h2, h3, h4]
  linear_combination (valCLM k hδ (u i) x) * Real.sin_sq_add_cos_sq (rotAng x.1))

theorem cut_comm (u : Fin n → H k hδ) : cutN n k hδ _ mult_cosA (cutN n k hδ _ mult_sinA u) =
    cutN n k hδ _ mult_sinA (cutN n k hδ _ mult_cosA u) := funext fun i =>
  mulF_comm (isCoef_of_s mult_cosA) (isCoef_of_s mult_sinA) (u i)

variable (n k) in
/-- **The rotation** `(u, v) ↦ (c u - σ v, σ u + c v)`, `c = cos φ(s)`, `σ = sin φ(s)`. -/
def rotE : ((Fin n → H k hδ) × (Fin n → H k hδ)) ≃L[ℝ] ((Fin n → H k hδ) × (Fin n → H k hδ)) :=
  let c := cutN n k hδ _ mult_cosA
  let σ := cutN n k hδ _ mult_sinA
  let p₁ := ContinuousLinearMap.fst ℝ (Fin n → H k hδ) (Fin n → H k hδ)
  let p₂ := ContinuousLinearMap.snd ℝ (Fin n → H k hδ) (Fin n → H k hδ)
  ContinuousLinearEquiv.equivOfInverse ((c.comp p₁ - σ.comp p₂).prod (σ.comp p₁ + c.comp p₂))
    ((c.comp p₁ + σ.comp p₂).prod (c.comp p₂ - σ.comp p₁))
    (fun w => Prod.ext (by
        change c (c w.1 - σ w.2) + σ (σ w.1 + c w.2) = w.1
        rw [map_sub, map_add, cut_comm hδ w.2]
        have := cut_sq hδ w.1
        change c (c w.1) + σ (σ w.1) = w.1 at this
        exact Eq.trans (by abel) this)
      (by
        change c (σ w.1 + c w.2) - σ (c w.1 - σ w.2) = w.2
        rw [map_sub, map_add, cut_comm hδ w.1]
        have := cut_sq hδ w.2
        change c (c w.2) + σ (σ w.2) = w.2 at this
        exact Eq.trans (by abel) this))
    (fun w => Prod.ext (by
        change c (c w.1 + σ w.2) - σ (c w.2 - σ w.1) = w.1
        rw [map_sub, map_add, cut_comm hδ w.2]
        have := cut_sq hδ w.1
        change c (c w.1) + σ (σ w.1) = w.1 at this
        exact Eq.trans (by abel) this)
      (by
        change σ (c w.1 + σ w.2) + c (c w.2 - σ w.1) = w.2
        rw [map_sub, map_add, cut_comm hδ w.1]
        have := cut_sq hδ w.2
        change c (c w.2) + σ (σ w.2) = w.2 at this
        exact Eq.trans (by abel) this))

theorem rotE_apply (w : (Fin n → H k hδ) × (Fin n → H k hδ)) : rotE n k hδ w =
    (cutN n k hδ _ mult_cosA w.1 - cutN n k hδ _ mult_sinA w.2, cutN n k hδ _ mult_sinA w.1 + cutN n k hδ _ mult_cosA w.2) := rfl

/-- The commutator with a cut-off function which is constant for `|s| > 1`. -/
theorem commMat_zero {χ : ℝ → ℝ} {Am Ap : ℝ} (hχ : ExpEnds χ Am 0 Ap 0) {Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ}
    (hm : Am = 0 ∨ ∀ i l x, x.1 < -1 → Z₁ i l x = Z₂ i l x) (hp : Ap = 0 ∨ ∀ i l x, 1 < x.1 → Z₁ i l x = Z₂ i l x)
    (i l : Fin n) (x : ℝ × ℝ) (hx : 1 < |x.1|) : commMat χ Z₁ Z₂ i l x = 0 := by
  have hd : ∀ {U : Set ℝ} {q : ℝ}, IsOpen U → x.1 ∈ U → (∀ s ∈ U, χ s = q) → Ds (fun x : ℝ × ℝ => χ x.1) x = 0 := fun {U q} hU hx h => by
    have : (fun x : ℝ × ℝ => χ x.1) =ᶠ[𝓝 x] fun _ => q := by
      filter_upwards [(hU.preimage continuous_fst).mem_nhds hx] with y hy using h _ hy
    rw [Ds, this.fderiv_eq]; simp
  rw [commMat]
  rcases lt_abs.1 hx with h | h
  · rw [hd isOpen_Ioi (show x.1 ∈ Ioi (1 : ℝ) from h) (q := Ap) fun s hs => by rw [hχ.right s hs]; simp]
    rcases hp with rfl | hp
    · rw [hχ.right _ h]; simp
    · rw [hp i l x h]; simp
  · have h' : x.1 < -1 := by linarith
    rw [hd isOpen_Iio (show x.1 ∈ Iio (-1 : ℝ) from h') (q := Am) fun s hs => by rw [hχ.left s hs]; simp]
    rcases hm with rfl | hm
    · rw [hχ.left _ h']; simp
    · rw [hm i l x h']; simp

/-- **Concatenation.**  `Z₁ = Z₀` for `s ≥ -1`, `Z₂ = Z₀` for `s ≤ 1`, `Z₃ = Z₁ + Z₂ - Z₀`. -/
theorem index_concat (J' : Fin n → Fin n → ℝ) {Z₀ Z₁ Z₂ Z₃ : Fin n → Fin n → ℝ × ℝ → ℝ} (h₀ : IsCoefMat Z₀) (h₁ : IsCoefMat Z₁)
    (h₂ : IsCoefMat Z₂) (h₃ : IsCoefMat Z₃) (e₁ : ∀ i l x, -1 ≤ x.1 → Z₁ i l x = Z₀ i l x) (e₂ : ∀ i l x, x.1 ≤ 1 → Z₂ i l x = Z₀ i l x)
    (e₃ : ∀ i l x, Z₃ i l x = Z₁ i l x + Z₂ i l x - Z₀ i l x) (F₀ : (dOp k hδ J' Z₀ h₀).IsFredholm) (F₁ : (dOp k hδ J' Z₁ h₁).IsFredholm)
    (F₂ : (dOp k hδ J' Z₂ h₂).IsFredholm) (F₃ : (dOp k hδ J' Z₃ h₃).IsFredholm) :
    fredholmIndex (dOp k hδ J' Z₁ h₁) + fredholmIndex (dOp k hδ J' Z₂ h₂) =
      fredholmIndex (dOp k hδ J' Z₃ h₃) + fredholmIndex (dOp k hδ J' Z₀ h₀) := by
  have k1 := isCompactOperator_mulMat_lowH (k := k) hδ (isCoef_commMat mult_cosA h₁ h₃) (commMat_zero expEnds_cosA
    (Or.inr fun i l x hx => by rw [e₃, e₂ i l x (by linarith)]; ring) (Or.inl rfl))
  have k2 := isCompactOperator_mulMat_lowH (k := k) hδ (isCoef_commMat mult_sinA h₁ h₀) (commMat_zero expEnds_sinA (Or.inl rfl)
    (Or.inr fun i l x hx => e₁ i l x (by linarith)))
  have k3 := isCompactOperator_mulMat_lowH (k := k) hδ (isCoef_commMat mult_sinA h₂ h₃) (commMat_zero expEnds_sinA (Or.inl rfl)
    (Or.inr fun i l x hx => by rw [e₃, e₁ i l x (by linarith)]; ring))
  have k4 := isCompactOperator_mulMat_lowH (k := k) hδ (isCoef_commMat mult_cosA h₂ h₀) (commMat_zero expEnds_cosA
    (Or.inr fun i l x hx => e₂ i l x (by linarith)) (Or.inl rfl))
  set K₁ := (mulMat k hδ _ (isCoef_commMat mult_cosA h₁ h₃)).comp
      (ContinuousLinearMap.pi fun l => (lowH k hδ).comp (ContinuousLinearMap.proj l) : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ))
  set K₂ := (mulMat k hδ _ (isCoef_commMat mult_sinA h₁ h₀)).comp
      (ContinuousLinearMap.pi fun l => (lowH k hδ).comp (ContinuousLinearMap.proj l) : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ))
  set K₃ := (mulMat k hδ _ (isCoef_commMat mult_sinA h₂ h₃)).comp
      (ContinuousLinearMap.pi fun l => (lowH k hδ).comp (ContinuousLinearMap.proj l) : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ))
  set K₄ := (mulMat k hδ _ (isCoef_commMat mult_cosA h₂ h₀)).comp
      (ContinuousLinearMap.pi fun l => (lowH k hδ).comp (ContinuousLinearMap.proj l) : (Fin n → H (k + 1) hδ) →L[ℝ] (Fin n → H k hδ))
  set p₁ := ContinuousLinearMap.fst ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ)
  set p₂ := ContinuousLinearMap.snd ℝ (Fin n → H (k + 1) hδ) (Fin n → H (k + 1) hδ)
  have a1 : IsCompactOperator (K₁.comp p₁ - K₂.comp p₂) := (k1.comp_clm p₁).sub (k2.comp_clm p₂)
  have a2 : IsCompactOperator (K₃.comp p₁ + K₄.comp p₂) := (k3.comp_clm p₁).add (k4.comp_clm p₂)
  have hK : IsCompactOperator ((K₁.comp p₁ - K₂.comp p₂).prod (K₃.comp p₁ + K₄.comp p₂)) := by
    obtain ⟨C, hC, hC'⟩ := a1
    obtain ⟨C', hD, hD'⟩ := a2
    exact ⟨C ×ˢ C', hC.prod hD, by filter_upwards [hC', hD'] with x h1 h2 using ⟨h1, h2⟩⟩
  rw [← index_prodMap F₁ F₂, ← index_prodMap F₃ F₀]
  refine index_intertwine (rotE n (k + 1) hδ) (rotE n k hδ) (isFredholm_prodMap _ _ F₁ F₂) (isFredholm_prodMap _ _ F₃ F₀) hK fun w => ?_
  rw [rotE_apply, rotE_apply]
  refine Prod.ext ?_ ?_
  · change dOp k hδ J' Z₁ h₁ (cutN n (k + 1) hδ _ mult_cosA w.1 - cutN n (k + 1) hδ _ mult_sinA w.2) =
      (cutN n k hδ _ mult_cosA (dOp k hδ J' Z₃ h₃ w.1) - cutN n k hδ _ mult_sinA (dOp k hδ J' Z₀ h₀ w.2)) + (K₁ w.1 - K₂ w.2)
    rw [map_sub, dOp_cutN mult_cosA h₁ h₃, dOp_cutN mult_sinA h₁ h₀]
    change (_ + K₁ w.1) - (_ + K₂ w.2) = _
    abel
  · change dOp k hδ J' Z₂ h₂ (cutN n (k + 1) hδ _ mult_sinA w.1 + cutN n (k + 1) hδ _ mult_cosA w.2) =
      (cutN n k hδ _ mult_sinA (dOp k hδ J' Z₃ h₃ w.1) + cutN n k hδ _ mult_cosA (dOp k hδ J' Z₀ h₀ w.2)) + (K₃ w.1 + K₄ w.2)
    rw [map_add, dOp_cutN mult_sinA h₂ h₃, dOp_cutN mult_cosA h₂ h₀]
    change (_ + K₃ w.1) + (_ + K₄ w.2) = _
    abel

end Rot

/-! ### Loops without dependence on `s` -/

/-- **`ind D_S = - dim ker A_S`** on the weight `e^{δ|s|}`, if `0` is the only possible point of `σ(A_S)` in `[-δ, δ]`. -/
theorem index_const (ℓ : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (h0 : ∀ μ ∈ specSet (asymOp J S), |μ| ≤ δ → μ = 0) (hS : IsSymm S)
    (hs : IsLoopSmooth S) : fredholmIndex (dOp ℓ hδ0.le (matJ b J) (matS b S) (isCoef_matS hs)) = -(finrank ℝ (kerLoops J S) : ℤ) := by
  have := finiteDimensional_kerLoops (J := J) hS
  set E := (Fin n → H (ℓ + 1) hδ0.le)
  have f1 : HasFiniteIndex (LinearMap.inl ℝ E (kerLoops J S)) ∧
      linIndex (LinearMap.inl ℝ E (kerLoops J S)) = -(finrank ℝ (kerLoops J S) : ℤ) := by
    have hk : LinearMap.ker (LinearMap.inl ℝ E (kerLoops J S)) = ⊥ := LinearMap.ker_eq_bot.2 LinearMap.inl_injective
    have hr : LinearMap.range (LinearMap.inl ℝ E (kerLoops J S)) = LinearMap.ker (LinearMap.snd ℝ E (kerLoops J S)) := by
      rw [LinearMap.ker_snd]
    let e : ((E × kerLoops J S) ⧸ LinearMap.range (LinearMap.inl ℝ E (kerLoops J S))) ≃ₗ[ℝ] kerLoops J S :=
      (Submodule.quotEquivOfEq _ _ hr).trans ((LinearMap.snd ℝ E (kerLoops J S)).quotKerEquivOfSurjective LinearMap.snd_surjective)
    refine ⟨⟨by rw [hk]; infer_instance, e.symm.finiteDimensional⟩, ?_⟩
    unfold linIndex
    rw [hk, finrank_bot, e.finrank_eq, Nat.cast_zero, zero_sub]
  have h1 := linIndex_comp f1.1 (HasFiniteIndex.equiv (dIsoC b ℓ hδ0 h0 hS hs isCutoff_stdCutoff).toLinearEquiv)
  rw [linIndex_equiv, add_zero, f1.2] at h1
  rw [← h1, fredholmIndex]
  congr 1
  refine LinearMap.ext fun u => ?_
  change _ = dIsoC b ℓ hδ0 h0 hS hs isCutoff_stdCutoff (u, 0)
  rw [dIsoC_apply, dOpC_apply, map_zero, add_zero]; rfl

end SFT.Fredholm
