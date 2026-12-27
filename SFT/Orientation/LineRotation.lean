import SFT.Orientation.NeckCaps
import SFT.Orientation.CutChange
import SFT.Orientation.NeckGlueNear

/-!
# Rotations with two functions on the cylinder

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*.

For functions `c`, `s` on `ℝ × S¹` with `c² + s² = 1` which are constant near the two ends, the map `(x, y) ↦ (c x + s y, c y - s x)` is an isomorphism of `H^{k,d} × H^{k,d}`.

* `IsLnOp T Y`: the operator `T` is `∂_s + J ∂_t + Y(s, t)`.
* **`LnRot.near`**: the rotation takes `T₁ ⊕ T₂` to `T₃ ⊕ T₄` up to a compact operator, if at the ends the coefficients agree where the functions do not vanish.
* **`LnRot.glue_eq`**: two rotations with angles between `0` and `π/2` which have this property act in the same way on orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-! ## 1. Functions which are constant near the ends -/

/-- **A coefficient which is constant for `s < -L` and for `s > L`.** -/
structure EndFn (c : ℝ × ℝ → ℝ) (a b : ℝ) : Prop where
  coef : IsCoef c
  ends : ∃ L : ℝ, (∀ p : ℝ × ℝ, p.1 < -L → c p = a) ∧ ∀ p : ℝ × ℝ, L < p.1 → c p = b

theorem EndFn.of_smooth {c : ℝ × ℝ → ℝ} {a b L : ℝ} (hs : ContDiff ℝ ∞ c) (hp : ∀ s t, c (s, t + 1) = c (s, t)) (hm : ∀ p : ℝ × ℝ, p.1 < -L → c p = a) (hM : ∀ p : ℝ × ℝ, L < p.1 → c p = b) : EndFn c a b :=
  ⟨isCoef_of_ends hs hp hm hM, L, hm, hM⟩

theorem EndFn.const (a : ℝ) : EndFn (fun _ => a) a a := ⟨IsCoef.const a, 0, fun _ _ => rfl, fun _ _ => rfl⟩

theorem EndFn.refl {c : ℝ × ℝ → ℝ} {a b : ℝ} (h : EndFn c a b) : EndFn (fun p => c (-p)) b a := by
  obtain ⟨L, h1, h2⟩ := h.ends
  refine .of_smooth (L := L) (h.coef.smPer.1.comp contDiff_neg) (fun s t => ?_) (fun p hp => h2 _ (by change L < -p.1; linarith)) fun p hp => h1 _ (by change -p.1 < -L; linarith)
  have := h.coef.smPer.2 (-s) (-t - 1)
  rw [sub_add_cancel] at this
  change c (-s, -(t + 1)) = c (-s, -t)
  rw [this]; congr 2; ring

/-- The multiplication with a coefficient. -/
def mulC {c : ℝ × ℝ → ℝ} (hc : IsCoef c) (k : ℕ) (hd : 0 ≤ d) : Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd := ContinuousLinearMap.pi fun i => (mulF k hd c hc).comp (ContinuousLinearMap.proj i)

theorem val_mulC (hk : 2 ≤ k) {c : ℝ × ℝ → ℝ} (hc : IsCoef c) (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (mulC hc k hd u) p = c p • Mdl.val hk u p := Mdl.ext_inner fun i => by
  rw [Mdl.inner_val, inner_smul_right, Mdl.inner_val]; exact Mdl.evC_mulF hk hc (u i) p

theorem val_add' (hk : 2 ≤ k) (u v : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (u + v) p = Mdl.val hk u p + Mdl.val hk v p := map_add (Mdl.valL hk p) u v
theorem val_sub' (hk : 2 ≤ k) (u v : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (u - v) p = Mdl.val hk u p - Mdl.val hk v p := map_sub (Mdl.valL hk p) u v
theorem val_neg' (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (-u) p = -Mdl.val hk u p := map_neg (Mdl.valL hk p) u

/-! ## 2. The operators -/

/-- **The operator `∂_s + J ∂_t + Y`.** -/
structure IsLnOp (hk : 2 ≤ k) (J₀ : ComplexStr V) (T : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V k hd) (Y : ℝ × ℝ → V →L[ℝ] V) : Prop where
  coef : IsCoefMat (matG Y)
  val : ∀ u p, Mdl.val hk (T u) p = fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p (1, 0) + J₀.J (fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p (0, 1)) + Y p (Mdl.val (show 2 ≤ k + 1 by omega) u p)

theorem isLnOp_dOp (hk : 2 ≤ k) {Y : ℝ × ℝ → V →L[ℝ] V} {Z : Fin (finrank ℝ V) → Fin (finrank ℝ V) → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) (hY : ∀ i l p, matG Y i l p = Z i l p) : IsLnOp hk J₀ (dOp k hd (matJ (Mdl.bas V) J₀) Z hZ) Y :=
  ⟨fun i l => (funext (hY i l) : matG Y i l = Z i l) ▸ hZ i l, val_dOpG hk J₀ hZ hY⟩

/-- `Y` for the loops `S₁` for `s → -∞` and `S₂` for `s → ∞`. -/
def lnY (S₁ S₂ : SmLoop V) (p : ℝ × ℝ) : V →L[ℝ] V := stdCutoff (-0 + p.1) • S₁.1 (p.2 : S¹) + stdCutoff (0 - p.1) • S₂.1 (p.2 : S¹)

theorem isLnOp_canZ (hk : 2 ≤ k) (S₁ S₂ : SmLoop V) : IsLnOp hk J₀ (dOp k hd (matJ (Mdl.bas V) J₀) (SmLoop.canZ (Mdl.bas V) S₁ S₂ 0) (SmLoop.isCoef_canZ S₁ S₂ 0)) (lnY S₁ S₂) :=
  isLnOp_dOp hk _ fun i l p => by
    rw [matG, lnY, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, inner_add_right, inner_smul_right, inner_smul_right]; rfl

theorem isLnOp_loop (hk : 2 ≤ k) (S : SmLoop V) : IsLnOp hk J₀ (dOp k hd (matJ (Mdl.bas V) J₀) (matS (Mdl.bas V) S.1) (isCoef_matS S.2.2)) fun p => S.1 (p.2 : S¹) := isLnOp_dOp hk _ fun _ _ _ => rfl

theorem lnY_right (S₁ S₂ : SmLoop V) {p : ℝ × ℝ} (h : 1 < p.1) : lnY S₁ S₂ p = S₂.1 (p.2 : S¹) := by
  rw [lnY, isCutoff_stdCutoff.zero_of_ge (by linarith), isCutoff_stdCutoff.one_of_le _ (by linarith), zero_smul, zero_add, one_smul]
theorem lnY_left (S₁ S₂ : SmLoop V) {p : ℝ × ℝ} (h : p.1 < -1) : lnY S₁ S₂ p = S₁.1 (p.2 : S¹) := by
  rw [lnY, isCutoff_stdCutoff.zero_of_ge (show 1 ≤ 0 - p.1 by linarith), isCutoff_stdCutoff.one_of_le _ (by linarith), zero_smul, add_zero, one_smul]

/-- **The commutator** of a function and the operators. -/
theorem IsLnOp.compact_mulC (hk : 2 ≤ k) {T T' : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V k hd} {Y Y' : ℝ × ℝ → V →L[ℝ] V} (hT : IsLnOp hk J₀ T Y) (hT' : IsLnOp hk J₀ T' Y') {c : ℝ × ℝ → ℝ} {a b : ℝ} (hc : EndFn c a b)
    (h0 : ∃ L : ℝ, ∀ p : ℝ × ℝ, L < |p.1| → c p • (Y p - Y' p) = 0) : IsCompactOperator (T ∘L mulC hc.coef (k + 1) hd - mulC hc.coef k hd ∘L T') := by
  obtain ⟨L, hL⟩ := h0
  obtain ⟨M, hm, hM⟩ := hc.ends
  let N : ℝ × ℝ → V →L[ℝ] V := fun p => fderiv ℝ c p (1, 0) • ContinuousLinearMap.id ℝ V + fderiv ℝ c p (0, 1) • J₀.J + c p • (Y p - Y' p)
  have hZ : IsCoefMat (matG N) := fun i l => by
    have h := ((hc.coef.ds.mul (IsCoef.const ⟪Mdl.bas V i, Mdl.bas V l⟫)).add (hc.coef.dt.mul (IsCoef.const ⟪Mdl.bas V i, J₀.J (Mdl.bas V l)⟫))).add (hc.coef.mul ((hT.coef i l).add ((IsCoef.const (-1)).mul (hT'.coef i l))))
    refine cast (congrArg IsCoef (funext fun p => ?_)) h
    simp only [matG, N, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_sub_right, inner_smul_right, Ds, Dt]
    ring
  have h0 : ∀ i l (p : ℝ × ℝ), max L (max M 0) < |p.1| → matG N i l p = 0 := fun i l p h => by
    have e : N p = 0 := by
      have h1 := hL p ((le_max_left _ _).trans_lt h)
      have h2 := (le_max_left M 0).trans_lt ((le_max_right L _).trans_lt h)
      have e : ∃ r : ℝ, c =ᶠ[𝓝 p] fun _ => r := by
        rcases lt_abs.1 h2 with h3 | h3
        · refine ⟨b, ?_⟩
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h3] with q hq using hM q hq
        · refine ⟨a, ?_⟩
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (show p.1 < -M by linarith)] with q hq using hm q hq
      obtain ⟨r, e⟩ := e
      simp only [N, e.fderiv_eq, h1]; simp
    rw [matG, e, _root_.zero_apply, inner_zero_right]
  have key := isCompactOperator_mulMat_lowH hd hZ (k := k) h0
  refine cast (congrArg (fun T : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V k hd => IsCompactOperator T) (ContinuousLinearMap.ext fun u => Mdl.val_injective hk fun p => ?_)) key
  have hk1 : 2 ≤ k + 1 := by omega
  have hv : DifferentiableAt ℝ (Mdl.val hk1 u) p := (Mdl.contDiff_val (by omega) u).differentiable one_ne_zero p
  have hcd : DifferentiableAt ℝ c p := hc.coef.smPer.1.differentiable (by simp) p
  have e1 : ∀ w, fderiv ℝ (Mdl.val hk1 (mulC hc.coef (k + 1) hd u)) p w = c p • fderiv ℝ (Mdl.val hk1 u) p w + fderiv ℝ c p w • Mdl.val hk1 u p := fun w => by
    rw [show Mdl.val hk1 (mulC hc.coef (k + 1) hd u) = fun q => c q • Mdl.val hk1 u q from funext (val_mulC hk1 hc.coef u), fderiv_fun_smul hcd hv]; rfl
  refine Eq.trans ?_ (val_sub' hk (T (mulC hc.coef (k + 1) hd u)) (mulC hc.coef k hd (T' u)) p).symm
  rw [val_mulC, hT.val, hT'.val, e1, e1, val_mulC]
  have e3 : Mdl.val hk ((mulMat k hd (matG N) hZ).comp (ContinuousLinearMap.pi fun l => (lowH k hd).comp (ContinuousLinearMap.proj l) : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V k hd) u) p = N p (Mdl.val hk1 u p) := by
    refine Mdl.ext_inner fun i => ?_
    rw [Mdl.inner_val, Mdl.inner_clm (N p), ContinuousLinearMap.comp_apply, mulMat_apply, Mdl.evC_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Mdl.evC_mulF, Mdl.inner_val]
      exact congrArg (matG N i l p * ·) (Mdl.evC_lowH hk (u l) p)
  rw [e3]
  simp only [N, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
  module

/-- Two operators whose coefficients agree near the ends differ by a compact operator. -/
theorem IsLnOp.compact_sub (hk : 2 ≤ k) {T T' : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V k hd} {Y Y' : ℝ × ℝ → V →L[ℝ] V} (hT : IsLnOp hk J₀ T Y) (hT' : IsLnOp hk J₀ T' Y') (h0 : ∃ L : ℝ, ∀ p : ℝ × ℝ, L < |p.1| → Y p = Y' p) : IsCompactOperator (T - T') := by
  obtain ⟨L, hL⟩ := h0
  have h1 := hT.compact_mulC hk hT' (EndFn.const 1) ⟨L, fun p hp => by rw [hL p hp, sub_self, smul_zero]⟩
  have o : ∀ (m : ℕ) (hm : 2 ≤ m) (u : Mdl.Sp V m hd), mulC (IsCoef.const 1) m hd u = u := fun m hm u => Mdl.val_injective hm fun p => by rw [val_mulC, one_smul]
  refine cast (congrArg (fun T : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V k hd => IsCompactOperator T) (ContinuousLinearMap.ext fun u => ?_)) h1
  change T (mulC _ (k + 1) hd u) - mulC _ k hd (T' u) = T u - T' u
  rw [o _ (by omega), o _ hk]

/-- The operator is determined by the coefficients. -/
theorem IsLnOp.unique (hk : 2 ≤ k) {T T' : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V k hd} {Y : ℝ × ℝ → V →L[ℝ] V} (hT : IsLnOp hk J₀ T Y) (hT' : IsLnOp hk J₀ T' Y) : T = T' :=
  ContinuousLinearMap.ext fun u => Mdl.val_injective hk fun p => by rw [hT.val, hT'.val]

/-! ## 3. The rotations -/

/-- **The two functions of a rotation**, with the values `(c₋, s₋)` and `(c₊, s₊)` near the ends. -/
structure LnRot (c s : ℝ × ℝ → ℝ) (c₁ s₁ c₂ s₂ : ℝ) : Prop where
  fc : EndFn c c₁ c₂
  fs : EndFn s s₁ s₂
  sq : ∀ p, c p * c p + s p * s p = 1

namespace LnRot

variable {c s c' s' : ℝ × ℝ → ℝ} {c₁ s₁ c₂ s₂ c₁' s₁' c₂' s₂' : ℝ} (h : LnRot c s c₁ s₁ c₂ s₂) (h' : LnRot c' s' c₁' s₁' c₂' s₂')

/-- The map `(x, y) ↦ (c x + s y, c y - s x)`. -/
def toL (k : ℕ) (hd : 0 ≤ d) : (Mdl.Sp V k hd × Mdl.Sp V k hd) →L[ℝ] (Mdl.Sp V k hd × Mdl.Sp V k hd) :=
  (mulC h.fc.coef k hd ∘L ContinuousLinearMap.fst ℝ _ _ + mulC h.fs.coef k hd ∘L ContinuousLinearMap.snd ℝ _ _).prod (mulC h.fc.coef k hd ∘L ContinuousLinearMap.snd ℝ _ _ - mulC h.fs.coef k hd ∘L ContinuousLinearMap.fst ℝ _ _)

theorem toL_apply (q : Mdl.Sp V k hd × Mdl.Sp V k hd) : h.toL k hd q = (mulC h.fc.coef k hd q.1 + mulC h.fs.coef k hd q.2, mulC h.fc.coef k hd q.2 - mulC h.fs.coef k hd q.1) := rfl

theorem val_toL (hk : 2 ≤ k) (q : Mdl.Sp V k hd × Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (h.toL k hd q).1 p = c p • Mdl.val hk q.1 p + s p • Mdl.val hk q.2 p ∧ Mdl.val hk (h.toL k hd q).2 p = c p • Mdl.val hk q.2 p - s p • Mdl.val hk q.1 p := by
  rw [toL_apply]; exact ⟨by rw [val_add', val_mulC, val_mulC], by rw [val_sub', val_mulC, val_mulC]⟩

include h in
/-- The inverse rotation. -/
theorem symm : LnRot c (fun p => -s p) c₁ (-s₁) c₂ (-s₂) where
  fc := h.fc
  fs := by
    obtain ⟨L, h1, h2⟩ := h.fs.ends
    exact .of_smooth (L := L) h.fs.coef.smPer.1.neg (fun a b => by rw [h.fs.coef.smPer.2]) (fun p hp => by rw [h1 p hp]) fun p hp => by rw [h2 p hp]
  sq p := by rw [neg_mul_neg]; exact h.sq p

theorem symm_toL (hk : 2 ≤ k) (q : Mdl.Sp V k hd × Mdl.Sp V k hd) : h.symm.toL k hd (h.toL k hd q) = q ∧ h.toL k hd (h.symm.toL k hd q) = q := by
  have e : ∀ {c s : ℝ} {v w : V}, c * c + s * s = 1 → c • (c • v + s • w) - s • (c • w - s • v) = v ∧ c • (c • w - s • v) + s • (c • v + s • w) = w := fun {c s v w} e =>
    ⟨by linear_combination (norm := module) e • v, by linear_combination (norm := module) e • w⟩
  refine ⟨Prod.ext (Mdl.val_injective hk fun p => ?_) (Mdl.val_injective hk fun p => ?_), Prod.ext (Mdl.val_injective hk fun p => ?_) (Mdl.val_injective hk fun p => ?_)⟩
  · rw [(h.symm.val_toL hk _ p).1, (h.val_toL hk _ p).1, (h.val_toL hk _ p).2, neg_smul, ← sub_eq_add_neg]; exact (e (h.sq p)).1
  · rw [(h.symm.val_toL hk _ p).2, (h.val_toL hk _ p).1, (h.val_toL hk _ p).2, neg_smul, sub_neg_eq_add]; exact (e (h.sq p)).2
  · rw [(h.val_toL hk _ p).1, (h.symm.val_toL hk _ p).1, (h.symm.val_toL hk _ p).2, neg_smul, neg_smul]; linear_combination (norm := module) h.sq p • Mdl.val hk q.1 p
  · rw [(h.val_toL hk _ p).2, (h.symm.val_toL hk _ p).1, (h.symm.val_toL hk _ p).2, neg_smul, neg_smul]; linear_combination (norm := module) h.sq p • Mdl.val hk q.2 p

/-- **The rotation as an isomorphism.** -/
def toE (hk : 2 ≤ k) (hd : 0 ≤ d) : (Mdl.Sp V k hd × Mdl.Sp V k hd) ≃L[ℝ] (Mdl.Sp V k hd × Mdl.Sp V k hd) :=
  ContinuousLinearEquiv.equivOfInverse (h.toL k hd) (h.symm.toL k hd) (fun q => (h.symm_toL hk q).1) fun q => (h.symm_toL hk q).2

theorem toE_apply (hk : 2 ≤ k) (q : Mdl.Sp V k hd × Mdl.Sp V k hd) : h.toE hk hd q = h.toL k hd q := rfl

/-- **The rotation and the operators.** -/
theorem near (hk : 2 ≤ k) {T₁ T₂ T₃ T₄ : FredholmOp (Mdl.Sp V (k + 1) hd) (Mdl.Sp V k hd)} {Y₁ Y₂ Y₃ Y₄ : ℝ × ℝ → V →L[ℝ] V} (h₁ : IsLnOp hk J₀ T₁.1 Y₁) (h₂ : IsLnOp hk J₀ T₂.1 Y₂) (h₃ : IsLnOp hk J₀ T₃.1 Y₃) (h₄ : IsLnOp hk J₀ T₄.1 Y₄)
    (e : ∃ L : ℝ, ∀ p : ℝ × ℝ, L < |p.1| → c p • (Y₃ p - Y₁ p) = 0 ∧ s p • (Y₃ p - Y₂ p) = 0 ∧ c p • (Y₄ p - Y₂ p) = 0 ∧ s p • (Y₄ p - Y₁ p) = 0) :
    Near (h.toE (show 2 ≤ k + 1 by omega) hd) (h.toE hk hd) (prodOp T₁ T₂) (prodOp T₃ T₄) := by
  obtain ⟨L, e⟩ := e
  have a1 := (h₃.compact_mulC hk h₁ h.fc ⟨L, fun p hp => (e p hp).1⟩).comp_clm (ContinuousLinearMap.fst ℝ (Mdl.Sp V (k + 1) hd) (Mdl.Sp V (k + 1) hd))
  have a2 := (h₃.compact_mulC hk h₂ h.fs ⟨L, fun p hp => (e p hp).2.1⟩).comp_clm (ContinuousLinearMap.snd ℝ (Mdl.Sp V (k + 1) hd) (Mdl.Sp V (k + 1) hd))
  have a3 := (h₄.compact_mulC hk h₂ h.fc ⟨L, fun p hp => (e p hp).2.2.1⟩).comp_clm (ContinuousLinearMap.snd ℝ (Mdl.Sp V (k + 1) hd) (Mdl.Sp V (k + 1) hd))
  have a4 := (h₄.compact_mulC hk h₁ h.fs ⟨L, fun p hp => (e p hp).2.2.2⟩).comp_clm (ContinuousLinearMap.fst ℝ (Mdl.Sp V (k + 1) hd) (Mdl.Sp V (k + 1) hd))
  refine near_of_isCompact ?_
  refine (congrArg (fun f : (Mdl.Sp V (k + 1) hd × Mdl.Sp V (k + 1) hd) → Mdl.Sp V k hd × Mdl.Sp V k hd => IsCompactOperator f) (funext fun q => ?_)).mp (((a1.add a2).clm_comp (ContinuousLinearMap.inl ℝ (Mdl.Sp V k hd) (Mdl.Sp V k hd))).add ((a3.sub a4).clm_comp (ContinuousLinearMap.inr ℝ (Mdl.Sp V k hd) (Mdl.Sp V k hd))))
  change ((T₃.1 (mulC h.fc.coef (k + 1) hd q.1) - mulC h.fc.coef k hd (T₁.1 q.1) + (T₃.1 (mulC h.fs.coef (k + 1) hd q.2) - mulC h.fs.coef k hd (T₂.1 q.2)), (0 : Mdl.Sp V k hd)) + ((0 : Mdl.Sp V k hd), T₄.1 (mulC h.fc.coef (k + 1) hd q.2) - mulC h.fc.coef k hd (T₂.1 q.2) - (T₄.1 (mulC h.fs.coef (k + 1) hd q.1) - mulC h.fs.coef k hd (T₁.1 q.1)))) =
    (T₃.1 (mulC h.fc.coef (k + 1) hd q.1 + mulC h.fs.coef (k + 1) hd q.2), T₄.1 (mulC h.fc.coef (k + 1) hd q.2 - mulC h.fs.coef (k + 1) hd q.1)) - (mulC h.fc.coef k hd (T₁.1 q.1) + mulC h.fs.coef k hd (T₂.1 q.2), mulC h.fc.coef k hd (T₂.1 q.2) - mulC h.fs.coef k hd (T₁.1 q.1))
  rw [map_add, map_sub]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sub]; abel
  · simp only [Prod.snd_add, Prod.snd_sub]; abel

/-! ## 4. Two rotations -/

/-- The length of `(c + c', s + s')`. -/
def len (c s c' s' : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Real.sqrt ((c p + c' p) * (c p + c' p) + (s p + s' p) * (s p + s' p))

variable {h h'}

section Mid

variable (hp : ∀ p, 0 ≤ c p ∧ 0 ≤ s p) (hp' : ∀ p, 0 ≤ c' p ∧ 0 ≤ s' p)

include h h' hp hp' in
theorem len_pos (p : ℝ × ℝ) : 0 < (c p + c' p) * (c p + c' p) + (s p + s' p) * (s p + s' p) := by
  nlinarith [h.sq p, h'.sq p, mul_nonneg (hp p).1 (hp' p).1, mul_nonneg (hp p).2 (hp' p).2]

include h h' hp hp' in
theorem len_ne (p : ℝ × ℝ) : len c s c' s' p ≠ 0 := (Real.sqrt_pos.2 (len_pos (h := h) (h' := h') hp hp' p)).ne'

include h h' hp hp' in
theorem len_mul (p : ℝ × ℝ) : len c s c' s' p * len c s c' s' p = (c p + c' p) * (c p + c' p) + (s p + s' p) * (s p + s' p) := Real.mul_self_sqrt (len_pos (h := h) (h' := h') hp hp' p).le

include h h' hp hp' in
/-- **The rotation by the mean value of the angles.** -/
theorem mid : LnRot (fun p => (c p + c' p) / len c s c' s' p) (fun p => (s p + s' p) / len c s c' s' p) ((c₁ + c₁') / Real.sqrt ((c₁ + c₁') * (c₁ + c₁') + (s₁ + s₁') * (s₁ + s₁'))) ((s₁ + s₁') / Real.sqrt ((c₁ + c₁') * (c₁ + c₁') + (s₁ + s₁') * (s₁ + s₁')))
    ((c₂ + c₂') / Real.sqrt ((c₂ + c₂') * (c₂ + c₂') + (s₂ + s₂') * (s₂ + s₂'))) ((s₂ + s₂') / Real.sqrt ((c₂ + c₂') * (c₂ + c₂') + (s₂ + s₂') * (s₂ + s₂'))) := by
  have hl : ContDiff ℝ ∞ (len c s c' s') := ((((h.fc.coef.smPer.1.add h'.fc.coef.smPer.1).mul (h.fc.coef.smPer.1.add h'.fc.coef.smPer.1)).add ((h.fs.coef.smPer.1.add h'.fs.coef.smPer.1).mul (h.fs.coef.smPer.1.add h'.fs.coef.smPer.1)))).sqrt fun p => (len_pos (h := h) (h' := h') hp hp' p).ne'
  have hper : ∀ a b, len c s c' s' (a, b + 1) = len c s c' s' (a, b) := fun a b => by
    rw [len, len, h.fc.coef.smPer.2, h.fs.coef.smPer.2, h'.fc.coef.smPer.2, h'.fs.coef.smPer.2]
  obtain ⟨L₁, a1, a2⟩ := h.fc.ends
  obtain ⟨L₂, a3, a4⟩ := h.fs.ends
  obtain ⟨L₃, a5, a6⟩ := h'.fc.ends
  obtain ⟨L₄, a7, a8⟩ := h'.fs.ends
  set L := max (max L₁ L₂) (max L₃ L₄) with hL
  have l1 : L₁ ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : L₂ ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : L₃ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have l4 : L₄ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨.of_smooth (L := L) ((h.fc.coef.smPer.1.add h'.fc.coef.smPer.1).div hl (len_ne (h := h) (h' := h') hp hp')) (fun a b => ?_) (fun p q => ?_) fun p q => ?_, .of_smooth (L := L) ((h.fs.coef.smPer.1.add h'.fs.coef.smPer.1).div hl (len_ne (h := h) (h' := h') hp hp')) (fun a b => ?_) (fun p q => ?_) fun p q => ?_, fun p => ?_⟩
  · rw [hper, h.fc.coef.smPer.2, h'.fc.coef.smPer.2]
  · rw [len, a1 p (by linarith), a3 p (by linarith), a5 p (by linarith), a7 p (by linarith)]
  · rw [len, a2 p (by linarith), a4 p (by linarith), a6 p (by linarith), a8 p (by linarith)]
  · rw [hper, h.fs.coef.smPer.2, h'.fs.coef.smPer.2]
  · rw [len, a1 p (by linarith), a3 p (by linarith), a5 p (by linarith), a7 p (by linarith)]
  · rw [len, a2 p (by linarith), a4 p (by linarith), a6 p (by linarith), a8 p (by linarith)]
  · have hr := len_ne (h := h) (h' := h') hp hp' p
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, len_mul (h := h) (h' := h') hp hp']
    exact div_self (len_pos (h := h) (h' := h') hp hp' p).ne'

end Mid

/-- The product of two rotations. -/
theorem comp_eq (hk : 2 ≤ k) {a b a' b' e f e' f' : ℝ × ℝ → ℝ} {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : ℝ} (g₁ : LnRot a b x₁ x₂ x₃ x₄) (g₂ : LnRot a' b' y₁ y₂ y₃ y₄) (g₃ : LnRot e f z₁ z₂ z₃ z₄) (g₄ : LnRot e' f' w₁ w₂ w₃ w₄)
    (hr : ∀ p, a p * a' p - b p * b' p = e p * e' p - f p * f' p) (hi : ∀ p, a p * b' p + b p * a' p = e p * f' p + f p * e' p) (q : Mdl.Sp V k hd × Mdl.Sp V k hd) : g₁.toL k hd (g₂.toL k hd q) = g₃.toL k hd (g₄.toL k hd q) := by
  refine Prod.ext (Mdl.val_injective hk fun p => ?_) (Mdl.val_injective hk fun p => ?_)
  · rw [(g₁.val_toL hk _ p).1, (g₂.val_toL hk _ p).1, (g₂.val_toL hk _ p).2, (g₃.val_toL hk _ p).1, (g₄.val_toL hk _ p).1, (g₄.val_toL hk _ p).2]
    linear_combination (norm := module) hr p • Mdl.val hk q.1 p + hi p • Mdl.val hk q.2 p
  · rw [(g₁.val_toL hk _ p).2, (g₂.val_toL hk _ p).1, (g₂.val_toL hk _ p).2, (g₃.val_toL hk _ p).2, (g₄.val_toL hk _ p).1, (g₄.val_toL hk _ p).2]
    linear_combination (norm := module) hr p • Mdl.val hk q.2 p - hi p • Mdl.val hk q.1 p

/-- **Two rotations with angles between `0` and `π/2`** act in the same way on orientations. -/
theorem glue_eq (hk : 2 ≤ k) (hp : ∀ p, 0 ≤ c p ∧ 0 ≤ s p) (hp' : ∀ p, 0 ≤ c' p ∧ 0 ≤ s' p) {T₁ T₂ T₃ T₄ : FredholmOp (Mdl.Sp V (k + 1) hd) (Mdl.Sp V k hd)} {Y₁ Y₂ Y₃ Y₄ : ℝ × ℝ → V →L[ℝ] V} (h₁ : IsLnOp hk J₀ T₁.1 Y₁) (h₂ : IsLnOp hk J₀ T₂.1 Y₂) (h₃ : IsLnOp hk J₀ T₃.1 Y₃) (h₄ : IsLnOp hk J₀ T₄.1 Y₄)
    (e : ∃ L : ℝ, ∀ p : ℝ × ℝ, L < |p.1| → c p • (Y₃ p - Y₁ p) = 0 ∧ s p • (Y₃ p - Y₂ p) = 0 ∧ c p • (Y₄ p - Y₂ p) = 0 ∧ s p • (Y₄ p - Y₁ p) = 0)
    (e' : ∃ L : ℝ, ∀ p : ℝ × ℝ, L < |p.1| → c' p • (Y₃ p - Y₁ p) = 0 ∧ s' p • (Y₃ p - Y₂ p) = 0 ∧ c' p • (Y₄ p - Y₂ p) = 0 ∧ s' p • (Y₄ p - Y₁ p) = 0)
    (n : Near (h.toE (show 2 ≤ k + 1 by omega) hd) (h.toE hk hd) (prodOp T₁ T₂) (prodOp T₃ T₄)) (n' : Near (h'.toE (show 2 ≤ k + 1 by omega) hd) (h'.toE hk hd) (prodOp T₁ T₂) (prodOp T₃ T₄)) (r : Or (prodOp T₁ T₂)) : glue n r = glue n' r := by
  have hm' := mid (h := h) (h' := h') hp hp'
  have nm := hm'.near hk h₁ h₂ h₃ h₄ (by
    obtain ⟨L, e⟩ := e
    obtain ⟨L', e'⟩ := e'
    refine ⟨max L L', fun p hq => ?_⟩
    obtain ⟨x1, x2, x3, x4⟩ := e p ((le_max_left _ _).trans_lt hq)
    obtain ⟨y1, y2, y3, y4⟩ := e' p ((le_max_right _ _).trans_lt hq)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_eq_inv_mul, mul_smul, add_smul, x1, y1, add_zero, smul_zero]
    · rw [div_eq_inv_mul, mul_smul, add_smul, x2, y2, add_zero, smul_zero]
    · rw [div_eq_inv_mul, mul_smul, add_smul, x3, y3, add_zero, smul_zero]
    · rw [div_eq_inv_mul, mul_smul, add_smul, x4, y4, add_zero, smul_zero])
  have hr : ∀ p, (c p + c' p) / len c s c' s' p * ((c p + c' p) / len c s c' s' p) - (s p + s' p) / len c s c' s' p * ((s p + s' p) / len c s c' s' p) = c' p * c p - s' p * s p := fun p => by
    have l0 := len_ne (h := h) (h' := h') hp hp' p
    have l1 := len_mul (h := h) (h' := h') hp hp' p
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_iff (mul_ne_zero l0 l0), l1]
    linear_combination (-(c p * c p - s p * s p)) * h'.sq p - (c' p * c' p - s' p * s' p) * h.sq p - (c p * c' p - s p * s' p) * (h.sq p + h'.sq p)
  have hi : ∀ p, (c p + c' p) / len c s c' s' p * ((s p + s' p) / len c s c' s' p) + (s p + s' p) / len c s c' s' p * ((c p + c' p) / len c s c' s' p) = c' p * s p + s' p * c p := fun p => by
    have l0 := len_ne (h := h) (h' := h') hp hp' p
    have l1 := len_mul (h := h) (h' := h') hp hp' p
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_iff (mul_ne_zero l0 l0), l1]
    linear_combination (-(2 * c p * s p)) * h'.sq p - (2 * c' p * s' p) * h.sq p - (c p * s' p + s p * c' p) * (h.sq p + h'.sq p)
  have key : ∀ (m : ℕ) (hm : 2 ≤ m) (v : Mdl.Sp V m hd × Mdl.Sp V m hd), h'.toE hm hd v = hm'.toE hm hd ((h.toE hm hd).symm (hm'.toE hm hd v)) := fun m hm v => by
    obtain ⟨w, rfl⟩ := (h.toE hm hd).surjective v
    have h1 : hm'.toE hm hd (h.toE hm hd w) = h.toE hm hd (hm'.toE hm hd w) := comp_eq hm hm' h h hm' (fun p => by ring) (fun p => by ring) w
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
    exact (comp_eq hm hm' hm' h' h hr hi w).symm
  exact glue_eq_of_mid n n' nm (key _ _) (key _ hk) r

end LnRot

end SFT.Orientation
