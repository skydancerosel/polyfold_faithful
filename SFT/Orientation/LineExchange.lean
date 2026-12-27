import SFT.Orientation.LineRotation
import SFT.Orientation.StackOrder
import SFT.Orientation.TotGlueComm

/-!
# The trivial cylinder on the line

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*.

The operator `∂_s + J ∂_t + S(t)` on `ℝ × S¹` is obtained from the operator with the loop `0` by an exchange at the positive end, with the orientation `o`, and then by one at the negative end, with the orientation `o⁻`.

* `spliceOr_first`: the first exchange gives the orientation `o` of the operator with the loop `0` for `s → -∞` and `S` for `s → ∞`.
* `spliceOr_second`: the second one gives the orientation which one has from the gluing of the two caps.
* **`glue_lineUnit`**: together with the complex orientation of the constants, which are opposite at the two ends, this is `1 ⊗ 1*`.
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

/-! ## 1. Two exchanges in a coordinate -/

section Abstract

variable {X F P R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
  {T T' : FredholmOp X F} {U Z D : FredholmOp P R} {A : P ≃L[ℝ] X} {Γ : R ≃L[ℝ] F}

/-- The map `(z, u) ↦ (-u, z)`. -/
def turnE (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] : (P × P) ≃L[ℝ] (P × P) := (ContinuousLinearEquiv.prodComm ℝ P P).trans ((ContinuousLinearEquiv.neg ℝ (M := P)).prodCongr (.refl ℝ P))

theorem turnE_apply (q : P × P) : turnE P q = (-q.2, q.1) := rfl

theorem near_turn (Z D : FredholmOp P R) : Near (turnE P) (turnE R) (prodOp Z D) (prodOp D Z) := near_of_eq fun q => Prod.ext (map_neg D.1 q.2) rfl

/-- The sign of this map. -/
theorem glue_turn (z : Or Z) (r : Or D) : glue (near_turn Z D) (sumRay z r) = sgn (par Z * par D + par D) (sumRay r z) := by
  have n1 := near_of_eq (swap_sum₀ D Z)
  have e2 : ∀ v, (prodOp D Z).1 ((ContinuousLinearEquiv.neg ℝ (M := P)).prodCongr (ContinuousLinearEquiv.refl ℝ P) v) = (ContinuousLinearEquiv.neg ℝ (M := R)).prodCongr (ContinuousLinearEquiv.refl ℝ R) ((prodOp D Z).1 v) := fun v => Prod.ext (map_neg D.1 v.1) rfl
  have n2 := near_of_eq e2
  refine (glue_glue n1 n2 (near_turn Z D) _).symm.trans ?_
  rw [glue_eq_conjOr n1 (swap_sum₀ D Z), glue_eq_conjOr n2 e2, sumRay_swap, conjOr_sgn, conjOr_neg_left, sgn_sgn]

/-- **An exchange which is, in the coordinates `A` and `i`, a turn after a map `G`** which takes `t ⊕ u` to `z ⊕ r`. -/
theorem spliceOr_coord {P' R' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P'] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R'] {T₀ : FredholmOp P R} {U' Z' : FredholmOp P' R'} {M : Splice X P' X P'} {M' : Splice F R' F R'} {i : P ≃L[ℝ] P'} {i' : R ≃L[ℝ] R'}
    (h : SpliceCpt M M' T U' T' Z') {G : (P × P) ≃L[ℝ] (P × P)} {G' : (R × R) ≃L[ℝ] (R × R)} (eA : ∀ x y, M.equiv (A x, i y) = (A (-(G (x, y)).2), i (G (x, y)).1)) (eΓ : ∀ x y, M'.equiv (Γ x, i' y) = (Γ (-(G' (x, y)).2), i' (G' (x, y)).1))
    (e₁ : Near A Γ T₀ T) (e₂ : Near A Γ D T') (iU : Near i i' U U') (iZ : Near i i' Z Z') (n : Near G G' (prodOp T₀ U) (prodOp Z D)) (hZ : Even (par Z)) {t : Or T₀} {u : Or U} {z : Or Z} {r : Or D} {j : ℕ} (hn : glue n (sumRay t u) = sgn j (sumRay z r)) (hj : Even (j + par D + par U)) :
    spliceOr h (glue e₁ t) (glue iU u) = sumRay (glue e₂ r) (glue iZ z) := by
  have m1 := e₁.sum iU
  have m2 := e₂.sum iZ
  have a1 := m1.trans h.near
  have a2 := n.trans (near_turn Z D)
  have a3 := a2.trans m2
  have k : glue a1 (sumRay t u) = glue a3 (sumRay t u) := glue_congr a1 a3 (fun v => eA v.1 v.2) (fun v => eΓ v.1 v.2) _
  rw [← glue_glue m1 h.near a1, glue_sum e₁ iU m1, ← glue_glue a2 m2 a3, ← glue_glue n (near_turn Z D) a2, hn, glue_sgn, glue_turn, glue_sgn, glue_sgn, glue_sum e₂ iZ m2, sgn_sgn] at k
  rw [spliceOr, k, sgn_sgn]
  refine sgn_of_even ?_ _
  have h1 := hZ.mul_right (par D)
  have h2 := iU.even_par
  rw [Nat.even_iff] at *
  omega

end Abstract

/-! ## 2. The exchange at the positive end -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {S : SmLoop V}

theorem isLnOp_capF (hk : 2 ≤ k) (a : CapGap J₀ S d) : IsLnOp hk J₀ (capF a k).1 (lnY (Mdl.zeroLoop V) S) := isLnOp_canZ hk _ _

theorem isLnOp_revF (hk : 2 ≤ k) (b : CapGap J₀ S.neg d) : IsLnOp hk J₀ (revF hk b).1 (lnY S (Mdl.zeroLoop V)) := isLnOp_canZ hk _ _

theorem zeroLoop_apply (t : S¹) : (Mdl.zeroLoop V).1 t = 0 := rfl

/-- The map `(x, y) ↦ (x, y)` as a rotation. -/
theorem lnRot_one : LnRot (fun _ => 1) (fun _ => 0) 1 0 1 0 := ⟨EndFn.const 1, EndFn.const 0, fun _ => by norm_num⟩

theorem lnRot_one_apply (hk : 2 ≤ k) (q : Mdl.Sp V k hd × Mdl.Sp V k hd) : lnRot_one.toE hk hd q = q := Prod.ext
  (Mdl.val_injective hk fun p => by rw [LnRot.toE_apply, (lnRot_one.val_toL hk q p).1, one_smul, zero_smul, add_zero])
  (Mdl.val_injective hk fun p => by rw [LnRot.toE_apply, (lnRot_one.val_toL hk q p).2, one_smul, zero_smul, sub_zero])

variable {c s : ℝ × ℝ → ℝ}

/-- **The rotation at the positive end**: `(x, y) ↦ (s x + c y, s y - c x)` with `c = 0` for `s → ∞` preserves `C_0 ⊕ C_S` and its orientations. -/
theorem glue_first (hk : 2 ≤ k) {c₁ s₁ s₂ : ℝ} (h : LnRot s c s₁ c₁ s₂ 0) (hp : ∀ p, 0 ≤ s p ∧ 0 ≤ c p) (z : CapGap J₀ (Mdl.zeroLoop V) d) (a : CapGap J₀ S d) :
    ∃ n : Near (h.toE (show 2 ≤ k + 1 by omega) a.pos.le) (h.toE hk a.pos.le) (prodOp (capF z k) (capF a k)) (prodOp (capF z k) (capF a k)), ∀ r, glue n r = r := by
  have o1 := isLnOp_capF hk z
  have o2 := isLnOp_capF hk a
  have e : ∃ L : ℝ, ∀ p : ℝ × ℝ, L < |p.1| → s p • (lnY (Mdl.zeroLoop V) (Mdl.zeroLoop V) p - lnY (Mdl.zeroLoop V) (Mdl.zeroLoop V) p) = 0 ∧ c p • (lnY (Mdl.zeroLoop V) (Mdl.zeroLoop V) p - lnY (Mdl.zeroLoop V) S p) = 0 ∧ s p • (lnY (Mdl.zeroLoop V) S p - lnY (Mdl.zeroLoop V) S p) = 0 ∧ c p • (lnY (Mdl.zeroLoop V) S p - lnY (Mdl.zeroLoop V) (Mdl.zeroLoop V) p) = 0 := by
    obtain ⟨L, -, h2⟩ := h.fs.ends
    refine ⟨max L 1, fun p hq => ?_⟩
    rcases lt_abs.1 hq with h1 | h1
    · have h3 := h2 p ((le_max_left _ _).trans_lt h1)
      rw [h3]; simp
    · have h3 : p.1 < -1 := by linarith [le_max_right L 1]
      rw [lnY_left _ _ h3, lnY_left _ _ h3, sub_self, smul_zero, smul_zero]; exact ⟨rfl, rfl, rfl, rfl⟩
  have n := h.near hk (T₁ := capF z k) (T₂ := capF a k) (T₃ := capF z k) (T₄ := capF a k) o1 o2 o1 o2 e
  have e' : ∃ L : ℝ, ∀ p : ℝ × ℝ, L < |p.1| → (1 : ℝ) • (lnY (Mdl.zeroLoop V) (Mdl.zeroLoop V) p - lnY (Mdl.zeroLoop V) (Mdl.zeroLoop V) p) = 0 ∧ (0 : ℝ) • (lnY (Mdl.zeroLoop V) (Mdl.zeroLoop V) p - lnY (Mdl.zeroLoop V) S p) = 0 ∧ (1 : ℝ) • (lnY (Mdl.zeroLoop V) S p - lnY (Mdl.zeroLoop V) S p) = 0 ∧ (0 : ℝ) • (lnY (Mdl.zeroLoop V) S p - lnY (Mdl.zeroLoop V) (Mdl.zeroLoop V) p) = 0 :=
    ⟨0, fun p _ => by simp⟩
  have n' := lnRot_one.near hk (T₁ := capF z k) (T₂ := capF a k) (T₃ := capF z k) (T₄ := capF a k) o1 o2 o1 o2 e'
  refine ⟨n, fun r => ?_⟩
  rw [LnRot.glue_eq hk hp (fun _ => ⟨zero_le_one, le_rfl⟩) o1 o2 o1 o2 e e' n n' r, glue_congr n' (near_id _) (fun v => lnRot_one_apply (by omega) v) (fun v => lnRot_one_apply hk v), glue_refl]

section First

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T T' : FredholmOp X F}
  {P' R' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P'] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R'] {U' Z' : FredholmOp P' R'} {M : Splice X P' X P'} {M' : Splice F R' F R'}

/-- **The exchange at the positive end** gives the orientation `o` itself. -/
theorem spliceOr_first (hk : 2 ≤ k) {c₁ s₁ s₂ : ℝ} (h : LnRot s c s₁ c₁ s₂ 0) (hp : ∀ p, 0 ≤ s p ∧ 0 ≤ c p) (z : CapGap J₀ (Mdl.zeroLoop V) d) (a : CapGap J₀ S d)
    {A : Mdl.Sp V (k + 1) a.pos.le ≃L[ℝ] X} {Γ : Mdl.Sp V k a.pos.le ≃L[ℝ] F} {i : Mdl.Sp V (k + 1) a.pos.le ≃L[ℝ] P'} {i' : Mdl.Sp V k a.pos.le ≃L[ℝ] R'} (hs : SpliceCpt M M' T U' T' Z')
    (eA : ∀ x y, M.equiv (A x, i y) = (A (-(h.toL (k + 1) a.pos.le (x, y)).2), i (h.toL (k + 1) a.pos.le (x, y)).1)) (eΓ : ∀ x y, M'.equiv (Γ x, i' y) = (Γ (-(h.toL k a.pos.le (x, y)).2), i' (h.toL k a.pos.le (x, y)).1))
    (e₁ : Near A Γ (capF z k) T) (e₂ : Near A Γ (capF a k) T') (iU : Near i i' (capF a k) U') (iZ : Near i i' (capF z k) Z') (o : Or (capF a k)) : spliceOr hs (glue e₁ (zeroOr hk z)) (glue iU o) = sumRay (glue e₂ o) (glue iZ (zeroOr hk z)) := by
  obtain ⟨n, hn⟩ := glue_first hk h hp z a
  exact spliceOr_coord hs eA eΓ e₁ e₂ iU iZ n (even_par_zero hk z) (j := 0) ((hn _).trans (sgn_of_even Even.zero _).symm) (by rw [zero_add]; exact Even.add_self _)

end First

/-! ## 3. The exchange at the negative end -/

/-- **The map of the two caps** without a shift: `(x, y) ↦ (c x + s y~, c y~ - s x)`. -/
def rotRefl {c₁ s₁ c₂ s₂ : ℝ} (h : LnRot c s c₁ s₁ c₂ s₂) (hk : 2 ≤ k) (hd : 0 ≤ d) (e : Mdl.Sp V k hd ≃L[ℝ] Mdl.Sp V k hd) : (Mdl.Sp V k hd × Mdl.Sp V k hd) ≃L[ℝ] (Mdl.Sp V k hd × Mdl.Sp V k hd) :=
  ((ContinuousLinearEquiv.refl ℝ _).prodCongr e).trans (h.toE hk hd)

/-- The functions of `neckMatrix_rot`. -/
theorem lnRot_neck : LnRot (fun p => mC (fun _ => 0) rotAng 1 p.1) (fun p => mS (fun _ => 0) rotAng 1 p.1) 1 0 0 1 := by
  have h := neckMatrix_rot
  refine ⟨.of_smooth (L := 1) ((h.smooth_mC 1).comp contDiff_fst) (fun _ _ => rfl) (fun p hp => fc_left h (by linarith)) fun p hp => fc_right h (by linarith), .of_smooth (L := 1) ((h.smooth_mS 1).comp contDiff_fst) (fun _ _ => rfl) (fun p hp => fs_left h (by linarith)) fun p hp => fs_right h (by linarith), fun p => ?_⟩
  rw [mC, mS, mul_zero, Real.exp_zero, one_mul, one_mul, ← _root_.sq, ← _root_.sq]; simp

theorem lnRot_neck_pos (p : ℝ × ℝ) : 0 ≤ mC (fun _ => 0) rotAng 1 p.1 ∧ 0 ≤ mS (fun _ => 0) rotAng 1 p.1 := ⟨neckMatrix_rot.mC_nonneg p.1, (neckMatrix_pos (s := p.1) neckMatrix_rot ⟨zero_le_one, le_rfl⟩).1⟩

/-- The gluing map of the caps without a shift. -/
theorem capHat_zero (hk : 2 ≤ k) (e : Mdl.Sp V k hd ≃L[ℝ] Mdl.Sp V k hd) (q : Mdl.Sp V k hd × Mdl.Sp V k hd) : capHat (finrank ℝ V) k hd neckMatrix_rot e 0 (q.2, q.1) = rotRefl lnRot_neck hk hd e q := by
  have h1 : capHat (finrank ℝ V) k hd neckMatrix_rot e 0 (q.2, q.1) = mulM (finrank ℝ V) k hd neckMatrix_rot (q.1, e q.2) := by
    rw [capHat_apply, B_apply, neg_zero, shN_zero, shN_zero]
  rw [h1]
  refine Prod.ext (Mdl.val_injective hk fun p => ?_) (Mdl.val_injective hk fun p => ?_)
  · exact (val_mulM' hk neckMatrix_rot _ p).1.trans (lnRot_neck.val_toL hk (q.1, e q.2) p).1.symm
  · exact (val_mulM' hk neckMatrix_rot _ p).2.trans (lnRot_neck.val_toL hk (q.1, e q.2) p).2.symm

section Second

variable (hk : 2 ≤ k) (z : CapGap J₀ (Mdl.zeroLoop V) d) (a : CapGap J₀ S d) (b : CapGap J₀ S.neg d) {D : FredholmOp (Mdl.Sp V (k + 1) a.pos.le) (Mdl.Sp V k a.pos.le)} (hD : IsLnOp hk J₀ D.1 fun p => S.1 (p.2 : S¹))

include hD in
/-- The coefficients at the ends. -/
theorem second_ends {s₁ c₂ : ℝ} (h : LnRot c s c₂ 0 0 s₁) : ∃ L : ℝ, ∀ p : ℝ × ℝ, L < |p.1| → c p • (lnY (Mdl.zeroLoop V) (Mdl.zeroLoop V) p - lnY (Mdl.zeroLoop V) S p) = 0 ∧ s p • (lnY (Mdl.zeroLoop V) (Mdl.zeroLoop V) p - lnY S (Mdl.zeroLoop V) p) = 0 ∧
    c p • (S.1 (p.2 : S¹) - lnY S (Mdl.zeroLoop V) p) = 0 ∧ s p • (S.1 (p.2 : S¹) - lnY (Mdl.zeroLoop V) S p) = 0 := by
  obtain ⟨L, -, h1⟩ := h.fc.ends
  obtain ⟨L', h2, -⟩ := h.fs.ends
  refine ⟨max (max L L') 1, fun p hq => ?_⟩
  have l1 : L ≤ max (max L L') 1 := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : L' ≤ max (max L L') 1 := (le_max_right _ _).trans (le_max_left _ _)
  have l3 := le_max_right (max L L') 1
  rcases lt_abs.1 hq with h3 | h3
  · have h4 : 1 < p.1 := by linarith
    rw [h1 p (by linarith), lnY_right _ _ h4, lnY_right _ _ h4, lnY_right _ _ h4, sub_self, sub_self]; simp
  · have h4 : p.1 < -1 := by linarith
    rw [h2 p (by linarith), lnY_left _ _ h4, lnY_left _ _ h4, lnY_left _ _ h4, sub_self, sub_self]; simp

include hD in
theorem near_rotRefl {s₁ c₂ : ℝ} (h : LnRot c s c₂ 0 0 s₁) : Near (rotRefl h (show 2 ≤ k + 1 by omega) a.pos.le (reflE _ (k + 1) a.pos.le)) (rotRefl h hk a.pos.le (reflE' _ k a.pos.le)) (prodOp (capF a k) (capF b k)) (prodOp (capF z k) D) :=
  ((near_id (capF a k)).sum (near_of_eq (revF_refl hk b))).trans (h.near hk (T₁ := capF a k) (T₂ := revF hk b) (T₃ := capF z k) (T₄ := D) (isLnOp_capF hk a) (isLnOp_revF hk b) (isLnOp_capF hk z) hD (second_ends hk a hD h))

/-- Any two such maps act in the same way. -/
theorem glue_rotRefl {s₁ c₂ s₁' c₂' : ℝ} {c' s' : ℝ × ℝ → ℝ} (h : LnRot c s c₂ 0 0 s₁) (h' : LnRot c' s' c₂' 0 0 s₁') (hp : ∀ p, 0 ≤ c p ∧ 0 ≤ s p) (hp' : ∀ p, 0 ≤ c' p ∧ 0 ≤ s' p) (r : Or (prodOp (capF a k) (capF b k))) :
    glue (near_rotRefl hk z a b hD h) r = glue (near_rotRefl hk z a b hD h') r := by
  have m1 := (near_id (capF a k)).sum (near_of_eq (revF_refl hk b))
  have n := h.near hk (T₁ := capF a k) (T₂ := revF hk b) (T₃ := capF z k) (T₄ := D) (isLnOp_capF hk a) (isLnOp_revF hk b) (isLnOp_capF hk z) hD (second_ends hk a hD h)
  have n' := h'.near hk (T₁ := capF a k) (T₂ := revF hk b) (T₃ := capF z k) (T₄ := D) (isLnOp_capF hk a) (isLnOp_revF hk b) (isLnOp_capF hk z) hD (second_ends hk a hD h')
  refine (glue_glue m1 n (near_rotRefl hk z a b hD h) r).symm.trans (Eq.trans ?_ (glue_glue m1 n' (near_rotRefl hk z a b hD h') r))
  exact LnRot.glue_eq hk hp hp' (isLnOp_capF hk a) (isLnOp_revF hk b) (isLnOp_capF hk z) hD (second_ends hk a hD h) (second_ends hk a hD h') n n' _

include hk hD in
/-- The gluing map of the caps and the operator `D`. -/
theorem near_capHat₀ : Near (capHat (finrank ℝ V) (k + 1) a.pos.le neckMatrix_rot (reflE _ _ _) 0) (capHat (finrank ℝ V) k a.pos.le neckMatrix_rot (reflE' _ _ _) 0) (prodOp (capF b k) (capF a k)) (prodOp (capF z k) D) := by
  have n0 := near_of_eq (swap_sum₀ (capF a k) (capF b k))
  have n1 := near_rotRefl hk z a b hD lnRot_neck
  have n2 := n0.trans n1
  exact Near.congr n2 (fun q => (capHat_zero (show 2 ≤ k + 1 by omega) (reflE _ (k + 1) a.pos.le) (q.2, q.1)).symm) fun q => (capHat_zero hk (reflE' _ k a.pos.le) (q.2, q.1)).symm

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T T' : FredholmOp X F}
  {P' R' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P'] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R'] {U' Z' : FredholmOp P' R'} {M : Splice X P' X P'} {M' : Splice F R' F R'}

include hk z hD in
theorem par_second : Even (par (capF a k) + par (capF b k) + par D) := by
  have h1 := Near.even_par (near_rotRefl hk z a b hD lnRot_neck)
  rw [par_sum, par_sum] at h1
  have h2 := even_par_zero hk z
  rw [Nat.even_iff] at *; omega

include hk in
/-- The reflection of `C_0`. -/
theorem refl_zero (u : Mdl.Sp V (k + 1) z.pos.le) : (capF z k).1 (reflE (finrank ℝ V) (k + 1) z.pos.le u) = reflE' (finrank ℝ V) k z.pos.le ((capF z k).1 u) := by
  have h1 := revOp_refl (J₀ := J₀) (hd := z.pos.le) hk (Mdl.zeroLoop V) u
  have h2 : (Mdl.zeroLoop V).neg = Mdl.zeroLoop V := Subtype.ext (ContinuousMap.ext fun t => neg_zero)
  rw [h2] at h1
  exact h1

/-- **The reflection preserves the complex orientation** of `C_0`. -/
theorem glue_refl_zero : glue (near_of_eq (refl_zero hk z)) (zeroOr hk z) = zeroOr hk z :=
  glue_complex _ _ _ _ _ (capOp_zero_jN hk) (capOp_zero_jN hk)
    (fun u => Mdl.val_injective (show 2 ≤ k + 1 by omega) fun p => by rw [val_reflE, val_jN, val_jN, val_reflE])
    fun u => Mdl.val_injective hk fun p => by rw [val_reflE', val_jN, val_jN, val_reflE', map_neg]

/-- **The exchange at the negative end** gives the orientation `r` which one has from the gluing of the caps. -/
theorem spliceOr_second {s₁ c₂ : ℝ} (h : LnRot c s c₂ 0 0 s₁) (hp : ∀ p, 0 ≤ c p ∧ 0 ≤ s p) (hpD : Even (par D))
    {A : Mdl.Sp V (k + 1) a.pos.le ≃L[ℝ] X} {Γ : Mdl.Sp V k a.pos.le ≃L[ℝ] F} {i : Mdl.Sp V (k + 1) a.pos.le ≃L[ℝ] P'} {i' : Mdl.Sp V k a.pos.le ≃L[ℝ] R'} (hs : SpliceCpt M M' T U' T' Z')
    (eA : ∀ x y, M.equiv (A x, i y) = (A (-(h.toL (k + 1) a.pos.le (x, reflE _ (k + 1) a.pos.le y)).2), i (reflE _ (k + 1) a.pos.le (h.toL (k + 1) a.pos.le (x, reflE _ (k + 1) a.pos.le y)).1)))
    (eΓ : ∀ x y, M'.equiv (Γ x, i' y) = (Γ (-(h.toL k a.pos.le (x, reflE' _ k a.pos.le y)).2), i' (reflE' _ k a.pos.le (h.toL k a.pos.le (x, reflE' _ k a.pos.le y)).1)))
    (e₁ : Near A Γ (capF a k) T) (e₂ : Near A Γ D T') (iU : Near i i' (capF b k) U') (iZ : Near i i' (capF z k) Z') {x : Or (capF a k)} {y : Or (capF b k)} {r : Or D} (hr : glue (near_capHat₀ hk z a b hD) (sumRay y x) = sumRay (zeroOr hk z) r) :
    spliceOr hs (glue e₁ x) (glue iU y) = sumRay (glue e₂ r) (glue iZ (zeroOr hk z)) := by
  have m1 := near_rotRefl hk z a b hD h
  have m2 := (near_of_eq (refl_zero hk z)).sum (near_id D)
  have n0 := near_of_eq (swap_sum₀ (capF a k) (capF b k))
  have m0 := near_rotRefl hk z a b hD lnRot_neck
  have k1 : glue m1 (sumRay x y) = sgn (par (capF a k) * par (capF b k)) (sumRay (zeroOr hk z) r) := by
    rw [glue_rotRefl hk z a b hD h lnRot_neck hp lnRot_neck_pos, ← hr]
    have e1 : glue (near_capHat₀ hk z a b hD) (sumRay y x) = glue (n0.trans m0) (sumRay y x) := glue_congr _ _ (fun q => capHat_zero (by omega) _ (q.2, q.1)) (fun q => capHat_zero hk _ (q.2, q.1)) _
    rw [e1, ← glue_glue n0 m0 (n0.trans m0), glue_eq_conjOr n0 (swap_sum₀ (capF a k) (capF b k)), sumRay_swap, glue_sgn, sgn_sgn, mul_comm (par (capF b k)), sgn_of_even (Even.add_self _)]
  refine spliceOr_coord hs eA eΓ e₁ e₂ iU iZ (m1.trans m2) (even_par_zero hk z) (j := par (capF a k) * par (capF b k)) ?_ ?_
  · rw [← glue_glue m1 m2 (m1.trans m2), k1, glue_sgn, glue_sum (near_of_eq (refl_zero hk z)) (near_id D) m2, glue_refl, glue_refl_zero]
  · have h1 := par_second hk z a b hD
    have h2 : Even (par (capF b k)) ↔ Even (par (capF a k)) := by
      have h3 : Even (par (capF a k) + par (capF b k)) := (Nat.even_add.1 h1).2 hpD
      exact (Nat.even_add.1 h3).symm
    rcases Nat.even_or_odd (par (capF a k)) with h3 | h3
    · exact ((h3.mul_right _).add hpD).add (h2.2 h3)
    · have h4 : Odd (par (capF b k)) := Nat.not_even_iff_odd.1 fun h5 => Nat.not_even_iff_odd.2 h3 (h2.1 h5)
      exact ((h3.mul h4).add_even hpD).add_odd h4

end Second

/-! ## 4. The constants -/

section Columns

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  {Uy Ux Z D : FredholmOp E F} {A : FredholmOp (E × K) F} {C : (E × E) ≃L[ℝ] (E × E)} {C' : (F × F) ≃L[ℝ] (F × F)}

/-- `D` with other columns `K`, written on the right. -/
theorem near_right {L : K →L[ℝ] F} (hA : ∀ q, A.1 q = D.1 q.1 + L q.2) : Near (ContinuousLinearEquiv.prodComm ℝ K E) (punitE F).symm (prodOp (zK K) D) A := by
  have n1 := near_cols L D
  have e : ∀ v, A.1 (ContinuousLinearEquiv.prodComm ℝ K E v) = ContinuousLinearEquiv.refl ℝ F ((colsOp L D).1 v) := fun v => (hA _).trans (add_comm _ _)
  exact (n1.trans (near_of_eq e)).congr (fun _ => rfl) fun _ => rfl

/-- `(κ, q) ↦ ((C q)₁, ((C q)₂, κ))`. -/
def colsRight (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] (C : (E × E) ≃L[ℝ] (E × E)) : (K × (E × E)) ≃L[ℝ] (E × (E × K)) := ((ContinuousLinearEquiv.prodComm ℝ K (E × E)).trans (C.prodCongr (.refl ℝ K))).trans (ContinuousLinearEquiv.prodAssoc ℝ E E K)

theorem colsRight_apply (q : K × (E × E)) : colsRight K C q = ((C q.2).1, ((C q.2).2, q.1)) := rfl

/-- **The map of the caps beside the constants.** -/
theorem exists_glue_right (B : K →L[ℝ] F × F) (hC : Near C C' (prodOp Uy Ux) (prodOp Z D)) (n0 : Near (ContinuousLinearEquiv.prodComm ℝ K E) (punitE F).symm (prodOp (zK K) D) A) (hK : Even (finrank ℝ K)) :
    ∃ n : Near (colsRight K C) C' (colsOp B (prodOp Uy Ux)) (prodOp Z A), ∀ {y : Or Uy} {x : Or Ux} {z : Or Z} {r : Or D} (_ : glue hC (sumRay y x) = sumRay z r) (κ : Or (zK K)), glue n (colsOr B κ (sumRay y x)) = sumRay z (glue n0 (sumRay κ r)) := by
  have c0 := near_cols B (prodOp Uy Ux)
  have c1 := (near_id (zK K)).sum hC
  have c2 := (near_assoc (zK K) Z D).symm
  have w := near_of_eq (swap_sum₀ Z (zK K))
  have c3 := w.sum (near_id D)
  have c4 := near_assoc Z (zK K) D
  have c5 := (near_id Z).sum n0
  have d2 := c1.trans c2
  have d3 := d2.trans c3
  have d4 := d3.trans c4
  have d5 := d4.trans c5
  have n : Near (colsRight K C) C' (colsOp B (prodOp Uy Ux)) (prodOp Z A) := (c0.symm.trans d5).congr (fun _ => rfl) fun _ => rfl
  refine ⟨n, fun {y x z r} e κ => ?_⟩
  have a1 := c0.trans n
  have e1 : glue n (colsOr B κ (sumRay y x)) = glue d5 (sumRay κ (sumRay y x)) := by
    rw [colsOr, glue_glue c0 n a1]; exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  rw [e1, ← glue_glue d4 c5 d5, ← glue_glue d3 c4 d4, ← glue_glue d2 c3 d3, ← glue_glue c1 c2 d2, glue_sum (near_id (zK K)) hC c1, glue_refl, e, glue_assoc_symm, glue_sum w (near_id D) c3, glue_refl, glue_eq_conjOr w (swap_sum₀ Z (zK K)), sumRay_swap,
    sgn_of_even ((show Even (par (zK K)) from (par_zK (K := K)).symm ▸ hK).mul_right _), glue_assoc, glue_sum (near_id Z) n0 c5, glue_refl]

end Columns

/-! ## 5. The orientation of the operator with the loop `S` -/

section Main

variable [FiniteDimensional ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1)] [CompleteSpace (kerLoops (sumCS J₀) (sumSmLoop S).1)] (hk : 2 ≤ k) (a : CapGap J₀ S d) (b : CapGap J₀ S.neg d) (z : CapGap J₀ (Mdl.zeroLoop V) d) (h : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), d < |μ|)
  (a' : CapGap (sumCS J₀) (sumSmLoop S) d) (b'' : CapGap (sumCS J₀) (sumSmLoop S.neg) d) (b' : CapGap (sumCS J₀) (sumSmLoop S).neg d) (zS : CapGap (sumCS J₀) (Mdl.zeroLoop (SumV V)) d) (hS : ∀ ν ∈ specSet (Fredholm.asymOp (sumCS J₀) (sumSmLoop S).1), |ν| ≤ d → ν = 0)
  {D : FredholmOp (Mdl.Sp (SumV V) (k + 1) a.pos.le) (Mdl.Sp (SumV V) k a.pos.le)} (hD : IsLnOp hk (sumCS J₀) D.1 fun p => (sumSmLoop S).1 (p.2 : S¹))

include hD in
/-- `D` on maps with opposite constants at the two ends. -/
theorem anti_eq : ∃ L : kerLoops (sumCS J₀) (sumSmLoop S).1 →L[ℝ] Mdl.Sp (SumV V) k a.pos.le, ∀ q, (antiOp (Mdl.bas (SumV V)) k a.pos.le (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1).1 q = D.1 q.1 + L q.2 := by
  have e : D.1 = dOp k a.pos.le (matJ (Mdl.bas (SumV V)) (sumCS J₀)) (matS (Mdl.bas (SumV V)) (sumSmLoop S).1) (isCoef_matS (sumSmLoop S).2.2) := hD.unique hk (isLnOp_loop hk (sumSmLoop S))
  refine ⟨(antiOp (Mdl.bas (SumV V)) k a.pos.le (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1).1 ∘L ContinuousLinearMap.inr ℝ _ _, fun q => ?_⟩
  rw [e]
  have h1 : q = (q.1, 0) + (0, q.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  conv_lhs => rw [h1, map_add]
  refine congrArg (· + _) ?_
  change dOp k a.pos.le _ _ _ q.1 + cutL (Mdl.bas (SumV V)) (sumCS J₀) k a.pos.le (sumSmLoop S).2.2 (isTest1_deriv_cut isCutoff_stdCutoff) (-0 - 0) = _
  rw [neg_zero, sub_zero, map_zero, add_zero]

set_option maxHeartbeats 800000 in
/-- **The orientation of `D` from the two caps, together with the complex orientation of the constants, is `1 ⊗ 1*`** for `D` on the maps with opposite constants at the two ends. There is no sign, for even and for odd orbits. -/
theorem glue_lineUnit (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1)) (hK : Even (finrank ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1)))
    (n0 : Near (ContinuousLinearEquiv.prodComm ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1) (Mdl.Sp (SumV V) (k + 1) a.pos.le)) (punitE (Mdl.Sp (SumV V) k a.pos.le)).symm (prodOp (zK (kerLoops (sumCS J₀) (sumSmLoop S).1)) D) (antiOp (Mdl.bas (SumV V)) k a.pos.le (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1))
    (o : Or (capF a k)) {r : Or D} (hr : glue (near_capHat₀ hk zS a' b' hD) (sumRay (loopOr b'' b' rfl (sumSmLoop_neg S) (sumOr hk b b'' (negOr hk a b z h o))) (sumOr hk a a' o)) = sumRay (zeroOr hk zS) r) :
    glue n0 (sumRay (cstOr h0) r) = unitOr (isIso_antiOp (b := Mdl.bas (SumV V)) (k := k) (hδ := a.pos.le) (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1) := by
  obtain ⟨n, hn⟩ := exists_glue_right 0 (near_capHat₀ hk zS a' b' hD) n0 hK
  have key := hn hr (cstOr h0)
  have zc : CapGap iStr (Mdl.zeroLoop ℂ) d := capGap_zero a.pos a.lt
  obtain ⟨s₁, e₁⟩ := exists_near_sum hk zc b b'' b' (sumSmLoop_neg S)
  obtain ⟨s₂, e₂⟩ := exists_near_sum hk zc a a' a' rfl
  obtain ⟨s, e⟩ := exists_near_zero hk zc z zS
  obtain ⟨hm, em⟩ := glue_capHat hk a b z h 0
  have hk1 : 2 ≤ k + 1 := by omega
  have main : glue n (colsOr 0 (cstOr h0) (sumRay (loopOr b'' b' rfl (sumSmLoop_neg S) (sumOr hk b b'' (negOr hk a b z h o))) (sumOr hk a a' o))) =
      sumRay (zeroOr hk zS) (unitOr (isIso_antiOp (b := Mdl.bas (SumV V)) (k := k) (hδ := a.pos.le) (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1)) := by
    refine glue_capSum s₁ s₂ s (even_par_zero hk z) (isIso_antiOp (b := Mdl.bas (SumV V)) (k := k) (hδ := a.pos.le) (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1) (isIso_midF a.pos h) (sndS_anti hk a h hS h0) 0
      (jN_sq (J₀ := iStr) hk1) (jN_sq hk) (cstJ_sq h0) (capOp_zero_jN hk) (fun q q' h1 h2 => cxRel_iff.1 (cxRel_anti hk a hS h0 (cxRel_iff.2 h1) h2)) n hm (fun q => ?_) (fun w => ?_) (fun q q' h1 h2 h3 => ?_) (fun w w' h1 h2 => ?_) (e₁ _) (e₂ o) e (em o)
    · refine (mapL_mulB hk1 (sndS V) neckMatrix_rot 0 (q.2.2, reflE _ (k + 1) a.pos.le q.2.1)).trans ?_
      rw [mapL_reflE hk1]; rfl
    · refine (mapL_mulB hk (sndS V) neckMatrix_rot 0 (w.2, reflE' _ k a.pos.le w.1)).trans ?_
      rw [mapL_reflE' hk]; rfl
    · have r1 : CxRel hk1 q.2.1 q'.2.1 := cxRel_iff.2 h2
      have r2 : CxRel hk1 q.2.2 q'.2.2 := cxRel_iff.2 h3
      have r3 := CxRel.B (x := (q.2.2, reflE _ (k + 1) a.pos.le q.2.1)) (x' := (q'.2.2, reflE _ (k + 1) a.pos.le q'.2.1)) r2 r1.reflE 0
      have r4 := CxRel.mulM neckMatrix_rot r3.1 r3.2
      exact ⟨cxRel_iff.1 r4.1, cxRel_iff.1 r4.2, h1⟩
    · have r1 : CxRel hk w.1 w'.1 := cxRel_iff.2 h1
      have r2 : CxRel hk w.2 w'.2 := cxRel_iff.2 h2
      have r3 := CxRel.B (x := (w.2, reflE' _ k a.pos.le w.1)) (x' := (w'.2, reflE' _ k a.pos.le w'.1)) r2 r1.reflE' 0
      have r4 := CxRel.mulM neckMatrix_rot r3.1 r3.2
      exact ⟨cxRel_iff.1 r4.1, cxRel_iff.1 r4.2⟩
  exact (exists_unique_sumRay_right (zeroOr hk zS) _).unique (key.symm.trans main) rfl

end Main

end SFT.Orientation
