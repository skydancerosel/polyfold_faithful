import SFT.Orientation.CoordShift

/-!
# Two coordinates at a puncture with a local square root

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientation of an operator depends on the asymptotic markers, not on the coordinates); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`φ`, `ψ`, `φ'` are holomorphic coordinates at the puncture `x` with `ψ = φ ∘ τ` and `φ' = ψ ∘ τ` near `x`. The map `W = J_ψ⁻¹ J_φ` of `CoordShift` takes the exchange `R_φ` to `R_ψ`, and `R_ψ` to `R_φ'`. If `R_ψ` acts on orientations as `σ R_φ`, `σ = ±1`, then `R_φ'` acts as `σ R_ψ`, hence as `R_φ`.

* `reading_secs`, `reading_forms`; `isExch_secs`, `isExch_forms`: sections and forms satisfy the assumptions of `CoordShift`.
* `IsPull.next_secs`, `IsPull.next_forms`: `W` is also the pull-back for `ψ`, `φ'`.
* **`glue_eq_of_square`**: the argument on orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. The orientations -/

section Abstract

variable {E F P R P' R' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P'] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
  {T S : FredholmOp E F} {U Z : FredholmOp P R} {Y : FredholmOp P' R'} {A₀ A₁ : (E × P) ≃L[ℝ] (E × P)} {Γ₀ Γ₁ : (F × R) ≃L[ℝ] (F × R)} {w : (E × P') ≃L[ℝ] (E × P')} {γ : (F × R') ≃L[ℝ] (F × R')}

/-- `w` takes `A₀` to `A₁`, on `E × P' × P`. -/
def Carries (w : (E × P') ≃L[ℝ] (E × P')) (A₀ A₁ : (E × P) ≃L[ℝ] (E × P)) : Prop :=
  ∀ h v u, A₁ ((w (h, v)).1, u) = ((w ((A₀ (h, u)).1, v)).1, (A₀ (h, u)).2) ∧ (w ((A₀ (h, u)).1, v)).2 = (w (h, v)).2

/-- `A` on `E × P`, as a map of `(E × P') × P`. -/
def besideE (P' : Type*) [NormedAddCommGroup P'] [NormedSpace ℝ P'] (A : (E × P) ≃L[ℝ] (E × P)) : ((E × P') × P) ≃L[ℝ] ((E × P') × P) :=
  ((permE E P' P).trans (A.prodCongr (ContinuousLinearEquiv.refl ℝ P'))).trans (permE E P P')

theorem besideE_apply (A : (E × P) ≃L[ℝ] (E × P)) (h : E) (v : P') (u : P) : besideE P' A ((h, v), u) = (((A (h, u)).1, v), (A (h, u)).2) := rfl

theorem near_beside (n : Near A₀ Γ₀ (prodOp T U) (prodOp S Z)) (Y : FredholmOp P' R') : Near (besideE P' A₀) (besideE R' Γ₀) (prodOp (prodOp T Y) U) (prodOp (prodOp S Y) Z) :=
  ((near_perm T Y U).trans (n.sum (near_id Y))).trans (near_perm S Z Y)

/-- Two gluing maps act on orientations in the same way or with opposite signs. -/
theorem glue_sign {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    {T₁ : FredholmOp E₁ F₁} {T₂ : FredholmOp E₂ F₂} {A A' : E₁ ≃L[ℝ] E₂} {Γ Γ' : F₁ ≃L[ℝ] F₂} (n : Near A Γ T₁ T₂) (n' : Near A' Γ' T₁ T₂) : ∃ m : ℕ, ∀ q, glue n' q = sgn m (glue n q) := by
  have r : Or T₁ := rayOfNeZero ℝ _ (stdVec_ne_zero T₁)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, glue n' r = sgn m (glue n r) := by
    rcases eq_or_eq_sgn (glue n r) (glue n' r) with h | h
    · exact ⟨0, h.trans (sgn_of_even (by simp) _).symm⟩
    · exact ⟨1, h⟩
  refine ⟨m, fun q => ?_⟩
  rcases eq_or_eq_sgn r q with rfl | rfl
  · exact hm
  · rw [glue_sgn, glue_sgn, hm, sgn_sgn, sgn_sgn, add_comm]

/-- `glue` for `A` beside the identity. -/
theorem glue_beside (n : Near A₀ Γ₀ (prodOp T U) (prodOp S Z)) (n' : Near A₁ Γ₁ (prodOp T U) (prodOp S Z)) {m : ℕ} (h : ∀ q, glue n' q = sgn m (glue n q)) (Q : Or (prodOp (prodOp T Y) U)) : glue (near_beside n' Y) Q = sgn m (glue (near_beside n Y) Q) := by
  obtain ⟨q, u, rfl⟩ := exists_sumRay Q
  obtain ⟨r, y, rfl⟩ := exists_sumRay q
  have key : ∀ {A : (E × P) ≃L[ℝ] (E × P)} {Γ : (F × R) ≃L[ℝ] (F × R)} (k : Near A Γ (prodOp T U) (prodOp S Z)), glue (near_beside k Y) (sumRay (sumRay r y) u) = sgn (par Y * par U) (glue (near_perm S Z Y) (sumRay (glue k (sumRay r u)) y)) := fun k => by
    refine (glue_glue ((near_perm T Y U).trans (k.sum (near_id Y))) (near_perm S Z Y) (near_beside k Y) _).symm.trans ?_
    rw [← glue_glue (near_perm T Y U) (k.sum (near_id Y)) ((near_perm T Y U).trans (k.sum (near_id Y))), glue_perm, glue_sgn, glue_sgn, glue_sum k (near_id Y), glue_refl]
  rw [key n', key n, h, sumRay_sgn_left, glue_sgn, sgn_sgn, sgn_sgn, add_comm]

/-- **The sign between two exchanges is carried by `w`.** -/
theorem sign_carried {A₀' A₁' : (E × P) ≃L[ℝ] (E × P)} {Γ₀' Γ₁' : (F × R) ≃L[ℝ] (F × R)} (n₀ : Near A₀ Γ₀ (prodOp T U) (prodOp S Z)) (n₁ : Near A₁ Γ₁ (prodOp T U) (prodOp S Z)) (n₀' : Near A₀' Γ₀' (prodOp T U) (prodOp S Z)) (n₁' : Near A₁' Γ₁' (prodOp T U) (prodOp S Z))
    (hT : Near w γ (prodOp T Y) (prodOp T Y)) (hS : Near w γ (prodOp S Y) (prodOp S Y)) (c : Carries w A₀ A₁) (cF : Carries γ Γ₀ Γ₁) (c' : Carries w A₀' A₁') (cF' : Carries γ Γ₀' Γ₁') {m : ℕ} (h : ∀ q, glue n₀' q = sgn m (glue n₀ q)) (q) :
    glue n₁' q = sgn m (glue n₁ q) := by
  -- the square for one pair
  have sq : ∀ {A A' : (E × P) ≃L[ℝ] (E × P)} {Γ Γ' : (F × R) ≃L[ℝ] (F × R)} (k : Near A Γ (prodOp T U) (prodOp S Z)) (k' : Near A' Γ' (prodOp T U) (prodOp S Z)), Carries w A A' → Carries γ Γ Γ' →
      ∀ Q, glue (near_beside k' Y) (glue (hT.sum (near_id U)) Q) = glue (hS.sum (near_id Z)) (glue (near_beside k Y) Q) := @fun A A' Γ Γ' k k' b b' Q => by
    rw [glue_glue (hT.sum (near_id U)) (near_beside k' Y) ((hT.sum (near_id U)).trans (near_beside k' Y)), glue_glue (near_beside k Y) (hS.sum (near_id Z)) ((near_beside k Y).trans (hS.sum (near_id Z)))]
    refine glue_congr _ _ (fun ⟨⟨x, v⟩, u⟩ => ?_) (fun ⟨⟨x, v⟩, u⟩ => ?_) Q
    · obtain ⟨b1, b2⟩ := b x v u
      change besideE P' A' (((w (x, v)).1, (w (x, v)).2), u) = (w ((A (x, u)).1, v), (A (x, u)).2)
      rw [besideE_apply, b1, ← b2]
    · obtain ⟨b1, b2⟩ := b' x v u
      change besideE R' Γ' (((γ (x, v)).1, (γ (x, v)).2), u) = (γ ((Γ (x, u)).1, v), (Γ (x, u)).2)
      rw [besideE_apply, b1, ← b2]
  -- the sign for `A₁`, `A₁'`
  obtain ⟨l, hl⟩ := glue_sign n₁ n₁'
  have r : Or T := rayOfNeZero ℝ _ (stdVec_ne_zero T)
  have u : Or U := rayOfNeZero ℝ _ (stdVec_ne_zero U)
  have y : Or Y := rayOfNeZero ℝ _ (stdVec_ne_zero Y)
  let Q := sumRay (sumRay r y) u
  have e1 := sq n₀' n₁' c' cF' Q
  rw [glue_beside n₁ n₁' hl, glue_beside n₀ n₀' h, glue_sgn, ← sq n₀ n₁ c cF Q] at e1
  have e2 : Even (l + m) := by
    by_contra hn
    refine sgn_one_ne (glue (near_beside n₁ Y) (glue (hT.sum (near_id U)) Q)) ?_
    have e3 := congrArg (sgn m) e1
    rw [sgn_sgn, sgn_sgn, sgn_of_even (Even.add_self m)] at e3
    refine (sgn_congr ?_ _).trans e3
    rw [Nat.even_iff] at hn ⊢
    omega
  rw [hl]; exact sgn_congr e2 _

/-- **If `w` takes `A₀` to `A₁'` and `A₀'` to `A₂`, and `A₀'`, `A₁'` act in the same way on orientations, then `A₀` and `A₂` act in the same way.** -/
theorem glue_eq_of_square {A₀' A₁' A₂ : (E × P) ≃L[ℝ] (E × P)} {Γ₀' Γ₁' Γ₂ : (F × R) ≃L[ℝ] (F × R)} (n₀ : Near A₀ Γ₀ (prodOp T U) (prodOp S Z)) (n₁' : Near A₁' Γ₁' (prodOp T U) (prodOp S Z)) (n₀' : Near A₀' Γ₀' (prodOp T U) (prodOp S Z)) (n₂ : Near A₂ Γ₂ (prodOp T U) (prodOp S Z))
    (hT : Near w γ (prodOp T Y) (prodOp T Y)) (hS : Near w γ (prodOp S Y) (prodOp S Y)) (c : Carries w A₀ A₁') (cF : Carries γ Γ₀ Γ₁') (c' : Carries w A₀' A₂) (cF' : Carries γ Γ₀' Γ₂) (h : ∀ q, glue n₀' q = glue n₁' q) (q) : glue n₂ q = glue n₀ q := by
  obtain ⟨m, hm⟩ := glue_sign n₀ n₀'
  have h1 := sign_carried n₀ n₁' n₀' n₂ hT hS c cF c' cF' hm q
  rw [h1, ← h, hm, sgn_sgn, sgn_of_even (Even.add_self m)]

end Abstract

/-! ## 2. Sections and forms -/

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ Φ' Φ'' : B.Frame V A}

variable (hB hℓ m) in
/-- The values of the sections. -/
def valS (y : X.S) : ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →ₗ[ℝ] F := (sev hB (hℓ.trans (Nat.le_succ ℓ)) m y).toLinearMap

variable (B hℓ m) in
/-- The values of the forms. -/
def valF (y : X.S) : ((B.sp ℓ hℓ) m) →ₗ[ℝ] (E2 →L[ℝ] F) := (B.ev hℓ m y).toLinearMap

variable (hℓ m) in
/-- Twice the value of the forms on the vector field `∂_s` of the frame. -/
def dsF (Φ : B.Frame V A) (y : X.S) : ((B.sp ℓ hℓ) m) →ₗ[ℝ] F := (2 : ℝ) • ((ContinuousLinearMap.apply ℝ F (X.ds Φ.φ y)).toLinearMap ∘ₗ valF B m hℓ y)

lemma dsF_apply (Φ : B.Frame V A) (y : X.S) (ξ) : dsF m hℓ Φ y ξ = (2 : ℝ) • B.ev hℓ m y ξ (X.ds Φ.φ y) := rfl

theorem reading_secs (Φ : B.Frame V A) : Reading Φ (valS m hB hℓ) (valS m hB hℓ) := ⟨fun _ _ h => h, fun _ _ _ _ h => h, fun y _ _ h => sev_proj hB h y⟩

theorem ext_secs (h) (hh : ∀ y ∉ W.pts, valS m hB hℓ y h = 0) : h = 0 := BunMap.sev_ext fun y hy => (hh y hy).trans (map_zero _).symm

lemma isForm_zero : B.IsForm fun _ => (0 : E2 →L[ℝ] F) := ⟨fun y _ v => by simp, fun _ _ => rfl⟩

theorem reading_forms (Φ : B.Frame V A) : Reading Φ (valF B m hℓ) (dsF m hℓ Φ) where
  of_ev y ξ h := by rw [dsF_apply, show B.ev hℓ m y ξ = 0 from h, _root_.zero_apply, smul_zero]
  inj y hU hW ξ h := Φ.form_ext (ξ := fun y => B.ev hℓ m y ξ) (B.ev_mem_forms ξ).1 isForm_zero hU hW ((smul_eq_zero.1 h).resolve_left (by norm_num))
  proj y hU hW ξ := by rw [dsF_apply, map_smul, (B.ev_mem_forms ξ).1.proj hW]

theorem ext_forms (ξ) (hh : ∀ y ∉ W.pts, valF B m hℓ y ξ = 0) : ξ = 0 := B.ev_inj fun y => by
  by_cases hy : y ∈ W.pts
  · rw [ev_of_pt hy, ev_of_pt hy]
  · exact (hh y hy).trans (map_zero _).symm

variable {C : Φ.EndCut} (M : Φ.EndMaps C hB hℓ m)

theorem isExch_secs : IsExch Φ (valS m hB hℓ) (valS m hB hℓ) (show 2 ≤ ℓ + m + 1 by omega) C 1 M.spliceS.equiv where
  fst h u y _ _ := by
    change sev hB _ m y (M.cS h - M.eS u) = C.c y • sev hB _ m y h - _
    rw [map_sub, M.cS_apply, M.eS_apply, push, one_mul]
  off h u y hy := by
    change sev hB _ m y (M.cS h - M.eS u) = sev hB _ m y h
    rw [map_sub, M.cS_apply, M.eS_apply, Φ.push_off C.χ _ _ hy, C.off y hy, one_smul, sub_zero]
  snd h u p := by
    refine (map_add (Mdl.valL (show 2 ≤ ℓ + m + 1 by omega) p) (M.rS h) (M.kS u)).trans ?_
    simp only [one_mul]
    exact congrArg₂ (· + ·) (M.rS_apply h p) (M.kS_apply u p)

theorem isExch_secs_symm : IsExch Φ (valS m hB hℓ) (valS m hB hℓ) (show 2 ≤ ℓ + m + 1 by omega) C (-1) M.spliceS.equiv.symm where
  fst h u y _ _ := by
    change sev hB _ m y (M.cS h + M.eS u) = C.c y • sev hB _ m y h - _
    rw [map_add, M.cS_apply, M.eS_apply, push, neg_one_mul, neg_smul, sub_neg_eq_add]
  off h u y hy := by
    change sev hB _ m y (M.cS h + M.eS u) = sev hB _ m y h
    rw [map_add, M.cS_apply, M.eS_apply, Φ.push_off C.χ _ _ hy, C.off y hy, one_smul, add_zero]
  snd h u p := by
    refine (map_sub (Mdl.valL (show 2 ≤ ℓ + m + 1 by omega) p) (M.kS u) (M.rS h)).trans ?_
    refine (congrArg₂ (· - ·) (M.kS_apply u p) (M.rS_apply h p)).trans ?_
    rw [sub_eq_neg_add]
    refine congrArg (· + _) ?_
    unfold Frame.rd
    split_ifs
    · beta_reduce; rw [neg_one_mul, neg_smul]; rfl
    · exact neg_zero

theorem isExch_forms : IsExch Φ (valF B m hℓ) (dsF m hℓ Φ) (show 2 ≤ ℓ + m by omega) C 1 M.spliceF.equiv where
  fst ξ u y hU hW := by
    rw [dsF_apply, dsF_apply]
    change (2 : ℝ) • B.ev hℓ m y (M.cF ξ - M.eF u) _ = _
    rw [map_sub, M.cF_apply, M.eF_apply, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply, Φ.pushF_ds C.χ _ _ hU hW, push, one_mul]
    module
  off ξ u y hy := by
    change B.ev hℓ m y (M.cF ξ - M.eF u) = B.ev hℓ m y ξ
    rw [map_sub, M.cF_apply, M.eF_apply, Φ.pushF_off C.χ _ _ hy, C.off y hy, one_smul, smul_zero, sub_zero]
  snd ξ u p := by
    refine (map_add (Mdl.valL (show 2 ≤ ℓ + m by omega) p) (M.rF ξ) (M.kF u)).trans ?_
    refine (congrArg₂ (· + ·) (M.rF_apply ξ p) (M.kF_apply u p)).trans ?_
    refine congrArg (· + _) (congrArg (fun g => Frame.rd Φ.φ g p) (funext fun y => ?_))
    rw [dsF_apply, map_smul]; module

theorem isExch_forms_symm : IsExch Φ (valF B m hℓ) (dsF m hℓ Φ) (show 2 ≤ ℓ + m by omega) C (-1) M.spliceF.equiv.symm where
  fst ξ u y hU hW := by
    rw [dsF_apply, dsF_apply]
    change (2 : ℝ) • B.ev hℓ m y (M.cF ξ + M.eF u) _ = _
    rw [map_add, M.cF_apply, M.eF_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, Φ.pushF_ds C.χ _ _ hU hW, push]
    module
  off ξ u y hy := by
    change B.ev hℓ m y (M.cF ξ + M.eF u) = B.ev hℓ m y ξ
    rw [map_add, M.cF_apply, M.eF_apply, Φ.pushF_off C.χ _ _ hy, C.off y hy, one_smul, smul_zero, add_zero]
  snd ξ u p := by
    refine (map_sub (Mdl.valL (show 2 ≤ ℓ + m by omega) p) (M.kF u) (M.rF ξ)).trans ?_
    refine (congrArg₂ (· - ·) (M.kF_apply u p) (M.rF_apply ξ p)).trans ?_
    rw [sub_eq_neg_add]
    refine congrArg (· + _) ?_
    unfold Frame.rd
    split_ifs
    · beta_reduce; rw [dsF_apply, map_smul]; module
    · exact neg_zero

/-! ## 3. The next pair of coordinates -/

/-- The same map `τ` for `ψ` and `φ'`. -/
def Shift.next (σ : Shift Φ Φ') (hs : σ.τ.target ⊆ Φ'.U) (hs' : σ.τ.source ⊆ Φ''.U) (h : ∀ y ∈ σ.τ.source, Φ''.φ y = Φ'.φ (σ.τ y)) : Shift Φ' Φ'' := ⟨σ.τ, hs, hs', h, σ.pts, σ.smooth⟩

variable {P : Type*} [AddCommGroup P] [Module ℝ P] {σ : Shift Φ Φ'} (hs : σ.τ.target ⊆ Φ'.U) (hs' : σ.τ.source ⊆ Φ''.U) (hφ : ∀ y ∈ σ.τ.source, Φ''.φ y = Φ'.φ (σ.τ y))

theorem IsPull.next_secs {w : (((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × P) →ₗ[ℝ] (((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × P)} (hw : IsPull σ (valS m hB hℓ) (valS m hB hℓ) (valS m hB hℓ) (valS m hB hℓ) w) (h1 : Φ''.Λ' = Φ'.Λ') (h2 : Φ'.Λ' = Φ.Λ') :
    IsPull (σ.next hs hs' hφ) (valS m hB hℓ) (valS m hB hℓ) (valS m hB hℓ) (valS m hB hℓ) w := ⟨fun y hy hW v => by rw [h1]; exact (hw.near y hy hW v).trans (by rw [h2]; rfl), hw.snd, hw.off⟩

/-- The vector fields `∂_s` for `ψ` at `y` and `φ` at `τ(y)`, multiplied by the same complex number, are those for `φ'` and `ψ`. -/
theorem exists_ds_mul (σ : Shift Φ Φ') (hs : σ.τ.target ⊆ Φ'.U) (hs' : σ.τ.source ⊆ Φ''.U) (hφ : ∀ y ∈ σ.τ.source, Φ''.φ y = Φ'.φ (σ.τ y)) {y : X.S} (hy : y ∈ σ.τ.source) (hW : y ∉ W.pts) : ∃ q c : ℂ,
    X.ds Φ'.φ y = X.vec Φ'.φ y c ∧ X.ds Φ.φ (σ.τ y) = X.vec Φ.φ (σ.τ y) c ∧ X.ds Φ''.φ y = X.vec Φ'.φ y (q * c) ∧ X.ds Φ'.φ (σ.τ y) = X.vec Φ.φ (σ.τ y) (q * c) := by
  have hz := σ.τ.map_source hy
  have s1 := Φ'.sub (σ.sub' hy)
  have s2 := Φ.sub (σ.sub hz)
  have s3 := Φ''.sub (hs' hy)
  have s4 := Φ'.sub (hs hz)
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ.τ y := ((σ.smooth y hy).contMDiffAt (σ.τ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  -- the chain rule
  have ch : ∀ {φ₁ φ₂ : OpenPartialHomeomorph X.S ℂ} {x₂ : X.S}, X.IsHolChart φ₂ x₂ → σ.τ y ∈ φ₂.source → (∀ z ∈ σ.τ.source, φ₁ z = φ₂ (σ.τ z)) → ∀ v, X.dφ φ₁ y v = X.dφ φ₂ (σ.τ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ.τ y v) := fun {φ₁ φ₂ x₂} h2 hz2 h v => by
    have a1 := (h2.hasMFDerivAt hz2).comp y hd.hasMFDerivAt
    have a2 := a1.congr_of_eventuallyEq (f₁ := φ₁) (by filter_upwards [σ.τ.open_source.mem_nhds hy] with z hz using h z hz)
    exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) a2.mfderiv
  have c1 := ch Φ.hφ s2 σ.φ_eq
  have c2 := ch Φ'.hφ s4 hφ
  let c : ℂ := -2 * Real.pi * Φ'.φ y
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) (Φ'.ne_zero (σ.sub' hy) hW)
  let b : ℂ := X.dφ Φ'.φ y (X.ds Φ''.φ y)
  have hb : b / c * c = b := div_mul_cancel₀ b hc
  refine ⟨b / c, c, rfl, by change X.vec _ _ _ = X.vec _ _ (-2 * Real.pi * Φ'.φ y); rw [σ.φ_eq y hy], by rw [hb]; exact (Φ'.hφ.vec_dφ s1 _).symm, ?_⟩
  have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ.τ y (X.ds Φ''.φ y) = X.ds Φ'.φ (σ.τ y) := by
    have b1 : X.dφ Φ'.φ (σ.τ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ.τ y (X.ds Φ''.φ y)) = -2 * Real.pi * Φ'.φ (σ.τ y) := by
      rw [← c2, ← hφ y hy]; exact Φ''.hφ.dφ_vec s3 _
    have b2 := Φ'.hφ.vec_dφ s4 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ.τ y (X.ds Φ''.φ y))
    rw [b1] at b2; exact b2.symm
  have e2 : b = X.dφ Φ.φ (σ.τ y) (X.ds Φ'.φ (σ.τ y)) := (c1 _).trans (congrArg (X.dφ Φ.φ (σ.τ y)) e1)
  rw [hb, e2, Φ.hφ.vec_dφ s2]

/-- The value of a form on a multiple of `∂_s`, in the frame. -/
lemma frame_mul (Φ : B.Frame V A) {y : X.S} (hU : y ∈ Φ.U) (hW : y ∉ W.pts) (ξ : (B.sp ℓ hℓ) m) (q c : ℂ) :
    Φ.Λ' y (B.ev hℓ m y ξ (X.vec Φ.φ y (q * c))) = (q.re • ContinuousLinearMap.id ℝ V - q.im • Φ.J₀.J) (Φ.Λ' y (B.ev hℓ m y ξ (X.vec Φ.φ y c))) := by
  have f0 := (B.ev_mem_forms ξ).1
  have h2 := anti_mul (K := B.K y) (η := B.ev hℓ m y ξ) (fun v => f0.anti y hW v) Φ.hφ (Φ.sub hU) q c
  have h4 : ∀ f, B.P y f = f → Φ.Λ' y (B.K y f) = Φ.J₀.J (Φ.Λ' y f) := fun f hf => by
    conv_lhs => rw [← hf, ← Φ.proj y hU hW, Φ.cplx y hU hW, Φ.inv y hU hW]
  rw [h2]
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul]
  rw [h4 _ (f0.proj hW _)]

theorem IsPull.next_forms {w : (((B.sp ℓ hℓ) m) × P) →ₗ[ℝ] (((B.sp ℓ hℓ) m) × P)} (hw : IsPull σ (valF B m hℓ) (dsF m hℓ Φ) (valF B m hℓ) (dsF m hℓ Φ') w) (h1 : Φ''.Λ' = Φ'.Λ') (h2 : Φ'.Λ' = Φ.Λ') (hJ : Φ'.J₀ = Φ.J₀) :
    IsPull (σ.next hs hs' hφ) (valF B m hℓ) (dsF m hℓ Φ') (valF B m hℓ) (dsF m hℓ Φ'') w where
  near y hy hW v := by
    obtain ⟨q, c, a1, a2, a3, a4⟩ := exists_ds_mul σ hs hs' hφ hy hW
    have hz := σ.τ.map_source hy
    have k := hw.near y hy hW v
    have hzW := σ.pts y hy hW
    rw [dsF_apply, dsF_apply, map_smul, map_smul, a1, a2] at k
    have k' := smul_right_injective V (two_ne_zero (α := ℝ)) k
    change Φ''.Λ' y (dsF m hℓ Φ'' y _) = Φ'.Λ' (σ.τ y) (dsF m hℓ Φ' (σ.τ y) _)
    rw [dsF_apply, dsF_apply, map_smul, map_smul, a3, a4, h1, frame_mul Φ' (σ.sub' hy) hW, k', hJ, h2, frame_mul Φ (σ.sub hz) hzW]
  snd := hw.snd
  off := hw.off

end SFT.Orientation
