import SFT.Orientation.Homotopy
import SFT.Orientation.GlueExample

/-!
# The laws of the exchange of ends

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1 and Theorem 1.8.7: the orientation of an operator is carried to one with other asymptotic operators by exchanges at the ends. Here the fourth operator `T₀` is any Fredholm operator; it need not
be an isomorphism.

* `spliceOr_eq_of_path`: the exchange does not depend on the cut-off maps, along a path of rotations.
* **`spliceOr_flip`**: `T₁` and `T₂` in the other order, with the sign `(-1)^{ind T₁ ind T₂ + ind T₀}`.
* `SpliceComm`: cut-off maps at two different ends of one operator; **`glue_comm`**: the exchanges at two ends commute up to the sign `(-1)^{(ind P + ind P')(ind Q + ind Q')}`, `P, P'` the two operators of the first end and `Q, Q'` those of the second end.
* `spliceComm_example`: an example.

If the operators `P`, `Q` have an even index, as the complex linear ones, the sign is `(-1)^{ind P' ind Q'}`: the sign of the exchange of the two ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

section One

variable {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]
  {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀}

/-- **The exchange does not depend on the cut-off maps**, along a path of rotations; `T₀` is arbitrary. -/
theorem spliceOr_eq_of_path {R : I → Splice X₁ X₂ X₃ X₀} {R' : I → Splice Y₁ Y₂ Y₃ Y₀} (hR : SplicePath R) (hR' : SplicePath R') (h : ∀ t, SpliceCpt (R t) (R' t) T₁ T₂ T₃ T₀) (r : Or T₁) (r' : Or T₂) : spliceOr (h 0) r r' = spliceOr (h 1) r r' :=
  congrArg (sgn (par T₂)) (glue_eq_of_path (fun t => (R t).equiv) (fun t => (R' t).equiv) hR.equiv hR'.equiv hR.equiv_symm (fun t => (h t).near) (sumRay r r'))

/-- Every orientation of a direct sum is a sum. -/
theorem exists_sumRay (q : Or (prodOp T₃ T₀)) : ∃ (r : Or T₃) (r₀ : Or T₀), sumRay r r₀ = q := by
  have r₀ : Or T₀ := rayOfNeZero ℝ _ (stdVec_ne_zero T₀)
  obtain ⟨r, h, -⟩ := exists_unique_sumRay r₀ q
  exact ⟨r, r₀, h⟩

/-- **The exchange with `T₁` and `T₂` in the other order.** -/
theorem spliceOr_flip {R : Splice X₁ X₂ X₃ X₀} {R' : Splice Y₁ Y₂ Y₃ Y₀} (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (r : Or T₁) (r' : Or T₂) : spliceOr h.flip r' r = sgn (par T₁ * par T₂ + par T₀) (spliceOr h r r') := by
  have s0 : ∀ v, (prodOp T₂ T₁).1 (ContinuousLinearEquiv.prodComm ℝ X₁ X₂ v) = ContinuousLinearEquiv.prodComm ℝ Y₁ Y₂ ((prodOp T₁ T₂).1 v) := fun _ => rfl
  have d0 : ∀ v, (prodOp T₃ T₀).1 ((ContinuousLinearEquiv.neg ℝ (M := X₃)).prodCongr (ContinuousLinearEquiv.refl ℝ X₀) v) = (ContinuousLinearEquiv.neg ℝ (M := Y₃)).prodCongr (ContinuousLinearEquiv.refl ℝ Y₀) ((prodOp T₃ T₀).1 v) := fun v => Prod.ext (map_neg T₃.1 v.1) rfl
  have e1 := glue_glue (near_of_eq s0) h.flip.near ((near_of_eq s0).trans h.flip.near) (sumRay r r')
  have e2 := glue_glue h.near (near_of_eq d0) (h.near.trans (near_of_eq d0)) (sumRay r r')
  have e3 : glue ((near_of_eq s0).trans h.flip.near) (sumRay r r') = glue (h.near.trans (near_of_eq d0)) (sumRay r r') := by
    refine glue_congr _ _ (fun v => ?_) (fun v => ?_) _
    · exact Prod.ext (neg_sub (R.c₁₃ v.1) (R.s₂₃ v.2)).symm (add_comm (R.c₂₀ v.2) (R.s₁₀ v.1))
    · exact Prod.ext (neg_sub (R'.c₁₃ v.1) (R'.s₂₃ v.2)).symm (add_comm (R'.c₂₀ v.2) (R'.s₁₀ v.1))
  rw [e3] at e1
  have e6 := e1.trans e2.symm
  obtain ⟨p, p₀, hp⟩ := exists_sumRay (glue h.near (sumRay r r'))
  rw [glue_eq_conjOr _ s0, glue_eq_conjOr _ d0, sumRay_swap, glue_sgn, ← hp, conjOr_neg_left] at e6
  have e7 : glue h.flip.near (sumRay r' r) = sgn (par T₁ * par T₂ + par T₃) (sumRay p p₀) := by rw [← sgn_sgn, ← e6, sgn_sgn, sgn_of_even (Even.add_self _)]
  rw [spliceOr, spliceOr, e7, ← hp, sgn_sgn, sgn_sgn]
  obtain ⟨a, ha⟩ := par_add h
  exact sgn_congr ⟨par T₁ * par T₂ + a, by omega⟩ _

end One

/-! ## Two ends -/

section Two

variable {X P Q X₁ P' X₂ Q' X' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup P'] [NormedSpace ℝ P']
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [NormedAddCommGroup X'] [NormedSpace ℝ X']

/-- **Cut-off maps at two different ends of one operator.** `A` exchanges at the first end and then `B` at the second one; `B₁` exchanges at the second end and then `A₁` at the first one. -/
structure SpliceComm (A : Splice X P X₁ P') (B : Splice X₁ Q X' Q') (B₁ : Splice X Q X₂ Q') (A₁ : Splice X₂ P X' P') : Prop where
  c_c : ∀ x, B.c₁₃ (A.c₁₃ x) = A₁.c₁₃ (B₁.c₁₃ x)
  c_p : ∀ y, B.c₁₃ (A.s₂₃ y) = A₁.s₂₃ y
  c_q : ∀ z, B.s₂₃ z = A₁.c₁₃ (B₁.s₂₃ z)
  p_x : ∀ x, A.s₁₀ x = A₁.s₁₀ (B₁.c₁₃ x)
  p_p : ∀ y, A.c₂₀ y = A₁.c₂₀ y
  p_q : ∀ z, A₁.s₁₀ (B₁.s₂₃ z) = 0
  q_x : ∀ x, B.s₁₀ (A.c₁₃ x) = B₁.s₁₀ x
  q_p : ∀ y, B.s₁₀ (A.s₂₃ y) = 0
  q_q : ∀ z, B.c₂₀ z = B₁.c₂₀ z

/-- The exchange at the first end and then at the second one. -/
def twoA (A : Splice X P X₁ P') (B : Splice X₁ Q X' Q') : ((X × P) × Q) ≃L[ℝ] ((X' × P') × Q') :=
  (((A.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ Q)).trans (permE X₁ P' Q)).trans (B.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ P'))).trans (permE X' Q' P')

/-- The exchange at the second end and then at the first one. -/
def twoB (B₁ : Splice X Q X₂ Q') (A₁ : Splice X₂ P X' P') : ((X × P) × Q) ≃L[ℝ] ((X' × P') × Q') :=
  (((permE X P Q).trans (B₁.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ P))).trans (permE X₂ Q' P)).trans (A₁.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ Q'))

theorem two_eq {A : Splice X P X₁ P'} {B : Splice X₁ Q X' Q'} {B₁ : Splice X Q X₂ Q'} {A₁ : Splice X₂ P X' P'} (h : SpliceComm A B B₁ A₁) (v : (X × P) × Q) : twoA A B v = twoB B₁ A₁ v := by
  obtain ⟨⟨x, y⟩, z⟩ := v
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change B.c₁₃ (A.c₁₃ x - A.s₂₃ y) - B.s₂₃ z = A₁.c₁₃ (B₁.c₁₃ x - B₁.s₂₃ z) - A₁.s₂₃ y
    rw [map_sub, map_sub, h.c_c, h.c_p, h.c_q]; abel
  · change A.s₁₀ x + A.c₂₀ y = A₁.s₁₀ (B₁.c₁₃ x - B₁.s₂₃ z) + A₁.c₂₀ y
    rw [map_sub, h.p_q, sub_zero, h.p_x, h.p_p]
  · change B.s₁₀ (A.c₁₃ x - A.s₂₃ y) + B.c₂₀ z = B₁.s₁₀ x + B₁.c₂₀ z
    rw [map_sub, h.q_p, sub_zero, h.q_x, h.q_q]

variable {Y R S Y₁ R' Y₂ S' Y' : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup R'] [NormedSpace ℝ R']
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup S'] [NormedSpace ℝ S'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [CompleteSpace X] [CompleteSpace P] [CompleteSpace Q] [CompleteSpace X₁] [CompleteSpace P'] [CompleteSpace X₂] [CompleteSpace Q'] [CompleteSpace X']
  [CompleteSpace Y] [CompleteSpace R] [CompleteSpace S] [CompleteSpace Y₁] [CompleteSpace R'] [CompleteSpace Y₂] [CompleteSpace S'] [CompleteSpace Y']
  {A : Splice X P X₁ P'} {B : Splice X₁ Q X' Q'} {B₁ : Splice X Q X₂ Q'} {A₁ : Splice X₂ P X' P'} {A' : Splice Y R Y₁ R'} {B' : Splice Y₁ S Y' S'} {B₁' : Splice Y S Y₂ S'} {A₁' : Splice Y₂ R Y' R'}
  {T : FredholmOp X Y} {U : FredholmOp P R} {V : FredholmOp Q S} {T₁ : FredholmOp X₁ Y₁} {U' : FredholmOp P' R'} {T₂ : FredholmOp X₂ Y₂} {V' : FredholmOp Q' S'} {T' : FredholmOp X' Y'}

theorem glue_perm (T : FredholmOp X Y) (U : FredholmOp P R) (V : FredholmOp Q S) (r : Or T) (a : Or U) (b : Or V) : glue (near_perm T U V) (sumRay (sumRay r a) b) = sgn (par U * par V) (sumRay (sumRay r b) a) :=
  (glue_eq_conjOr _ (fun _ => rfl) _).trans (conjOr_perm _ _ _ _)

/-- **The exchanges at two different ends commute** up to the sign `(-1)^{(ind U + ind U')(ind V + ind V')}`. The values of the gluing maps are written as sums with fixed orientations `a'`, `b'` of `U'`, `V'`. -/
theorem glue_comm (hX : SpliceComm A B B₁ A₁) (hY : SpliceComm A' B' B₁' A₁') (hA : SpliceCpt A A' T U T₁ U') (hB : SpliceCpt B B' T₁ V T' V') (hB₁ : SpliceCpt B₁ B₁' T V T₂ V') (hA₁ : SpliceCpt A₁ A₁' T₂ U T' U')
    {r : Or T} {a : Or U} {b : Or V} {a' : Or U'} {b' : Or V'} {r₁ : Or T₁} {r₂ : Or T₂} {q q' : Or T'} (e₁ : glue hA.near (sumRay r a) = sumRay r₁ a') (e₂ : glue hB.near (sumRay r₁ b) = sumRay q b')
    (f₁ : glue hB₁.near (sumRay r b) = sumRay r₂ b') (f₂ : glue hA₁.near (sumRay r₂ a) = sumRay q' a') : q' = sgn ((par U + par U') * (par V + par V')) q := by
  -- the first order
  have n1 := hA.near.sum (near_id V)
  have n2 := hB.near.sum (near_id U')
  have m1 := n1.trans (near_perm T₁ U' V)
  have m2 := m1.trans n2
  have m3 : Near (twoA A B) (twoA A' B') (prodOp (prodOp T U) V) (prodOp (prodOp T' U') V') := m2.trans (near_perm T' V' U')
  have g1 : glue m3 (sumRay (sumRay r a) b) = sgn (par U' * par V + par V' * par U') (sumRay (sumRay q a') b') := by
    refine (glue_glue m2 (near_perm T' V' U') m3 _).symm.trans ?_
    rw [← glue_glue m1 n2 m2, ← glue_glue n1 (near_perm T₁ U' V) m1, glue_sum hA.near (near_id V) n1, glue_refl, e₁, glue_perm, glue_sgn, glue_sgn, glue_sum hB.near (near_id U') n2, glue_refl, e₂, glue_perm, sgn_sgn]
  -- the second order
  have n3 := hB₁.near.sum (near_id U)
  have n4 := hA₁.near.sum (near_id V')
  have m4 := (near_perm T U V).trans n3
  have m5 := m4.trans (near_perm T₂ V' U)
  have m6 : Near (twoB B₁ A₁) (twoB B₁' A₁') (prodOp (prodOp T U) V) (prodOp (prodOp T' U') V') := m5.trans n4
  have g2 : glue m6 (sumRay (sumRay r a) b) = sgn (par U * par V + par V' * par U) (sumRay (sumRay q' a') b') := by
    refine (glue_glue m5 n4 m6 _).symm.trans ?_
    rw [← glue_glue m4 (near_perm T₂ V' U) m5, ← glue_glue (near_perm T U V) n3 m4, glue_perm, glue_sgn, glue_sgn, glue_sgn, glue_sum hB₁.near (near_id U) n3, glue_refl, f₁, glue_perm, glue_sgn, glue_sum hA₁.near (near_id V') n4, glue_refl, f₂, sgn_sgn]
  have g3 : glue m3 (sumRay (sumRay r a) b) = glue m6 (sumRay (sumRay r a) b) := glue_congr m3 m6 (two_eq hX) (two_eq hY) _
  rw [g1, g2, ← sumRay_sgn_left, ← sumRay_sgn_left, ← sumRay_sgn_left, ← sumRay_sgn_left] at g3
  have g4 := (exists_unique_sumRay b' _).unique g3 rfl
  have g5 := (exists_unique_sumRay a' _).unique g4 rfl
  have g6 : q' = sgn (par U * par V + par V' * par U) (sgn (par U' * par V + par V' * par U') q) := by rw [g5, sgn_sgn, sgn_of_even (Even.add_self _)]
  rw [g6, sgn_sgn]
  exact sgn_congr ⟨(par U + par U') * (par V + par V'), by ring⟩ q

/-- **An example**: `V × V` stands for the functions near the two ends of a piece; the first end is rotated by `θ`, the second by `φ`. -/
theorem spliceComm_example (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (θ φ : ℝ) : SpliceComm (neckOne V θ).flip (neckTwo V φ) (neckTwo V φ) (neckOne V θ).flip where
  c_c _ := rfl
  c_p _ := Prod.ext rfl (smul_zero (Real.cos φ))
  c_q _ := Prod.ext (smul_zero (Real.sin θ)).symm rfl
  p_x _ := rfl
  p_p _ := rfl
  p_q _ := smul_zero (Real.cos θ)
  q_x _ := rfl
  q_p _ := smul_zero (Real.sin φ)
  q_q _ := rfl

end Two

end SFT.Orientation
