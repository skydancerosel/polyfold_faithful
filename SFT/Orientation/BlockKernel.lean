import SFT.Orientation.BlockAtFace
import SFT.Orientation.TwoFloors

/-!
# The operator at a face in block form: operators with a kernel

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (math/0010059), §1.8.

The curves on the two floors need not be isolated: the operators `L_u`, `L_v` are onto and may have a kernel. An orientation of an operator which is onto is an orientation of its kernel, given by a frame.

* `kerOr a`: the orientation of an operator which is onto, given by a basis `a` of the kernel. `kerLineOr`, `unitOr` are the cases of one vector and of none.
* `conjOr_kerOr`, **`sumRay_kerOr`**, `sumRay_kerOr_unitOr`: other coordinates, sums.
* **`colsOr_kerOr`**: for one column the kernel has the frame `(k, (0, a_1), …, (0, a_n))`, `k` any vector with a positive first component.
* **`tr_block_frames`**: if an orientation is `(-1)^j h ∧ (o_u ⊕ o_v ⊕ o_C)` in the coordinates of the splitting, and `o_u`, `o_v`, `o_C` are on `L_u`, `L_v`, `L_C` the frames `a_u`, `a_v`, `a_C` up to signs, then on the operator in block form it is the product of the signs times the frame `(k, a_u, a_v, a_C)`, `h(k) > 0`.
* **`tr_block_frame`**: the case of an isomorphism `L_C` with the orientation `1 ⊗ 1*`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {E F G H E₀ F₀ E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]

/-! ## 1. Frames -/

theorem coker_of_surjective {T : FredholmOp E F} (hs : Function.Surjective T.1) : 0 = finrank ℝ (Coker T) := by
  have : Subsingleton (Coker T) := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hs)
  exact finrank_zero_of_subsingleton.symm

/-- The orientation of an operator which is onto, given by a basis of the kernel. -/
def kerOr {T : FredholmOp E F} (hs : Function.Surjective T.1) {n : ℕ} {a : Fin n → Ker T} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker T)) : Or T :=
  rayOfNeZero ℝ (vec T a hn (Fin.elim0 : Fin 0 → Coker T) (coker_of_surjective hs)) (vec_ne_zero_of ha hn (linearIndependent_empty_type (R := ℝ)) _)

theorem kerLineOr_eq_kerOr {T : FredholmOp E F} (hs : Function.Surjective T.1) (h1 : 1 = finrank ℝ (Ker T)) (h0 : 0 = finrank ℝ (Coker T)) {k : Ker T} (hk : k ≠ 0) : kerLineOr h1 h0 hk = kerOr hs (a := fun _ : Fin 1 => k) (linearIndependent_unique_iff.2 hk) h1 := rfl

theorem unitOr_eq_kerOr {T : FredholmOp E F} (h : IsIso T) : unitOr h = kerOr h.2 (a := Fin.elim0) (linearIndependent_empty_type (R := ℝ)) h.ker := rfl

theorem kerOr_congr {T : FredholmOp E F} (hs : Function.Surjective T.1) {n : ℕ} {a a' : Fin n → Ker T} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker T)) (e : ∀ i, a i = a' i) (ha' : LinearIndependent ℝ a') : kerOr hs ha hn = kerOr hs ha' hn := by
  obtain rfl : a = a' := funext e
  rfl

/-- The frame in other coordinates. -/
theorem conjOr_kerOr (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) {T : FredholmOp E F} {S : FredholmOp G H} (h : ∀ v, S.1 (A v) = Γ (T.1 v)) (hs : Function.Surjective T.1) (hs' : Function.Surjective S.1) {n : ℕ} {a : Fin n → Ker T} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker T))
    {a' : Fin n → Ker S} (ha' : LinearIndependent ℝ a') (hn' : n = finrank ℝ (Ker S)) (e : ∀ i, (a' i).1 = A (a i).1) : conjOr A Γ h (kerOr hs ha hn) = kerOr hs' ha' hn' := by
  refine ray_congr ((conj_vec A Γ h a hn (linearIndependent_empty_type (R := ℝ)) _).trans ?_) _ _
  exact vec_congr (funext fun i => Subtype.ext (e i).symm) (funext fun i => i.elim0) _ _ _ _

theorem surjective_sum {T : FredholmOp E F} {S : FredholmOp G H} (hs : Function.Surjective T.1) (hs' : Function.Surjective S.1) : Function.Surjective (prodOp T S).1 := fun y => by
  obtain ⟨x, hx⟩ := hs y.1
  obtain ⟨x', hx'⟩ := hs' y.2
  exact ⟨(x, x'), Prod.ext hx hx'⟩

/-- **The frame of a sum**: first the frame of the first operator. -/
theorem sumRay_kerOr {T : FredholmOp E F} {S : FredholmOp G H} (hs : Function.Surjective T.1) (hs' : Function.Surjective S.1) {n n' : ℕ} {a : Fin n → Ker T} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker T)) {a' : Fin n' → Ker S} (ha' : LinearIndependent ℝ a')
    (hn' : n' = finrank ℝ (Ker S)) {b : Fin (n + n') → Ker (prodOp T S)} (hb : LinearIndependent ℝ b) (hm : n + n' = finrank ℝ (Ker (prodOp T S))) (e : ∀ i, (b (Fin.castAdd n' i)).1 = ((a i).1, 0)) (e' : ∀ i, (b (Fin.natAdd n i)).1 = (0, (a' i).1)) :
    sumRay (kerOr hs ha hn) (kerOr hs' ha' hn') = kerOr (surjective_sum hs hs') hb hm := by
  have z : LinearIndependent ℝ (Fin.elim0 : Fin 0 → Coker T) := linearIndependent_empty_type
  have z' : LinearIndependent ℝ (Fin.elim0 : Fin 0 → Coker S) := linearIndependent_empty_type
  have g := vecSum_vec ha hn z (coker_of_surjective hs) ha' hn' z' (coker_of_surjective hs') hm (coker_of_surjective (surjective_sum hs hs'))
  rw [zero_mul, pow_zero, one_smul] at g
  refine (sumRay_ray _ _).trans (ray_congr (g.trans (vec_congr (funext fun i => ?_) (funext fun i => (Fin.cast (Nat.add_zero 0) i).elim0) _ _ _ _)) _ _)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; exact Subtype.ext (e i).symm
  · rw [Fin.append_right]; exact Subtype.ext (e' i).symm

/-- A sum with an isomorphism has the same frame. -/
theorem sumRay_kerOr_unitOr {T : FredholmOp E F} {S : FredholmOp G H} (hs : Function.Surjective T.1) (h : IsIso S) {n : ℕ} {a : Fin n → Ker T} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker T)) {b : Fin n → Ker (prodOp T S)} (hb : LinearIndependent ℝ b)
    (hm : n = finrank ℝ (Ker (prodOp T S))) (e : ∀ i, (b i).1 = ((a i).1, 0)) : sumRay (kerOr hs ha hn) (unitOr h) = kerOr (surjective_sum hs h.2) hb hm :=
  sumRay_kerOr hs h.2 ha hn (a' := Fin.elim0) (linearIndependent_empty_type (R := ℝ)) h.ker (b := b) hb hm e fun i => i.elim0

/-! ## 2. One column -/

variable (B : ℝ →L[ℝ] F) {D : FredholmOp E F}

theorem surjective_cols (hs : Function.Surjective D.1) : Function.Surjective (colsOp B D).1 := fun y => by
  obtain ⟨x, hx⟩ := hs y
  exact ⟨(0, x), by change B 0 + D.1 x = y; rw [map_zero, zero_add, hx]⟩

/-- **One column over an operator which is onto.** If `o` is the frame `a` of `ker D`, then `e ∧ o` is the frame `(k, (0, a_1), …, (0, a_n))` of the kernel, where `k` is any vector of the kernel with a positive first component. It does not depend on the column. -/
theorem colsOr_kerOr (hs : Function.Surjective D.1) {n : ℕ} {a : Fin n → Ker D} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker D)) {b : Fin (1 + n) → Ker (colsOp B D)} (hb : LinearIndependent ℝ b) (hm : 1 + n = finrank ℝ (Ker (colsOp B D)))
    (hpos : 0 < (b (Fin.castAdd n 0)).1.1) (e : ∀ i, (b (Fin.natAdd 1 i)).1 = (0, (a i).1)) : colsOr B lineK (kerOr hs ha hn) = kerOr (surjective_cols B hs) hb hm := by
  let k := b (Fin.castAdd n 0)
  let δ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 k.1.1 hpos.ne')
  let l : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight k.1.2
  have hk : B k.1.1 + D.1 k.1.2 = 0 := k.2
  have sp : ∀ w, (colsOp B D).1 (triE δ (ContinuousLinearEquiv.refl ℝ E) l w) = ContinuousLinearEquiv.refl ℝ F ((colsOp (0 : ℝ →L[ℝ] F) D).1 w) := fun w => by
    change B (k.1.1 * w.1) + D.1 (w.2 + w.1 • k.1.2) = 0 + D.1 w.2
    rw [map_add, map_smul, mul_comm, ← smul_eq_mul, map_smul, zero_add, add_left_comm, ← smul_add, hk, smul_zero, add_zero]
  have s : ∀ w, (colsOp B D).1 (((ContinuousLinearEquiv.refl ℝ (ℝ × E)).trans (triE δ (ContinuousLinearEquiv.refl ℝ E) l)) w) = ((punitE F).symm.trans (ContinuousLinearEquiv.refl ℝ F)) ((prodOp (zK ℝ) D).1 w) := fun w =>
    (sp w).trans (congrArg _ (zero_cols_spec D w))
  have h1 := glue_cols_tri δ (near_refl (Cpt.refl D)) l 0 B lineK (kerOr hs ha hn)
  rw [glue_refl, conjOr_posScale hpos, glue_eq_conjOr _ sp, colsOr_zero, conjOr_conjOr _ _ _ _ _ _ s] at h1
  rw [← h1]
  -- the frame of the sum
  have n1 : 1 + n = finrank ℝ (Ker (prodOp (zK ℝ) D)) := hm.trans (conjKerEquiv _ _ s).finrank_eq.symm
  let b₀ : Fin (1 + n) → Ker (prodOp (zK ℝ) D) := fun i => (conjKerEquiv _ _ s).symm (b i)
  have hb₀ : LinearIndependent ℝ b₀ := hb.map' _ (conjKerEquiv _ _ s).symm.ker
  have hz : Function.Surjective (zK ℝ).1 := fun _ => ⟨0, Subsingleton.elim _ _⟩
  have hb1 : ∀ i, ((conjKerEquiv _ _ s) (b₀ i)) = b i := fun i => (conjKerEquiv _ _ s).apply_symm_apply (b i)
  have inj := (conjKerEquiv _ _ s).injective
  have u1 : ∀ i : Fin 1, (b₀ (Fin.castAdd n i)).1 = ((lineVec i).1, 0) := fun i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    have hv : (prodOp (zK ℝ) D).1 ((1 : ℝ), (0 : E)) = 0 := Prod.ext rfl (map_zero D.1)
    have e2 : conjKerEquiv _ _ s ⟨((1 : ℝ), (0 : E)), hv⟩ = b (Fin.castAdd n 0) := Subtype.ext (Prod.ext (mul_one k.1.1) (by change (0 : E) + (1 : ℝ) • k.1.2 = k.1.2; rw [one_smul, zero_add]))
    exact congrArg Subtype.val (inj ((hb1 _).trans e2.symm))
  have u2 : ∀ i : Fin n, (b₀ (Fin.natAdd 1 i)).1 = (0, (a i).1) := fun i => by
    have hv : (prodOp (zK ℝ) D).1 ((0 : ℝ), (a i).1) = 0 := Prod.ext rfl (a i).2
    have e2 : conjKerEquiv _ _ s ⟨((0 : ℝ), (a i).1), hv⟩ = b (Fin.natAdd 1 i) := Subtype.ext ((Prod.ext (mul_zero k.1.1) (by change (a i).1 + (0 : ℝ) • k.1.2 = (a i).1; rw [zero_smul, add_zero])).trans (e i).symm)
    exact congrArg Subtype.val (inj ((hb1 _).trans e2.symm))
  have a1 : sumRay lineK (kerOr hs ha hn) = kerOr (surjective_sum hz hs) hb₀ n1 := sumRay_kerOr hz hs linearIndependent_lineVec finrank_ker_zeroOp.symm ha hn hb₀ n1 u1 u2
  rw [a1]
  exact conjOr_kerOr _ _ s _ _ hb₀ n1 hb hm fun i => (congrArg Subtype.val (hb1 i)).symm

/-! ## 3. The block form -/

variable {Tu Lu : FredholmOp E₀ F₀} {Tv Lv : FredholmOp E₁ F₁} {Tc Lc : FredholmOp E₂ F₂} {T S : FredholmOp E F} {a : E ≃L[ℝ] (ℝ × ((E₀ × E₁) × E₂))} {g : F ≃L[ℝ] ((F₀ × F₁) × F₂)} {B₀ C : ℝ →L[ℝ] (F₀ × F₁) × F₂}

/-- **The orientation of an operator in block form, with kernels.** Let `(a, g)` take `T` up to a compact operator to a column next to `T_u ⊕ T_v ⊕ T_C`, and the orientation `o` of `T` to `(-1)^j h ∧ (o_u ⊕ o_v ⊕ o_C)`. Let `S` differ from `T` by a compact operator, and let `(a, g)` take `S` to a column next to `L_u ⊕ L_v ⊕ L_C`, where
`L_u`, `L_v`, `L_C` are onto. Let the transported orientations be `(-1)^{i_u}`, `(-1)^{i_v}`, `(-1)^{i_C}` times the frames `a_u`, `a_v`, `a_C` of the kernels. Then the orientation of `S` is `(-1)^{j + i_u + i_v + i_C}` times the frame `(k, a_u, a_v, a_C)` of `ker S`, where `k` is any vector of the kernel with `h(k) > 0`. -/
theorem tr_block_frames (hu : Function.Surjective Lu.1) (hv : Function.Surjective Lv.1) (hc : Function.Surjective Lc.1) (cu : Cpt Tu Lu) (cv : Cpt Tv Lv) (cc : Cpt Tc Lc) {ou : Or Tu} {ov : Or Tv} {oc : Or Tc} (cS : Cpt T S)
    (n : Near a g T (colsOp B₀ (prodOp (prodOp Tu Tv) Tc))) {o : Or T} {j : ℕ} (ho : glue n o = sgn j (colsOr B₀ lineK (sumRay (sumRay ou ov) oc))) (hS : ∀ x, (colsOp C (prodOp (prodOp Lu Lv) Lc)).1 (a x) = g (S.1 x)) (hs : Function.Surjective S.1)
    {nu nv nc iu iv ic : ℕ} {au : Fin nu → Ker Lu} (hau : LinearIndependent ℝ au) (hnu : nu = finrank ℝ (Ker Lu)) (hou : tr cu ou = sgn iu (kerOr hu hau hnu)) {av : Fin nv → Ker Lv} (hav : LinearIndependent ℝ av) (hnv : nv = finrank ℝ (Ker Lv)) (hov : tr cv ov = sgn iv (kerOr hv hav hnv))
    {ac : Fin nc → Ker Lc} (hac : LinearIndependent ℝ ac) (hnc : nc = finrank ℝ (Ker Lc)) (hoc : tr cc oc = sgn ic (kerOr hc hac hnc))
    {b : Fin (1 + (nu + nv + nc)) → Ker S} (hb : LinearIndependent ℝ b) (hm : 1 + (nu + nv + nc) = finrank ℝ (Ker S)) (hpos : 0 < (a (b (Fin.castAdd (nu + nv + nc) 0)).1).1) (e₁ : ∀ i, a (b (Fin.natAdd 1 (Fin.castAdd nc (Fin.castAdd nv i)))).1 = (0, (((au i).1, 0), 0)))
    (e₂ : ∀ i, a (b (Fin.natAdd 1 (Fin.castAdd nc (Fin.natAdd nu i)))).1 = (0, ((0, (av i).1), 0))) (e₃ : ∀ i, a (b (Fin.natAdd 1 (Fin.natAdd (nu + nv) i))).1 = (0, (0, (ac i).1))) : tr cS o = sgn (j + (iu + iv + ic)) (kerOr hs hb hm) := by
  have c0 : Cpt (prodOp Tu Tv) (prodOp Lu Lv) := Cpt.sum cu cv
  have c1 : Cpt (prodOp (prodOp Tu Tv) Tc) (prodOp (prodOp Lu Lv) Lc) := Cpt.sum c0 cc
  have huv := surjective_sum hu hv
  have hall := surjective_sum huv hc
  -- the frames of the kernels
  let q : Ker S ≃ₗ[ℝ] Ker (colsOp C (prodOp (prodOp Lu Lv) Lc)) := conjKerEquiv a g hS
  let b' : Fin (1 + (nu + nv + nc)) → Ker (colsOp C (prodOp (prodOp Lu Lv) Lc)) := fun i => q (b i)
  have hb' : LinearIndependent ℝ b' := hb.map' _ q.ker
  let k₁ : Fin (nu + nv) → Ker (prodOp Lu Lv) := Fin.append (kerInl Lu.1 Lv.1 ∘ au) (kerInr Lu.1 Lv.1 ∘ av)
  have r₁ : ∀ i, (k₁ (Fin.castAdd nv i)).1 = ((au i).1, 0) := fun i => congrArg Subtype.val (Fin.append_left _ _ i)
  have r₂ : ∀ i, (k₁ (Fin.natAdd nu i)).1 = (0, (av i).1) := fun i => congrArg Subtype.val (Fin.append_right _ _ i)
  let k₂ : Fin (nu + nv + nc) → Ker (prodOp (prodOp Lu Lv) Lc) := Fin.append (kerInl (prodOp Lu Lv).1 Lc.1 ∘ k₁) (kerInr (prodOp Lu Lv).1 Lc.1 ∘ ac)
  have s₁ : ∀ i, (k₂ (Fin.castAdd nc i)).1 = ((k₁ i).1, 0) := fun i => congrArg Subtype.val (Fin.append_left _ _ i)
  have s₂ : ∀ i, (k₂ (Fin.natAdd (nu + nv) i)).1 = (0, (ac i).1) := fun i => congrArg Subtype.val (Fin.append_right _ _ i)
  have t : ∀ i, (b' (Fin.natAdd 1 i)).1 = (0, (k₂ i).1) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [s₁]
      revert i
      refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · rw [r₁]; exact e₁ i
      · rw [r₂]; exact e₂ i
    · rw [s₂]; exact e₃ i
  have hk₂ : LinearIndependent ℝ k₂ := by
    have h1 : LinearIndependent ℝ fun i => (b' (Fin.natAdd 1 i)).1 := (hb'.comp _ (Fin.natAdd_injective _ _)).map' (Submodule.subtype _) (Submodule.ker_subtype _)
    rw [show (fun i => (b' (Fin.natAdd 1 i)).1) = ((LinearMap.inr ℝ ℝ ((E₀ × E₁) × E₂)) ∘ₗ Submodule.subtype _) ∘ k₂ from funext t] at h1
    exact h1.of_comp
  have hk₁ : LinearIndependent ℝ k₁ := by
    have h1 : LinearIndependent ℝ (k₂ ∘ Fin.castAdd nc) := hk₂.comp _ (Fin.castAdd_injective _ _)
    rw [show k₂ ∘ Fin.castAdd nc = kerInl (prodOp Lu Lv).1 Lc.1 ∘ k₁ from funext fun i => Fin.append_left _ _ i] at h1
    exact LinearIndependent.of_comp (kerInl (prodOp Lu Lv).1 Lc.1) h1
  have d1 : nu + nv = finrank ℝ (Ker (prodOp Lu Lv)) := by rw [← kerSum_finrank, ← hnu, ← hnv]
  have d2 : nu + nv + nc = finrank ℝ (Ker (prodOp (prodOp Lu Lv) Lc)) := by rw [← kerSum_finrank, ← d1, ← hnc]
  have w1 := sumRay_kerOr hu hv hau hnu hav hnv hk₁ d1 r₁ r₂
  have w2 := sumRay_kerOr huv hc hk₁ d1 hac hnc hk₂ d2 s₁ s₂
  have v1 : sumRay (tr cu ou) (tr cv ov) = sgn (iu + iv) (kerOr huv hk₁ d1) := by rw [hou, hov, sumRay_sgn_left, sumRay_sgn_right, sgn_sgn, w1]
  have v2 : sumRay (sumRay (tr cu ou) (tr cv ov)) (tr cc oc) = sgn (iu + iv + ic) (kerOr hall hk₂ d2) := by rw [v1, hoc, sumRay_sgn_left, sumRay_sgn_right, sgn_sgn, w2]
  have w3 := colsOr_kerOr C hall hk₂ d2 hb' (hm.trans q.finrank_eq) hpos t
  -- the transport
  have m : Near (ContinuousLinearEquiv.refl ℝ (ℝ × ((E₀ × E₁) × E₂))) (ContinuousLinearEquiv.refl ℝ ((F₀ × F₁) × F₂)) (colsOp B₀ (prodOp (prodOp Tu Tv) Tc)) (colsOp C (prodOp (prodOp Lu Lv) Lc)) := near_cols_glue (near_refl c1) B₀ C
  have w4 : glue m (colsOr B₀ lineK (sumRay (sumRay ou ov) oc)) = sgn (iu + iv + ic) (kerOr (surjective_cols C hall) hb' (hm.trans q.finrank_eq)) := by
    have h1 := glue_cols (near_refl c1) B₀ C lineK (sumRay (sumRay ou ov) oc)
    rw [glue_refl_eq_tr c1, tr_sum c0 cc, tr_sum cu cv, v2, colsOr_sgn, w3] at h1
    rw [← h1]
    exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  have nS : Near a g S (colsOp C (prodOp (prodOp Lu Lv) Lc)) := near_of_eq hS
  refine glue_injective nS ?_
  rw [← glue_refl_eq_tr cS, glue_glue (near_refl cS) nS ((near_refl cS).trans nS), glue_sgn, glue_eq_conjOr nS hS, conjOr_kerOr a g hS hs (surjective_cols C hall) hb hm hb' (hm.trans q.finrank_eq) fun _ => rfl, ← sgn_sgn, ← w4, ← glue_sgn, ← ho,
    glue_glue n m (n.trans m)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-- **The case of an isomorphism over the trivial cylinders**: the frame is `(k, a_u, a_v)`. -/
theorem tr_block_frame (hu : Function.Surjective Lu.1) (hv : Function.Surjective Lv.1) (hc : IsIso Lc) (cu : Cpt Tu Lu) (cv : Cpt Tv Lv) (cc : Cpt Tc Lc) {ou : Or Tu} {ov : Or Tv} {oc : Or Tc} (hoc : tr cc oc = unitOr hc) (cS : Cpt T S)
    (n : Near a g T (colsOp B₀ (prodOp (prodOp Tu Tv) Tc))) {o : Or T} {j : ℕ} (ho : glue n o = sgn j (colsOr B₀ lineK (sumRay (sumRay ou ov) oc))) (hS : ∀ x, (colsOp C (prodOp (prodOp Lu Lv) Lc)).1 (a x) = g (S.1 x)) (hs : Function.Surjective S.1)
    {nu nv iu iv : ℕ} {au : Fin nu → Ker Lu} (hau : LinearIndependent ℝ au) (hnu : nu = finrank ℝ (Ker Lu)) (hou : tr cu ou = sgn iu (kerOr hu hau hnu)) {av : Fin nv → Ker Lv} (hav : LinearIndependent ℝ av) (hnv : nv = finrank ℝ (Ker Lv)) (hov : tr cv ov = sgn iv (kerOr hv hav hnv))
    {b : Fin (1 + (nu + nv)) → Ker S} (hb : LinearIndependent ℝ b) (hm : 1 + (nu + nv) = finrank ℝ (Ker S)) (hpos : 0 < (a (b (Fin.castAdd (nu + nv) 0)).1).1) (e₁ : ∀ i, a (b (Fin.natAdd 1 (Fin.castAdd nv i))).1 = (0, (((au i).1, 0), 0)))
    (e₂ : ∀ i, a (b (Fin.natAdd 1 (Fin.natAdd nu i))).1 = (0, ((0, (av i).1), 0))) : tr cS o = sgn (j + (iu + iv)) (kerOr hs hb hm) :=
  tr_block_frames hu hv hc.2 cu cv cc cS n ho hS hs hau hnu hou hav hnv hov (nc := 0) (ic := 0) (ac := Fin.elim0) (linearIndependent_empty_type (R := ℝ)) hc.ker (hoc.trans (sgn_of_even Even.zero _).symm) (b := b) hb hm hpos e₁ e₂ fun i => i.elim0

end SFT.Orientation
