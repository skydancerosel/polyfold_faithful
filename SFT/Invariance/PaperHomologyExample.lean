import SFT.Invariance.GeometricInverse
import SFT.Invariance.PaperConjugation

/-!
# The homologies on the two completions of the Weyl algebra are different

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

Let `a` be an odd and `b` an even letter, and `H = ħ⁻¹ p_a - q_b p_a`. This is one element of `W V`, with finitely many monomials, `H H = 0` and `ħ H ∈ W₊` (`ham`), so it is a Hamiltonian over `ħ` in all versions of the Weyl algebra, with the same coefficients.

* **`subsingleton_homology_paper`**: on `W₊ = WPPos V pol` the homology of `[H, ·]` is `0`. For `pol = True` this is the algebra of the source with real powers of `T` as coefficients. The element `1` is exact: `[H, g] = 1` for `g = κ_a⁻¹ q_a ∑_k ħ^k q_b^k`, since `H = ħ⁻¹ (1 - ħ q_b) p_a`.
* **`one_ne_zero_hat`**: on `W₊` in the completion `WHat V K` the class of `1` is not `0`, for all `K`. The coefficients of an element `g` with `[H, g] = 1` at the monomials `ħ^k q_b^k q_a` are determined and not `0`, and a common bound `T(N) ≤ T(P) + K A + c` excludes this.
* **`isEmpty_ringEquiv`**, **`not_isoOverHbar`**: so the two homology rings are not isomorphic, for all `K`. The homology depends on the completion, and the theorems on the invariance for the two versions are different statements.
* `exists_not_isoOverHbar`: the hypotheses can be satisfied.

The example is algebraic. It is not shown here that `H` comes from the holomorphic curves of a stable Hamiltonian structure.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl.PaperHomologyExample

open Function
open scoped NNReal

variable {O : Type*} {V : Vars O} {K : ℝ≥0} {pol : Prop} {a b : O}

/-! ## 1. The Hamiltonian -/

/-- The monomial `ħ⁻¹ p_a`. -/
def i₀ (a : O) : Mon O := ⟨0, Finsupp.single a 1, -1, 0⟩

/-- The monomial `q_b p_a`. -/
def i₁ (a b : O) : Mon O := ⟨Finsupp.single b 1, Finsupp.single a 1, 0, 0⟩

/-- The monomial `ħ^k q_b^k`. -/
def nn (b : O) (k : ℕ) : Mon O := ⟨Finsupp.single b k, 0, k, 0⟩

/-- The monomial `ħ^k q_b^k q_a`. -/
def jj (a b : O) (k : ℕ) : Mon O := ⟨Finsupp.single b k + Finsupp.single a 1, 0, k, 0⟩

section Basic

variable (ha : V.odd a) (hb : ¬ V.odd b)
include ha hb

theorem ne_ab : a ≠ b := fun h => hb (h ▸ ha)

omit ha hb in
theorem red₀ : (i₀ a).IsReduced V := fun o _ => ⟨by simp [i₀], by classical simp only [i₀, Finsupp.single_apply]; split_ifs <;> simp⟩

omit ha in
theorem red₁ : (i₁ a b).IsReduced V := fun o ho => ⟨by
  classical
  have : b ≠ o := fun h => hb (h ▸ ho)
  simp [i₁, this], by classical simp only [i₁, Finsupp.single_apply]; split_ifs <;> simp⟩

omit ha hb in
theorem ħinv_mul_p : W.ħinv V * W.p V a = mon V (i₀ a) := by
  have h := mon_mul_mon (V := V) (m := ⟨0, 0, -1, 0⟩) (m' := ⟨0, Finsupp.single a 1, 0, 0⟩) (fun o => Or.inl rfl)
  refine h.trans ?_
  simp [inv]
  congr 1; ext <;> simp [i₀]

omit ha in
theorem mpar_i₁ : V.mpar (i₁ a b) = V.mpar (i₀ a) := by simp [Vars.mpar, i₀, i₁, V.par_single, tot, hb]

omit hb in
theorem mpar_i₀ : V.mpar (i₀ a) = 1 := by simp [Vars.mpar, i₀, V.par_single, tot, ha]

omit ha hb in
theorem support_H : support (W.ħinv V * W.p V a - W.q V b * W.p V a).1 ⊆ {i₀ a, i₁ a b} := fun m hm => by
  classical
  rw [ħinv_mul_p, W.q_mul_p] at hm
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  apply hm
  change (mon V (i₀ a)).1 m - (mon V (i₁ a b)).1 m = 0
  rw [mon_apply, mon_apply, if_neg (fun h' => h.1 h'.1), if_neg (fun h' => h.2 h'.1), sub_zero]

/-- **The Hamiltonian `H = ħ⁻¹ p_a - q_b p_a`** over `ħ`, for an odd letter `a` and an even letter `b`. -/
def ham : HbarHam (hbarPartW V) where
  H := W.ħinv V * W.p V a - W.q V b * W.p V a
  odd := by
    change W.grade _ = _
    rw [ħinv_mul_p, W.q_mul_p]
    have e : W.grade (mon V (i₀ a) - mon V (i₁ a b)) = W.grade (mon V (i₀ a)) - W.grade (mon V (i₁ a b)) := map_sub (parityW V).σ _ _
    refine e.trans ?_
    rw [W.grade_mon, W.grade_mon, mpar_i₁ hb, mpar_i₀ ha, χ_one, neg_smul, neg_smul, one_smul, one_smul, neg_sub_neg, neg_sub]; rfl
  sq := by
    have h1 : W.p V a * W.p V a = 0 := (W.sq_odd a ha).2
    have h2 : W.p V a * W.q V b = W.q V b * W.p V a := by rw [W.p_mul_q_of_ne (ne_ab ha hb), sgn, if_neg (fun h => hb h.2), one_smul]
    have h3 : W.p V a * W.ħinv V = W.ħinv V * W.p V a := (W.ħinv_comm (W.p V a)).symm
    have h4 : W.p V a * (W.ħinv V * W.p V a - W.q V b * W.p V a) = 0 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, h3, h2, mul_assoc, mul_assoc, h1, mul_zero, mul_zero, sub_zero]
    rw [sub_mul, mul_assoc, mul_assoc, h4, mul_zero, mul_zero, sub_zero]
  mem := W.ħ_mul_mem_iff.2 fun m hm => by
    rcases support_H hm with rfl | rfl
    · exact le_rfl
    · exact neg_one_lt_zero.le

theorem ham_H : (ham ha hb).H = W.ħinv V * W.p V a - W.q V b * W.p V a := rfl

/-- `H` lies in the completion with a common bound, for all `K`. -/
theorem mem_hatSub (K : ℝ≥0) : (ham ha hb).H ∈ hatSub V K :=
  ProductData.adm_of_finite (V.dataHat K) ((Set.toFinite _).subset support_H) fun m hm => (ham ha hb).H.2.1 m hm

/-- `H` lies in the algebra without a common bound. -/
theorem admP (pol : Prop) : V.AdmP pol (support (ham ha hb).H.1) :=
  .of_finite (fun m hm => (ham ha hb).H.2.1 m hm) ((Set.toFinite _).subset support_H)

end Basic

/-! ## 2. The completion with a common bound -/

section Hat

variable (ha : V.odd a) (hb : ¬ V.odd b)
include ha hb

/-- The coefficient of `ħ^{k+1} q_b^{k+1}` in `(q_b p_a) (ħ^k q_b^k q_a)` is not `0`. -/
theorem c_ne (k : ℕ) : V.c (i₁ a b) (jj a b k) (nn b (k + 1)) ≠ 0 := by
  classical
  have hab := ne_ab ha hb
  unfold Vars.c
  rw [if_pos (Prod.ext (by simp [Mon.deg, i₁, jj, nn]; ring) (by simp [Mon.deg, i₁, jj, nn]))]
  refine mul_ne_zero (χ_ne_zero _) ?_
  rw [V.L_eq_prod (S := {a, b}) (by
    intro o ho
    have h1 := Finsupp.mem_support_iff.1 ho
    by_contra h2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    apply h1
    simp [i₁, Ne.symm h2.1, Ne.symm h2.2]) (by
    intro o ho
    have h1 := Finsupp.mem_support_iff.1 ho
    by_contra h2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    apply h1
    simp [jj, Ne.symm h2.1, Ne.symm h2.2]) (by
    intro o ho
    have h1 := Finsupp.mem_support_iff.1 ho
    by_contra h2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    apply h1
    simp [nn, Ne.symm h2.2])]
  rw [Finset.prod_pair hab]
  refine mul_ne_zero ?_ ?_
  · simp only [Mon.x_apply, i₁, jj, nn, Finsupp.add_apply, Finsupp.single_apply, if_neg hab.symm, Finsupp.coe_zero, Pi.zero_apply, zero_add, if_true]
    rw [letterC_pq, if_pos (show ((0, 0) : ℕ × ℕ) = 0 from rfl)]
    exact Nat.cast_ne_zero.2 (V.κ_pos a).ne'
  · simp only [Mon.x_apply, i₁, jj, nn, Finsupp.add_apply, Finsupp.single_apply, if_neg hab, Finsupp.coe_zero, Pi.zero_apply, add_zero, if_true]
    rw [letterC_of_noContr (Or.inl rfl) (fun h => (hb h).elim), if_pos (by simp [add_comm])]
    exact one_ne_zero

omit ha hb in
theorem eq_jj₀ {m : Mon O} {k : ℕ} (h : Contr (i₀ a) m (nn b k)) : m = jj a b k := by
  classical
  obtain ⟨Z, e1, e2, hZ, -, e5, e6⟩ := h
  have hp : Z = Finsupp.single a 1 + m.p := by simpa [i₀, nn] using e2
  have hm : m.p = 0 := by ext o; have := hZ o; rw [hp] at this; simp [i₀] at this ⊢; omega
  rw [hm, add_zero] at hp
  subst hp
  refine Mon.ext ?_ hm ?_ ?_
  · simpa [i₀, nn, jj] using e1.symm
  · simp [i₀, nn] at e5; simp [jj]; omega
  · simpa [i₀, nn, jj] using e6.symm

omit ha hb in
theorem eq_jj₁ {m : Mon O} {k : ℕ} (h : Contr (i₁ a b) m (nn b (k + 1))) : m = jj a b k := by
  classical
  obtain ⟨Z, e1, e2, e3, -, e5, e6⟩ := h
  have hp : Z = Finsupp.single a 1 + m.p := by simpa [i₁, nn] using e2
  have hm : m.p = 0 := by ext o; have := e3 o; rw [hp] at this; simp [i₁] at this ⊢; omega
  rw [hm, add_zero] at hp
  subst hp
  refine Mon.ext ?_ hm ?_ ?_
  · refine add_left_cancel (a := Finsupp.single b 1) ?_
    simp only [i₁, nn, jj] at e1 ⊢
    rw [← e1, ← add_assoc, ← Finsupp.single_add, add_comm 1 k]
  · simp [i₁, nn] at e5; simp [jj]; omega
  · simpa [i₁, nn, jj] using e6.symm

/-- `H = ħ⁻¹ p_a - q_b p_a` -/
def HH (V : Vars O) (K : ℝ≥0) (a b : O) : WHat V K := (V.dataHat K).basis (i₀ a) - (V.dataHat K).basis (i₁ a b)

/-- `1` is not `H g ± g' H` for elements of the second completion. -/
theorem one_ne (g g' : WHat V K) : HH V K a b * g - g' * HH V K a b ≠ 1 := fun e => by
  classical
  have r0 : (i₀ a) ∈ (V.dataHat K).red := red₀
  have r1 : (i₁ a b) ∈ (V.dataHat K).red := red₁ hb
  -- the second product has no terms without `p`
  have h2 : ∀ k, (g' * HH V K a b).1 (nn b k) = 0 := fun k => by
    by_contra h
    obtain ⟨m, m', -, h1, Z, -, e2, e3, -⟩ := WHat.exists_of_mul_ne h
    have h3 : m'.p = Finsupp.single a 1 := by
      by_contra h4
      apply h1
      change ((V.dataHat K).basis (i₀ a)).1 m' - ((V.dataHat K).basis (i₁ a b)).1 m' = 0
      rw [ProductData.basis_apply r0, ProductData.basis_apply r1, if_neg (fun h => h4 (by rw [h]; rfl)), if_neg (fun h => h4 (by rw [h]; rfl)), sub_zero]
    have h4 := DFunLike.congr_fun e2 a
    have h5 := e3 a
    simp [nn, h3] at h4
    omega
  have key : ∀ k, ((V.dataHat K).basis (i₀ a) * g).1 (nn b k) - ((V.dataHat K).basis (i₁ a b) * g).1 (nn b k) = (1 : WHat V K).1 (nn b k) := fun k => by
    have h3 : (HH V K a b * g - g' * HH V K a b).1 (nn b k) = (1 : WHat V K).1 (nn b k) := by rw [e]
    have h4 : (HH V K a b * g).1 (nn b k) - (g' * HH V K a b).1 (nn b k) = (1 : WHat V K).1 (nn b k) := h3
    rw [h2, sub_zero, HH, sub_mul] at h4
    exact h4
  have b0 : ∀ k, ((V.dataHat K).basis (i₀ a) * g).1 (nn b k) = g.1 (jj a b k) * V.c (i₀ a) (jj a b k) (nn b k) := fun k => by
    rw [ProductData.basis_mul_apply r0]
    exact finsum_eq_single _ _ fun m hm => by
      by_contra h
      exact hm (eq_jj₀ (Vars.exists_contraction (right_ne_zero_of_mul h)))
  have b1 : ∀ k, ((V.dataHat K).basis (i₁ a b) * g).1 (nn b (k + 1)) = g.1 (jj a b k) * V.c (i₁ a b) (jj a b k) (nn b (k + 1)) := fun k => by
    rw [ProductData.basis_mul_apply r1]
    exact finsum_eq_single _ _ fun m hm => by
      by_contra h
      exact hm (eq_jj₁ (Vars.exists_contraction (right_ne_zero_of_mul h)))
  have b2 : ((V.dataHat K).basis (i₁ a b) * g).1 (nn b 0) = 0 := by
    rw [ProductData.basis_mul_apply r1]
    refine finsum_eq_zero_of_forall_eq_zero fun m => ?_
    by_contra h
    obtain ⟨Z, e1, -, e3, -⟩ := Vars.exists_contraction (right_ne_zero_of_mul h)
    have h5 := DFunLike.congr_fun e1 b
    have h6 := e3 b
    have hab := ne_ab ha hb
    simp [nn, i₁, hab] at h5 h6
    omega
  have G : ∀ k, g.1 (jj a b k) ≠ 0 := fun k => by
    induction k with
    | zero =>
      have h := key 0
      rw [b2, sub_zero, b0, WHat.one_apply, if_pos (by ext <;> simp [nn])] at h
      exact left_ne_zero_of_mul (by rw [h]; exact one_ne_zero)
    | succ k ih =>
      have h := key (k + 1)
      rw [b0, b1, WHat.one_apply, if_neg (fun h => by have := congrArg Mon.h h; simp [nn] at this; omega)] at h
      intro h0
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact mul_ne_zero ih (c_ne ha hb k) h
  obtain ⟨c, hc⟩ := g.2.2.1
  obtain ⟨k, hk⟩ := exists_nat_gt (c / V.T b)
  have h := (hc _ (G k)).2
  rw [div_lt_iff₀ (V.T_pos b)] at hk
  simp only [jj, Vars.act_add] at h
  have h7 : V.act (Finsupp.single a 1) = V.T a := by simp [Vars.act]
  have h8 : V.act (Finsupp.single b k) = k * V.T b := by simp [Vars.act]
  have h9 : V.act 0 = 0 := by simp [Vars.act]
  rw [h7, h8, h9] at h
  have := V.T_pos a
  linarith

theorem toHat_H (K : ℝ≥0) : ((ham ha hb).toHat (mem_hatSub ha hb K)).H = HH V K a b := WHat.ext fun n => by
  classical
  change (W.ħinv V * W.p V a - W.q V b * W.p V a).1 n = _
  rw [ħinv_mul_p, W.q_mul_p]
  change (mon V (i₀ a)).1 n - (mon V (i₁ a b)).1 n = ((V.dataHat K).basis (i₀ a)).1 n - ((V.dataHat K).basis (i₁ a b)).1 n
  rw [ProductData.basis_apply (red₀ (V := V)), ProductData.basis_apply (red₁ (V := V) hb), mon_apply, mon_apply]
  simp only [red₀ (V := V), red₁ hb, and_true]

/-- **In the completion with a common bound the class of `1` is not `0`**, for all `K`. -/
theorem one_ne_zero_hat (K : ℝ≥0) : (1 : ((ham ha hb).toHat (mem_hatSub ha hb K)).hbarHomology) ≠ 0 := fun h => by
  set h' := (ham ha hb).toHat (mem_hatSub ha hb K) with hh
  obtain ⟨g, hg⟩ := h'.cls_eq_zero.1 ((map_one h'.cls).trans h)
  have e := congrArg Subtype.val hg
  rw [HbarHam.D_val, hh, toHat_H ha hb K] at e
  exact one_ne ha hb _ _ e

end Hat

/-! ## 3. The algebra without a common bound -/

/-- The monomial `m` in `WP V pol`. -/
abbrev bb (m : Mon O) : WP V pol := (V.dataP pol).basis m

theorem bb_val (m : Mon O) : (bb m : WP V pol).1 = (mon V m).1 := by
  classical
  by_cases h : m.IsReduced V
  · funext n
    exact ((V.dataP pol).basis_apply h n).trans (V.data.basis_apply h n).symm
  · exact (congrArg (fun f : WP V pol => f.1) (ProductData.basis_of_notMem (D := V.dataP pol) h)).trans (congrArg (fun f : W V => f.1) (ProductData.basis_of_notMem (D := V.data) h)).symm

theorem bb_mul (m m' : Mon O) : ((bb m : WP V pol) * bb m').1 = (mon V m * mon V m').1 :=
  mul_val_congr (V.dataP pol) V.data rfl (bb_val m) (bb_val m')

/-- The letter `p_o`. -/
def pp (o : O) : WP V pol := bb ⟨0, Finsupp.single o 1, 0, 0⟩

/-- The letter `q_o`. -/
def qq (o : O) : WP V pol := bb ⟨Finsupp.single o 1, 0, 0, 0⟩

/-- The element `ħ`. -/
def hh : WP V pol := WP.hT V pol 1 0

/-- The element `ħ⁻¹`. -/
def hi : WP V pol := WP.hT V pol (-1) 0

theorem hi_hh : (hi * hh : WP V pol) = 1 := by rw [hi, hh, WP.hT_mul]; norm_num; rfl

theorem hh_c (f : WP V pol) : hh * f = f * hh := WP.hT_comm _ _ f

theorem hi_c (f : WP V pol) : hi * f = f * hi := WP.hT_comm _ _ f

theorem p_mul_q_same (ha : V.odd a) : (pp a * qq a : WP V pol) = - (qq a * pp a) + (V.κ a : ℚ) • hh := by
  apply Subtype.ext
  have h := congrArg (fun f : W V => f.1) (W.p_mul_q_self (V := V) a)
  rw [sgn, if_pos ⟨ha, ha⟩, neg_smul, one_smul] at h
  have e : (qq a * pp a : WP V pol).1 = (W.q V a * W.p V a).1 := bb_mul _ _
  refine (bb_mul _ _).trans (h.trans ?_)
  change -(W.q V a * W.p V a).1 + (V.κ a : ℚ) • (W.ħ V).1 = -(qq a * pp a : WP V pol).1 + (V.κ a : ℚ) • (hh : WP V pol).1
  rw [e, show (hh : WP V pol).1 = (W.ħ V).1 from bb_val _]

theorem p_mul_q (hb : ¬ V.odd b) (hab : a ≠ b) : (pp a * qq b : WP V pol) = qq b * pp a := by
  apply Subtype.ext
  have h := congrArg (fun f : W V => f.1) (W.p_mul_q_of_ne (V := V) hab)
  rw [sgn, if_neg (fun h => hb h.2), one_smul] at h
  exact (bb_mul _ _).trans (h.trans (bb_mul _ _).symm)

theorem q_mul_q (hb : ¬ V.odd b) : (qq a * qq b : WP V pol) = qq b * qq a := by
  apply Subtype.ext
  have h := congrArg (fun f : W V => f.1) (W.qq (V := V) a b)
  rw [sgn, if_neg (fun h => hb h.2), one_smul] at h
  exact (bb_mul _ _).trans (h.trans (bb_mul _ _).symm)

/-- The element `ħ q_b`. -/
def xx (b : O) : WP V pol := bb ⟨Finsupp.single b 1, 0, 1, 0⟩

theorem xx_eq : (hh * qq b : WP V pol) = xx b := by
  apply Subtype.ext
  refine (bb_mul _ _).trans ?_
  have := mon_mul_mon (V := V) (m := ⟨0, 0, 1, 0⟩) (m' := ⟨Finsupp.single b 1, 0, 0, 0⟩) (fun o => Or.inl rfl)
  rw [this, xx, bb_val]
  simp [inv]
  congr 1; ext <;> simp

theorem bb_ne {m n : Mon O} (h : (bb m : WP V pol).1 n ≠ 0) : n = m := by
  classical
  rw [bb_val, mon_apply] at h
  exact (ite_ne_right_iff.1 h).1.1

theorem pow_supp (k : ℕ) (n : Mon O) (h : ((xx b : WP V pol) ^ k).1 n ≠ 0) : n = nn b k := by
  classical
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    have : n = 0 := bb_ne (V := V) (m := 0) h
    rw [this]; ext <;> simp [nn]
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨m, m', h1, h2, h3⟩ := WP.exists_of_mul_ne h
    obtain ⟨Z, e1, e2, hZ, hZ', e5, e6⟩ := Vars.exists_contraction h3
    obtain rfl := ih m h1
    obtain rfl := bb_ne h2
    have z : Z = 0 := by
      have : Z + n.p = 0 := by simpa [nn, add_comm] using e2
      exact (add_eq_zero.1 this).1
    subst z
    refine Mon.ext ?_ ?_ ?_ ?_
    · simpa [nn, ← Finsupp.single_add] using e1
    · simpa [nn] using e2
    · simpa [nn] using e5
    · simpa [nn] using e6

/-- **The series `∑_k ħ^k q_b^k` is an element of `WP V pol`.** -/
theorem locFin_pow (hb : ¬ V.odd b) : LocFin (D := V.dataP pol) fun k : ℕ => (xx b : WP V pol) ^ k := by
  classical
  refine ⟨⟨Set.range (nn b), ?_, fun k n hn => ⟨k, (pow_supp k n hn).symm⟩⟩, fun n => ?_⟩
  · have h1 : ∀ C, (V.band (Set.range (nn b)) C).Finite := fun C => by
      refine ((Set.finite_Iic ⌊C⌋₊).image (nn b)).subset ?_
      rintro _ ⟨⟨k, rfl⟩, -, h⟩
      exact ⟨k, Nat.le_floor (by exact_mod_cast h), rfl⟩
    refine ⟨?_, ⟨0, ?_⟩, fun C => ⟨(h1 C).image _, fun A => (h1 C).subset fun _ hm => hm.1, fun _ => h1 C⟩⟩
    · rintro _ ⟨k, rfl⟩ o' ho'
      refine ⟨?_, zero_le_one⟩
      change Finsupp.single b k o' ≤ 1
      have hh' : o' ≠ b := fun h => hb (by rw [← h]; exact ho')
      rw [Finsupp.single_eq_of_ne hh']; exact zero_le_one
    · rintro _ ⟨k, rfl⟩; simp [Mon.dg, nn]
  · refine (Set.finite_singleton n.h.toNat).subset fun k hk => ?_
    rw [pow_supp k n hk]; simp [nn]

theorem grade_bb (m : Mon O) : WP.grade (bb m : WP V pol) = χ (V.mpar m) • bb m := WP.ext fun n => by
  classical
  change χ (V.mpar n) * (bb m : WP V pol).1 n = χ (V.mpar m) * (bb m : WP V pol).1 n
  by_cases h : (bb m : WP V pol).1 n = 0
  · rw [h, mul_zero, mul_zero]
  · rw [bb_ne h]

variable (ha : V.odd a) (hb : ¬ V.odd b)
include ha hb

theorem toWP_H (pol : Prop) : ((ham ha hb).toWP (admP ha hb pol)).H = hi * pp a - qq b * pp a := WP.ext fun n => by
  have h1 : (hi * pp a : WP V pol).1 = (W.ħinv V * W.p V a).1 := bb_mul _ _
  have h2 : (qq b * pp a : WP V pol).1 = (W.q V b * W.p V a).1 := bb_mul _ _
  change (W.ħinv V * W.p V a).1 n - (W.q V b * W.p V a).1 n = (hi * pp a : WP V pol).1 n - (qq b * pp a : WP V pol).1 n
  rw [h1, h2]

/-- **`1` is exact in the algebra without a common bound**: `[H, g] = 1` for `g = κ_a⁻¹ q_a ∑_k ħ^k q_b^k`. -/
theorem exists_exact (pol : Prop) : ∃ g ∈ WPPos V pol, ((ham ha hb).toWP (admP ha hb pol)).H * g - WP.grade g * ((ham ha hb).toWP (admP ha hb pol)).H = 1 := by
  obtain ⟨H, hHdef⟩ : ∃ H : WP V pol, H = hi * pp a - qq b * pp a := ⟨_, rfl⟩
  rw [toWP_H ha hb pol, ← hHdef]
  have hab : a ≠ b := fun h => by subst h; exact hb ha
  set G : WP V pol := csum (D := V.dataP pol) _ (locFin_pow hb) with hG
  set u : WP V pol := 1 - xx b with hu
  have g1 : u * G = 1 := by rw [hu, sub_mul, one_mul]; nth_rw 1 [hG, csum_pow_eq (locFin_pow hb)]; exact add_sub_cancel_right _ _
  have g2 : G * u = 1 := by rw [hu, mul_sub, mul_one]; nth_rw 1 [hG, csum_pow_eq' (locFin_pow hb)]; exact add_sub_cancel_right _ _
  have cx : ∀ f : WP V pol, f * qq b = qq b * f → u * f = f * u := fun f hf => by
    rw [hu, sub_mul, mul_sub, one_mul, mul_one, ← xx_eq, mul_assoc, ← hf, ← mul_assoc, hh_c, mul_assoc]
  have cG : ∀ f : WP V pol, u * f = f * u → G * f = f * G := fun f hf => by
    calc G * f = G * (f * (u * G)) := by rw [g1, mul_one]
      _ = G * (u * f) * G := by rw [hf]; simp only [mul_assoc]
      _ = f * G := by rw [← mul_assoc G, g2, one_mul]
  have up := cx (pp a) (p_mul_q hb hab)
  have uq := cx (qq a) (q_mul_q hb)
  have Gp := cG _ up
  have Gq := cG _ uq
  have eH : H = hi * (u * pp a) := by
    rw [hHdef, hu, sub_mul, one_mul, mul_sub, ← xx_eq, mul_assoc, ← mul_assoc hi, hi_hh, one_mul]
  have hκ : (V.κ a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (V.κ_pos a).ne'
  have G0 : G ∈ WPPos V pol := fun m hm => by
    obtain ⟨k, hk⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
    rw [pow_supp k m hk]; exact Int.natCast_nonneg _
  have q0 : (qq a : WP V pol) ∈ WPPos V pol := fun m hm => by rw [bb_ne hm]
  have Gσ : WP.grade G = G := by
    have uσ : WP.grade u = u := by
      have e : WP.grade u = WP.grade 1 - WP.grade (xx b) := map_sub (parityP V pol).σ _ _
      rw [e, WP.grade_one, xx, grade_bb, show V.mpar ⟨Finsupp.single b 1, 0, 1, 0⟩ = 0 by simp [Vars.mpar, V.par_single, tot, hb], χ_zero, one_smul, hu, xx]
    calc WP.grade G = WP.grade G * (u * G) := by rw [g1, mul_one]
      _ = WP.grade (G * u) * G := by rw [WP.grade_mul, uσ, mul_assoc]
      _ = G := by rw [g2, WP.grade_one, one_mul]
  have qσ : WP.grade (qq a : WP V pol) = -qq a := by
    rw [qq, grade_bb, show V.mpar ⟨Finsupp.single a 1, 0, 0, 0⟩ = 1 by simp [Vars.mpar, V.par_single, tot, ha], χ_one, neg_smul, one_smul]
  have gσ : WP.grade ((V.κ a : ℚ)⁻¹ • (qq a * G)) = -((V.κ a : ℚ)⁻¹ • (qq a * G)) := by
    have e : WP.grade ((V.κ a : ℚ)⁻¹ • (qq a * G)) = (V.κ a : ℚ)⁻¹ • WP.grade (qq a * G) := map_rat_smul (parityP V pol).σ _ _
    rw [e, WP.grade_mul, qσ, Gσ, neg_mul, smul_neg]
  refine ⟨(V.κ a : ℚ)⁻¹ • (qq a * G), (WPPos V pol).smul_mem (mul_mem q0 G0) _, ?_⟩
  rw [gσ, neg_mul, sub_neg_eq_add]
  · have e1 : H * (qq a * G) = hi * (pp a * qq a) := by
      rw [eH]
      calc hi * (u * pp a) * (qq a * G) = hi * (u * pp a) * (G * qq a) := by rw [Gq]
        _ = hi * u * (pp a * G) * qq a := by simp only [mul_assoc]
        _ = hi * (u * G) * pp a * qq a := by rw [← Gp]; simp only [mul_assoc]
        _ = _ := by rw [g1, mul_one, mul_assoc]
    have e2 : qq a * G * H = hi * (qq a * pp a) := by
      rw [eH]
      calc qq a * G * (hi * (u * pp a)) = (qq a * G * hi) * (u * pp a) := by simp only [mul_assoc]
        _ = hi * qq a * (G * u) * pp a := by rw [← hi_c]; simp only [mul_assoc]
        _ = _ := by rw [g2, mul_one, mul_assoc]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, e1, e2, ← mul_add, p_mul_q_same ha, neg_add_cancel_comm, mul_smul_comm, hi_hh, smul_smul, inv_mul_cancel₀ hκ, one_smul]

/-- **The homology on `WPPos V pol` is `0`.** For `pol = True` this is the algebra of the source. -/
theorem subsingleton_homology_paper (pol : Prop) : Subsingleton ((ham ha hb).toWP (admP ha hb pol)).hbarHomology := by
  obtain ⟨g, hg, e⟩ := exists_exact ha hb pol
  set h' := (ham ha hb).toWP (admP ha hb pol)
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_one h'.cls]
  exact ((h'.cls_eq_zero (z := 1)).2 ⟨⟨g, hg⟩, Subtype.ext e⟩).symm

/-! ## 4. The comparison -/

/-- **The homology rings on the two algebras are not isomorphic**, for all `K`, although `H` is the same function on the monomials. -/
theorem isEmpty_ringEquiv (pol : Prop) (K : ℝ≥0) :
    IsEmpty (((ham ha hb).toWP (admP ha hb pol)).hbarHomology ≃+* ((ham ha hb).toHat (mem_hatSub ha hb K)).hbarHomology) := ⟨fun φ => by
  have := subsingleton_homology_paper ha hb pol
  apply one_ne_zero_hat ha hb K
  rw [← map_one φ, Subsingleton.elim (1 : ((ham ha hb).toWP (admP ha hb pol)).hbarHomology) 0, map_zero]⟩

theorem not_isoOverHbar (pol : Prop) (K : ℝ≥0) : ¬ ((ham ha hb).toWP (admP ha hb pol)).IsoOverHbar ((ham ha hb).toHat (mem_hatSub ha hb K)) := fun ⟨φ, _⟩ =>
  (isEmpty_ringEquiv ha hb pol K).false φ.toRingEquiv

omit ha hb in
/-- **The hypotheses can be satisfied**: there are letters and one Hamiltonian over `ħ` in `W V` for which the two homologies differ for all `K`. -/
theorem exists_not_isoOverHbar : ∃ (V : Vars ℕ) (h : HbarHam (hbarPartW V)) (hs : V.AdmP True (support h.H.1)), ∀ K : ℝ≥0, ∃ hK : h.H ∈ hatSub V K, ¬ (h.toWP hs).IsoOverHbar (h.toHat hK) :=
  have h1 : exampleVars.odd 1 := by simp [exampleVars]
  ⟨exampleVars, ham h1 not_odd_zero, admP _ _ _, fun K => ⟨mem_hatSub _ _ K, not_isoOverHbar _ _ True K⟩⟩

end SFT.Weyl.PaperHomologyExample
