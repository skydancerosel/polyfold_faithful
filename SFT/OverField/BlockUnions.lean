import SFT.OverField.NormalExp
import SFT.Marked.MarkedFamilies

/-!
# The unions of connected blocks and `U(t) = :e^{F(t)}:`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3. The curves in a cobordism, connected or not, are counted by `U = :e^F:`, where `F` counts the connected ones. With closed forms the coefficients are integrals, and the formula comes from a product formula for the integral over a disjoint union. This file states that product formula with its sign and shows that it is equivalent to the layers of the exponential.

* `MarkedFam.sum_withT`: the coefficients of the series of a family.
* **`MarkedFam.nprod_sum_apply`**: the coefficients of the normally ordered product of two even series are, up to the sign which depends only on the monomial and the word, the sums over the pairs `(a, β)` and the splittings of the word into `w'` on `a` and `w''` on `β` of `ε (-1)^{|N_β| |P_a|} c(a, w') c(β, w'')`. The ends of the union are ordered as `N_β N_a` and `P_β P_a`, and `ε` brings `w` into the order `w'' w'`.
* `MarkedFam.layer k j`: the members with `j` components, if `k` is the number of the components.
* **`UnionIdentity`**: `(j + 1) ∑_β c(β, w) = ∑_{(a, β')} ε (-1)^{|N_β'| |P_a|} c(a, w') c(β', w'')`, where `β` runs over the members with `j + 1` components, `a` over the connected ones and `β'` over the members with `j` components, for each type of the ends. The factor `j + 1` is the number of the choices of one component. **`unionIdentity_iff`**: this is equivalent to `(j + 1) U_{j+1} = :F U_j:`.
* **`MarkedFam.sum_eq_nexp`**: then `U = :e^F:`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function MarkedPieces
open scoped NNReal

/-! ## 1. The exponential from the number of the factors -/

/-- **`:e^F:` from the number of the factors**: if `U = ∑ U_j` with `U_0 = 1` and `(j + 1) U_{j+1} = :F U_j:`, then `U = :e^F:`. -/
theorem HatOver.eq_nexp_of_layers {O : Type*} {V : Vars O} {K : ℝ≥0} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {M₀ : Set (Mon O)} {F W : V.HatOver K 𝕜} (h : HatOver.ExpData M₀ F) (U : ℕ → V.HatOver K 𝕜) (h0 : U 0 = 1)
    (hs : ∀ j : ℕ, ((j : 𝕜) + 1) • U (j + 1) = nprod F (U j)) (hW : ∀ m, W.1 m = ∑ᶠ j, (U j).1 m) : W = nexp h := by
  have key : ∀ j, U j = ex F j := fun j => by
    induction j with
    | zero => rw [h0, ex_zero]
    | succ j ih =>
      have hj : ((j : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      rw [← inv_smul_smul₀ hj (U (j + 1)), hs, ih, ex, ex, nprod_smul, smul_smul, npow_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_succ]
  exact HatOver.ext fun m => by rw [hW, nexp_apply]; exact finsum_congr fun j => by rw [key]

variable {O τ : Type*} {V : Vars O} {K : ℝ≥0} [Finite τ] {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## 2. The coefficients of a series -/

/-- All monomials of a word have its exponent of `ħ`. -/
theorem h_of_wordT_ne {O : Type*} {V : Vars O} {N P : List O} {h : ℤ} {A : ℝ} {m : Mon O} (hm : (wordT V N P h A).1 m ≠ 0) : m.h = h := by
  classical
  rw [wordT_apply] at hm
  rw [(ite_ne_right_iff.1 hm).1.1]

namespace MarkedFam

variable {a b : ZMod 2} {X Y : Type*} (F : MarkedFam V K odd 𝕜 a X) (G : MarkedFam V K odd 𝕜 b Y)

/-- The coefficient of the word of the ends of a member. -/
def endCoef (m : Mon O) (x : X) : ℚ := (wordT V (F.N x) (F.P x) (F.h x) (F.A x)).1 m

/-- **The coefficients of the series of a family.** -/
theorem sum_withT (m : Mon O) {w : List τ} (hw : IsFree odd w) : F.sum.1 (withT m (cnt w)) = (χ (coefSign V odd m w) : 𝕜) / fac 𝕜 (cnt w) * ∑ᶠ x, F.c x w * (F.endCoef m x : 𝕜) := by
  classical
  set n := withT m (cnt w)
  have hz := (exists_wordSign V odd m hw).choose_spec
  have hcs : coefSign V odd m w = (exists_wordSign V odd m hw).choose + tri (formPar odd) w + (tot (V.par m.q) * tot (V.par m.p) + tot (V.par m.q)) := by
    rw [coefSign, dif_pos hw]
  have hfin : (support fun i : X × (τ →₀ ℕ) => F.coef i * ((F.term i).1.1 n : 𝕜)).Finite := (F.locFin.fin n).subset fun i hi => Rat.cast_ne_zero.1 (right_ne_zero_of_mul hi)
  rw [sum_apply, finsum_curry _ hfin, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun x => ?_
  rw [finsum_eq_single _ (cnt w) fun e he => ?_]
  · by_cases hc : F.c x (wd (cnt w)) = 0
    · obtain ⟨s, h1, -⟩ := perm_sign_of_swap (V := V) (F.swap x) (perm_of_cnt (cnt_wd (cnt w)) : (wd (cnt w)).Perm w) []
      simp only [List.nil_append, hc] at h1
      have h2 : F.c x w = 0 := (mul_eq_zero.1 h1.symm).resolve_left (Rat.cast_ne_zero.2 (χ_ne_zero s))
      simp [coef, hc, h2]
    · obtain ⟨s, h1, h2⟩ := perm_sign_of_swap (V := V) (F.swap x) (perm_of_cnt (cnt_wd (cnt w)) : (wd (cnt w)).Perm w) []
      simp only [List.nil_append] at h1
      have e1 : (F.mword x (wd (cnt w))).1 n = χ s * (χ (exists_wordSign V odd m hw).choose * F.endCoef m x) := by
        rw [mword, markedWord_congr h2]
        change χ s * (markedWord V odd _ _ w _ _).1 _ = _
        rw [hz]; rfl
      rw [F.term_eq hc, coef, h1, e1, sg, tri_perm _ (perm_of_cnt (cnt_wd (cnt w)) : (wd (cnt w)).Perm w), hcs, smul_eq_mul]
      by_cases h3 : F.endCoef m x = 0
      · simp [h3]
      have h4 := W.isReduced _ h3
      have h5 : m = ⟨cnt (F.N x), cnt (F.P x), F.h x, F.A x⟩ := by
        have h3' := h3
        rw [endCoef, wordT_apply] at h3'
        exact (ite_ne_right_iff.1 h3').1.1
      have p1 : tot (V.par m.q) = parity V (F.N x) := by rw [h5, tot_par_cnt]
      have p2 : tot (V.par m.p) = parity V (F.P x) := by rw [h5, tot_par_cnt]
      have e5 := congrArg (Rat.cast : ℚ → 𝕜) (χ_mul_self s)
      rw [p1, p2]
      simp only [χ_add]
      push_cast at e5 ⊢
      linear_combination ((χ (parity V (F.N x) * parity V (F.P x)) : 𝕜) * χ (parity V (F.N x)) * χ (tri (formPar odd) w) * F.c x w * χ (exists_wordSign V odd m hw).choose * F.endCoef m x / fac 𝕜 (cnt w)) * e5
  · by_contra h
    obtain ⟨-, h2, -⟩ := F.term_ne (Rat.cast_ne_zero.1 (right_ne_zero_of_mul h))
    have h3 := congrArg (fun n : Mon (O ⊕ τ) => n.p.comapDomain Sum.inr Sum.inr_injective.injOn) h2
    simp only [n, typ, withT_inr, cnt_wd] at h3
    exact he h3.symm

/-- The monomials of a series. -/
theorem exists_withT_of_sum_ne {n : Mon (O ⊕ τ)} (h : F.sum.1 n ≠ 0) : ∃ (m : Mon O) (w : List τ), IsFree odd w ∧ n = withT m (cnt w) := by
  obtain ⟨x, w, -, rfl, hr⟩ := F.exists_of_sum_ne h
  exact ⟨_, w, (isReduced_withT.1 hr).2, rfl⟩

/-! ## 3. The coefficients of a normally ordered product -/

open Classical in
/-- The contribution of two members and two words to a coefficient of the normally ordered product. -/
def normCoef (n : Mon (O ⊕ τ)) (v : X) (u : Y) (w' w'' : List τ) : 𝕜 := if n.h = F.h v + G.h u then F.pairCoef G n v u w' w'' else 0

omit [Finite τ] [CharZero 𝕜] in
theorem cNorm_term {V' : Vars O} {f g : WHat V' K} {j k : ℤ} (hf : ∀ m, f.1 m ≠ 0 → m.h = j) (hg : ∀ m, g.1 m ≠ 0 → m.h = k) (n : Mon O) :
    (WHat.nprod f g).1 n = open Classical in if n.h = j + k then (f * g).1 n else 0 := by
  classical
  rw [WHat.nprod_apply]
  split_ifs with h
  · rw [WHat.mul_apply]
    refine finsum_congr fun p => ?_
    by_cases h1 : f.1 p.1 = 0
    · simp [h1]
    by_cases h2 : g.1 p.2 = 0
    · simp [h2]
    rw [Vars.cNorm, if_pos (by rw [hf _ h1, hg _ h2, h])]
  · refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    by_cases h1 : f.1 p.1 = 0
    · simp [h1]
    by_cases h2 : g.1 p.2 = 0
    · simp [h2]
    rw [Vars.cNorm, if_neg (by rw [hf _ h1, hg _ h2]; exact h), mul_zero]

theorem term_h {i : X × (τ →₀ ℕ)} {m : Mon (O ⊕ τ)} (h : (F.term i).1.1 m ≠ 0) : m.h = F.h i.1 := by
  rw [(F.term_ne h).2.1]; rfl

/-- The coefficients of a normally ordered product, as a sum over the splittings of a word. -/
theorem nprod_sum_withT (m : Mon O) (w : List τ) : (HatOver.nprod F.sum G.sum).1 (withT m (cnt w)) =
    ∑ᶠ vu : X × Y, ((splits (formPar odd) w).map fun s => F.normCoef G (withT m (cnt w)) vu.1 vu.2 s.1 s.2.1).sum / fac 𝕜 (cnt w) := by
  classical
  set n := withT m (cnt w)
  let V' := V.withForms τ odd
  have l1 : LocFin (D := V'.dataNorm K) fun i => toNorm V' K (toHat _ K (F.term i)) := ⟨F.locFin.supp, F.locFin.fin⟩
  have l2 : LocFin (D := V'.dataNorm K) fun i => toNorm V' K (toHat _ K (G.term i)) := ⟨G.locFin.supp, G.locFin.fin⟩
  have h1 : (HatOver.nprod F.sum G.sum).1 n = ∑ᶠ p : (X × (τ →₀ ℕ)) × (Y × (τ →₀ ℕ)), F.normCoef G n p.1.1 p.2.1 (wd p.1.2) (wd p.2.2) / (fac 𝕜 p.1.2 * fac 𝕜 p.2.2) := by
    refine (wsum_mul_wsum_apply F.coef G.coef l1 l2 n).trans (finsum_congr fun p => ?_)
    by_cases hv : F.c p.1.1 (wd p.1.2) = 0
    · simp [coef, normCoef, pairCoef, hv]
    by_cases hu : G.c p.2.1 (wd p.2.2) = 0
    · simp [coef, normCoef, pairCoef, hu]
    change _ * _ * ((WHat.nprod (toHat _ K (F.term p.1)) (toHat _ K (G.term p.2))).1 n : 𝕜) = _
    rw [cNorm_term (fun m hm => F.term_h hm) (fun m hm => G.term_h hm), normCoef]
    split_ifs
    · change _ * _ * ((((F.term p.1).1 * (G.term p.2).1 : W _).1 n : ℚ) : 𝕜) = _
      rw [F.term_eq hv, G.term_eq hu, coef, coef, pairCoef, χ_add]
      push_cast; ring
    · simp
  have hp0 : ∀ v u w' w'', F.normCoef G n v u w' w'' ≠ 0 → F.pairCoef G n v u w' w'' ≠ 0 := fun v u w' w'' h => (ite_ne_right_iff.1 h).2
  have hfin : (support fun p : (X × (τ →₀ ℕ)) × (Y × (τ →₀ ℕ)) => F.normCoef G n p.1.1 p.2.1 (wd p.1.2) (wd p.2.2) / (fac 𝕜 p.1.2 * fac 𝕜 p.2.2)).Finite := by
    refine (mul_pairs_finite F.locFin G.locFin n).subset fun p hp => ?_
    have h2 := hp0 p.1.1 p.2.1 (wd p.1.2) (wd p.2.2) (fun h => hp (by simp only [h, zero_div]))
    have hu : G.c p.2.1 (wd p.2.2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have hv : F.c p.1.1 (wd p.1.2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h2))
    change ((F.term p.1).1 * (G.term p.2).1 : W _).1 n ≠ 0
    rw [F.term_eq hv, G.term_eq hu]
    exact Rat.cast_ne_zero.1 (right_ne_zero_of_mul h2)
  let e := Equiv.prodProdProdComm X Y (τ →₀ ℕ) (τ →₀ ℕ)
  rw [h1, ← finsum_comp_equiv e, finsum_curry _ (hfin.preimage e.injective.injOn)]
  refine finsum_congr fun vu => ?_
  have h2 : ∀ s ∈ splits (formPar odd) w, F.normCoef G n vu.1 vu.2 s.1 s.2.1 = F.normCoef G n vu.1 vu.2 (wd (cnt s.1)) (wd (cnt s.2.1)) := fun s _ => by
    unfold normCoef
    rw [F.pairCoef_perm G n vu.1 vu.2 (perm_of_cnt (cnt_wd _).symm) (perm_of_cnt (cnt_wd _).symm)]
  rw [List.map_congr_left h2, sum_splits_cnt (formPar odd) w fun a b => F.normCoef G n vu.1 vu.2 (wd a) (wd b), mul_div_cancel_left₀ _ (fac_ne_zero 𝕜 _)]
  refine finsum_eq_sum_of_support_subset _ fun b hb => ?_
  have h3 := hp0 vu.1 vu.2 (wd b.1) (wd b.2) (fun h => hb (by
    change F.normCoef G n vu.1 vu.2 (wd b.1) (wd b.2) / _ = 0
    rw [h, zero_div]))
  obtain ⟨m', hm'⟩ := F.exists_of_ne G (Rat.cast_ne_zero.1 (right_ne_zero_of_mul h3))
  rw [cnt_wd, cnt_wd] at hm'
  have h4 := congrArg (fun n : Mon (O ⊕ τ) => n.p.comapDomain Sum.inr Sum.inr_injective.injOn) hm'
  simp only [n, withT_inr] at h4
  exact Finset.mem_coe.2 (Finset.mem_antidiagonal.2 h4.symm)

/-- **The sign and the ends of a disjoint union**: `(-1)^{|N_u| |P_v|}` and the coefficient of the word with the ends `N_u N_v` and `P_u P_v`. -/
def unionCoef (m : Mon O) (vu : X × Y) : ℚ :=
  χ (parity V (G.N vu.2) * parity V (F.P vu.1)) * (wordT V (G.N vu.2 ++ F.N vu.1) (G.P vu.2 ++ F.P vu.1) (F.h vu.1 + G.h vu.2) (F.A vu.1 + G.A vu.2)).1 m

omit [Finite τ] in
open Classical in
/-- The joins with the exponent `h_v + h_u` of `ħ` are the disjoint unions. -/
theorem joinSum_eq_unionCoef (m : Mon O) (vu : X × Y) : (if m.h = F.h vu.1 + G.h vu.2 then F.joinSum G m vu else 0) = F.unionCoef G m vu := by
  let M₀ := Pieces.emptyMatch (F.P vu.1) (G.N vu.2)
  have e0 : F.joinMon G vu.1 vu.2 M₀ = ⟨cnt (G.N vu.2 ++ F.N vu.1), cnt (G.P vu.2 ++ F.P vu.1), F.h vu.1 + G.h vu.2, F.A vu.1 + G.A vu.2⟩ := by
    unfold joinMon
    rw [Pieces.emptyMatch_restN, Pieces.emptyMatch_restP]
    congr 1
    exact add_eq_left.2 (by rfl)
  have e1 : F.matchWeight G m vu.1 vu.2 M₀ = χ (parity V (G.N vu.2) * parity V (F.P vu.1)) * (word V (G.N vu.2 ++ F.N vu.1) (G.P vu.2 ++ F.P vu.1)).1 ⟨m.q, m.p, 0, 0⟩ := by
    unfold matchWeight
    rw [Pieces.emptyMatch_restN, Pieces.emptyMatch_restP, Pieces.emptyMatch_ksign]
    have : IsEmpty M₀.dom := ⟨fun i => absurd i.2 (Finset.notMem_empty _)⟩
    rw [Finset.prod_of_isEmpty, mul_one]
  unfold unionCoef
  rw [Pieces.wordT_apply_eq]
  split_ifs with h h1 h1
  · rw [joinSum, Finset.sum_eq_single M₀ (fun M hM hne => ?_) fun hM => ?_]
    · exact e1
    · exfalso
      refine hne (Pieces.eq_emptyMatch fun hne' => ?_)
      have h2 := congrArg Mon.h (Finset.mem_filter.1 hM).2
      change F.h vu.1 + G.h vu.2 + M.dom.card = m.h at h2
      have := Finset.card_pos.2 hne'
      omega
    · refine absurd ?_ hM
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, e0.trans h1⟩
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun M hM => ?_
    exfalso
    have h2 := (Finset.mem_filter.1 hM).2
    have h3 := congrArg Mon.h h2
    change F.h vu.1 + G.h vu.2 + M.dom.card = m.h at h3
    have h4 : M = M₀ := Pieces.eq_emptyMatch fun hne' => by
      have := Finset.card_pos.2 hne'
      omega
    exact h1 (e0.symm.trans (h4 ▸ h2))
  · exact absurd (congrArg Mon.h h1).symm h
  · rw [mul_zero]

end MarkedFam

/-! ## 4. The product formula for unions -/

section Even

variable {X Y : Type*} (F : MarkedFam V K odd 𝕜 0 X) (G : MarkedFam V K odd 𝕜 0 Y)

/-- The integrals over a union of `a` and `β`: the sum over the splittings of `w` into `w'` on `a` and `w''` on `β` of `ε(w', w'') c(a, w') c(β, w'')`, where `ε` brings `w` into the order `w'' w'`. -/
def unionInt (w : List τ) (x : X × Y) : 𝕜 := ((splits (formPar odd) w).map fun s => (χ s.2.2 : 𝕜) * F.c x.1 s.1 * G.c x.2 s.2.1).sum

/-- **The coefficients of the normally ordered product of two even series.** -/
theorem MarkedFam.nprod_sum_apply (m : Mon O) {w : List τ} (hw : IsFree odd w) : (HatOver.nprod F.sum G.sum).1 (withT m (cnt w)) =
    (χ (coefSign V odd m w) : 𝕜) / fac 𝕜 (cnt w) * ∑ᶠ x : X × Y, unionInt F G w x * (F.unionCoef G m x : 𝕜) := by
  classical
  rw [F.nprod_sum_withT G m w, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun vu => ?_
  have h1 : F.floorSum G w vu = unionInt F G w vu := by
    unfold MarkedFam.floorSum unionInt
    simp only [zero_mul, add_zero]
  have h2 := F.sum_pairCoef G m hw vu.1 vu.2
  have h3 := F.joinSum_eq_unionCoef G m vu
  by_cases h : m.h = F.h vu.1 + G.h vu.2
  · have h4 : ∀ s ∈ splits (formPar odd) w, F.normCoef G (withT m (cnt w)) vu.1 vu.2 s.1 s.2.1 = F.pairCoef G (withT m (cnt w)) vu.1 vu.2 s.1 s.2.1 := fun s _ => if_pos h
    rw [if_pos h] at h3
    rw [List.map_congr_left h4, h2, h1, h3, smul_eq_mul]; ring
  · have h4 : ∀ s ∈ splits (formPar odd) w, F.normCoef G (withT m (cnt w)) vu.1 vu.2 s.1 s.2.1 = 0 := fun s _ => if_neg h
    rw [if_neg h] at h3
    rw [List.map_congr_left h4, ← h3]
    simp

/-- The members in a set. -/
def MarkedFam.restrict {a : ZMod 2} (F : MarkedFam V K odd 𝕜 a X) (E : Set X) : MarkedFam V K odd 𝕜 a X := open Classical in
  { N := F.N
    P := F.P
    h := F.h
    A := F.A
    c := fun x w => if x ∈ E then F.c x w else 0
    swap := fun x l i j l' => by
      split_ifs
      · exact F.swap x l i j l'
      · rw [mul_zero]
    par := fun x w h => F.par x w (ite_ne_right_iff.1 h).2
    period := F.period.imp fun _ hb x w h => hb x w (ite_ne_right_iff.1 h).2
    finite := fun C => (F.finite C).subset fun _ ⟨w, h, h'⟩ => ⟨w, (ite_ne_right_iff.1 h).2, h'⟩ }

/-- **The members with `j` components**, if `k` is the number of the components. -/
def MarkedFam.layer (k : Y → ℕ) (j : ℕ) : MarkedFam V K odd 𝕜 0 Y := G.restrict {y | k y = j}

/-- **The product formula for unions**: for each number `j`, each type `m` of the ends and each word `w` without a repeated odd letter, `(j + 1) ∑_β c(β, w)`, summed over the members `β` with `j + 1` components, is the sum over the pairs of a connected `a` and a member `β'` with `j` components, and over the splittings of `w`, of the products of the integrals with the sign `ε (-1)^{|N_β'| |P_a|}`. -/
def UnionIdentity (k : Y → ℕ) : Prop := ∀ (j : ℕ) (m : Mon O) (w : List τ), IsFree odd w →
  ((j : 𝕜) + 1) * ∑ᶠ y, (G.layer k (j + 1)).c y w * (G.endCoef m y : 𝕜) = ∑ᶠ x : X × Y, unionInt F (G.layer k j) w x * (F.unionCoef G m x : 𝕜)

/-- **The product formula for unions is equivalent to `(j + 1) U_{j+1} = :F U_j:`.** -/
theorem unionIdentity_iff (k : Y → ℕ) : UnionIdentity F G k ↔ ∀ j : ℕ, ((j : 𝕜) + 1) • (G.layer k (j + 1)).sum = HatOver.nprod F.sum (G.layer k j).sum := by
  have e : ∀ (j : ℕ) (m : Mon O) (w : List τ), IsFree odd w → (((j : 𝕜) + 1) • (G.layer k (j + 1)).sum).1 (withT m (cnt w)) =
      (χ (coefSign V odd m w) : 𝕜) / fac 𝕜 (cnt w) * (((j : 𝕜) + 1) * ∑ᶠ y, (G.layer k (j + 1)).c y w * (G.endCoef m y : 𝕜)) := fun j m w hw => by
    change ((j : 𝕜) + 1) * (G.layer k (j + 1)).sum.1 _ = _
    rw [(G.layer k (j + 1)).sum_withT m hw, mul_left_comm]; rfl
  constructor
  · intro h j
    refine HatOver.ext fun n => ?_
    by_cases hn : ∃ (m : Mon O) (w : List τ), IsFree odd w ∧ n = withT m (cnt w)
    · obtain ⟨m, w, hw, rfl⟩ := hn
      rw [e j m w hw, h j m w hw, F.nprod_sum_apply (G.layer k j) m hw]; rfl
    · have h1 : (((j : 𝕜) + 1) • (G.layer k (j + 1)).sum).1 n = 0 := by
        by_contra h1
        exact hn ((G.layer k (j + 1)).exists_withT_of_sum_ne (right_ne_zero_of_mul (a := (j : 𝕜) + 1) h1))
      have h2 : (HatOver.nprod F.sum (G.layer k j).sum).1 n = 0 := by
        by_contra h2
        obtain ⟨m, m', g1, g2, -, g3⟩ := HatOver.exists_of_nprod_ne h2
        have hr := HatOver.isReduced _ h2
        obtain ⟨x, w', -, rfl, -⟩ := F.exists_of_sum_ne g1
        obtain ⟨y, w'', -, rfl, -⟩ := (G.layer k j).exists_of_sum_ne g2
        obtain ⟨Z, z1, z2, -, z3, -⟩ := g3
        have hZ : ∀ i, Z (Sum.inr i) = 0 := fun i => Nat.eq_zero_of_le_zero ((z3 _).trans (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).le)
        have q0 : ∀ i, n.q (Sum.inr i) = 0 := fun i => by
          have := congrArg (fun f : O ⊕ τ →₀ ℕ => f (Sum.inr i)) z1
          simp only [Finsupp.add_apply, MarkedFam.typ, withT, Finsupp.mapDomain_of_notMem_range _ (Sum.inr i : O ⊕ τ) (show (Sum.inr i : O ⊕ τ) ∉ Set.range Sum.inl by simp)] at this
          omega
        refine hn ⟨⟨n.q.comapDomain Sum.inl Sum.inl_injective.injOn, n.p.comapDomain Sum.inl Sum.inl_injective.injOn, n.h, n.A⟩, wd (n.p.comapDomain Sum.inr Sum.inr_injective.injOn), ?_, ?_⟩
        all_goals
          have e1 : n = withT ⟨n.q.comapDomain Sum.inl Sum.inl_injective.injOn, n.p.comapDomain Sum.inl Sum.inl_injective.injOn, n.h, n.A⟩ (cnt (wd (n.p.comapDomain Sum.inr Sum.inr_injective.injOn))) := by
            rw [cnt_wd]
            refine Mon.ext ?_ ?_ rfl rfl
            · ext (o | i)
              · simp [withT, Finsupp.mapDomain_apply Sum.inl_injective]
              · rw [q0]; exact (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).symm
            · ext (o | i)
              · simp only [withT, Finsupp.add_apply]
                rw [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]; simp
              · simp only [withT, Finsupp.add_apply]
                rw [Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]; simp
        · rw [e1] at hr
          exact (isReduced_withT.1 hr).2
        · exact e1
      rw [h1, h2]
  · intro h j m w hw
    have h1 : (((j : 𝕜) + 1) • (G.layer k (j + 1)).sum).1 (withT m (cnt w)) = _ := congrArg (fun f : (V.withForms τ odd).HatOver K 𝕜 => f.1 (withT m (cnt w))) (h j)
    rw [e j m w hw, F.nprod_sum_apply (G.layer k j) m hw] at h1
    exact mul_left_cancel₀ (div_ne_zero (Rat.cast_ne_zero.2 (χ_ne_zero _)) (fac_ne_zero 𝕜 _)) h1

/-- The series of a family is the sum over the numbers of the components. -/
theorem MarkedFam.sum_eq_finsum_layer (k : Y → ℕ) (n : Mon (O ⊕ τ)) : G.sum.1 n = ∑ᶠ j, (G.layer k j).sum.1 n := by
  classical
  have hfin : (support fun i : Y × (τ →₀ ℕ) => G.coef i * ((G.term i).1.1 n : 𝕜)).Finite := (G.locFin.fin n).subset fun i hi => Rat.cast_ne_zero.1 (right_ne_zero_of_mul hi)
  have h1 : ∀ j i, (G.layer k j).coef i * (((G.layer k j).term i).1.1 n : 𝕜) = if k i.1 = j then G.coef i * ((G.term i).1.1 n : 𝕜) else 0 := fun j i => by
    split_ifs with h
    · have hc : (G.layer k j).c i.1 (wd i.2) = G.c i.1 (wd i.2) := if_pos h
      have e1 : (G.layer k j).coef i = G.coef i := by unfold MarkedFam.coef; rw [hc]; rfl
      have e2 : (G.layer k j).term i = G.term i := by unfold MarkedFam.term; rw [hc]; rfl
      rw [e1, e2]
    · have hc : (G.layer k j).c i.1 (wd i.2) = 0 := if_neg h
      simp [MarkedFam.coef, hc]
  simp only [MarkedFam.sum_apply, h1]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  have h2 : ∀ j, (∑ᶠ i : Y × (τ →₀ ℕ), if k i.1 = j then G.coef i * ((G.term i).1.1 n : 𝕜) else 0) = ∑ i ∈ hfin.toFinset, if k i.1 = j then G.coef i * ((G.term i).1.1 n : 𝕜) else 0 := fun j =>
    finsum_eq_sum_of_support_subset _ fun i hi => by simpa using (ite_ne_right_iff.1 hi).2
  rw [finsum_congr h2, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset.image fun i => k i.1) fun j hj => ?_, Finset.sum_comm]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ hi)]
  · obtain ⟨i, hi, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, (ite_ne_right_iff.1 h3).1⟩)

open Classical in
/-- **The block without components**: there is one member without components; it has no ends, no area and the exponent `0` of `ħ`, and its integral is `1` for the empty word and `0` for the other words. -/
def HasEmptyBlock (k : Y → ℕ) : Prop := ∃ y₀, k y₀ = 0 ∧ G.N y₀ = [] ∧ G.P y₀ = [] ∧ G.h y₀ = 0 ∧ G.A y₀ = 0 ∧ ∀ y w, k y = 0 → G.c y w = if y = y₀ ∧ w = [] then 1 else 0

theorem HasEmptyBlock.layer_zero {G : MarkedFam V K odd 𝕜 0 Y} {k : Y → ℕ} (h : HasEmptyBlock G k) : (G.layer k 0).sum = 1 := by
  classical
  obtain ⟨y₀, h0, h1, h2, h3, h4, h5⟩ := h
  have hw : wd (0 : τ →₀ ℕ) = [] := List.eq_nil_of_length_eq_zero (by rw [← degree_cnt, cnt_wd]; rfl)
  refine HatOver.ext fun n => ?_
  rw [MarkedFam.sum_apply, finsum_eq_single _ (y₀, 0) fun i hi => ?_]
  · have hc : (G.layer k 0).c y₀ (wd 0) = 1 := (if_pos h0).trans ((h5 _ _ h0).trans (if_pos ⟨rfl, hw⟩))
    have e1 : (G.layer k 0).coef (y₀, 0) = 1 := by
      rw [MarkedFam.coef, hc]
      have : (G.layer k 0).sg y₀ (wd 0) = 0 := by
        change parity V (G.N y₀) * parity V (G.P y₀) + parity V (G.N y₀) + tri _ (wd 0) = 0
        rw [h1, h2, hw]; simp [parity]
      simp [this, fac]
    have e2 : ((G.layer k 0).term (y₀, 0)).1 = 1 := by
      rw [MarkedFam.term_eq _ (by rw [hc]; exact one_ne_zero)]
      change markedWord V odd (G.N y₀) (G.P y₀) (wd 0) (G.h y₀) (G.A y₀) = 1
      rw [h1, h2, h3, h4, hw]
      simp only [markedWord, wordT, word, List.map_nil, List.append_nil, List.prod_nil, one_mul]
      rfl
    rw [e1, e2, one_mul, HatOver.one_apply]
    change (((V.withForms τ odd).data.basis (V.withForms τ odd).data.one).1 n : 𝕜) = _
    rw [ProductData.basis_apply (V.withForms τ odd).data.one_mem]
    change ((if n = 0 then 1 else 0 : ℚ) : 𝕜) = _
    split_ifs <;> simp
  · by_cases hk : k i.1 = 0
    · have hc : (G.layer k 0).c i.1 (wd i.2) = 0 := by
        refine (if_pos hk).trans ((h5 _ _ hk).trans (if_neg fun h => hi (Prod.ext h.1 ?_)))
        rw [← cnt_wd i.2, h.2]; rfl
      simp [MarkedFam.coef, hc]
    · have hc : (G.layer k 0).c i.1 (wd i.2) = 0 := if_neg hk
      simp [MarkedFam.coef, hc]

/-- **`U(t) = :e^{F(t)}:`** follows from the product formula for unions. -/
theorem MarkedFam.sum_eq_nexp {F : MarkedFam V K odd 𝕜 0 X} {G : MarkedFam V K odd 𝕜 0 Y} {M₀ : Set (Mon (O ⊕ τ))} (h : HatOver.ExpData M₀ F.sum) {k : Y → ℕ} (h0 : HasEmptyBlock G k) (hU : UnionIdentity F G k) :
    G.sum = HatOver.nexp h :=
  HatOver.eq_nexp_of_layers h (fun j => (G.layer k j).sum) h0.layer_zero ((unionIdentity_iff F G k).1 hU) (G.sum_eq_finsum_layer k)

end Even

end SFT.Weyl
