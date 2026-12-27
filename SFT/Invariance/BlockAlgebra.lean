import SFT.Invariance.GeometricInverse

/-!
# The count with one block, for words

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3: the generating series of the curves in a cobordism, connected or not, intertwines the Hamiltonians of the two ends. This file contains the algebraic part, for abstract sets of rigid pieces and of blocks. A *block* stands for all the components in the level without shift; it need not be connected, and its ends have even total parity.

* `PMatch.wsign_lower`, `PMatch.wsign_upper`: the sign in the Weyl algebra and the sign at a boundary point, if one of the two words is odd and the other is even. The two differ by `(-1)^{b(N)}`, `N` the negative ends of the joined curve. For two odd words see `PMatch.wsign_eq_ksign`.
* `Fam V K X`: a family of words with coefficients whose sum exists in the second completion `WHat V K`; `Fam.sum`; `Fam.face`: the contribution of two members to a boundary identity.
* **`Blocks V K Y`**: a family with even words. `Pieces.fam`: the rigid pieces as such a family, with the sign `(-1)^{b(N)}`; `Pieces.fam_sum`: its sum is the Hamiltonian. **The coefficients of a block carry no sign `(-1)^{b(N)}`.**
* **`BlockBoundary S⁻ B S⁺`**: for each type the signed weights of the pairs (piece of `S⁻` below, block above) and of the pairs (block below, piece of `S⁺` above), with all partial matchings, the empty one included, have the same sum.
* **`BlockBoundary.intertwines`**: then `H⁻ U = U H⁺`; `blockBoundary_iff`: the two are equivalent.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

/-! ## 1. The signs -/

section Signs

variable {O L : Type*} {V : Vars O} {ℓ : L → O}

/-- **The two signs for words of arbitrary parities.** -/
theorem wickExp_add_faceExp {Nv Pv Nu Pu : List L} (hn : (Nv ++ Pv ++ Nu ++ Pu).Nodup) {r : List (L × L)} (h : IsMatching ℓ Pv Nu r) :
    wickExp V ℓ Nv Pv Nu Pu r + faceExp V ℓ Nv Pv Nu Pu r = wpar (lpar V ℓ) Nv * wpar (lpar V ℓ) Nu + wpar (lpar V ℓ) Pv * wpar (lpar V ℓ) Pu +
      wpar (lpar V ℓ) (r.map Prod.fst) * (wpar (lpar V ℓ) Pu + wpar (lpar V ℓ) Nu + (wpar (lpar V ℓ) Pv + wpar (lpar V ℓ) Nv)) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_rank (Nv ++ Pv ++ Nu ++ Pu)
  have hF := wpar_pairWord V h.letter
  have hFs := pairWord_subset h
  have hRs := freeOf_subset Nu (r.map Prod.snd)
  have hSs := freeOf_subset Pv (r.map Prod.fst)
  have hsub : (Pv ++ Nu).Sublist (Nv ++ Pv ++ Nu ++ Pu) := by
    simp only [List.append_assoc]; exact (((List.sublist_append_left Nu Pu).append_left Pv)).trans (List.sublist_append_right _ _)
  have hn1 : (Pv ++ Nu).Nodup := hn.sublist hsub
  obtain ⟨hPn, hNn, hPN⟩ := List.nodup_append.1 hn1
  have hp := h.perm hn1
  have hswap := pairWord_swap_perm r
  have hFF := invs_pairWord_swap (V := V) ρ h.letter fun z hz => ne_of_rank hρ (fun x hx => hsub.subset (List.mem_append_left _ hx))
    (fun x hx => hsub.subset (List.mem_append_right _ hx)) (List.disjoint_of_nodup_append hn1) z.1 (h.fst_subset (List.mem_map_of_mem hz)) z.2 (h.mem z hz)
  have wS := wpar_perm (lpar V ℓ) (freeOf_perm hPn (h.fst.nodup hPn) h.fst_subset)
  have wR := wpar_perm (lpar V ℓ) (freeOf_perm hNn h.snd h.snd_subset)
  have wz : wpar (lpar V ℓ) (r.map Prod.snd) = wpar (lpar V ℓ) (r.map Prod.fst) := by
    unfold wpar
    rw [List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z hz => by simp only [Function.comp, lpar, h.letter z hz])
  rw [wpar_append] at wS wR
  rw [wz] at wR
  unfold wickExp faceExp
  set F := pairWord r
  set F' := pairWord (r.map Prod.swap)
  set R := freeOf Nu (r.map Prod.snd)
  set S := freeOf Pv (r.map Prod.fst)
  have hperm : (Nv ++ Pv ++ Nu ++ Pu).Perm (F ++ R ++ Nv ++ Pu ++ S) := by
    have h1 := (hp.symm.append_left Nv).append_right Pu
    rw [← Multiset.coe_eq_coe] at h1 ⊢
    simp only [← Multiset.coe_add] at h1 ⊢
    rw [show (Nv : Multiset L) + Pv + Nu + Pu = Nv + (Pv + Nu) + Pu by abel, h1]; abel
  have hsrc : (Nv ++ Pv ++ Nu ++ Pu).Perm (Pu ++ Nu ++ Pv ++ Nv) := by
    rw [← Multiset.coe_eq_coe]; simp only [← Multiset.coe_add]; abel
  have hdst : (F ++ R ++ Nv ++ Pu ++ S).Perm (F' ++ Pu ++ S ++ R ++ Nv) := by
    have h1 := hswap
    rw [← Multiset.coe_eq_coe] at h1 ⊢
    simp only [← Multiset.coe_add] at h1 ⊢
    rw [h1]; abel
  have a0 : Nv ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have a1 : Pv ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have a2 : Nu ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have a3 : Pu ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  obtain ⟨hn3, -, g3⟩ := List.nodup_append.1 hn
  obtain ⟨hn2, -, g2⟩ := List.nodup_append.1 hn3
  obtain ⟨-, -, g1⟩ := List.nodup_append.1 hn2
  have dj : ∀ {X Y : List L}, (∀ x ∈ X, ∀ y ∈ Y, x ≠ y) → List.Disjoint X Y := fun h x hx hy => h x hx x hy rfl
  have dNP : List.Disjoint Nv Pv := dj g1
  have dNN : List.Disjoint Nv Nu := dj fun x hx => g2 x (by simp [hx])
  have dPN : List.Disjoint Pv Nu := dj fun x hx => g2 x (by simp [hx])
  have dNU : List.Disjoint Nv Pu := dj fun x hx => g3 x (by simp [hx])
  have dPU : List.Disjoint Pv Pu := dj fun x hx => g3 x (by simp [hx])
  have dUU : List.Disjoint Nu Pu := dj fun x hx => g3 x (by simp [hx])
  have k1 := cross_swap (lpar V ℓ) ρ Nv Pv (ne_of_rank hρ a0 a1 dNP)
  have k2 := cross_swap (lpar V ℓ) ρ Nv Nu (ne_of_rank hρ a0 a2 dNN)
  have k3 := cross_swap (lpar V ℓ) ρ Nv Pu (ne_of_rank hρ a0 a3 dNU)
  have k4 := cross_swap (lpar V ℓ) ρ Pv Nu (ne_of_rank hρ a1 a2 dPN)
  have k5 := cross_swap (lpar V ℓ) ρ Pv Pu (ne_of_rank hρ a1 a3 dPU)
  have k6 := cross_swap (lpar V ℓ) ρ Nu Pu (ne_of_rank hρ a2 a3 dUU)
  have k7 := cross_swap (lpar V ℓ) ρ R Pu (ne_of_rank hρ (fun x hx => a2 (hRs hx)) a3 fun x hx hy => dUU (hRs hx) hy)
  have k8 := cross_swap (lpar V ℓ) ρ R S (ne_of_rank hρ (fun x hx => a2 (hRs hx)) (fun x hx => a1 (hSs hx)) fun x hx hy => dPN (hSs hy) (hRs hx))
  have k9 := cross_swap (lpar V ℓ) ρ Nv S (ne_of_rank hρ a0 (fun x hx => a1 (hSs hx)) fun x hx hy => dNP hx (hSs hy))
  have cF : ∀ X, cross (lpar V ℓ) ρ F' X = cross (lpar V ℓ) ρ F X := fun X => cross_perm _ _ hswap (List.Perm.refl _)
  rw [koszulExp_eq _ ρ hperm hn hρ, koszulExp_eq _ ρ (hsrc.symm.trans (hperm.trans hdst)) (hsrc.nodup_iff.1 hn) fun x hx y hy =>
    hρ x (hsrc.symm.subset hx) y (hsrc.symm.subset hy)]
  simp only [invs_append, cross_append_left, cF]
  have key : ∀ n p m u z R S : ZMod 2, z + S = p → z + R = m →
      (n * p + n * m + n * u + p * m + p * u + m * u) + z + (R * u + R * S + n * u + n * S) = n * m + p * u + z * (u + m + (p + n)) := by decide
  have key' := key (wpar (lpar V ℓ) Nv) _ _ (wpar (lpar V ℓ) Pu) _ _ _ wS wR
  linear_combination (norm := (ring_nf; reduce_mod_char)) key' + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k3 + k9 + hFF

theorem χ_eq_of_add {a b c : ZMod 2} (h : a + b = c) : χ a = χ c * χ b := by
  rw [← h, χ_add, mul_assoc, χ_mul_self, mul_one]

section

variable {Nv Pv Nu Pu : List O} (e : PMatch Pv Nu)

/-- The two signs of a partial matching, with the parity `z` of the matched letters. -/
theorem PMatch.exists_wsign_ksign : ∃ z : ZMod 2, z + parity V e.restN = parity V Nu ∧ z + parity V e.restP = parity V Pv ∧
    e.wsign Nv Pu V = χ (parity V Nv * parity V Nu + parity V Pv * parity V Pu + z * (parity V Pu + parity V Nu + (parity V Pv + parity V Nv))) * e.ksign Nv Pu V := by
  classical
  have p1 : wpar (lpar V (posL Nv Pv Nu Pu)) (lNv Nv Pv Nu Pu) = parity V Nv := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Nv))
  have p2 : wpar (lpar V (posL Nv Pv Nu Pu)) (lPv Nv Pv Nu Pu) = parity V Pv := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Pv))
  have p3 : wpar (lpar V (posL Nv Pv Nu Pu)) (lNu Nv Pv Nu Pu) = parity V Nu := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Nu))
  have p4 : wpar (lpar V (posL Nv Pv Nu Pu)) (lPu Nv Pv Nu Pu) = parity V Pu := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Pu))
  have hm := e.isMatching (Nv := Nv) (Pu := Pu)
  have hn := nodup_labels Nv Pv Nu Pu
  have h := wickExp_add_faceExp hn hm (V := V)
  rw [p1, p2, p3, p4] at h
  obtain ⟨hn3, -, -⟩ := List.nodup_append.1 hn
  obtain ⟨hn2, hNn, -⟩ := List.nodup_append.1 hn3
  obtain ⟨-, hPn, -⟩ := List.nodup_append.1 hn2
  have wS := wpar_perm (lpar V (posL Nv Pv Nu Pu)) (freeOf_perm hPn (hm.fst.nodup hPn) hm.fst_subset)
  have wR := wpar_perm (lpar V (posL Nv Pv Nu Pu)) (freeOf_perm hNn hm.snd hm.snd_subset)
  have wz : wpar (lpar V (posL Nv Pv Nu Pu)) (e.lpairs.map Prod.snd) = wpar (lpar V (posL Nv Pv Nu Pu)) (e.lpairs.map Prod.fst) := by
    unfold wpar
    rw [List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z hz => by simp only [Function.comp, lpar, hm.letter z hz])
  rw [wpar_append, p2, e.freeOf_lPv] at wS
  rw [wpar_append, p3, wz, e.freeOf_lNu] at wR
  refine ⟨wpar (lpar V (posL Nv Pv Nu Pu)) (e.lpairs.map Prod.fst), ?_, ?_, ?_⟩
  · rw [← wR, wpar_pos]; rfl
  · rw [← wS, wpar_pos]; rfl
  · rw [e.wsign_eq, e.ksign_eq]
    exact χ_eq_of_add h

/-- **The sign for an odd word below an even word.** -/
theorem PMatch.wsign_lower (hu : parity V Pu + parity V Nu = 0) (hv : parity V Pv + parity V Nv = 1) :
    χ (parity V Nv) * e.wsign Nv Pu V = χ (parity V (e.restN ++ Nv)) * e.ksign Nv Pu V := by
  obtain ⟨z, h1, -, h3⟩ := e.exists_wsign_ksign (V := V) (Nv := Nv) (Pu := Pu)
  have key : ∀ n p m u z R : ZMod 2, u + m = 0 → p + n = 1 → z + R = m → n + (n * m + p * u + z * (u + m + (p + n))) = R + n := by decide
  rw [h3, ← mul_assoc, ← χ_add, key _ _ _ _ _ _ hu hv h1, Pieces.parity_append]

/-- **The sign for an even word below an odd word.** -/
theorem PMatch.wsign_upper (hu : parity V Pu + parity V Nu = 1) (hv : parity V Pv + parity V Nv = 0) :
    χ (parity V Nu) * e.wsign Nv Pu V = χ (parity V (e.restN ++ Nv)) * e.ksign Nv Pu V := by
  obtain ⟨z, h1, -, h3⟩ := e.exists_wsign_ksign (V := V) (Nv := Nv) (Pu := Pu)
  have key : ∀ n p m u z R : ZMod 2, u + m = 1 → p + n = 0 → z + R = m → m + (n * m + p * u + z * (u + m + (p + n))) = R + n := by decide
  rw [h3, ← mul_assoc, ← χ_add, key _ _ _ _ _ _ hu hv h1, Pieces.parity_append]

end

end Signs

/-! ## 2. Families of words -/

variable {O : Type*}

/-- **A family of words with coefficients**, whose sum exists in the second completion. -/
structure Fam (V : Vars O) (K : ℝ≥0) (X : Type*) where
  /-- the letters of the negative ends -/
  N : X → List O
  /-- the letters of the positive ends -/
  P : X → List O
  /-- the exponent of `ħ` -/
  h : X → ℤ
  /-- the area -/
  A : X → ℝ
  /-- the coefficient -/
  c : X → ℚ
  period : ∃ b : ℝ, ∀ x, c x ≠ 0 → -b ≤ A x ∧ ((N x).map V.T).sum ≤ ((P x).map V.T).sum + K * A x + b
  finite : ∀ C : ℝ, {x | c x ≠ 0 ∧ ((P x).map V.T).sum ≤ C ∧ A x ≤ C ∧ ((2 * h x + (N x).length + (P x).length : ℤ) : ℝ) ≤ C}.Finite

variable {V : Vars O} {K : ℝ≥0} {X Y : Type*}

theorem degree_cnt (l : List O) : (cnt l).degree = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [cnt_cons, map_add, ih, Finsupp.degree_single, List.length_cons, add_comm]

theorem wordT_mem_hatSub (N P : List O) (h : ℤ) (A : ℝ) : wordT V N P h A ∈ hatSub V K := by
  rw [wordT_eq]; exact (hatSub V K).smul_mem (mon_mem_hatSub _) _

namespace Fam

variable (F : Fam V K X) (G : Fam V K Y)

/-- The type of a member. -/
def typ (x : X) : Mon O := ⟨cnt (F.N x), cnt (F.P x), F.h x, F.A x⟩

/-- The member `c q^N p^P ħ^h T^A`. -/
def term (x : X) : hatSub V K := ⟨F.c x • wordT V (F.N x) (F.P x) (F.h x) (F.A x), (hatSub V K).smul_mem (wordT_mem_hatSub _ _ _ _) _⟩

theorem term_ne {x : X} {m : Mon O} (h : (F.term x).1.1 m ≠ 0) : F.c x ≠ 0 ∧ m = F.typ x ∧ m.IsReduced V := by
  classical
  have h1 : F.c x * (wordT V (F.N x) (F.P x) (F.h x) (F.A x)).1 m ≠ 0 := h
  refine ⟨left_ne_zero_of_mul h1, ?_, W.isReduced _ (right_ne_zero_of_mul h1)⟩
  have h2 := right_ne_zero_of_mul h1
  rw [wordT_apply] at h2
  by_contra h3
  exact h2 (if_neg fun h4 => h3 h4.1)

theorem nu_typ (x : X) : (F.typ x).nu = 2 * F.h x + (F.N x).length + (F.P x).length := by
  change 2 * F.h x + ((cnt (F.N x)).degree : ℤ) + ((cnt (F.P x)).degree : ℤ) = _
  rw [degree_cnt, degree_cnt]

theorem finite_typ (C : ℝ) : {x | F.c x ≠ 0 ∧ V.act (F.typ x).p ≤ C ∧ (F.typ x).A ≤ C ∧ ((F.typ x).nu : ℝ) ≤ C}.Finite := by
  refine (F.finite C).subset fun x ⟨h1, h2, h3, h4⟩ => ⟨h1, (act_cnt _).symm.trans_le h2, h3, ?_⟩
  rw [nu_typ] at h4; exact h4

/-- The members can be summed. -/
theorem locFin : LocFin (D := V.dataHat K) fun x => toHat V K (F.term x) := by
  obtain ⟨b, hb⟩ := F.period
  refine ⟨⟨{m | m.IsReduced V ∧ ∃ x, F.c x ≠ 0 ∧ m = F.typ x}, ⟨fun m hm => hm.1, ⟨b, ?_⟩, fun C => ?_⟩, fun x m hm => ?_⟩, fun m => ?_⟩
  · rintro m ⟨-, x, hx, rfl⟩
    refine ⟨(hb x hx).1, ?_⟩
    change V.act (cnt (F.N x)) ≤ V.act (cnt (F.P x)) + K * F.A x + b
    rw [act_cnt, act_cnt]; exact (hb x hx).2
  · refine ((F.finite_typ C).image F.typ).subset ?_
    rintro m ⟨⟨-, x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, h⟩, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := F.term_ne hm
    exact ⟨h3, x, h1, h2⟩
  · refine (F.finite_typ (max (V.act m.p) (max m.A m.nu))).subset fun x hx => ?_
    obtain ⟨h1, h2, -⟩ := F.term_ne hx
    refine ⟨h1, ?_⟩
    rw [← h2]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

/-- **The generating series** of a family. -/
def sum : WHat V K := csum (D := V.dataHat K) (fun x => toHat V K (F.term x)) F.locFin

theorem sum_apply (m : Mon O) : F.sum.1 m = ∑ᶠ x, (F.term x).1.1 m := rfl

theorem exists_of_sum_ne {m : Mon O} (h : F.sum.1 m ≠ 0) : ∃ x, F.c x ≠ 0 ∧ m = F.typ x ∧ m.IsReduced V := by
  obtain ⟨x, hx⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  exact ⟨x, F.term_ne hx⟩

/-! ## 3. The product of two families -/

/-- The type of the join of `v` (below) and `u` (above) along `M`. -/
def joinMon (v : X) (u : Y) (M : PMatch (F.P v) (G.N u)) : Mon O :=
  ⟨cnt (M.restN ++ F.N v), cnt (G.P u ++ M.restP), F.h v + G.h u + M.dom.card, F.A v + G.A u⟩

open Classical in
/-- **The contribution of `v` (below) and `u` (above) to a boundary identity** for the type `m`, for the weight `r` of the pair: all partial matchings, the empty one included, with the sign of the boundary point, the number of the angles and the word of the free ends. -/
def face (r : ℚ) (v : X) (u : Y) (m : Mon O) : W V := ∑ M : PMatch (F.P v) (G.N u) with F.joinMon G v u M = m,
  (r * M.ksign (F.N v) (G.P u) V * ∏ i : M.dom, (V.κ ((F.P v).get i.1) : ℚ)) • word V (M.restN ++ F.N v) (G.P u ++ M.restP)

theorem face_apply_of_ne {r : ℚ} {v : X} {u : Y} {m k : Mon O} (hk : k ≠ ⟨m.q, m.p, 0, 0⟩) : (F.face G r v u m).1 k = 0 := by
  classical
  refine (map_sum (Pieces.coeffHom (V := V) k) _ _).trans (Finset.sum_eq_zero fun M hM => ?_)
  obtain ⟨-, h2⟩ := Finset.mem_filter.1 hM
  change _ * (word V _ _).1 k = 0
  rw [← wordT_zero, wordT_apply, if_neg, mul_zero]
  rintro ⟨h3, -⟩
  exact hk (by rw [h3, ← h2]; rfl)

open Classical in
/-- **Wick's theorem for the coefficients of a product.** -/
theorem term_mul_term_apply (v : X) (u : Y) (m : Mon O) : ((F.term v).1 * (G.term u).1).1 m = ∑ M : PMatch (F.P v) (G.N u) with F.joinMon G v u M = m,
    (F.c v * G.c u * (M.wsign (F.N v) (G.P u) V * ∏ i : M.dom, (V.κ ((F.P v).get i.1) : ℚ))) * (word V (M.restN ++ F.N v) (G.P u ++ M.restP)).1 ⟨m.q, m.p, 0, 0⟩ := by
  have e1 : wordT V (F.N v) (F.P v) (F.h v) (F.A v) * wordT V (G.N u) (G.P u) (G.h u) (G.A u) =
      word V (F.N v) (F.P v) * word V (G.N u) (G.P u) * mon V ⟨0, 0, F.h v + G.h u, F.A v + G.A u⟩ := by
    rw [wordT, wordT, ← mon_central_mul, mul_assoc, ← mul_assoc (mon V _), mon_central (F.h v) (F.A v) (word V (G.N u) (G.P u))]
    simp only [mul_assoc]
  have e2 : (F.term v).1 * (G.term u).1 = ∑ M : PMatch (F.P v) (G.N u), (F.c v * G.c u * (M.wsign (F.N v) (G.P u) V * ∏ i : M.dom, (V.κ ((F.P v).get i.1) : ℚ))) •
      wordT V (M.restN ++ F.N v) (G.P u ++ M.restP) (F.h v + G.h u + M.dom.card) (F.A v + G.A u) := by
    change (F.c v • wordT V _ _ _ _) * (G.c u • wordT V _ _ _ _) = _
    rw [smul_mul_smul_comm, e1, wick, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    have e3 : W.ħ V ^ M.dom.card * word V (M.restN ++ F.N v) (G.P u ++ M.restP) * mon V ⟨0, 0, F.h v + G.h u, F.A v + G.A u⟩ =
        wordT V (M.restN ++ F.N v) (G.P u ++ M.restP) (F.h v + G.h u + M.dom.card) (F.A v + G.A u) := by
      rw [Pieces.ħ_pow_eq, mon_central, mul_assoc, mon_central_mul, wordT, zero_add, add_comm (M.dom.card : ℤ)]
    rw [smul_mul_assoc, e3, smul_smul]
  rw [e2, Finset.sum_filter]
  refine (map_sum (Pieces.coeffHom (V := V) m) _ _).trans (Finset.sum_congr rfl fun M _ => ?_)
  change _ * (wordT V _ _ _ _).1 m = _
  rw [Pieces.wordT_apply_eq]
  change _ * (if F.joinMon G v u M = m then _ else 0) = _
  split_ifs <;> simp

/-- **The coefficients of the product of two series.** -/
theorem sum_mul_sum_apply (m : Mon O) : (F.sum * G.sum).1 m = ∑ᶠ x : X × Y, ((F.term x.1).1 * (G.term x.2).1).1 m :=
  csum_mul_csum_apply (D := V.dataHat K) F.locFin G.locFin m

/-- **The comparison with a boundary identity**: if for the weight `r x` of each pair the sign in the algebra and the sign at the boundary point differ by `(-1)^{b(N)}`, `N` the negative ends of the joined curve, the coefficients of the product are those of the sum of the contributions. -/
theorem sum_mul_sum_eq (r : X × Y → ℚ) (hr : ∀ x (M : PMatch (F.P x.1) (G.N x.2)), F.c x.1 * G.c x.2 * M.wsign (F.N x.1) (G.P x.2) V = χ (parity V (M.restN ++ F.N x.1)) * (r x * M.ksign (F.N x.1) (G.P x.2) V)) (m : Mon O) :
    (support fun x : X × Y => F.face G (r x) x.1 x.2 m).Finite ∧ (F.sum * G.sum).1 m = χ (tot (V.par m.q)) * (∑ᶠ x : X × Y, F.face G (r x) x.1 x.2 m).1 ⟨m.q, m.p, 0, 0⟩ := by
  classical
  have h1 : ∀ x : X × Y, ((F.term x.1).1 * (G.term x.2).1).1 m = χ (tot (V.par m.q)) * (F.face G (r x) x.1 x.2 m).1 ⟨m.q, m.p, 0, 0⟩ := fun x => by
    rw [term_mul_term_apply]
    have e : (F.face G (r x) x.1 x.2 m).1 ⟨m.q, m.p, 0, 0⟩ = ∑ M : PMatch (F.P x.1) (G.N x.2) with F.joinMon G x.1 x.2 M = m,
        (r x * M.ksign (F.N x.1) (G.P x.2) V * ∏ i : M.dom, (V.κ ((F.P x.1).get i.1) : ℚ)) * (word V (M.restN ++ F.N x.1) (G.P x.2 ++ M.restP)).1 ⟨m.q, m.p, 0, 0⟩ :=
      map_sum (Pieces.coeffHom (V := V) ⟨m.q, m.p, 0, 0⟩) _ _
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have h2 : m.q = cnt (M.restN ++ F.N x.1) := by rw [← (Finset.mem_filter.1 hM).2]; rfl
    have h3 : tot (V.par m.q) = parity V (M.restN ++ F.N x.1) := by rw [h2, tot_par_cnt]
    rw [h3, ← mul_assoc (F.c x.1 * G.c x.2), hr x M]
    ring
  have hs : (support fun x : X × Y => F.face G (r x) x.1 x.2 m).Finite := by
    refine (mul_pairs_finite (D := V.dataHat K) F.locFin G.locFin m).subset fun x hx => ?_
    change ((F.term x.1).1 * (G.term x.2).1).1 m ≠ 0
    rw [h1]
    refine mul_ne_zero (χ_ne_zero _) fun h => hx (W.ext fun k => ?_)
    by_cases hk : k = ⟨m.q, m.p, 0, 0⟩
    · rw [hk]; exact h
    · exact F.face_apply_of_ne G hk
  refine ⟨hs, ?_⟩
  have h4 : (∑ᶠ x : X × Y, F.face G (r x) x.1 x.2 m).1 ⟨m.q, m.p, 0, 0⟩ = ∑ᶠ x : X × Y, (F.face G (r x) x.1 x.2 m).1 ⟨m.q, m.p, 0, 0⟩ :=
    (Pieces.coeffHom (V := V) ⟨m.q, m.p, 0, 0⟩).map_finsum hs
  rw [sum_mul_sum_apply, finsum_congr h1, h4, ← smul_eq_mul (χ _), smul_finsum]
  rfl

end Fam

/-! ## 4. Pieces and blocks -/

/-- **A family of blocks**: the words are even. The coefficients stand for the signed counts divided by the numbers of automorphisms, without a sign `(-1)^{b(N)}`. -/
structure Blocks (V : Vars O) (K : ℝ≥0) (Y : Type*) extends Fam V K Y where
  even : ∀ y, c y ≠ 0 → parity V (P y) + parity V (N y) = 0

/-- The series of a family of blocks is even. -/
theorem Blocks.grade_sum (B : Blocks V K Y) : WHat.grade B.sum = B.sum := by
  refine WHat.ext fun m => ?_
  rw [WHat.grade_apply]
  by_cases h : B.sum.1 m = 0
  · rw [h, mul_zero]
  · obtain ⟨y, h1, h2, -⟩ := B.exists_of_sum_ne h
    have h3 : V.mpar m = 0 := by rw [h2, Fam.typ, mpar_cnt, add_comm, B.even y h1]
    rw [h3, χ_zero, one_mul]

/-- **The rigid pieces as a family of words**: the coefficient is `c (-1)^{b(N)}`. -/
def Pieces.fam (S : Pieces V X) (b : ℝ) (hb : ∀ x, S.c x ≠ 0 → ((S.N x).map V.T).sum ≤ ((S.P x).map V.T).sum + K * S.A x + b) : Fam V K X where
  N := S.N
  P := S.P
  h x := S.g x - 1
  A := S.A
  c x := S.c x * χ (parity V (S.N x))
  period := by
    obtain ⟨a, ha⟩ := S.bdd
    refine ⟨max b (-a), fun x hx => ⟨?_, ?_⟩⟩
    · linarith [(ha x (left_ne_zero_of_mul hx)).2, le_max_right b (-a)]
    · linarith [hb x (left_ne_zero_of_mul hx), le_max_left b (-a)]
  finite C := by
    refine (S.finite (C + (C / 2 + 1) + C)).subset fun x ⟨h1, h2, h3, h4⟩ => ⟨left_ne_zero_of_mul h1, ?_⟩
    push_cast at h4
    have h5 : (0 : ℝ) ≤ (S.N x).length := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ (S.P x).length := Nat.cast_nonneg _
    linarith

/-- **The sum of the family of the pieces is the Hamiltonian.** -/
theorem Pieces.fam_sum (S : Pieces V X) (b : ℝ) (hb : ∀ x, S.c x ≠ 0 → ((S.N x).map V.T).sum ≤ ((S.P x).map V.T).sum + K * S.A x + b) :
    (S.fam b hb).sum = toHat V K ⟨S.H, S.H_mem_hatSub b hb⟩ := rfl

variable {X' : Type*} (S : Pieces V X) (B : Blocks V K Y) (S' : Pieces V X') {b b' : ℝ}
  (hb : ∀ x, S.c x ≠ 0 → ((S.N x).map V.T).sum ≤ ((S.P x).map V.T).sum + K * S.A x + b) (hb' : ∀ x, S'.c x ≠ 0 → ((S'.N x).map V.T).sum ≤ ((S'.P x).map V.T).sum + K * S'.A x + b')

/-- **The boundary identity with one block**: for each type `m` the pairs (rigid piece of `S⁻` below, block above) and the pairs (block below, rigid piece of `S⁺` above), with all partial matchings, have the same signed sum. In a pair the weight is the product of the two weights.

*Signs.* Let `ε` be an odd letter for the direction in which the level without shift can be moved, placed before the positive ends of a block. The boundary orientation is `-1` times the orientation glued from the upper and the lower part, in this order. If the block is above, `ε` is already in front; if it is below, it has to pass the ends of the upper piece, which are odd. So the two sorts of boundary points have opposite signs. -/
def BlockBoundary : Prop := ∀ m : Mon O, ∑ᶠ x : X × Y, (S.fam b hb).face B.toFam (S.c x.1 * B.c x.2) x.1 x.2 m = ∑ᶠ x : Y × X', B.face (S'.fam b' hb') (B.c x.1 * S'.c x.2) x.1 x.2 m

theorem lower_sign (x : X × Y) (M : PMatch (S.P x.1) (B.N x.2)) :
    S.c x.1 * χ (parity V (S.N x.1)) * B.c x.2 * M.wsign (S.N x.1) (B.P x.2) V = χ (parity V (M.restN ++ S.N x.1)) * (S.c x.1 * B.c x.2 * M.ksign (S.N x.1) (B.P x.2) V) := by
  by_cases h1 : S.c x.1 = 0
  · simp [h1]
  by_cases h2 : B.c x.2 = 0
  · simp [h2]
  linear_combination S.c x.1 * B.c x.2 * M.wsign_lower (B.even _ h2) (S.odd _ h1)

theorem upper_sign (x : Y × X') (M : PMatch (B.P x.1) (S'.N x.2)) :
    B.c x.1 * (S'.c x.2 * χ (parity V (S'.N x.2))) * M.wsign (B.N x.1) (S'.P x.2) V = χ (parity V (M.restN ++ B.N x.1)) * (B.c x.1 * S'.c x.2 * M.ksign (B.N x.1) (S'.P x.2) V) := by
  by_cases h1 : S'.c x.2 = 0
  · simp [h1]
  by_cases h2 : B.c x.1 = 0
  · simp [h2]
  linear_combination B.c x.1 * S'.c x.2 * M.wsign_upper (S'.odd _ h1) (B.even _ h2)

/-- **The boundary identity with one block is equivalent to `H⁻ U = U H⁺`.** -/
theorem blockBoundary_iff : BlockBoundary S B S' hb hb' ↔ toHat V K ⟨S.H, S.H_mem_hatSub b hb⟩ * B.sum = B.sum * toHat V K ⟨S'.H, S'.H_mem_hatSub b' hb'⟩ := by
  have h1 := (S.fam b hb).sum_mul_sum_eq B.toFam (fun x => S.c x.1 * B.c x.2) (lower_sign S B)
  have h2 := B.sum_mul_sum_eq (S'.fam b' hb') (fun x => B.c x.1 * S'.c x.2) (upper_sign B S')
  rw [← S.fam_sum b hb, ← S'.fam_sum b' hb']
  constructor
  · intro h
    refine WHat.ext fun m => ?_
    rw [(h1 m).2, (h2 m).2, h m]
  · intro h m
    refine W.ext fun k => ?_
    have e1 := (Pieces.coeffHom (V := V) k).map_finsum (h1 m).1
    have e2 := (Pieces.coeffHom (V := V) k).map_finsum (h2 m).1
    by_cases hk : k = ⟨m.q, m.p, 0, 0⟩
    · have h3 := congrArg (fun f : WHat V K => f.1 m) h
      simp only [(h1 m).2, (h2 m).2] at h3
      rw [hk]
      exact mul_left_cancel₀ (χ_ne_zero _) h3
    · refine e1.trans (Eq.trans ?_ e2.symm)
      exact (finsum_eq_zero_of_forall_eq_zero fun x => (S.fam b hb).face_apply_of_ne B.toFam hk).trans (finsum_eq_zero_of_forall_eq_zero fun x => B.face_apply_of_ne (S'.fam b' hb') hk).symm

/-- **`H⁻ U = U H⁺`** from the boundary identity with one block. -/
theorem BlockBoundary.intertwines {S : Pieces V X} {B : Blocks V K Y} {S' : Pieces V X'} {hb : ∀ x, S.c x ≠ 0 → ((S.N x).map V.T).sum ≤ ((S.P x).map V.T).sum + K * S.A x + b}
    {hb' : ∀ x, S'.c x ≠ 0 → ((S'.N x).map V.T).sum ≤ ((S'.P x).map V.T).sum + K * S'.A x + b'} (h : BlockBoundary S B S' hb hb') :
    toHat V K ⟨S.H, S.H_mem_hatSub b hb⟩ * B.sum = B.sum * toHat V K ⟨S'.H, S'.H_mem_hatSub b' hb'⟩ := (blockBoundary_iff S B S' hb hb').1 h

end SFT.Weyl
