import SFT.OverField.BlockUnions

/-!
# The product formula for unions from the formula for each class

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3. Let `F` be the family of the connected members and `G` the family of all unions. For a connected `a` and a union `β'` let `join a β'` be the class of their disjoint union. A union `β` with `j + 1` components has `j + 1` choices of one component, so its integral satisfies

`(j + 1) c(β, w) = ∑_{(a, β') : join a β' = β} s(a, β') ∑_{w', w''} ε(w', w'') c(a, w') c(β', w'')`,

where `s(a, β')` compares the lists of the ends of `β` with those of `β'` followed by those of `a`, with the sign `(-1)^{|N_β'| |P_a|}`.

* `MarkedFam.finite_union`: only finitely many pairs contribute to a coefficient.
* `IsUnionCount`: the formula for each class.
* **`IsUnionCount.unionIdentity`**: it implies `UnionIdentity`, so that the series of `G` is the normally ordered exponential of that of `F` (`MarkedFam.sum_eq_nexp`). The factors `1/k!` of the exponential come from the numbers `j + 1`; isomorphic components need no other treatment.
* `wordT_perm`: the words of two lists with the same letters agree up to a sign. **`unionCoef_eq`**: so the condition on `s(a, β')` in `IsUnionCount` holds for `unionSign`, if the invariants of `join a β'` are the sums.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function MarkedPieces
open scoped NNReal

variable {O τ : Type*} {V : Vars O} {K : ℝ≥0} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The sign between the words of two pairs of lists with the same letters. -/
def permSign (V : Vars O) (N P N' P' : List O) : ℚ := χ (ordExp V N + ordExp V P + (ordExp V N' + ordExp V P'))

theorem permSign_ne_zero (N P N' P' : List O) : permSign V N P N' P' ≠ 0 := χ_ne_zero _

/-- **The words of two lists with the same letters agree up to a sign.** -/
theorem wordT_perm {N N' P P' : List O} (hN : N.Perm N') (hP : P.Perm P') (h : ℤ) (A : ℝ) (m : Mon O) : (wordT V N P h A).1 m = permSign V N P N' P' * (wordT V N' P' h A).1 m := by
  classical
  rw [wordT_apply, wordT_apply, cnt_perm hN, cnt_perm hP]
  split_ifs
  · rw [permSign, χ_add (ordExp V N + ordExp V P), mul_assoc, χ_mul_self, mul_one]
  · rw [mul_zero]

namespace MarkedFam

section Finite

variable {X Y : Type*} (F : MarkedFam V K odd 𝕜 0 X) (G : MarkedFam V K odd 𝕜 0 Y) [Finite τ]

/-- **Only finitely many pairs contribute to a coefficient** of the normally ordered product. -/
theorem finite_union (m : Mon O) {w : List τ} (hw : IsFree odd w) : (support fun x : X × Y => unionInt F G w x * (F.unionCoef G m x : 𝕜)).Finite := by
  classical
  let n := withT m (cnt w)
  refine ((mul_pairs_finite F.locFin G.locFin n).image fun p => (p.1.1, p.2.1)).subset fun x hx => ?_
  have h1 : unionInt F G w x ≠ 0 := left_ne_zero_of_mul hx
  have h2 : F.unionCoef G m x ≠ 0 := Rat.cast_ne_zero.1 (right_ne_zero_of_mul hx)
  rw [← F.joinSum_eq_unionCoef G m x] at h2
  have h3 : F.floorSum G w x = unionInt F G w x := by unfold MarkedFam.floorSum unionInt; simp only [zero_mul, add_zero]
  have h4 := F.sum_pairCoef G m hw x.1 x.2
  have h5 : ((splits (formPar odd) w).map fun s => F.pairCoef G n x.1 x.2 s.1 s.2.1).sum ≠ 0 := by
    rw [h4, h3]
    exact mul_ne_zero (Rat.cast_ne_zero.2 (χ_ne_zero _)) (mul_ne_zero h1 (Rat.cast_ne_zero.2 (ite_ne_right_iff.1 h2).2))
  obtain ⟨s, -, h6⟩ : ∃ s ∈ splits (formPar odd) w, F.pairCoef G n x.1 x.2 s.1 s.2.1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h5 (by rw [List.map_congr_left hc]; simp)
  rw [F.pairCoef_perm G n x.1 x.2 (perm_of_cnt (cnt_wd (cnt s.1)).symm) (perm_of_cnt (cnt_wd (cnt s.2.1)).symm)] at h6
  have hu : G.c x.2 (wd (cnt s.2.1)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h6)
  have hv : F.c x.1 (wd (cnt s.1)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h6))
  refine ⟨((x.1, cnt s.1), (x.2, cnt s.2.1)), ?_, rfl⟩
  change ((F.term _).1 * (G.term _).1 : W _).1 n ≠ 0
  rw [F.term_eq hv, G.term_eq hu]
  exact Rat.cast_ne_zero.1 (right_ne_zero_of_mul h6)

end Finite

end MarkedFam

variable {X Y : Type*}

open Classical in
/-- **The product formula for each class.** `k` is the number of the components, `join a β'` the class of the union of `a` and `β'`, and `s a β'` the sign for the lists of the ends. The formula is needed only for the members whose word of the ends is not `0`. -/
structure IsUnionCount (F : MarkedFam V K odd 𝕜 0 X) (G : MarkedFam V K odd 𝕜 0 Y) (k : Y → ℕ) (join : X → Y → Y) (s : X → Y → ℚ) : Prop where
  num : ∀ x y w w', F.c x w ≠ 0 → G.c y w' ≠ 0 → k (join x y) = k y + 1
  coef : ∀ m x y, F.unionCoef G m (x, y) = s x y * G.endCoef m (join x y)
  count : ∀ (j : ℕ) y w, k y = j + 1 → IsFree odd w → (∃ m, G.endCoef m y ≠ 0) → ((j : 𝕜) + 1) * G.c y w = ∑ᶠ p : X × Y, if join p.1 p.2 = y then (s p.1 p.2 : 𝕜) * unionInt F G w p else 0

/-- **The sign of a union** for the lists of the ends of `y`, `x` and of the union `z`: `(-1)^{|N_y| |P_x|}` and the sign which brings `N_y N_x`, `P_y P_x` into the order of the lists of `z`. -/
def unionSign (F : MarkedFam V K odd 𝕜 0 X) (G : MarkedFam V K odd 𝕜 0 Y) (x : X) (y z : Y) : ℚ :=
  χ (parity V (G.N y) * parity V (F.P x)) * permSign V (G.N y ++ F.N x) (G.P y ++ F.P x) (G.N z) (G.P z)

/-- If the ends of `z` are those of `y` and `x`, and `h`, `A` are the sums, then the sign of the union is `unionSign`. -/
theorem unionCoef_eq {F : MarkedFam V K odd 𝕜 0 X} {G : MarkedFam V K odd 𝕜 0 Y} {x : X} {y z : Y} (hN : (G.N y ++ F.N x).Perm (G.N z)) (hP : (G.P y ++ F.P x).Perm (G.P z)) (hh : G.h z = F.h x + G.h y) (hA : G.A z = F.A x + G.A y) (m : Mon O) :
    F.unionCoef G m (x, y) = unionSign F G x y z * G.endCoef m z := by
  unfold MarkedFam.unionCoef MarkedFam.endCoef unionSign
  rw [wordT_perm hN hP, hh, hA, mul_assoc]

theorem unionInt_ne {F : MarkedFam V K odd 𝕜 0 X} {G : MarkedFam V K odd 𝕜 0 Y} {w : List τ} {x : X × Y} (h : unionInt F G w x ≠ 0) : ∃ w' w'', F.c x.1 w' ≠ 0 ∧ G.c x.2 w'' ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h ?_
  unfold unionInt
  rw [List.map_congr_left (g := fun _ => (0 : 𝕜)) fun s _ => ?_]
  · simp
  · by_cases h1 : F.c x.1 s.1 = 0
    · rw [h1, mul_zero, zero_mul]
    · rw [hc _ s.2.1 h1, mul_zero]

theorem unionInt_layer (F : MarkedFam V K odd 𝕜 0 X) (G : MarkedFam V K odd 𝕜 0 Y) (k : Y → ℕ) (j : ℕ) (w : List τ) (x : X × Y) : unionInt F (G.layer k j) w x = open Classical in if k x.2 = j then unionInt F G w x else 0 := by
  classical
  unfold unionInt
  split_ifs with h
  · refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    rw [show (G.layer k j).c x.2 s.2.1 = G.c x.2 s.2.1 from if_pos h]
  · rw [List.map_congr_left (g := fun _ => (0 : 𝕜)) fun s _ => by rw [show (G.layer k j).c x.2 s.2.1 = 0 from if_neg h, mul_zero]]
    simp

variable [Finite τ]

/-- **The product formula for unions from the formula for each class.** -/
theorem IsUnionCount.unionIdentity {F : MarkedFam V K odd 𝕜 0 X} {G : MarkedFam V K odd 𝕜 0 Y} {k : Y → ℕ} {join : X → Y → Y} {s : X → Y → ℚ} (h : IsUnionCount F G k join s) : UnionIdentity F G k := fun j m w hw => by
  classical
  let g : Y × (X × Y) → 𝕜 := fun p => if join p.2.1 p.2.2 = p.1 ∧ k p.1 = j + 1 then unionInt F G w p.2 * (F.unionCoef G m p.2 : 𝕜) else 0
  have hg : (support g).Finite := ((F.finite_union G m hw).image fun x => (join x.1 x.2, x)).subset fun p hp => by
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hp
    exact ⟨p.2, h2, Prod.ext h1.1 rfl⟩
  have e1 : ((j : 𝕜) + 1) * ∑ᶠ y, (G.layer k (j + 1)).c y w * (G.endCoef m y : 𝕜) = ∑ᶠ y, ∑ᶠ x, g (y, x) := by
    rw [← smul_eq_mul, smul_finsum]
    refine finsum_congr fun y => ?_
    by_cases hy : k y = j + 1
    · rw [show (G.layer k (j + 1)).c y w = G.c y w from if_pos hy]
      by_cases hm : G.endCoef m y = 0
      · have h0 : ∀ x, g (y, x) = 0 := fun x => by
          by_cases hx : join x.1 x.2 = y ∧ k y = j + 1
          · refine (if_pos hx).trans ?_
            rw [h.coef m x.1 x.2, hx.1, hm]; simp
          · exact if_neg hx
        rw [finsum_congr h0, finsum_zero, hm]; simp
      · rw [smul_eq_mul, ← mul_assoc, h.count j y w hy hw ⟨m, hm⟩, mul_comm, ← smul_eq_mul, smul_finsum]
        refine finsum_congr fun x => ?_
        change _ = if join x.1 x.2 = y ∧ k y = j + 1 then unionInt F G w x * (F.unionCoef G m x : 𝕜) else 0
        by_cases hx : join x.1 x.2 = y
        · rw [if_pos hx, if_pos ⟨hx, hy⟩, h.coef m x.1 x.2, hx, smul_eq_mul]; push_cast; ring
        · rw [if_neg hx, if_neg fun h' => hx h'.1, smul_zero]
    · rw [show (G.layer k (j + 1)).c y w = 0 from if_neg hy, finsum_congr (g := fun _ => (0 : 𝕜)) fun x => if_neg fun h' => hy h'.2, finsum_zero]
      simp
  have e2 : ∑ᶠ x : X × Y, unionInt F (G.layer k j) w x * (F.unionCoef G m x : 𝕜) = ∑ᶠ x, ∑ᶠ y, g (y, x) := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_single _ (join x.1 x.2) fun y hy => if_neg fun h' => hy h'.1.symm, unionInt_layer]
    change _ = if join x.1 x.2 = join x.1 x.2 ∧ k (join x.1 x.2) = j + 1 then _ else _
    by_cases hx : unionInt F G w x = 0
    · simp [hx]
    · obtain ⟨w', w'', h1, h2⟩ := unionInt_ne hx
      rw [h.num _ _ _ _ h1 h2]
      by_cases hk : k x.2 = j
      · rw [if_pos hk, if_pos ⟨rfl, by rw [hk]⟩]
      · rw [if_neg hk, if_neg fun h' => hk (by omega), zero_mul]
  change ((j : 𝕜) + 1) * ∑ᶠ y, (G.layer k (j + 1)).c y w * (G.endCoef m y : 𝕜) = _
  rw [e1, e2, ← finsum_curry g hg, ← finsum_curry (fun p : (X × Y) × Y => g (p.2, p.1)) (hg.preimage (Equiv.prodComm _ _).injective.injOn), ← finsum_comp_equiv (Equiv.prodComm (X × Y) Y)]
  rfl

end SFT.Weyl
