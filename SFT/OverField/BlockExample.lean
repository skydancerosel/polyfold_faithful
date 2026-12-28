import SFT.OverField.BlockInvariance
import SFT.Algebra.MarkedExamples

/-!
# An example of the integrals over blocks with a closed form

Two orbits, one even and one odd, and one even form. The two ends have the same Hamiltonian `H(t) = ħ⁻¹ T (p₁ + r p₁ t)` with the odd letter `p₁`. There is one connected block, a plane with the even letter `p₀`; its integral is a real number `r` for one marked point and `0` otherwise, so `F = r ħ⁻¹ T p₀ t`. The unions of `j` planes have the integral `r^j` for `j` marked points. All conditions of `IsBlockData` hold: in the product formula for unions the `j + 1` distributions of the marked points give the factor `j + 1`.

* **`exBlocks_isBlockData`**: the conditions hold for every `r`; `exBlocks_iso`: the conclusion; `exBlocks_F_ne`: `F ≠ 0` for `r ≠ 0`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function MarkedPieces
open scoped NNReal

/-- An even orbit `false` and an odd orbit `true`. -/
def evenOdd : Vars Bool := ⟨fun _ => 1, fun _ => one_pos, fun b => b = true, fun _ => 1, fun _ => one_pos, fun _ => Set.toFinite _⟩

/-- One even form. -/
abbrev evenForm : Unit → Prop := fun _ => False

theorem formPar_evenForm : formPar evenForm = fun _ => 0 := funext fun _ => if_neg not_false

theorem wpar_evenForm (w : List Unit) : wpar (formPar evenForm) w = 0 := by simp [wpar, formPar_evenForm]

theorem parity_replicate (j : ℕ) : parity evenOdd (List.replicate j false) = 0 := by
  simp [parity, wpar, Vars.π, evenOdd]

/-- The Hamiltonian of both ends. -/
def exEnds (r : ℝ) : MarkedPieces evenOdd evenForm ℝ Unit where
  N _ := []
  P _ := [true]
  g _ := 0
  A _ := 1
  c _ w := exInt r w
  swap _ l i j l' := by
    rw [exInt_two r (l ++ i :: j :: l') (by simp; omega), mul_zero]
  par _ w _ := by
    rw [wpar_evenForm]
    simp [parity, wpar, Vars.π, evenOdd]
  bdd := ⟨0, fun _ _ _ => by simp⟩
  finite _ := Set.toFinite _

theorem exEnds_boundary (r : ℝ) : (exEnds r).Boundary := fun m w _ => finsum_eq_zero_of_forall_eq_zero fun vu => by
  classical
  have h : (exEnds r).faceSum m vu = 0 := Finset.sum_eq_zero fun M hM => by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hM).2.1
    exact (Nat.not_lt_zero _ (M.f ⟨i, hi⟩).2).elim
  rw [h, Rat.cast_zero, mul_zero]

theorem exEnds_period (r : ℝ) (K : ℝ≥0) : (exEnds r).PeriodBound K := ⟨0, fun _ _ _ => by
  change (0 : ℝ) ≤ ([true].map fun _ => (1 : ℝ)).sum + K * 1 + 0
  simp; positivity⟩

theorem swap_aux (f : ℕ → ℝ) (l : List Unit) (i j : Unit) (l' : List Unit) :
    f (l ++ i :: j :: l').length = (χ (formPar evenForm i * formPar evenForm j) : ℝ) * f (l ++ j :: i :: l').length := by
  rw [formPar_evenForm]; simp

/-- The connected blocks: one plane. -/
def exConn (K : ℝ≥0) (r : ℝ) : MarkedFam evenOdd K evenForm ℝ 0 Unit where
  N _ := []
  P _ := [false]
  h _ := -1
  A _ := 1
  c _ w := if w.length = 1 then r else 0
  swap _ := swap_aux fun n => if n = 1 then r else 0
  par _ w _ := by rw [wpar_evenForm]; simp [parity, wpar, Vars.π, evenOdd]
  period := ⟨0, fun _ _ _ => ⟨by simp, by simp [evenOdd]; positivity⟩⟩
  finite _ := Set.toFinite _

/-- All blocks: `j` planes. -/
def exUnions (K : ℝ≥0) (r : ℝ) : MarkedFam evenOdd K evenForm ℝ 0 ℕ where
  N _ := []
  P j := List.replicate j false
  h j := -j
  A j := j
  c j w := if w.length = j then r ^ j else 0
  swap j := swap_aux fun n => if n = j then r ^ j else 0
  par j w _ := by rw [wpar_evenForm, parity_replicate]; simp [parity]
  period := ⟨0, fun j _ _ => ⟨by simp, by simp [evenOdd]; positivity⟩⟩
  finite C := by
    refine (Set.finite_Iic ⌊C⌋₊).subset fun j ⟨_, _, _, h, _⟩ => ?_
    exact Nat.le_floor h

open Classical in
theorem layer_c (K : ℝ≥0) (r : ℝ) (i y : ℕ) (w : List Unit) : ((exUnions K r).layer id i).c y w = if y = i ∧ w.length = i then r ^ i else 0 := by
  by_cases h : y = i
  · subst h
    refine (if_pos rfl).trans ?_
    change (if w.length = y then r ^ y else 0) = _
    simp
  · rw [if_neg fun h' => h h'.1]
    exact if_neg h

theorem mem_splits_length {w : List Unit} {s : List Unit × List Unit × ZMod 2} (h : s ∈ splits (formPar evenForm) w) : s.1.length + s.2.1.length = w.length ∧ s.2.2 = 0 := by
  induction w generalizing s with
  | nil => rw [splits_nil, List.mem_singleton] at h; subst h; exact ⟨rfl, rfl⟩
  | cons x w ih =>
    rw [splits, List.mem_append, List.mem_map, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨h1, h2⟩ := ih ht
      exact ⟨by simp only [List.length_cons]; omega, by simp only [h2, formPar_evenForm]; simp⟩
    · obtain ⟨h1, h2⟩ := ih ht
      exact ⟨by simp only [List.length_cons]; omega, h2⟩

/-- One splitting has no letter on the left. -/
theorem sum_splits_zero (w : List Unit) : ((splits (formPar evenForm) w).map fun s => if s.1.length = 0 then (1 : ℝ) else 0).sum = 1 := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [splits, List.map_append, List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    rw [ih]; simp

/-- As many splittings as letters have one letter on the left. -/
theorem sum_splits_one (w : List Unit) : ((splits (formPar evenForm) w).map fun s => if s.1.length = 1 then (1 : ℝ) else 0).sum = w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [splits, List.map_append, List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def, List.length_cons, Nat.add_eq_right]
    rw [ih, sum_splits_zero]; push_cast; ring

/-- **The product formula for unions holds in the example.** -/
theorem exUnions_union (K : ℝ≥0) (r : ℝ) : UnionIdentity (exConn K r) (exUnions K r) id := fun j m w _ => by
  classical
  have h1 : ∀ i y, ((exUnions K r).layer id i).c y w = if y = i ∧ w.length = i then r ^ i else 0 := fun i y => layer_c K r i y w
  rw [finsum_eq_single _ (j + 1) fun y hy => by rw [h1, if_neg fun h => hy h.1, zero_mul], h1]
  have h2 : ∀ x : Unit × ℕ, unionInt (exConn K r) ((exUnions K r).layer id j) w x = if x.2 = j ∧ w.length = j + 1 then ((j : ℝ) + 1) * r ^ (j + 1) else 0 := fun x => by
    have e : ∀ s ∈ splits (formPar evenForm) w, (χ s.2.2 : ℝ) * (exConn K r).c x.1 s.1 * ((exUnions K r).layer id j).c x.2 s.2.1 =
        (if x.2 = j ∧ w.length = j + 1 then r ^ (j + 1) else 0) * if s.1.length = 1 then 1 else 0 := fun s hs => by
      obtain ⟨g1, g2⟩ := mem_splits_length hs
      rw [layer_c, g2]
      change _ * (if s.1.length = 1 then r else 0) * _ = _
      by_cases a1 : s.1.length = 1
      · by_cases a2 : x.2 = j
        · by_cases a3 : s.2.1.length = j
          · have a4 : w.length = j + 1 := by omega
            simp [a1, a2, a3, a4, pow_succ']
          · have a4 : w.length ≠ j + 1 := by omega
            simp [a2, a3, a4]
        · simp [a2]
      · simp [a1]
    unfold unionInt
    rw [List.map_congr_left e, List.sum_map_mul_left, sum_splits_one]
    split_ifs with h
    · rw [h.2]; push_cast; ring
    · rw [zero_mul]
  rw [finsum_eq_single _ ((), j) fun x hx => by rw [h2, if_neg fun h => hx (Prod.ext rfl h.1), zero_mul], h2]
  have h3 : (exUnions K r).endCoef m (j + 1) = (exConn K r).unionCoef (exUnions K r) m ((), j) := by
    unfold MarkedFam.unionCoef MarkedFam.endCoef
    change (wordT evenOdd [] (List.replicate (j + 1) false) (-((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℝ)).1 m =
      χ (parity evenOdd [] * parity evenOdd [false]) * (wordT evenOdd ([] ++ []) (List.replicate j false ++ [false]) (-1 + -(j : ℤ)) (1 + (j : ℝ))).1 m
    rw [← List.replicate_succ', show parity evenOdd [] = 0 by simp [parity], zero_mul, χ_zero, one_mul, List.append_nil,
      show (-((j + 1 : ℕ) : ℤ)) = -1 + -(j : ℤ) by push_cast; ring, show ((j + 1 : ℕ) : ℝ) = 1 + (j : ℝ) by push_cast; ring]
  rw [h3]
  split_ifs with a a' a'
  · ring
  · exact absurd ⟨rfl, a.2⟩ a'
  · exact absurd ⟨rfl, a'.2⟩ a
  · ring

/-- A family without negative ends has no letters `q`. -/
theorem noQ_sum {X : Type*} {K : ℝ≥0} {a : ZMod 2} (S : MarkedFam evenOdd K evenForm ℝ a X) (hS : ∀ x, S.N x = []) (m : Mon (Bool ⊕ Unit)) (hm : S.sum.1 m ≠ 0) : m.q = 0 := by
  obtain ⟨x, w, -, rfl, -⟩ := S.exists_of_sum_ne hm
  change Finsupp.mapDomain Sum.inl (cnt (S.N x)) = 0
  rw [hS]; exact Finsupp.mapDomain_zero

/-- Series without letters `q` commute, if one of them is even. -/
theorem noQ_comm {X Y : Type*} {K : ℝ≥0} (S : MarkedFam evenOdd K evenForm ℝ 1 X) (G : MarkedFam evenOdd K evenForm ℝ 0 Y) (hS : ∀ x, S.N x = []) (hG : ∀ x, G.N x = []) : S.sum * G.sum = G.sum * S.sum := by
  rw [HatOver.mul_eq_nprod (Or.inr (noQ_sum G hG)), HatOver.mul_eq_nprod (Or.inr (noQ_sum S hS)), HatOver.Par.nprod_comm G.mpar_sum]

/-- **All conditions on the integrals over blocks hold in the example.** -/
theorem exBlocks_isBlockData (K : ℝ≥0) (r : ℝ) : IsBlockData (exEnds_period r K) (exEnds_period r K) (exConn K r) (exUnions K r) id where
  elem :=
    { area := fun _ _ _ => zero_le_one
      period := fun _ _ _ => by
        change (0 : ℝ) ≤ ([false].map fun _ => (1 : ℝ)).sum + K * 1
        simp; positivity
      stable := fun _ _ _ h => absurd h one_ne_zero }
  low _ _ _ := le_rfl
  empty := by
    classical
    refine ⟨0, rfl, rfl, rfl, rfl, Nat.cast_zero, fun y w hy => ?_⟩
    obtain rfl : y = 0 := hy
    change (if w.length = 0 then r ^ 0 else 0) = _
    simp
  union := exUnions_union K r
  boundary := (blockBoundaryT_iff _ _ _).1 (noQ_comm _ _ (fun _ => rfl) fun _ => rfl)

/-- The conclusion in the example. -/
theorem exBlocks_iso (K : ℝ≥0) (r : ℝ) : ((exEnds r).hbarHam (exEnds_period r K) (fun _ _ _ => le_rfl) (exEnds_boundary r)).IsoOverCoeff ((exEnds r).hbarHam (exEnds_period r K) (fun _ _ _ => le_rfl) (exEnds_boundary r)) :=
  (exBlocks_isBlockData K r).isoOverCoeff _ _ _ _

/-- **`F ≠ 0`** for `r ≠ 0`: its coefficient at `p₀ t` is not `0`. -/
theorem exBlocks_F_ne (K : ℝ≥0) {r : ℝ} (hr : r ≠ 0) : (exConn K r).sum ≠ 0 := fun h => by
  classical
  have hw : IsFree evenForm [()] := fun _ h => h.elim
  let m : Mon Bool := ⟨0, Finsupp.single false 1, -1, 1⟩
  have h1 := (exConn K r).sum_withT m hw
  have h2 : (exConn K r).endCoef m () ≠ 0 := by
    unfold MarkedFam.endCoef
    rw [wordT_apply]
    have e : m = ⟨cnt ([] : List Bool), cnt [false], -1, 1⟩ := by simp [m]
    have hr : m.IsReduced evenOdd := fun o ho => ⟨Nat.zero_le _, by
      obtain rfl : o = true := ho
      simp [m]⟩
    exact ne_of_eq_of_ne (if_pos ⟨e, e ▸ hr⟩) (χ_ne_zero _)
  rw [h, finsum_eq_single _ () fun x hx => absurd rfl hx] at h1
  refine mul_ne_zero (div_ne_zero (Rat.cast_ne_zero.2 (χ_ne_zero _)) (fac_ne_zero ℝ _)) (mul_ne_zero ?_ (Rat.cast_ne_zero.2 h2)) h1.symm
  change (if [()].length = 1 then r else 0) ≠ 0
  simpa using hr

end SFT.Weyl
