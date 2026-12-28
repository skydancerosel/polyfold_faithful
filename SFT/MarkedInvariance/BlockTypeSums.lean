import SFT.MarkedInvariance.BlockJoinCount
import SFT.MarkedInvariance.BlockFamily
import SFT.Invariance.BlockCount
import SFT.Marked.SplitWords

/-!
# The joins of a type as the joins with an invariant

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.4.

The identity `BlockBoundaryT` is a sum over the pairs of classes without marked points on the curve and with only the three marked points of the sphere `c` on the block, for each type `m` of the free ends. The boundary of the spaces of solutions gives a sum over the pairs of all classes, for each invariant `i` of the joined buildings. This file compares the two sums.

* `typeInv m r`: the invariant of the joined buildings of the type `m` with `r` marked points. `joinInv_iff`: the type of a join is `m` if and only if its invariant is `typeInv m r`.
* `joinWeight`: the sum of the weights of the matchings which give the invariant `i`, the empty matching included. By `joinInv_iff` these are the matchings which give the type `m` of the free ends.
* `MarkedFam.finite_joins`: for each type and each splitting of a word finitely many pairs contribute.
* **`finsum_floorSum_eq`**: the sum of the family over all pairs is the sum over the pairs of classes with all marked points, and over the sets of the marked points on the lower floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff NNReal
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

/-! ## 1. Finitely many pairs -/

namespace Weyl.MarkedFam

variable {O τ X Y : Type*} {V : Vars O} {K : ℝ≥0} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {a b : ZMod 2}

/-- On the members with bounded periods, area and exponent, and with a fixed word, the exponent is bounded from below. -/
theorem exists_nu_lower (F : MarkedFam V K odd 𝕜 a X) (w : List τ) (C : ℝ) :
    ∃ B : ℝ, ∀ x, F.c x w ≠ 0 → ((F.P x).map V.T).sum ≤ C → F.A x ≤ C → -B ≤ ((2 * F.h x + (F.N x).length + (F.P x).length : ℤ) : ℝ) := by
  have h1 := F.finite (max (C + w.length) w.length)
  obtain ⟨B, hB⟩ := (h1.image fun x => -((2 * F.h x + (F.N x).length + (F.P x).length : ℤ) : ℝ)).bddAbove
  refine ⟨max B 0, fun x hx h2 h3 => ?_⟩
  by_contra h4
  have h5 := not_le.1 h4
  have h6 := le_max_right B 0
  have h7 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have h8 := hB ⟨x, ⟨w, hx, le_max_of_le_left (by linarith), le_max_of_le_left (by linarith), le_max_of_le_right (by push_cast at h5 ⊢; linarith)⟩, rfl⟩
  have h9 := le_max_left B 0
  simp only at h8
  linarith

/-- **For each type of the free ends and each splitting only finitely many pairs contribute.** -/
theorem finite_joins (F : MarkedFam V K odd 𝕜 a X) (G : MarkedFam V K odd 𝕜 b Y) (m : Mon O) (w' w'' : List τ) :
    {x : X × Y | F.c x.1 w' ≠ 0 ∧ G.c x.2 w'' ≠ 0 ∧ ∃ M, F.joinMon G x.1 x.2 M = m}.Finite := by
  obtain ⟨p, hp⟩ := F.period
  obtain ⟨q, hq⟩ := G.period
  set C : ℝ := max (V.act m.p) (|m.A| + |p| + |q|) with hC
  set C' : ℝ := max (V.act m.p + (C + K * C + |q|)) C with hC'
  obtain ⟨B, hB⟩ := F.exists_nu_lower w' C'
  obtain ⟨B', hB'⟩ := G.exists_nu_lower w'' C
  set D : ℝ := ((2 * m.h : ℤ) : ℝ) + (∑ o ∈ m.q.support, m.q o + ∑ o ∈ m.p.support, m.p o : ℕ) with hD
  have hK : (0 : ℝ) ≤ K := K.2
  refine ((F.finite (max (C' + w'.length) (D + B' + w'.length))).prod (G.finite (max (C + w''.length) (D + B + w''.length)))).subset ?_
  rintro ⟨x, y⟩ ⟨h1, h2, M, hM⟩
  obtain ⟨a1, a2⟩ := hp x _ h1
  obtain ⟨b1, b2⟩ := hq y _ h2
  have e1 : ((G.P y).map V.T).sum + (M.restP.map V.T).sum = V.act m.p := by
    rw [← hM]; simp only [joinMon]; rw [act_cnt, List.map_append, List.sum_append]
  have e3 : F.A x + G.A y = m.A := by rw [← hM]; rfl
  have e5 := Pieces.sumT_split (V := V) M
  have e6 := sumT_nonneg (V := V) M.restP
  have e7 := sumT_nonneg (V := V) (G.P y)
  have p1 := le_abs_self p
  have q1 := le_abs_self q
  have p0 := abs_nonneg p
  have q0 := abs_nonneg q
  have m1 := le_abs_self m.A
  have c1 := le_max_left (V.act m.p) (|m.A| + |p| + |q|)
  have c2 := le_max_right (V.act m.p) (|m.A| + |p| + |q|)
  rw [← hC] at c1 c2
  have d1 := le_max_left (V.act m.p + (C + K * C + |q|)) C
  have d2 := le_max_right (V.act m.p + (C + K * C + |q|)) C
  rw [← hC'] at d1 d2
  have y1 : ((G.P y).map V.T).sum ≤ C := by linarith
  have y2 : G.A y ≤ C := by linarith
  have y3 : K * G.A y ≤ K * C := mul_le_mul_of_nonneg_left y2 hK
  have x1 : ((F.P x).map V.T).sum ≤ C' := by linarith
  have x2 : F.A x ≤ C' := by linarith
  have n1 := hB x h1 x1 x2
  have n2 := hB' y h2 y1 y2
  have l1 : ∀ l : List O, l.length = ∑ o ∈ (cnt l).support, cnt l o := fun l => by
    induction l with
    | nil => rfl
    | cons o l ih =>
      classical
      have h3 : ∀ f : O →₀ ℕ, ∑ o ∈ f.support, f o = f.sum fun _ n => n := fun f => rfl
      rw [cnt_cons, h3, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, ← h3, ← ih, List.length_cons, add_comm]
  have l2 : ((2 * F.h x + (F.N x).length + (F.P x).length : ℤ) : ℝ) + ((2 * G.h y + (G.N y).length + (G.P y).length : ℤ) : ℝ) = D := by
    have h3 := l1 (M.restN ++ F.N x)
    have h4 := l1 (G.P y ++ M.restP)
    have h5 := M.length_restN
    have h6 := M.length_restP
    have h7 : F.h x + G.h y + M.dom.card = m.h := by rw [← hM]; rfl
    have h8 : m.q = cnt (M.restN ++ F.N x) := by rw [← hM]; rfl
    have h9 : m.p = cnt (G.P y ++ M.restP) := by rw [← hM]; rfl
    rw [hD, h8, h9, ← h3, ← h4, ← h7, List.length_append, List.length_append]
    have h10 : ((M.restN.length : ℝ) + M.dom.card) = (G.N y).length := by exact_mod_cast h5
    have h11 : ((M.restP.length : ℝ) + M.dom.card) = (F.P x).length := by exact_mod_cast h6
    push_cast
    linarith
  refine ⟨⟨w', h1, le_max_of_le_left (by linarith), ?_, le_max_of_le_right ?_⟩, ⟨w'', h2, le_max_of_le_left (by linarith), ?_, le_max_of_le_right ?_⟩⟩
  · have : (0 : ℝ) ≤ w'.length := Nat.cast_nonneg _
    exact le_max_of_le_left (by linarith)
  · push_cast at n1 n2 l2 ⊢; linarith
  · have : (0 : ℝ) ≤ w''.length := Nat.cast_nonneg _
    exact le_max_of_le_left (by linarith)
  · push_cast at n1 n2 l2 ⊢; linarith

end Weyl.MarkedFam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 2. The invariant of a type -/

/-- **The invariant of the joined buildings of the type `m`** with `r` marked points. -/
def typeInv (m : Weyl.Mon (Good H)) (r : ℕ) : Invariants H :=
  ((m.A, 2 - 2 * m.h - Multiset.card (Finsupp.toMultiset m.q) - Multiset.card (Finsupp.toMultiset m.p), r), (Finsupp.toMultiset m.q).map (fun g => some g.1), (Finsupp.toMultiset m.p).map fun g => some g.1)

variable [T2Space Q] [CompactSpace Q] {hN : H.IsNondegenerate} {par : orbits H → ZMod 2} {τ : Type*} {odd : τ → Prop}

/-- The type and the invariant of a join determine each other. The numbers `c`, `c'` are `0` for a curve and `2` for a block, whose sphere is not counted in the exponent of `ħ`. -/
theorem joinInv_iff (I : ClassIntegrals hN par odd ℝ) {x y : BClass H} {r s : ℕ} (M : Weyl.PMatch (I.LP x) (I.LN y)) (m : Weyl.Mon (Good H)) {hx hy c c' : ℤ}
    (e1 : 2 * hx + (I.LN x).length + (I.LP x).length = c - x.inv.1.2.1) (e2 : 2 * hy + (I.LN y).length + (I.LP y).length = c' - y.inv.1.2.1) (hc : c + c' = 2) :
    I.joinInv (x.withMarks r) (y.withMarks s) M = typeInv m (r + s) ↔ (⟨Weyl.cnt (M.restN ++ I.LN x), Weyl.cnt (I.LP y ++ M.restP), hx + hy + M.dom.card, x.2 + y.2⟩ : Weyl.Mon (Good H)) = m := by
  have h5 := M.length_restN
  have h6 := M.length_restP
  have hcard : ∀ {l : List (Good H)} {f : Good H →₀ ℕ}, ((l.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = (Finsupp.toMultiset f).map (fun g => some g.1) → Multiset.card (Finsupp.toMultiset f) = l.length := fun {l f} h => by
    have := congrArg Multiset.card h
    rw [Multiset.card_map, Multiset.coe_card, List.length_map] at this
    exact this.symm
  constructor
  · intro h
    have h2 : ((((M.restN ++ I.LN x).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H))) = _ := congrArg (fun t : Invariants H => t.2.1) h
    have h3 : ((((I.LP y ++ M.restP).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H))) = _ := congrArg (fun t : Invariants H => t.2.2) h
    have h4 : x.inv.1.2.1 + y.inv.1.2.1 = 2 - 2 * m.h - Multiset.card (Finsupp.toMultiset m.q) - Multiset.card (Finsupp.toMultiset m.p) := congrArg (fun t : Invariants H => t.1.2.1) h
    refine Weyl.Mon.ext (Building.RigidCount.coe_eq_toMultiset.1 h2) (Building.RigidCount.coe_eq_toMultiset.1 h3) ?_ (congrArg (fun t : Invariants H => t.1.1) h)
    rw [hcard h2, hcard h3, List.length_append, List.length_append] at h4
    change hx + hy + (M.dom.card : ℤ) = m.h
    push_cast at h4
    omega
  · rintro rfl
    have h2 := (Building.RigidCount.coe_eq_toMultiset (l := M.restN ++ I.LN x)).2 rfl
    have h3 := (Building.RigidCount.coe_eq_toMultiset (l := I.LP y ++ M.restP)).2 rfl
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext h2 h3)
    change x.inv.1.2.1 + y.inv.1.2.1 = 2 - 2 * (hx + hy + (M.dom.card : ℤ)) - Multiset.card (Finsupp.toMultiset (Weyl.cnt (M.restN ++ I.LN x))) - Multiset.card (Finsupp.toMultiset (Weyl.cnt (I.LP y ++ M.restP)))
    rw [hcard h2, hcard h3, List.length_append, List.length_append]
    push_cast
    omega

open Classical in
/-- **The sum of the weights of the matchings with the invariant `i`**, the empty matching included. -/
def joinWeight (I : ClassIntegrals hN par odd ℝ) (i : Invariants H) (a a' : BClass H) : ℚ := ∑ M : Weyl.PMatch (I.LP a) (I.LN a') with I.joinInv a a' M = i, I.faceWeight a a' M

/-! ## 3. The sum over the classes with all marked points -/

/-- The classes with `r₀` marked points and those with `r` marked points correspond to each other. -/
theorem finsum_withMarks {r₀ s₀ r s : ℕ} {T K : BClass H × BClass H → ℝ} (hT : ∀ x, T x ≠ 0 → x.1.1.2.1 = r₀ ∧ x.2.1.2.1 = s₀) (hK : ∀ p, K p ≠ 0 → p.1.1.2.1 = r ∧ p.2.1.2.1 = s)
    (hTK : ∀ x : BClass H × BClass H, x.1.1.2.1 = r₀ → x.2.1.2.1 = s₀ → T x = K (x.1.withMarks r, x.2.withMarks s)) : (∑ᶠ x, T x = ∑ᶠ p, K p) ∧ ((support T).Finite → (support K).Finite) := by
  let φ : BClass H × BClass H → BClass H × BClass H := fun x => (x.1.withMarks r, x.2.withMarks s)
  let A : Set (BClass H × BClass H) := {x | x.1.1.2.1 = r₀ ∧ x.2.1.2.1 = s₀}
  let B : Set (BClass H × BClass H) := {p | p.1.1.2.1 = r ∧ p.2.1.2.1 = s}
  have hbij : BijOn φ A B := by
    refine ⟨fun x _ => ⟨rfl, rfl⟩, fun x hx y hy hxy => ?_, fun p hp => ⟨(p.1.withMarks r₀, p.2.withMarks s₀), ⟨rfl, rfl⟩, ?_⟩⟩
    · have h1 : ∀ {a b : BClass H} {r r₀ : ℕ}, a.1.2.1 = r₀ → b.1.2.1 = r₀ → a.withMarks r = b.withMarks r → a = b := fun {a b r r₀} ha hb h => by
        have h2 := congrArg (fun c : BClass H => c.withMarks r₀) h
        change a.withMarks r₀ = b.withMarks r₀ at h2
        rw [← BClass.withMarks_self a, ← BClass.withMarks_self b, ha, hb, h2]
      exact Prod.ext (h1 hx.1 hy.1 (congrArg Prod.fst hxy)) (h1 hx.2 hy.2 (congrArg Prod.snd hxy))
    · change (p.1.withMarks r, p.2.withMarks s) = p
      rw [← hp.1, ← hp.2]; rfl
  refine ⟨?_, fun hf => (hf.image φ).subset fun p hp => ?_⟩
  · have h1 : ∑ᶠ x ∈ A, T x = ∑ᶠ x, T x := by rw [finsum_mem_def, indicator_eq_self.2 (show support T ⊆ A from fun x hx => hT x hx)]
    have h2 : ∑ᶠ p ∈ B, K p = ∑ᶠ p, K p := by rw [finsum_mem_def, indicator_eq_self.2 (show support K ⊆ B from fun p hp => hK p hp)]
    rw [← h1, ← h2]
    exact finsum_mem_eq_of_bijOn φ hbij fun x hx => hTK x hx.1 hx.2
  · obtain ⟨x, hx, rfl⟩ := hbij.surjOn (hK p hp)
    exact ⟨x, by rw [mem_support, hTK x hx.1 hx.2]; exact hp, rfl⟩

variable {V : Weyl.Vars (Good H)} {K : ℝ≥0} {a b : ZMod 2} {d : τ → ℕ}

/-- **The sum of `BlockBoundaryT` over the pairs of classes with all marked points.** The families `F`, `G` have the coefficients `C`, `D` with `r₀`, `s₀` marked points which are not counted in the word; `W` is the weight for the joins of the type `m`. -/
theorem finsum_floorSum_eq (hd : ∀ i, Weyl.formPar odd i = d i) (F : Weyl.MarkedFam V K odd ℝ a (BClass H)) (G : Weyl.MarkedFam V K odd ℝ b (BClass H)) (m : Weyl.Mon (Good H)) (w : List τ) {r₀ s₀ : ℕ} {C D : BClass H → List τ → ℝ}
    (hF : ∀ x u, F.c x u ≠ 0 → x.1.2.1 = r₀) (hF' : ∀ x u, x.1.2.1 = r₀ → F.c x u = C (x.withMarks (u.length + r₀)) u) (hC : ∀ x u, C x u ≠ 0 → x.1.2.1 = u.length + r₀)
    (hG : ∀ x u, G.c x u ≠ 0 → x.1.2.1 = s₀) (hG' : ∀ x u, x.1.2.1 = s₀ → G.c x u = D (x.withMarks (u.length + s₀)) u) (hD : ∀ x u, D x u ≠ 0 → x.1.2.1 = u.length + s₀) (W : BClass H → BClass H → ℚ)
    (hW : ∀ x y u u', u.length + u'.length = w.length → F.c x u ≠ 0 → G.c y u' ≠ 0 → F.joinSum G m (x, y) = W (x.withMarks (u.length + r₀)) (y.withMarks (u'.length + s₀))) :
    ∑ᶠ x : BClass H × BClass H, F.floorSum G w x * (F.joinSum G m x : ℝ) =
      ∑ᶠ p : BClass H × BClass H, ∑ S : Finset (Fin w.length), (Weyl.χ ((shuffleExp d w (Weyl.placeColour S) : ZMod 2) + a * (b + Weyl.wpar (Weyl.formPar odd) (Weyl.restrictWord w Sᶜ))) : ℝ) * (W p.1 p.2 : ℝ) * (C p.1 (Weyl.restrictWord w S) * D p.2 (Weyl.restrictWord w Sᶜ)) := by
  classical
  let sgn : Finset (Fin w.length) → ℝ := fun S => (Weyl.χ ((shuffleExp d w (Weyl.placeColour S) : ZMod 2) + a * (b + Weyl.wpar (Weyl.formPar odd) (Weyl.restrictWord w Sᶜ))) : ℝ)
  let T : Finset (Fin w.length) → BClass H × BClass H → ℝ := fun S x => sgn S * F.c x.1 (Weyl.restrictWord w S) * G.c x.2 (Weyl.restrictWord w Sᶜ) * (F.joinSum G m x : ℝ)
  let U : Finset (Fin w.length) → BClass H × BClass H → ℝ := fun S p => sgn S * (W p.1 p.2 : ℝ) * (C p.1 (Weyl.restrictWord w S) * D p.2 (Weyl.restrictWord w Sᶜ))
  have hT : ∀ x, F.floorSum G w x * (F.joinSum G m x : ℝ) = ∑ S, T S x := fun x => by
    rw [Weyl.MarkedFam.floorSum, Weyl.sum_splits_finset hd w fun u u' ε => (Weyl.χ (ε + a * (b + Weyl.wpar (Weyl.formPar odd) u')) : ℝ) * F.c x.1 u * G.c x.2 u', Finset.sum_mul]
  have hlen : ∀ S : Finset (Fin w.length), (Weyl.restrictWord w S).length + (Weyl.restrictWord w Sᶜ).length = w.length := fun S => by
    rw [Weyl.length_restrictWord, Weyl.length_restrictWord, Finset.card_add_card_compl, Fintype.card_fin]
  have hTf : ∀ S, (support (T S)).Finite := fun S => (F.finite_joins G m (Weyl.restrictWord w S) (Weyl.restrictWord w Sᶜ)).subset fun x hx => by
    have h1 := left_ne_zero_of_mul hx
    obtain ⟨M, hM, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hx))
    exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h1), right_ne_zero_of_mul h1, M, (Finset.mem_filter.1 hM).2⟩
  have key := fun S => finsum_withMarks (T := T S) (K := U S) (r₀ := r₀) (s₀ := s₀) (r := (Weyl.restrictWord w S).length + r₀) (s := (Weyl.restrictWord w Sᶜ).length + s₀)
    (fun x hx => ⟨hF _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))), hG _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hx))⟩)
    (fun p hp => ⟨hC _ _ (left_ne_zero_of_mul (right_ne_zero_of_mul hp)), hD _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul hp))⟩) fun x h1 h2 => by
      change sgn S * F.c x.1 _ * G.c x.2 _ * _ = sgn S * _ * (_ * _)
      rw [← hF' _ _ h1, ← hG' _ _ h2]
      by_cases hv : F.c x.1 (Weyl.restrictWord w S) = 0
      · rw [hv]; ring
      by_cases hu : G.c x.2 (Weyl.restrictWord w Sᶜ) = 0
      · rw [hu]; ring
      rw [← hW x.1 x.2 _ _ (hlen S) hv hu]; ring
  rw [finsum_congr hT, finsum_sum_comm _ _ fun S _ => hTf S, Finset.sum_congr rfl fun S _ => (key S).1, ← finsum_sum_comm _ _ fun S _ => (key S).2 (hTf S)]

end SFT
