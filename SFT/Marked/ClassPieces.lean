import SFT.Marked.SplitWords
import SFT.Algebra.MarkedPieces
import SFT.Hamiltonian.Hamiltonian
import SFT.Lift.AdmissiblePart

/-!
# The Hamiltonian with closed forms from the integrals over the classes

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2. The coefficients of `H(t)` are the integrals of the forms at the marked points over the spaces of the
connected curves of a class `a` (genus, number of the marked points, orbits at the ends, area). A class with `r` marked points has one integral `c(a, w)` for each word `w` of length `r`.

* `goodList`: a list of the good orbits of a multiset.
* **`ClassIntegrals`**: the integrals `c(a, w)`, for chosen lists of the ends; `ClassIntegrals.toPieces`: the data of `H(t)`; its index is a class without marked points.
* `ClassIntegrals.joinCls`: the class of the buildings which are joined from curves of the classes `a` (below) and `a'` (above) along a matching.
* **`ClassIntegrals.FaceIdentity`**: for each connected class `b` whose ends are good, without a repeated odd orbit, and each word `w` the sum of
  `(-1)^{ind u} ε(S) sign(M) ∏ κ · c(a, w|_S) c(a', w|_{Sᶜ})` over the pairs `(a, a')`, the sets `S` of the marked points on the lower floor and the matchings `M ≠ ∅` with the joined class `b` is zero.
* **`ClassIntegrals.boundary_toPieces`**: this gives the boundary identity of `MarkedPieces`; **`ClassIntegrals.H_mul_H`**: `H(t) H(t) = 0`.
* `ClassIntegrals.single`, `ClassIntegrals.single_faceIdentity`: an example with one class.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- For each type of the free ends and each splitting only finitely many pairs of classes contribute. -/
theorem Weyl.MarkedPieces.finite_pairs {O τ X : Type*} {V : Weyl.Vars O} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (S : Weyl.MarkedPieces V odd 𝕜 X) (m : Weyl.Mon O) (w' w'' : List τ) :
    {vu : X × X | S.c vu.1 w' ≠ 0 ∧ S.c vu.2 w'' ≠ 0 ∧ ∃ M, S.joinMon vu.1 vu.2 M = m}.Finite := by
  obtain ⟨b, hb⟩ := S.bdd
  have hu := S.finite_words w'' (V.act m.p + (m.h + 2 - b) + (m.A - b))
  refine (hu.biUnion fun u _ => (S.finite_words w' (V.act m.p + ((S.N u).map V.T).sum + (m.h + 2 - S.g u) + (m.A - S.A u))).prod (Set.finite_singleton u)).subset ?_
  rintro ⟨v, u⟩ ⟨h1, h2, M, rfl⟩
  obtain ⟨b1, b2⟩ := hb v _ h1
  have e1 : V.act (S.joinMon v u M).p = ((S.P u).map V.T).sum + (M.restP.map V.T).sum := by
    simp only [Weyl.MarkedPieces.joinMon]; rw [Weyl.act_cnt, List.map_append, List.sum_append]
  have e2 : ((S.joinMon v u M).h : ℝ) = S.g v + S.g u + M.dom.card - 2 := by simp only [Weyl.MarkedPieces.joinMon]; push_cast; ring
  have e3 : (S.joinMon v u M).A = S.A v + S.A u := rfl
  have e4 : (0 : ℝ) ≤ M.dom.card := Nat.cast_nonneg _
  have e5 := Weyl.Pieces.sumT_split (V := V) M
  have e6 := Weyl.sumT_nonneg (V := V) M.restP
  have e7 := Weyl.sumT_nonneg (V := V) (S.P u)
  refine Set.mem_biUnion (x := u) ⟨h2, ?_⟩ ⟨⟨h1, ?_⟩, rfl⟩
  · rw [e1, e2, e3]; linarith
  · simp only; rw [e1, e2, e3]; linarith

theorem sum_filter_congr {ι R : Type*} [Fintype ι] [AddCommMonoid R] {p q : ι → Prop} {_ : DecidablePred p} {_ : DecidablePred q} {f g : ι → R} (h : ∀ i, p i ↔ q i) (h' : ∀ i, q i → f i = g i) :
    ∑ i with p i, f i = ∑ i with q i, g i :=
  Finset.sum_congr (Finset.ext fun i => by simp [h i]) fun i hi => h' i (by simpa using hi)

theorem of_mem_filter_univ {ι : Type*} [Fintype ι] {p : ι → Prop} {_ : DecidablePred p} {i : ι} (h : i ∈ Finset.univ.filter p) : p i := (Finset.mem_filter.1 h).2

/-! ## 1. Lists of ends -/

/-- A list of the good orbits of a multiset. -/
def goodList (s : Multiset (OrbitsStar H)) : List (Good H) := s.toList.filterMap toGood

theorem coe_goodList {s : Multiset (OrbitsStar H)} (h : AllGood s) : (((goodList s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s := by
  have key : ∀ l : List (OrbitsStar H), (∀ o ∈ l, ∃ g : Good H, o = some g.1) → (l.filterMap toGood).map (fun g => (some g.1 : OrbitsStar H)) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons o l ih =>
      intro h
      obtain ⟨g, hg⟩ := h o List.mem_cons_self
      rw [List.filterMap_cons_some (toGood_eq_some.2 hg), List.map_cons, ih fun o ho => h o (List.mem_cons_of_mem _ ho), hg]
  rw [goodList, key _ fun o ho => h o (Multiset.mem_toList.1 ho), Multiset.coe_toList]

/-- The class with another number of marked points. -/
def BClass.withMarks (a : BClass H) (r : ℕ) : BClass H := ((a.1.1, r, a.1.2.2), a.2)

theorem BClass.withMarks_self (a : BClass H) : a.withMarks a.1.2.1 = a := rfl

variable [T2Space Q] [CompactSpace Q] {τ : Type*}

/-! ## 2. The integrals -/

/-- **The integrals of closed forms over the classes of curves.** `L s` is the chosen order of the orbits of the ends of one sign. -/
structure ClassIntegrals (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) (odd : τ → Prop) (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] where
  /-- the order of the ends -/
  L : Multiset (OrbitsStar H) → List (Good H)
  coe_L : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s
  /-- the integral over the class for a word of forms -/
  c : BClass H → List τ → 𝕜
  /-- the curves are connected, each marked point has one form, and the ends are good -/
  supp : ∀ a w, c a w ≠ 0 → a.IsConn ∧ a.1.2.1 = w.length ∧ AllGood a.1.2.2.1 ∧ AllGood a.1.2.2.2
  /-- genus and area are not negative -/
  nonneg : ∀ a w, c a w ≠ 0 → 0 ≤ a.1.1.sum ∧ 0 ≤ a.2
  /-- the forms commute in the graded sense -/
  swap : ∀ a l i j l', c a (l ++ i :: j :: l') = (Weyl.χ (Weyl.formPar odd i * Weyl.formPar odd j) : 𝕜) * c a (l ++ j :: i :: l')
  /-- the degree of the form is the dimension -/
  parity : ∀ a w, c a w ≠ 0 → Weyl.parity (vars hN par) (L a.1.2.2.2) + Weyl.parity (vars hN par) (L a.1.2.2.1) = 1 + Weyl.wpar (Weyl.formPar odd) w
  /-- finitely many classes below a bound -/
  finite : ∀ C : ℝ, {a : BClass H | (∃ w, c a w ≠ 0) ∧ totalPeriod a.1.2.2.2 + (a.1.2.1 : ℝ) + (a.1.1.sum : ℝ) + a.2 ≤ C}.Finite

namespace ClassIntegrals

variable {hN : H.IsNondegenerate} {par : orbits H → ZMod 2} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (I : ClassIntegrals hN par odd 𝕜)

/-- The negative ends of a class. -/
abbrev LN (a : BClass H) : List (Good H) := I.L a.1.2.2.1

/-- The positive ends of a class. -/
abbrev LP (a : BClass H) : List (Good H) := I.L a.1.2.2.2

theorem sumT_L {s : Multiset (OrbitsStar H)} (h : AllGood s) : ((I.L s).map (vars hN par).T).sum = totalPeriod s := by
  conv_rhs => rw [← I.coe_L s h]
  rw [totalPeriod, Multiset.map_coe, Multiset.sum_coe, List.map_map]; rfl

/-- **The data of `H(t)`.** The index is a class `x` without marked points; `c(x, w)` is the integral over the class with `|w|` marked points. -/
def toPieces : Weyl.MarkedPieces (vars hN par) odd 𝕜 (BClass H) where
  N := I.LN
  P := I.LP
  g x := x.1.1.sum
  A x := x.2
  c x w := if x.1.2.1 = 0 then I.c (x.withMarks w.length) w else 0
  swap x l i j l' := by
    split_ifs
    · have h : (l ++ i :: j :: l').length = (l ++ j :: i :: l').length := by simp
      rw [h, I.swap]
    · rw [mul_zero]
  par x w h := by
    obtain ⟨-, h⟩ := ite_ne_right_iff.1 h
    exact I.parity (x.withMarks w.length) w h
  bdd := ⟨0, fun x w h => by
    obtain ⟨-, h⟩ := ite_ne_right_iff.1 h
    exact ⟨by exact_mod_cast (I.nonneg _ _ h).1, (I.nonneg _ _ h).2⟩⟩
  finite C := by
    refine ((I.finite C).image fun a => a.withMarks 0).subset fun x hx => ?_
    obtain ⟨w, h1, h2⟩ := hx
    obtain ⟨h0, h1⟩ := ite_ne_right_iff.1 h1
    refine ⟨x.withMarks w.length, ⟨⟨w, h1⟩, ?_⟩, ?_⟩
    · have h3 : ((I.LP x).map (vars hN par).T).sum = totalPeriod x.1.2.2.2 := I.sumT_L (I.supp _ _ h1).2.2.2
      rw [h3] at h2; exact h2
    · change x.withMarks 0 = x
      rw [← h0, BClass.withMarks_self]

/-! ## 3. The identity of the faces -/

/-- **The class of the joined buildings**, for a matching `M` of the positions of the positive ends of `a` and the negative ends of `a'`. -/
def joinCls (a a' : BClass H) (M : Weyl.PMatch (I.LP a) (I.LN a')) : BClass H :=
  (({a.1.1.sum + a'.1.1.sum + M.dom.card - 1}, a.1.2.1 + a'.1.2.1, ((M.restN ++ I.LN a).map fun g => some g.1 : List (OrbitsStar H)), ((I.LP a' ++ M.restP).map fun g => some g.1 : List (OrbitsStar H))), a.2 + a'.2)

/-- The sign of the word `q^N p^P` of the free ends: its coefficient at the ordered monomial, `± 1`, and `0` if an odd orbit occurs twice in `N` or in `P`. -/
def endSign (V : Weyl.Vars (Good H)) (N P : List (Good H)) : ℚ := (Weyl.word V N P).1 ⟨Weyl.cnt N, Weyl.cnt P, 0, 0⟩

/-- **The sign for two numberings of the same ends** changes by the sign of the permutation. -/
theorem endSign_perm {L : Type*} (V : Weyl.Vars (Good H)) (ℓ : L → Good H) {N N' P P' : List L} (h : N.Perm N') (h' : P.Perm P') (hn : (P ++ N).Nodup) :
    endSign V (N.map ℓ) (P.map ℓ) = Weyl.koszul (fun x => V.odd (ℓ x)) (P ++ N) (P' ++ N') * endSign V (N'.map ℓ) (P'.map ℓ) := by
  rw [endSign, Weyl.word_perm h h' hn, Weyl.cnt_perm (h.map ℓ), Weyl.cnt_perm (h'.map ℓ)]; rfl

theorem endSign_ne_zero {V : Weyl.Vars (Good H)} {N P : List (Good H)} : endSign V N P ≠ 0 ↔ (⟨Weyl.cnt N, Weyl.cnt P, 0, 0⟩ : Weyl.Mon (Good H)).IsReduced V := by
  classical
  rw [endSign, ← Weyl.wordT_zero, Weyl.wordT_apply]
  constructor
  · intro h; by_contra h1; exact h (if_neg fun h2 => h1 h2.2)
  · intro h; rw [if_pos ⟨rfl, h⟩]; exact Weyl.χ_ne_zero _

/-- The sign and the angles at a matching: the sign `sign(M)` of the ends, `∏ κ` for the angles, and the sign of the word of the free ends. -/
def faceWeight (a a' : BClass H) (M : Weyl.PMatch (I.LP a) (I.LN a')) : ℚ :=
  M.ksign (I.LN a) (I.LP a') (vars hN par) * (∏ i : M.dom, ((vars hN par).κ ((I.LP a).get i.1) : ℚ)) * endSign (vars hN par) (M.restN ++ I.LN a) (I.LP a' ++ M.restP)

open Classical in
/-- **The identity of the faces.** `S` is the set of the marked points on the lower floor; `(-1)^{ind u}`, `ind u = 1 + deg (w|_{Sᶜ})`; the exponent `shuffleExp` is that of the sign which brings `w` into the order `w|_{Sᶜ} w|_S`. -/
def FaceIdentity (d : τ → ℕ) : Prop :=
  ∀ b : BClass H, b.IsConn → GoodEnds par b.1.2.2.1 → GoodEnds par b.1.2.2.2 → ∀ w : List τ, b.1.2.1 = w.length → Weyl.MarkedPieces.IsFree odd w →
    ∑ᶠ p : BClass H × BClass H, ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch (I.LP p.1) (I.LN p.2) with M.dom.Nonempty ∧ I.joinCls p.1 p.2 M = b,
      (-1 : 𝕜) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : 𝕜) ^ shuffleExp d w (Weyl.placeColour S) * (I.faceWeight p.1 p.2 M : 𝕜) *
        (I.c p.1 (Weyl.restrictWord w S) * I.c p.2 (Weyl.restrictWord w Sᶜ)) = 0

/-! ## 4. The boundary identity -/

theorem joinCls_iff (m : Weyl.Mon (Good H)) (r s : ℕ) (x y : BClass H) (M : Weyl.PMatch (I.LP x) (I.LN y)) :
    I.joinCls (x.withMarks r) (y.withMarks s) M = (Building.RigidCount.clsOf m).withMarks (r + s) ↔ I.toPieces.joinMon x y M = m := by
  constructor
  · intro h
    have h1 : ({x.1.1.sum + y.1.1.sum + M.dom.card - 1} : Multiset ℤ) = {m.h + 1} := congrArg (fun a : BClass H => a.1.1) h
    have h2 := Building.RigidCount.coe_eq_toMultiset.1 (congrArg (fun a : BClass H => a.1.2.2.1) h)
    have h3 := Building.RigidCount.coe_eq_toMultiset.1 (congrArg (fun a : BClass H => a.1.2.2.2) h)
    refine Weyl.Mon.ext h2 h3 ?_ (congrArg (fun a : BClass H => a.2) h)
    have h4 := Multiset.singleton_inj.1 h1
    change x.1.1.sum + y.1.1.sum + (M.dom.card : ℤ) - 2 = m.h
    omega
  · rintro rfl
    refine Prod.ext (Prod.ext ?_ (Prod.ext rfl (Prod.ext (Building.RigidCount.coe_eq_toMultiset.2 rfl) (Building.RigidCount.coe_eq_toMultiset.2 rfl)))) rfl
    refine Multiset.singleton_inj.2 ?_
    change x.1.1.sum + y.1.1.sum + (M.dom.card : ℤ) - 1 = x.1.1.sum + y.1.1.sum + (M.dom.card : ℤ) - 2 + 1
    omega

theorem matchWeight_eq {m : Weyl.Mon (Good H)} {x y : BClass H} {M : Weyl.PMatch (I.LP x) (I.LN y)} (h : I.toPieces.joinMon x y M = m) : I.toPieces.matchWeight m x y M = I.faceWeight x y M := by
  subst h; rfl

theorem goodEnds_of {f : Good H →₀ ℕ} (h : ∀ g : Good H, (vars hN par).odd g → f g ≤ 1) : GoodEnds par ((Finsupp.toMultiset f).map fun g => (some g.1 : OrbitsStar H)) := by
  classical
  refine ⟨fun o ho => by obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 ho; exact ⟨g, rfl⟩, fun P hP => ?_⟩
  by_cases hb : IsBad H P.1
  · rw [Multiset.count_eq_zero_of_notMem fun hm => ?_]
    · exact zero_le_one
    · obtain ⟨g, -, hg⟩ := Multiset.mem_map.1 hm
      exact g.2 (Option.some.inj hg ▸ hb)
  · have h1 := Multiset.count_map_eq_count' (fun g : Good H => (some g.1 : OrbitsStar H)) (Finsupp.toMultiset f) (fun g g' h => Subtype.ext (Option.some.inj h)) ⟨P, hb⟩
    exact (le_of_eq (h1.trans (Finsupp.count_toMultiset _ _))).trans (h ⟨P, hb⟩ hP)

/-- **The identity of the faces gives the boundary identity.** `d i` is the degree of the form `Θ_i`. -/
theorem boundary_toPieces {d : τ → ℕ} (hd : ∀ i, Weyl.formPar odd i = d i) (h : I.FaceIdentity d) : I.toPieces.Boundary := by
  classical
  intro m w hw
  -- the free ends of the type are good
  by_cases hr : (⟨m.q, m.p, 0, 0⟩ : Weyl.Mon (Good H)).IsReduced (vars hN par)
  swap
  · refine finsum_eq_zero_of_forall_eq_zero fun vu => ?_
    have h0 : I.toPieces.faceSum m vu = 0 := Finset.sum_eq_zero fun M hM => by
      have h1 := (Finset.mem_filter.1 hM).2.2
      have h2 : endSign (vars hN par) (M.restN ++ I.LN vu.1) (I.LP vu.2 ++ M.restP) = 0 := by
        by_contra h3
        refine hr ?_
        rw [← h1]
        exact endSign_ne_zero.1 h3
      exact (I.matchWeight_eq h1).trans (mul_eq_zero_of_right _ h2)
    rw [h0, Rat.cast_zero, mul_zero]
  have hb := h ((Building.RigidCount.clsOf m).withMarks w.length) (Multiset.card_singleton _) (goodEnds_of (hN := hN) fun g hg => (hr g hg).1) (goodEnds_of (hN := hN) fun g hg => (hr g hg).2) w rfl hw
  -- the terms of one splitting
  let sgn : Finset (Fin w.length) → 𝕜 := fun S => (-1 : 𝕜) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : 𝕜) ^ shuffleExp d w (Weyl.placeColour S)
  let K : BClass H × BClass H → Finset (Fin w.length) → 𝕜 := fun p S => ∑ M : Weyl.PMatch (I.LP p.1) (I.LN p.2) with M.dom.Nonempty ∧ I.joinCls p.1 p.2 M = (Building.RigidCount.clsOf m).withMarks w.length,
    sgn S * (I.faceWeight p.1 p.2 M : 𝕜) * (I.c p.1 (Weyl.restrictWord w S) * I.c p.2 (Weyl.restrictWord w Sᶜ))
  let T : BClass H × BClass H → Finset (Fin w.length) → 𝕜 := fun vu S =>
    sgn S * I.toPieces.c vu.1 (Weyl.restrictWord w S) * I.toPieces.c vu.2 (Weyl.restrictWord w Sᶜ) * (I.toPieces.faceSum m vu : 𝕜)
  have hT : ∀ vu, I.toPieces.floorSum w vu * (I.toPieces.faceSum m vu : 𝕜) = ∑ S, T vu S := fun vu => by
    rw [Weyl.MarkedPieces.floorSum, Weyl.sum_splits_finset hd w fun a b ε => (Weyl.χ (ε + (1 + Weyl.wpar (Weyl.formPar odd) b)) : 𝕜) * I.toPieces.c vu.1 a * I.toPieces.c vu.2 b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h1 : (Weyl.χ ((shuffleExp d w (Weyl.placeColour S) : ZMod 2) + (1 + Weyl.wpar (Weyl.formPar odd) (Weyl.restrictWord w Sᶜ))) : 𝕜) = sgn S := by
      have h2 : (1 + (wordDeg d (Weyl.restrictWord w Sᶜ) : ZMod 2)) = ((1 + wordDeg d (Weyl.restrictWord w Sᶜ) : ℕ) : ZMod 2) := by push_cast; rfl
      rw [Weyl.wpar_eq_wordDeg hd, h2, Weyl.χ_add, Weyl.χ_natCast, Weyl.χ_natCast]
      push_cast
      exact mul_comm _ _
    simp only [T, ← h1]
  have hlen : ∀ S : Finset (Fin w.length), (Weyl.restrictWord w S).length + (Weyl.restrictWord w Sᶜ).length = w.length := fun S => by
    rw [Weyl.length_restrictWord, Weyl.length_restrictWord, Finset.card_add_card_compl, Fintype.card_fin]
  let φ : Finset (Fin w.length) → BClass H × BClass H → BClass H × BClass H := fun S x => (x.1.withMarks (Weyl.restrictWord w S).length, x.2.withMarks (Weyl.restrictWord w Sᶜ).length)
  let A : Set (BClass H × BClass H) := {x | x.1.1.2.1 = 0 ∧ x.2.1.2.1 = 0}
  let B : Finset (Fin w.length) → Set (BClass H × BClass H) := fun S => {p | p.1.1.2.1 = (Weyl.restrictWord w S).length ∧ p.2.1.2.1 = (Weyl.restrictWord w Sᶜ).length}
  have hTK : ∀ S, ∀ x ∈ A, T x S = K (φ S x) S := fun S x hx => by
    simp only [T, K, Weyl.MarkedPieces.faceSum, Rat.cast_sum, Finset.mul_sum]
    have h0 := fun M => I.joinCls_iff m (Weyl.restrictWord w S).length (Weyl.restrictWord w Sᶜ).length x.1 x.2 M
    simp only [hlen] at h0
    refine sum_filter_congr (fun M => and_congr_right fun _ => (h0 M).symm) fun M hM => ?_
    · have h1 := (h0 M).1 hM.2
      refine (congrArg (fun q : ℚ => sgn S * I.toPieces.c x.1 (Weyl.restrictWord w S) * I.toPieces.c x.2 (Weyl.restrictWord w Sᶜ) * (q : 𝕜)) (I.matchWeight_eq h1)).trans ?_
      change sgn S * (if x.1.1.2.1 = 0 then _ else 0) * (if x.2.1.2.1 = 0 then _ else 0) * _ = _
      rw [if_pos hx.1, if_pos hx.2]
      change _ = sgn S * (I.faceWeight x.1 x.2 M : 𝕜) * _
      ring
  have hTs : ∀ S, support (T · S) ⊆ A := fun S x hx => by
    have h1 := left_ne_zero_of_mul hx
    exact ⟨(ite_ne_right_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h1))).1, (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1⟩
  have hKs : ∀ S, support (K · S) ⊆ B S := fun S p hp => by
    obtain ⟨M, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have h2 := right_ne_zero_of_mul h1
    exact ⟨(I.supp _ _ (left_ne_zero_of_mul h2)).2.1, (I.supp _ _ (right_ne_zero_of_mul h2)).2.1⟩
  have hbij : ∀ S, BijOn (φ S) A (B S) := fun S => by
    refine ⟨fun x _ => ⟨rfl, rfl⟩, fun x hx y hy hxy => ?_, fun p hp => ⟨(p.1.withMarks 0, p.2.withMarks 0), ⟨rfl, rfl⟩, ?_⟩⟩
    · have h1 : ∀ {a b : BClass H} {r : ℕ}, a.1.2.1 = 0 → b.1.2.1 = 0 → a.withMarks r = b.withMarks r → a = b := fun {a b r} ha hb h => by
        have h2 := congrArg (fun c : BClass H => c.withMarks 0) h
        change a.withMarks 0 = b.withMarks 0 at h2
        rw [← BClass.withMarks_self a, ← BClass.withMarks_self b, ha, hb, h2]
      exact Prod.ext (h1 hx.1 hy.1 (congrArg Prod.fst hxy)) (h1 hx.2 hy.2 (congrArg Prod.snd hxy))
    · change (p.1.withMarks (Weyl.restrictWord w S).length, p.2.withMarks (Weyl.restrictWord w Sᶜ).length) = p
      rw [← hp.1, ← hp.2]; rfl
  have hTf : ∀ S, (support (T · S)).Finite := fun S => (I.toPieces.finite_pairs m (Weyl.restrictWord w S) (Weyl.restrictWord w Sᶜ)).subset fun x hx => by
    have h1 := left_ne_zero_of_mul hx
    obtain ⟨M, hM, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Rat.cast_ne_zero.1 (right_ne_zero_of_mul hx))
    exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h1), right_ne_zero_of_mul h1, M, (Finset.mem_filter.1 hM).2.2⟩
  have hKf : ∀ S, (support (K · S)).Finite := fun S => ((hTf S).image (φ S)).subset fun p hp => by
    obtain ⟨x, hx, rfl⟩ := (hbij S).surjOn (hKs S hp)
    exact ⟨x, by rw [mem_support, hTK S x hx]; exact hp, rfl⟩
  have hsum : ∀ S, ∑ᶠ x, T x S = ∑ᶠ p, K p S := fun S => by
    have h1 : ∑ᶠ x ∈ A, T x S = ∑ᶠ x, T x S := by rw [finsum_mem_def, indicator_eq_self.2 (hTs S)]
    have h2 : ∑ᶠ p ∈ B S, K p S = ∑ᶠ p, K p S := by rw [finsum_mem_def, indicator_eq_self.2 (hKs S)]
    rw [← h1, ← h2]
    exact finsum_mem_eq_of_bijOn (φ S) (hbij S) (hTK S)
  rw [finsum_congr hT, finsum_sum_comm _ _ fun S _ => hTf S, Finset.sum_congr rfl fun S _ => hsum S, ← finsum_sum_comm _ _ fun S _ => hKf S]
  exact hb

/-- **`H(t) H(t) = 0`** from the identity of the faces. -/
theorem H_mul_H [Finite τ] {d : τ → ℕ} (hd : ∀ i, Weyl.formPar odd i = d i) (h : I.FaceIdentity d) : I.toPieces.H * I.toPieces.H = 0 := I.toPieces.H_mul_H (I.boundary_toPieces hd h)

/-! ## 5. An example -/

open Classical in
/-- **The integrals with one class of curves**, without marked points. -/
def single (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) (odd : τ → Prop) (a : BClass H) (r : 𝕜) (h1 : a.IsConn) (h2 : a.1.2.1 = 0) (h3 : AllGood a.1.2.2.1) (h4 : AllGood a.1.2.2.2) (h5 : 0 ≤ a.1.1.sum) (h6 : 0 ≤ a.2)
    (h7 : Weyl.parity (vars hN par) (goodList a.1.2.2.2) + Weyl.parity (vars hN par) (goodList a.1.2.2.1) = 1) : ClassIntegrals hN par odd 𝕜 where
  L := goodList
  coe_L _ h := coe_goodList h
  c a' w := if a' = a ∧ w = [] then r else 0
  supp a' w h := by obtain ⟨⟨rfl, rfl⟩, -⟩ := ite_ne_right_iff.1 h; exact ⟨h1, h2, h3, h4⟩
  nonneg a' w h := by obtain ⟨⟨rfl, rfl⟩, -⟩ := ite_ne_right_iff.1 h; exact ⟨h5, h6⟩
  swap a' l i j l' := by rw [if_neg (by simp), if_neg (by simp), mul_zero]
  parity a' w h := by obtain ⟨⟨rfl, rfl⟩, -⟩ := ite_ne_right_iff.1 h; rw [Weyl.wpar_nil, add_zero]; exact h7
  finite C := (Set.finite_singleton a).subset fun a' h => by obtain ⟨⟨w, hw⟩, -⟩ := h; exact (ite_ne_right_iff.1 hw).1.1

/-- If the curves have no negative ends there is no face, and the identity holds. -/
theorem single_faceIdentity (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) (odd : τ → Prop) (a : BClass H) (r : 𝕜) (h1 h2 h3 h4 h5 h6 h7) (h0 : a.1.2.2.1 = 0) (d : τ → ℕ) :
    (single hN par odd a r h1 h2 h3 h4 h5 h6 h7).FaceIdentity d := fun b _ _ _ w _ _ =>
  finsum_eq_zero_of_forall_eq_zero fun p => Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun M hM => by
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (if_neg fun h => ?_))
    obtain ⟨i, hi⟩ := (of_mem_filter_univ hM).1
    have h8 : goodList p.2.1.2.2.1 = [] := by rw [h.1, h0]; simp [goodList]
    have h9 := (M.f ⟨i, hi⟩).2
    change _ < (goodList p.2.1.2.2.1).length at h9
    rw [h8] at h9
    exact Nat.not_lt_zero _ h9

end ClassIntegrals

end SFT
