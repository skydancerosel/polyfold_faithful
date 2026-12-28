import SFT.MarkedInvariance.UnionClassJoin
import SFT.OverField.UnionClasses

/-!
# Unions of classes: signs, and the finitely many classes of the parts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

* `Weyl.unionIdentity_of_count`: the product formula for unions from the formula for each class, where the number of the components and the sign of a union are needed only for the pairs with an integral which is not `0`.
* `unionCoef_eq_listSign`: the sign of the union of two classes with good ends is `unionListSign`.
* **`SpherePerturbation.finite_partClasses`**: for a class `b` the pairs of classes of `b_i ⊔ c` and `(b ∖ b_i) ⊔ c`, for all solutions `b ⊔ c` with one floor in the class `b`, are finitely many.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

/-! ## 1. The product formula from the formula for each class -/

namespace Weyl

open MarkedPieces

variable {O τ : Type*} {V : Vars O} {K : ℝ≥0} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {X Y : Type*} [Finite τ]

open Classical in
/-- **The product formula for unions from the formula for each class.** The conditions on the number `k` of the components and on the sign `s` are needed only for the pairs with `unionInt ≠ 0`. -/
theorem unionIdentity_of_count {F : MarkedFam V K odd 𝕜 0 X} {G : MarkedFam V K odd 𝕜 0 Y} {k : Y → ℕ} {join : X → Y → Y} {s : X → Y → ℚ}
    (num : ∀ w x y, unionInt F G w (x, y) ≠ 0 → k (join x y) = k y + 1) (coef : ∀ w x y, unionInt F G w (x, y) ≠ 0 → ∀ m, F.unionCoef G m (x, y) = s x y * G.endCoef m (join x y))
    (count : ∀ (j : ℕ) y w, k y = j + 1 → IsFree odd w → (∃ m, G.endCoef m y ≠ 0) → ((j : 𝕜) + 1) * G.c y w = ∑ᶠ p : X × Y, if join p.1 p.2 = y then (s p.1 p.2 : 𝕜) * unionInt F G w p else 0) :
    UnionIdentity F G k := fun j m w hw => by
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
            by_cases hu : unionInt F G w x = 0
            · rw [hu, zero_mul]
            · rw [coef w x.1 x.2 hu m, hx.1, hm]; simp
          · exact if_neg hx
        rw [finsum_congr h0, finsum_zero, hm]; simp
      · rw [smul_eq_mul, ← mul_assoc, count j y w hy hw ⟨m, hm⟩, mul_comm, ← smul_eq_mul, smul_finsum]
        refine finsum_congr fun x => ?_
        change _ = if join x.1 x.2 = y ∧ k y = j + 1 then unionInt F G w x * (F.unionCoef G m x : 𝕜) else 0
        by_cases hx : join x.1 x.2 = y
        · rw [if_pos hx, if_pos ⟨hx, hy⟩]
          by_cases hu : unionInt F G w x = 0
          · rw [hu, mul_zero, zero_mul, smul_zero]
          · rw [coef w x.1 x.2 hu m, hx, smul_eq_mul]; push_cast; ring
        · rw [if_neg hx, if_neg fun h' => hx h'.1, smul_zero]
    · rw [show (G.layer k (j + 1)).c y w = 0 from if_neg hy, finsum_congr (g := fun _ => (0 : 𝕜)) fun x => if_neg fun h' => hy h'.2, finsum_zero]
      simp
  have e2 : ∑ᶠ x : X × Y, unionInt F (G.layer k j) w x * (F.unionCoef G m x : 𝕜) = ∑ᶠ x, ∑ᶠ y, g (y, x) := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_single _ (join x.1 x.2) fun y hy => if_neg fun h' => hy h'.1.symm, unionInt_layer]
    change _ = if join x.1 x.2 = join x.1 x.2 ∧ k (join x.1 x.2) = j + 1 then _ else _
    by_cases hx : unionInt F G w x = 0
    · simp [hx]
    · rw [num w x.1 x.2 hx]
      by_cases hk : k x.2 = j
      · rw [if_pos hk, if_pos ⟨rfl, by rw [hk]⟩]
      · rw [if_neg hk, if_neg fun h' => hk (by omega), zero_mul]
  change ((j : 𝕜) + 1) * ∑ᶠ y, (G.layer k (j + 1)).c y w * (G.endCoef m y : 𝕜) = _
  rw [e1, e2, ← finsum_curry g hg, ← finsum_curry (fun p : (X × Y) × Y => g (p.2, p.1)) (hg.preimage (Equiv.prodComm _ _).injective.injOn), ← finsum_comp_equiv (Equiv.prodComm (X × Y) Y)]
  rfl

end Weyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q]

/-! ## 2. The signs -/

section Signs

variable (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) {L : Multiset (OrbitsStar H) → List (Good H)} (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s)

theorem parity_vars (l : List (Good H)) : Weyl.parity (vars hN par) l = (l.map fun g => par g.1).sum := by
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  by_cases h : par g.1 = 1
  · exact (if_pos h).trans h.symm
  · exact (if_neg h).trans ((show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ h).symm

/-- The sign between two pairs of lists with the same letters, if the word is not `0`. -/
theorem permSign_eq_endSign {V : Weyl.Vars (Good H)} {N N' P P' : List (Good H)} (h1 : N.Perm N') (h2 : P.Perm P') (h0 : (⟨Weyl.cnt N', Weyl.cnt P', 0, 0⟩ : Weyl.Mon (Good H)).IsReduced V) :
    Weyl.permSign V N P N' P' = ClassIntegrals.endSign V N' P' * ClassIntegrals.endSign V N P := by
  have key : ∀ {N P : List (Good H)}, (⟨Weyl.cnt N, Weyl.cnt P, 0, 0⟩ : Weyl.Mon (Good H)).IsReduced V → ClassIntegrals.endSign V N P = Weyl.χ (Weyl.ordExp V N + Weyl.ordExp V P) := fun {N P} h => by
    classical
    rw [ClassIntegrals.endSign, ← Weyl.wordT_zero, Weyl.wordT_apply]
    exact if_pos ⟨rfl, h⟩
  rw [key h0, key (by rw [Weyl.cnt_perm h1, Weyl.cnt_perm h2]; exact h0), Weyl.permSign, Weyl.χ_add _ (Weyl.ordExp V N' + Weyl.ordExp V P'), mul_comm]

include hL in
/-- The lists of two multisets of good orbits have the same letters as the list of the sum. -/
theorem lists_perm {s t : Multiset (OrbitsStar H)} (hs : AllGood s) (ht : AllGood t) : (L s ++ L t).Perm (L (s + t)) := by
  have hi : Injective fun g : Good H => (some g.1 : OrbitsStar H) := fun a b h => Subtype.ext (Option.some.inj h)
  refine (List.map_perm_map_iff hi).1 (Multiset.coe_eq_coe.1 ?_)
  rw [hL (s + t) fun o ho => (Multiset.mem_add.1 ho).elim (hs o) (ht o), List.map_append, ← Multiset.coe_add, hL s hs, hL t ht]

include hL in
/-- If the word of the ends is not `0`, then no odd orbit occurs twice at the ends of one sign. -/
theorem goodEnds_of_isReduced {s : Multiset (OrbitsStar H)} (hs : AllGood s) (h : ∀ g : Good H, par g.1 = 1 → Weyl.cnt (L s) g ≤ 1) : GoodEnds par s := by
  classical
  refine ⟨hs, fun P hP => ?_⟩
  by_cases hm : some P ∈ s
  · obtain ⟨g, hg⟩ := hs _ hm
    obtain rfl := Option.some.inj hg
    have h2 := Multiset.count_map_eq_count' (fun g : Good H => (some g.1 : OrbitsStar H)) (L s : Multiset (Good H)) (fun a b h => Subtype.ext (Option.some.inj h)) g
    rw [Multiset.map_coe, hL s hs, Multiset.coe_count, ← Weyl.cnt_apply] at h2
    have h3 := h g hP
    rw [← h2] at h3
    convert h3
  · refine le_of_eq_of_le ?_ (Nat.zero_le 1)
    convert Multiset.count_eq_zero_of_notMem hm

variable {τ : Type*} {K : ℝ≥0} {odd : τ → Prop} {F G : Weyl.MarkedFam (vars hN par) K odd ℝ 0 (BClass H)}

include hL in
/-- **The sign of the union of two classes** with good ends is `unionListSign`. -/
theorem unionCoef_eq_listSign {x y z : BClass H} (hF : F.N x = L x.1.2.2.1 ∧ F.P x = L x.1.2.2.2) (hGy : G.N y = L y.1.2.2.1 ∧ G.P y = L y.1.2.2.2) (hGz : G.N z = L z.1.2.2.1 ∧ G.P z = L z.1.2.2.2)
    (gx : AllGood x.1.2.2.1 ∧ AllGood x.1.2.2.2) (gy : AllGood y.1.2.2.1 ∧ AllGood y.1.2.2.2) (h1 : z.1.2.2.1 = y.1.2.2.1 + x.1.2.2.1) (h2 : z.1.2.2.2 = y.1.2.2.2 + x.1.2.2.2) (hh : G.h z = F.h x + G.h y) (hA : G.A z = F.A x + G.A y) (m : Weyl.Mon (Good H)) :
    F.unionCoef G m (x, y) = unionListSign hN par L x y z * G.endCoef m z := by
  have p1 : (G.N y ++ F.N x).Perm (G.N z) := by rw [hF.1, hGy.1, hGz.1, h1]; exact lists_perm hL gy.1 gx.1
  have p2 : (G.P y ++ F.P x).Perm (G.P z) := by rw [hF.2, hGy.2, hGz.2, h2]; exact lists_perm hL gy.2 gx.2
  rw [Weyl.unionCoef_eq p1 p2 hh hA m]
  by_cases h0 : G.endCoef m z = 0
  · rw [h0, mul_zero, mul_zero]
  · refine congrArg (· * _) ?_
    have h3 : (⟨Weyl.cnt (G.N z), Weyl.cnt (G.P z), 0, 0⟩ : Weyl.Mon (Good H)).IsReduced (vars hN par) := by
      classical
      unfold Weyl.MarkedFam.endCoef at h0
      rw [Weyl.wordT_apply] at h0
      exact (ite_ne_right_iff.1 h0).1.2
    rw [Weyl.unionSign, permSign_eq_endSign p1 p2 h3, unionListSign, parity_vars, parity_vars, hF.1, hF.2, hGy.1, hGy.2, hGz.1, hGz.2]

end Signs

/-! ## 3. The classes of the parts -/

theorem sum_erase_zero (s : Multiset ℤ) : (s.erase 0).sum = s.sum := by
  by_cases h : (0 : ℤ) ∈ s
  · conv_rhs => rw [← Multiset.cons_erase h, Multiset.sum_cons, zero_add]
  · rw [Multiset.erase_of_notMem h]

theorem BClass.sum_join (a b' : BClass H) : (BClass.join a b').1.1.sum = a.1.1.sum + b'.1.1.sum := (sum_erase_zero _).trans (Multiset.sum_add _ _)

variable {J : H.CompatibleJ} [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

/-- The pairs of classes of `b_i ⊔ c` and `(b ∖ b_i) ⊔ c`, for the solutions with one floor in the class `b`. -/
def partClasses (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (b : BClass H) : Set (BClass H × BClass H) :=
  {p | ∃ (γ : Building H 3 (δ.δ 0).δ) (hm : γ.IsMarked) (ht : γ.data.top = 0) (i : γ.dom.PieceIdx) (hi : i ≠ Building.sphereIdx hm), IsSolutionFor 𝒰 Λ γ ∧ γ.cls = b ∧ p = ((Building.comp hm ht i).cls, (Building.rest hm ht i hi).cls)}

namespace SpherePerturbation

variable (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hN : H.IsNondegenerate)

include h hn hN in
/-- **The classes of the solutions with bounded numbers are finitely many**: bounds for the number of the marked points, for the periods at the positive ends, for the area, and for the genera and the number of the ends. -/
theorem finite_classes_le (C : ℕ) : {a : BClass H | (∃ α : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ α ∧ α.cls = a) ∧ a.1.2.1 ≤ C ∧ totalPeriod a.1.2.2.2 ≤ C ∧ a.2 ≤ C ∧ 2 * a.1.1.sum + Multiset.card a.1.2.2.1 + Multiset.card a.1.2.2.2 ≤ C}.Finite := by
  have h0 := (finite_singleton (0 : Invariants H)).union ((moduliCompact hn δ).finite_invariants_marks_le hN C (C + 2))
  refine (h0.biUnion fun t _ => h.finite_cls (t + sphereInv)).subset ?_
  rintro a ⟨⟨α, hα, rfl⟩, c1, c2, c3, c4⟩
  obtain ⟨t, h1, h2⟩ : ∃ t : Invariants H, (t = 0 ∨ maxHeight δ t ≠ 0) ∧ α.inv = t + sphereInv := by
    rcases h.inv α hα with h1 | ⟨t, h1, h2⟩
    · exact ⟨0, .inl rfl, h1.trans (zero_add _).symm⟩
    · exact ⟨t, .inr h1, h2⟩
  refine mem_biUnion (x := t) (h1.imp id fun h1 => ?_) ⟨α, hα, h2, rfl⟩
  have h3 := α.inv_cls
  rw [h2] at h3
  have h4 : α.cls.2 = t.1.1 := (congrArg (fun t => t.1.1) h3).trans (add_zero _)
  have h5 : α.cls.1.2.2 = t.2 := (congrArg (fun t => t.2) h3).trans (add_zero _)
  have h6 : α.cls.1.2.1 = t.1.2.2 + 3 := congrArg (fun t => t.1.2.2) h3
  have h7 : (α.cls.1.1.map fun g => 2 - 2 * g).sum - Multiset.card α.cls.1.2.2.1 - Multiset.card α.cls.1.2.2.2 = t.1.2.1 + 2 := congrArg (fun t => t.1.2.1) h3
  rw [sum_map_euler] at h7
  refine ⟨h1, by omega, ?_, ?_, ?_⟩
  · rw [← h5]; linarith
  · rw [← h4]; linarith
  · have h8 : -t.1.2.1 ≤ (C : ℤ) + 2 := by omega
    exact_mod_cast h8

include h hn hN in
/-- **The pairs of the classes of the parts of the solutions in the class `b` are finitely many.** -/
theorem finite_partClasses (hP : UnionPerturbation 𝒰 Λ) (b : BClass H) : (partClasses 𝒰 Λ b).Finite := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, b.1.2.1 + 3 ≤ C ∧ totalPeriod b.1.2.2.2 ≤ C ∧ b.2 ≤ C ∧ 2 * b.1.1.sum + Multiset.card b.1.2.2.1 + Multiset.card b.1.2.2.2 ≤ C := by
    refine ⟨max (max (b.1.2.1 + 3) ⌈totalPeriod b.1.2.2.2⌉₊) (max ⌈b.2⌉₊ (2 * b.1.1.sum + Multiset.card b.1.2.2.1 + Multiset.card b.1.2.2.2).toNat), by omega, ?_, ?_, ?_⟩
    · exact (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    · exact (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    · omega
  refine ((h.finite_classes_le hn hN C).prod (h.finite_classes_le hn hN C)).subset ?_
  rintro _ ⟨γ, hm, ht, i, hi, hγ, rfl, rfl⟩
  have hs : IsSolutionFor 𝒰 Λ (Building.comp hm ht i) ∧ IsSolutionFor 𝒰 Λ (Building.rest hm ht i hi) := by
    obtain ⟨h1, h2⟩ := Building.rest_union_comp hm i hi
    have h3 := (hP.parts ht (h := hm) ⟨Building.isPart_rest hm ht i hi, Building.isPart_withSphere hm ht i, h1, h2⟩).1 hγ
    exact ⟨h3.2, h3.1⟩
  set a := (Building.comp hm ht i).cls with ha
  set b' := (Building.rest hm ht i hi).cls with hb'
  have e := Building.cls_eq_join hm ht i hi
  rw [← ha, ← hb'] at e
  have e0 : γ.cls.1.1.sum = a.1.1.sum + b'.1.1.sum := by rw [e, BClass.sum_join]
  have e1 : γ.cls.1.2.1 = a.1.2.1 + b'.1.2.1 - 3 := by rw [e]; rfl
  have e2 : γ.cls.1.2.2.1 = b'.1.2.2.1 + a.1.2.2.1 := by rw [e]; rfl
  have e3 : γ.cls.1.2.2.2 = b'.1.2.2.2 + a.1.2.2.2 := by rw [e]; rfl
  have e4 : γ.cls.2 = a.2 + b'.2 := by rw [e]; rfl
  have g1 : 0 ≤ a.1.1.sum := Multiset.sum_nonneg (Building.comp hm ht i).genera_nonneg
  have g2 : 0 ≤ b'.1.1.sum := Multiset.sum_nonneg (Building.rest hm ht i hi).genera_nonneg
  have g3 : 0 ≤ a.2 := (Building.comp hm ht i).area_nonneg
  have g4 : 0 ≤ b'.2 := (Building.rest hm ht i hi).area_nonneg
  have g5 := totalPeriod_nonneg a.1.2.2.2
  have g6 := totalPeriod_nonneg b'.1.2.2.2
  have e5 : totalPeriod γ.cls.1.2.2.2 = totalPeriod b'.1.2.2.2 + totalPeriod a.1.2.2.2 := by rw [e3]; simp [totalPeriod]
  have e6 : Multiset.card γ.cls.1.2.2.1 = Multiset.card b'.1.2.2.1 + Multiset.card a.1.2.2.1 := by rw [e2, Multiset.card_add]
  have e7 : Multiset.card γ.cls.1.2.2.2 = Multiset.card b'.1.2.2.2 + Multiset.card a.1.2.2.2 := by rw [e3, Multiset.card_add]
  obtain ⟨c1, c2, c3, c4⟩ := hC
  refine ⟨⟨⟨_, hs.1, rfl⟩, ?_, ?_, ?_, ?_⟩, ⟨_, hs.2, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> first | omega | linarith

end SpherePerturbation

end SFT
