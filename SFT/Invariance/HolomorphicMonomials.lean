import SFT.Hamiltonian.RigidCount
import SFT.Invariance.GeometricInverse

/-!
# The monomials of the holomorphic buildings

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2–2.4. This file proves that the conditions `Elementary` of `SFT/Invariance/GeometricInverse.lean` hold for the monomials of the holomorphic buildings without marked points.

* `ends a`: the multiset of the good orbits of an exponent `a`; `monInv m`: the invariant `((A, χ, 0), N, P)` of a monomial `m = q^N p^P ħ^h T^A`, with `χ = -ν(m)`.
* `holMons`: the monomials `m` for which there is a holomorphic building with the invariant `monInv m`. **The building need not be connected**, and it need not have the type of the curve from which the monomial comes.
* **`exists_elementary_holMons`**: `holMons` satisfies the conditions `Elementary` with a constant `K` which depends only on `J`. A holomorphic building of area `0` without marked points has `ν ≥ 1`, since every floor has a component which is not a trivial cylinder; the finiteness is `ModuliCompact`.
* **`mem_holMons`**: the monomial of a building with good ends and without marked points, connected or not, lies in `holMons` if there is a holomorphic building with the same invariant. For the solutions of a consistent perturbation this is `ConsistentPerturbation.maxHeight_ne_zero`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set
open scoped Manifold ContDiff NNReal
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. The invariant of a monomial -/

/-- The orbits of an exponent, with multiplicities. -/
def ends : (Good H →₀ ℕ) →+ Multiset (OrbitsStar H) := (Multiset.mapAddMonoidHom fun g : Good H => (some g.1 : OrbitsStar H)).comp Finsupp.toMultiset

theorem ends_single (g : Good H) (k : ℕ) : ends (Finsupp.single g k) = k • {(some g.1 : OrbitsStar H)} := by
  change Multiset.map _ (Finsupp.toMultiset (Finsupp.single g k)) = _
  rw [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.map_singleton]

theorem ends_injective : Function.Injective (ends : (Good H →₀ ℕ) → Multiset (OrbitsStar H)) := fun a b h => by
  classical
  exact Function.LeftInverse.injective (g := Multiset.toFinsupp) Finsupp.toMultiset_toFinsupp (Multiset.map_injective (fun g g' h' => Subtype.ext (Option.some.inj h')) h)

theorem ends_cnt (l : List (Good H)) : ends (Weyl.cnt l) = (l.map fun g => (some g.1 : OrbitsStar H) : Multiset (OrbitsStar H)) := by
  induction l with
  | nil => exact map_zero _
  | cons g l ih => rw [Weyl.cnt_cons, map_add, ih, ends_single, one_nsmul, List.map_cons, ← Multiset.cons_coe, Multiset.singleton_add]

theorem card_ends (a : Good H →₀ ℕ) : Multiset.card (ends a) = a.degree := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Multiset.card_add, ha, hb]
  | single g k => rw [ends_single, Multiset.card_nsmul, Multiset.card_singleton, Finsupp.degree_single, mul_one]

/-- The invariant of a monomial: `χ = -ν`, no marked points. -/
def monInv (m : Weyl.Mon (Good H)) : Invariants H := ((m.A, -m.nu, 0), ends m.q, ends m.p)

theorem monInv_injective : Function.Injective (monInv : Weyl.Mon (Good H) → Invariants H) := fun m m' h => by
  have hA : m.A = m'.A := congrArg (fun t : Invariants H => t.1.1) h
  have hν : m.nu = m'.nu := neg_injective (congrArg (fun t : Invariants H => t.1.2.1) h)
  have hq : m.q = m'.q := ends_injective (congrArg (fun t : Invariants H => t.2.1) h)
  have hp : m.p = m'.p := ends_injective (congrArg (fun t : Invariants H => t.2.2) h)
  unfold Weyl.Mon.nu at hν
  rw [hq, hp] at hν
  exact Weyl.Mon.ext hq hp (by omega) hA

variable [T2Space Q] [CompactSpace Q]

theorem totalPeriod_ends (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) (a : Good H →₀ ℕ) : totalPeriod (ends a) = (vars hN par).act a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [totalPeriod, Weyl.Vars.act]
  | add a b ha hb => rw [map_add, totalPeriod_add, ha, hb, Weyl.Vars.act_add]
  | single g k =>
    rw [ends_single, totalPeriod, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul, Weyl.Vars.act, Finsupp.sum_single_index (by simp)]
    rfl

/-! ## 2. The conditions -/

variable {J : H.CompatibleJ}

/-- **The monomials of the holomorphic buildings without marked points**, connected or not. -/
def holMons (δ : WeightSequence J) : Set (Weyl.Mon (Good H)) := {m | maxHeight δ (monInv m) ≠ 0}

/-- **A building of area `0` without marked points has `χ ≤ -1`.** -/
theorem Building.euler_le_neg_one {δ : WeightSequence J} (γ : Building H 3 (δ.δ 0).δ) (hA : γ.inv.1.1 = 0) (hm : γ.inv.1.2.2 = 0) : γ.inv.1.2.1 ≤ -1 := by
  obtain ⟨x, -, hx⟩ := γ.isBuilding.nontrivial 0 (Nat.zero_le _)
  have h : (1 : ℤ) ≤ -γ.inv.1.2.1 + (γ.inv.1.2.2 : ℕ) := γ.isBuilding.one_le_of_partArea_eq_zero le_rfl (δ.δ 0).pos isClopen_univ hA (mem_univ x) hx
  rw [hm] at h
  push_cast at h
  omega

theorem sum_euler_le (s : Multiset ℤ) (h : ∀ g ∈ s, 0 ≤ g) : (s.map fun g => 2 - 2 * g).sum ≤ 2 * (Multiset.card (s.filter (· ≤ 1)) : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons g s ih =>
    have h7 := ih fun g hg => h g (Multiset.mem_cons_of_mem hg)
    have h8 := h g (Multiset.mem_cons_self g s)
    by_cases hg : g ≤ 1
    · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_pos (p := (· ≤ 1)) _ hg, Multiset.card_cons]; push_cast; linarith
    · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_neg (p := (· ≤ 1)) _ hg]; push Not at hg; linarith

/-- **Finitely many invariants** of holomorphic buildings without marked points have bounded periods `T(P)`, bounded area and `-χ` bounded above. -/
theorem ModuliCompact.finite_invariants_le {δ : WeightSequence J} (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (C : ℝ) :
    {t : Invariants H | maxHeight δ t ≠ 0 ∧ t.1.2.2 = 0 ∧ totalPeriod t.2.2 ≤ C ∧ t.1.1 ≤ C ∧ (-t.1.2.1 : ℝ) ≤ C}.Finite := by
  obtain ⟨K, hK0, hK⟩ := exists_period_bound J
  have hP := finite_totalPeriod_le (H := H) hN C
  have hNe := finite_totalPeriod_le (H := H) hN (C + K * C)
  obtain ⟨p, hp⟩ := (hP.image Multiset.card).bddAbove
  obtain ⟨q, hq⟩ := (hNe.image Multiset.card).bddAbove
  obtain ⟨M, hM⟩ := hc.exists_card_small_le C (q + p)
  refine (((finite_Icc (-⌊C⌋) (2 * (M : ℤ))).prod (hNe.prod hP)).biUnion fun x _ => hc.finite_inv_le (x.1, 0) (x.2.1, x.2.2) C).subset ?_
  rintro t ⟨h0, h1, h2, h3, h4⟩
  obtain ⟨γ, hγ, rfl⟩ := maxHeight_ne_zero_iff.1 h0
  have hPm : γ.inv.2.2 ∈ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C} := ⟨γ.none_notMem_pos, h2⟩
  have hNm : γ.inv.2.1 ∈ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C + K * C} := by
    refine ⟨γ.none_notMem_neg, ?_⟩
    have h5 := (abs_le.1 (hK δ γ hγ)).1
    linarith [mul_le_mul_of_nonneg_left h3 hK0]
  have h6 : -⌊C⌋ ≤ γ.inv.1.2.1 := by
    have h7 : -γ.inv.1.2.1 ≤ ⌊C⌋ := Int.le_floor.2 (by push_cast; exact h4)
    linarith
  have h8 : γ.inv.1.2.1 ≤ 2 * (M : ℤ) := by
    have h9 := hM γ hγ h3 (by rw [h1, zero_add]; exact add_le_add (hq ⟨_, hNm, rfl⟩) (hp ⟨_, hPm, rfl⟩))
    have h10 := sum_euler_le _ γ.genera_nonneg
    have h11 := γ.euler_eq
    omega
  exact mem_biUnion (show (γ.inv.1.2.1, γ.inv.2.1, γ.inv.2.2) ∈ _ from ⟨⟨h6, h8⟩, hNm, hPm⟩) ⟨Prod.ext rfl h1, rfl, h3, h0⟩

/-- **The monomials of the holomorphic buildings satisfy the conditions `Elementary`**, with a constant which depends only on `J`. So `1 + N` is invertible in the second completion for each series `N` with monomials in `holMons`. -/
theorem exists_elementary_holMons (J : H.CompatibleJ) (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) :
    ∃ K : ℝ≥0, ∀ δ : WeightSequence J, ModuliCompact δ → Weyl.Elementary (vars hN par) K (holMons δ) := by
  obtain ⟨K, hK0, hK⟩ := exists_period_bound J
  refine ⟨⟨K, hK0⟩, fun δ hc => ⟨fun m hm => ?_, fun m hm => ?_, fun m hm h0 => ?_, fun C => ?_⟩⟩
  · obtain ⟨γ, -, h⟩ := maxHeight_ne_zero_iff.1 hm
    exact (γ.area_nonneg).trans_eq (congrArg (fun t => t.1.1) h)
  · obtain ⟨γ, hγ, h⟩ := maxHeight_ne_zero_iff.1 hm
    have h1 := (abs_le.1 (hK δ γ hγ)).1
    rw [h] at h1
    change -(K * m.A) ≤ totalPeriod (ends m.p) - totalPeriod (ends m.q) at h1
    rw [totalPeriod_ends hN par, totalPeriod_ends hN par] at h1
    change _ ≤ _ + K * m.A
    linarith
  · obtain ⟨γ, -, h⟩ := maxHeight_ne_zero_iff.1 hm
    have h1 := γ.euler_le_neg_one ((congrArg (fun t => t.1.1) h).trans h0) (congrArg (fun t => t.1.2.2) h)
    rw [h] at h1
    change -m.nu ≤ -1 at h1
    omega
  · refine Finite.of_finite_image (f := monInv) ((hc.finite_invariants_le hN C).subset ?_) monInv_injective.injOn
    rintro _ ⟨m, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨h1, rfl, (totalPeriod_ends hN par m.p).trans_le h2, h3, ?_⟩
    change -((-m.nu : ℤ) : ℝ) ≤ C
    push_cast; rwa [neg_neg]

/-- **The monomial of a building** with the ends `l`, `l'` over good orbits and without marked points, connected or not, lies in `holMons` if there is a holomorphic building with the same invariant. The exponent of `ħ` is `∑ (g_c - 1)` over the connected pieces. -/
theorem mem_holMons {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ} (h : maxHeight δ α.inv ≠ 0) (hm : α.data.mark = ∅) {l l' : List (Good H)}
    (hl : α.inv.2.1 = (l.map fun g => (some g.1 : OrbitsStar H) : Multiset (OrbitsStar H))) (hl' : α.inv.2.2 = (l'.map fun g => (some g.1 : OrbitsStar H) : Multiset (OrbitsStar H))) :
    (⟨Weyl.cnt l, Weyl.cnt l', (α.cls.1.1.map fun g => g - 1).sum, α.cls.2⟩ : Weyl.Mon (Good H)) ∈ holMons δ := by
  have e : monInv (⟨Weyl.cnt l, Weyl.cnt l', (α.cls.1.1.map fun g => g - 1).sum, α.cls.2⟩ : Weyl.Mon (Good H)) = α.inv := by
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (Prod.ext ((ends_cnt l).trans hl.symm) ((ends_cnt l').trans hl'.symm))
    · have h1 : ∀ s : Multiset ℤ, (s.map fun g => 2 - 2 * g).sum = -(2 * (s.map fun g => g - 1).sum) := fun s => by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons g s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih]; ring
      have h2 := α.euler_eq
      rw [h1, show α.type.2.2.1 = α.inv.2.1 from rfl, show α.type.2.2.2 = α.inv.2.2 from rfl, hl, hl', ← ends_cnt, ← ends_cnt, card_ends, card_ends] at h2
      change -(2 * (α.type.1.map fun g => g - 1).sum + ((Weyl.cnt l).degree : ℤ) + ((Weyl.cnt l').degree : ℤ)) = _
      rw [h2]; ring
    · exact ((congrArg ncard (inter_univ _)).trans (by rw [hm, ncard_empty]) : α.inv.1.2.2 = 0).symm
  change maxHeight δ (monInv _) ≠ 0
  rw [e]; exact h

end SFT
