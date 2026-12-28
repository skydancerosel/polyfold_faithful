import SFT.Hamiltonian.IndexOneFinite
import SFT.Invariance.BlockIndex
import SFT.Invariance.BlockFaces

/-!
# Finitely many boundary points with a block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6 and 2.2–2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18.

* `ModuliCompact.exists_euler_le`: the Euler characteristics of the holomorphic buildings without marked points, with a bound for the period of the positive ends and for the area, are bounded above;
* `ModuliCompact.exists_join_bounds`: the bounds for the two floors of a joined building with a given invariant;
* **`MarkedPerturbation.mem_blockClasses_iff`**: the boundary points `IsBlockFace` are the joined buildings of a rigid curve and a rigid block;
* **`MarkedPerturbation.finite_blockFaces`**: there are finitely many with a given invariant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-! ## 1. Bounds -/

/-- **The Euler characteristic is bounded above** on the holomorphic buildings without marked points, if the period of the positive ends and the area are bounded. -/
theorem ModuliCompact.exists_euler_le (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (C : ℝ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ t : Invariants H, maxHeight δ t ≠ 0 → t.1.2.2 = 0 → totalPeriod t.2.2 ≤ C → t.1.1 ≤ C → t.1.2.1 ≤ M := by
  obtain ⟨K, hK0, hK⟩ := exists_period_bound J
  have hP := finite_totalPeriod_le (H := H) hN C
  have hNe := finite_totalPeriod_le (H := H) hN (C + K * C)
  obtain ⟨p, hp⟩ := (hP.image Multiset.card).bddAbove
  obtain ⟨q, hq⟩ := (hNe.image Multiset.card).bddAbove
  obtain ⟨M, hM⟩ := hc.exists_card_small_le C (q + p)
  refine ⟨2 * (M : ℤ), by positivity, fun t h0 h1 h2 h3 => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := maxHeight_ne_zero_iff.1 h0
  have hPm : γ.inv.2.2 ∈ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C} := ⟨γ.none_notMem_pos, h2⟩
  have hNm : γ.inv.2.1 ∈ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C + K * C} := by
    refine ⟨γ.none_notMem_neg, ?_⟩
    have h5 := (abs_le.1 (hK δ γ hγ)).1
    linarith [mul_le_mul_of_nonneg_left h3 hK0]
  have h9 := hM γ hγ h3 (by rw [h1, zero_add]; exact add_le_add (hq ⟨_, hNm, rfl⟩) (hp ⟨_, hPm, rfl⟩))
  have h10 := sum_euler_le _ γ.genera_nonneg
  have h11 := γ.euler_eq
  omega

/-- The invariant of a holomorphic building without marked points, or of such a building and the marked sphere, or of the marked sphere alone. -/
def Invariants.IsHolOrMarked (δ : WeightSequence J) (i : Invariants H) : Prop :=
  i = sphereInv ∨ ∃ t : Invariants H, (maxHeight δ t ≠ 0 ∧ t.1.2.2 = 0) ∧ (i = t ∨ i = t + sphereInv)

/-- **Bounds for the floors of a joined building** with a given invariant. -/
theorem ModuliCompact.exists_join_bounds (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (i : Invariants H) :
    ∃ C : ℝ, ∀ (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u), v.inv.IsHolOrMarked δ → u.inv.IsHolOrMarked δ → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = i →
      (totalPeriod v.inv.2.2 ≤ C ∧ v.inv.1.1 ≤ C ∧ -(v.inv.1.2.1 : ℝ) ≤ C) ∧ totalPeriod u.inv.2.2 ≤ C ∧ u.inv.1.1 ≤ C ∧ -(u.inv.1.2.1 : ℝ) ≤ C := by
  obtain ⟨K, hK0, hK⟩ := exists_period_bound J
  have z1 : ∀ t : Invariants H, (t + sphereInv).2.1 = t.2.1 := fun t => add_zero t.2.1
  have z2 : ∀ t : Invariants H, (t + sphereInv).2.2 = t.2.2 := fun t => add_zero t.2.2
  have z3 : ∀ t : Invariants H, (t + sphereInv).1.1 = t.1.1 := fun t => add_zero t.1.1
  have z4 : ∀ t : Invariants H, (t + sphereInv).1.2.1 = t.1.2.1 + 2 := fun t => rfl
  have hper : ∀ w : Building H 3 (δ.δ 0).δ, w.inv.IsHolOrMarked δ → totalPeriod w.inv.2.1 ≤ totalPeriod w.inv.2.2 + K * w.inv.1.1 := by
    intro w hw
    have h1 : ∀ t : Invariants H, maxHeight δ t ≠ 0 → totalPeriod t.2.1 ≤ totalPeriod t.2.2 + K * t.1.1 := fun t ht => by
      obtain ⟨γ, hγ, rfl⟩ := maxHeight_ne_zero_iff.1 ht
      have := (abs_le.1 (hK δ γ hγ)).1
      linarith
    rcases hw with h2 | ⟨t, ⟨ht, -⟩, h2 | h2⟩ <;> rw [h2]
    · change totalPeriod (0 : Multiset (OrbitsStar H)) ≤ totalPeriod (0 : Multiset (OrbitsStar H)) + K * 0
      rw [mul_zero, add_zero]
    · exact h1 t ht
    · rw [z1, z2, z3]
      exact h1 t ht
  set T := totalPeriod i.2.2
  set A := i.1.1
  let C₁ : ℝ := 2 * |T| + K * |A| + |A|
  obtain ⟨X, hX0, hX⟩ := hc.exists_euler_le hN C₁
  have hK' : 0 ≤ K * |A| := mul_nonneg hK0 (abs_nonneg _)
  have hchi : ∀ w : Building H 3 (δ.δ 0).δ, w.inv.IsHolOrMarked δ → totalPeriod w.inv.2.2 ≤ C₁ → w.inv.1.1 ≤ C₁ → w.inv.1.2.1 ≤ X + 2 := fun w hw h1 h2 => by
    rcases hw with h3 | ⟨t, ⟨ht, hm⟩, h3 | h3⟩ <;> rw [h3] at h1 h2 ⊢
    · change (2 : ℤ) ≤ _; omega
    · have := hX t ht hm h1 h2; omega
    · rw [z2] at h1
      rw [z3] at h2
      rw [z4]
      have := hX t ht hm h1 h2; omega
  refine ⟨max C₁ (X + 2 + |(i.1.2.1 : ℝ)|), fun v u hv hu M gv gu hi => ?_⟩
  rw [inv_join] at hi
  have eA : v.inv.1.1 + u.inv.1.1 = A := congrArg (fun t => t.1.1) hi
  have eX : v.inv.1.2.1 + u.inv.1.2.1 = i.1.2.1 := congrArg (fun t => t.1.2.1) hi
  have eP : u.inv.2.2 + M.uppOrbits = i.2.2 := congrArg (fun t => t.2.2) hi
  have a1 := v.area_nonneg
  have a2 := u.area_nonneg
  have t1 := congrArg totalPeriod eP
  have t2 := congrArg totalPeriod M.labels_pos
  have t3 := congrArg totalPeriod M.labels_neg
  rw [totalPeriod_add] at t1 t2 t3
  have p1 := totalPeriod_nonneg u.inv.2.2
  have p2 := totalPeriod_nonneg M.uppOrbits
  have p3 := totalPeriod_nonneg M.lowOrbits
  have p4 := hper u gu
  have b1 := le_abs_self T
  have b2 := le_abs_self A
  have b3 : K * u.inv.1.1 ≤ K * |A| := mul_le_mul_of_nonneg_left (by linarith) hK0
  have b4 := abs_nonneg T
  have b5 := abs_nonneg A
  have c1 : totalPeriod v.inv.2.2 ≤ C₁ := by change _ ≤ 2 * |T| + K * |A| + |A|; change _ = T at t1; linarith
  have c2 : totalPeriod u.inv.2.2 ≤ C₁ := by change _ ≤ 2 * |T| + K * |A| + |A|; change _ = T at t1; linarith
  have c3 : v.inv.1.1 ≤ C₁ := by change _ ≤ 2 * |T| + K * |A| + |A|; linarith
  have c4 : u.inv.1.1 ≤ C₁ := by change _ ≤ 2 * |T| + K * |A| + |A|; linarith
  have d1 : (v.inv.1.2.1 : ℝ) ≤ X + 2 := by exact_mod_cast hchi v gv c1 c3
  have d2 : (u.inv.1.2.1 : ℝ) ≤ X + 2 := by exact_mod_cast hchi u gu c2 c4
  have eX' : (v.inv.1.2.1 : ℝ) + u.inv.1.2.1 = i.1.2.1 := by exact_mod_cast eX
  have b6 := neg_abs_le (i.1.2.1 : ℝ)
  exact ⟨⟨c1.trans (le_max_left _ _), c3.trans (le_max_left _ _), le_trans (by linarith) (le_max_right _ _)⟩, c2.trans (le_max_left _ _), c4.trans (le_max_left _ _), le_trans (by linarith) (le_max_right _ _)⟩

/-! ## 2. The boundary points -/

variable [HasProperEmbedding E Q] {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {q₀ : Q}

theorem inv_mark_eq_zero {α : Building H 3 (δ.δ 0).δ} (h : α.data.mark = ∅) : α.inv.1.2.2 = 0 := by rw [ncard_mark, h, ncard_empty]

/-- A connected building is determined by its invariant up to its class in `BClass H`. -/
theorem cls_eq_of_inv {α β : Building H 3 (δ.δ 0).δ} (hα : α.cls.IsConn) (hβ : β.cls.IsConn) (h : α.inv = β.inv) : α.cls = β.cls := by
  have key : ∀ γ : Building H 3 (δ.δ 0).δ, γ.cls.IsConn → γ.cls = Invariants.class H γ.inv := fun γ hγ => by
    obtain ⟨x, -, -⟩ := γ.isBuilding.nontrivial 0 (Nat.zero_le _)
    exact γ.class_eq x fun y => isConn_iff.1 hγ y x
  rw [key α hα, key β hβ, h]

/-- **Finitely many rigid curves with a bound for period, area and `-χ`.** -/
theorem ConsistentPerturbation.finite_rigid_le (h : ConsistentPerturbation R 𝒰 Λ) (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (C : ℝ) :
    {z : Cl H 3 (δ.δ 0).δ | IsRigid R 𝒰 Λ z.out ∧ totalPeriod z.out.inv.2.2 ≤ C ∧ z.out.inv.1.1 ≤ C ∧ -(z.out.inv.1.2.1 : ℝ) ≤ C}.Finite := by
  refine ((hc.finite_invariants_le hN C).biUnion fun i _ => ?_ : (⋃ i ∈ _, {z : Cl H 3 (δ.δ 0).δ | IsRigid R 𝒰 Λ z.out ∧ z.out.inv = i}).Finite).subset ?_
  · rcases eq_empty_or_nonempty {z : Cl H 3 (δ.δ 0).δ | IsRigid R 𝒰 Λ z.out ∧ z.out.inv = i} with h1 | ⟨w, hw, hwi⟩
    · rw [h1]; exact finite_empty
    · exact (h.finite_index_one hn hR w.out.cls).subset fun z ⟨hz, hzi⟩ => ⟨cls_eq_of_inv hz.2.1 hw.2.1 (hzi.trans hwi.symm), hz.1⟩
  · rintro z ⟨hz, h1, h2, h3⟩
    exact mem_iUnion₂.2 ⟨z.out.inv, ⟨h.maxHeight_ne_zero _ hz.1.1.1 hz.1.1.2, inv_mark_eq_zero hz.2.2, h1, h2, h3⟩, hz, rfl⟩

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hq : NoLowIndex R 𝒰 Λ q₀)

include h in
theorem isHolOrMarked {β : Building H 3 (δ.δ 0).δ} (hβ : IsSolutionFor 𝒰 Λ β) : β.inv.IsHolOrMarked δ := by
  rcases h.inv β hβ with h1 | ⟨t, ht, h1⟩
  · exact Or.inl h1
  · refine Or.inr ⟨t, ⟨ht, ?_⟩, Or.inr h1⟩
    have h6 : β.inv.1.2.2 = 3 := ncard_mark.trans (h.ncard_mark_eq hβ)
    rw [h1] at h6
    exact Nat.add_right_cancel (h6.trans (Nat.zero_add 3).symm)

theorem _root_.SFT.ConsistentPerturbation.isHolOrMarked (h : ConsistentPerturbation R 𝒰 Λ) {v : Building H 3 (δ.δ 0).δ} (hv : IsRigid R 𝒰 Λ v) : v.inv.IsHolOrMarked δ :=
  Or.inr ⟨v.inv, ⟨h.maxHeight_ne_zero _ hv.1.1.1 hv.1.1.2, inv_mark_eq_zero hv.2.2⟩, Or.inl rfl⟩

include h hn hR h₀ h₁ hq in
/-- **The boundary points are the joined buildings of a rigid curve and a rigid block**, one above the other. -/
theorem mem_blockClasses_iff {i : Invariants H} {z : Cl H 3 (δ.δ 0).δ} : z ∈ blockClasses (IsRigid R 𝒰₀ Λ₀) (IsRigidBlock R 𝒰 Λ q₀) (IsRigid R 𝒰₁ Λ₁) i ↔ z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out := by
  refine and_congr_right fun _ => ⟨?_, fun hz => ?_⟩
  · rintro ⟨x, hx, M, rfl⟩
    obtain ⟨f⟩ := toCl_eq_iff.1 (toCl_out (joinOut x M).toCl).symm
    refine IsBlockFace.iso ?_ f
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.isBlockFace_join_upp hn hR x.1.2 x.2.2 h1 h2 M
    · exact h.isBlockFace_join_low hn hR x.1.2 x.2.2 h2 h1 M
  · have hm := h.isMarked hz.1
    have hs := ((h.solution_iff _ hm (h.ncard_mark_eq hz.1)).1 hz.1).1.stdCyl
    -- the pair of the representatives
    have key : ∀ (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u), (∀ a, ¬ v.data.IsTrivialCyl a) → (∀ a, ¬ u.data.IsTrivialCyl a) → Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) z.out) →
        ∃ x : ClOne δ × ClOne δ, Nonempty (Building.Iso v x.1.1.out) ∧ Nonempty (Building.Iso u x.2.1.out) ∧ ∃ M : PMatching x.1.1.out x.2.1.out, (joinOut x M).toCl = z := fun v u hv hu M nv nu ⟨e⟩ => by
      obtain ⟨fv⟩ := toCl_eq_iff.1 (toCl_out v.toCl).symm
      obtain ⟨fu⟩ := toCl_eq_iff.1 (toCl_out u.toCl).symm
      obtain ⟨a⟩ := nonempty_iso_floorBlock_of_iso e.symm (Nat.zero_le _) (Nat.zero_le _)
      obtain ⟨b⟩ := floorBlock_join_low hv hu M nv
      obtain ⟨a'⟩ := nonempty_iso_floorBlock_of_iso e.symm (i := 1) hz.2.2.1.ge le_rfl
      obtain ⟨b'⟩ := floorBlock_join_upp hv hu M nu
      obtain ⟨M', ⟨e'⟩⟩ := exists_join_iso_floorBlock (fv.top.trans hv) (fu.top.trans hu) hz.2.2.1 hs hm.no_cyl ((a.trans b).trans fv) ((a'.trans b').trans fu)
      exact ⟨(⟨v.toCl, fv.top.trans hv⟩, ⟨u.toCl, fu.top.trans hu⟩), ⟨fv⟩, ⟨fu⟩, M', (toCl_eq_iff.2 ⟨e'⟩).trans (toCl_out z)⟩
    rcases h.exists_join_of_isBlockFace hn hR h₀ h₁ hq hz with ⟨v, β, hv, hu, M, r1, r2, e⟩ | ⟨β, u, hv, hu, M, r1, r2, e⟩
    · obtain ⟨x, ⟨f⟩, ⟨g⟩, hx⟩ := key v β hv hu M (not_isTrivialCyl_of_conn hv r1.2.1) (h.not_isTrivialCyl_of_top r2.1 hu) e
      exact ⟨x, Or.inl ⟨r1.iso f, r2.iso g⟩, hx⟩
    · obtain ⟨x, ⟨f⟩, ⟨g⟩, hx⟩ := key β u hv hu M (h.not_isTrivialCyl_of_top r1.1 hv) (not_isTrivialCyl_of_conn hu r2.2.1) e
      exact ⟨x, Or.inr ⟨r1.iso f, r2.iso g⟩, hx⟩

include h hn hR h₀ h₁ hq in
/-- **Finitely many boundary points with a given invariant**, for a generic value `q₀`. -/
theorem finite_blockFaces (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hg : IsGenericValue R 𝒰 Λ q₀) (i : Invariants H) : {z : Cl H 3 (δ.δ 0).δ | z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out}.Finite := by
  obtain ⟨C, hC⟩ := hc.exists_join_bounds (δ := δ) hN i
  let B : Set (Cl H 3 (δ.δ 0).δ) := {z | IsRigidBlock R 𝒰 Λ q₀ z.out ∧ totalPeriod z.out.inv.2.2 ≤ C ∧ z.out.inv.1.1 ≤ C ∧ -(z.out.inv.1.2.1 : ℝ) ≤ C}
  have hB : B.Finite := h.finite_le hc hN hn hR hg C
  have h2 : ∀ x : Cl H 3 (δ.δ 0).δ × Cl H 3 (δ.δ 0).δ, {z : Cl H 3 (δ.δ 0).δ | ∃ (h1 : x.1.out.data.top = 0) (h2 : x.2.out.data.top = 0) (M : PMatching x.1.out x.2.out), (join le_rfl (δ.δ 0).pos (δ.δ 0).lt h1 h2 M).toCl = z}.Finite := fun x => by
    by_cases h3 : x.1.out.data.top = 0 ∧ x.2.out.data.top = 0
    · have := PMatching.finite le_rfl (δ.δ 0).pos (δ.δ 0).lt x.1.out x.2.out
      refine (finite_range fun M : PMatching x.1.out x.2.out => (join le_rfl (δ.δ 0).pos (δ.δ 0).lt h3.1 h3.2 M).toCl).subset ?_
      rintro _ ⟨-, -, M, rfl⟩
      exact ⟨M, rfl⟩
    · exact finite_empty.subset fun z ⟨h4, h5, _⟩ => h3 ⟨h4, h5⟩
  refine ((((h₀.finite_rigid_le hc hN hn hR C).prod hB).union (hB.prod (h₁.finite_rigid_le hc hN hn hR C))).biUnion fun x _ => h2 x).subset fun z hz => ?_
  obtain ⟨hi, x, hx, M, hM⟩ := (h.mem_blockClasses_iff hn hR h₀ h₁ hq).2 hz
  obtain ⟨f⟩ := toCl_eq_iff.1 (hM.trans (toCl_out z).symm)
  have hi' : (joinOut x M).inv = i := (inv_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm.trans hi
  refine mem_iUnion₂.2 ⟨(x.1.1, x.2.1), ?_, x.1.2, x.2.2, M, hM⟩
  rcases hx with ⟨r1, r2⟩ | ⟨r1, r2⟩
  · obtain ⟨c1, c2⟩ := hC _ _ x.1.2 x.2.2 M (h₀.isHolOrMarked r1) (h.isHolOrMarked r2.1) hi'
    exact Or.inl ⟨⟨r1, c1⟩, r2, c2⟩
  · obtain ⟨c1, c2⟩ := hC _ _ x.1.2 x.2.2 M (h.isHolOrMarked r1.1) (h₁.isHolOrMarked r2) hi'
    exact Or.inr ⟨⟨r1, c1⟩, r2, c2⟩

end MarkedPerturbation

end SFT
