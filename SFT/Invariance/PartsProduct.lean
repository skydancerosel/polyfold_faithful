import SFT.Invariance.DecompositionPartValue
import SFT.Invariance.SplitProduct
import SFT.Invariance.SphereCollar

/-!
# The collar formula of a building over its parts `b_i ⊔ c`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 16 and 18.

Let `α` be a building with one floor and a marked sphere `c`, and `D` an exact decomposition of `α` into buildings `β_b`, one of which, `β_a`, has a marked sphere. For every component `i ≠ c` of `α` let the part `b_i ⊔ c` of `α` be decomposed into parts of the buildings `β_b`.

* `Decomposition.exists_unique_part`, `Decomposition.exists_unique_comp`: every building `β_b`, `b ≠ a`, and every component of `β_a` besides the sphere belongs to exactly one of the parts of `α`.
* **`Decomposition.isCollarValue_parts`**: if the value at `β_a` and at its parts is the product over the components, and the values at the parts `b_i ⊔ c` of `α` are given by the collar formula, then so is the product of these values.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

/-- The products over the classes of a partition. -/
theorem prod_of_unique {I J : Type*} [Fintype I] [Fintype J] {M : Type*} [CommMonoid M] (q : I → J → Prop) (s : J → Prop) [∀ i, DecidablePred (q i)] [DecidablePred s] (h1 : ∀ i j, q i j → s j) (h2 : ∀ j, s j → ∃! i, q i j) (g : J → M) :
    ∏ i, ∏ j with q i j, g j = ∏ j with s j, g j := by
  simp only [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hs : s j
  · obtain ⟨i, hi, hu⟩ := h2 j hs
    rw [if_pos hs, Finset.prod_eq_single i (fun i' _ h => if_neg fun h' => h (hu i' h')) fun h => absurd (Finset.mem_univ i) h, if_pos hi]
  · rw [if_neg hs]
    exact Finset.prod_eq_one fun i _ => if_neg fun h => hs (h1 i j h)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

namespace Decomposition

variable {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} {D : Decomposition ρ L d β α}

/-- Every component of a building `β_b` has points of small depth. -/
theorem exists_shallow_pieceOf {M : ℝ} (hM : 0 < M) (b : K) (y : (β b).dom.S) : ∃ y', (β b).dom.pieceOf y' = (β b).dom.pieceOf y ∧ (⟨b, y'⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := by
  by_cases h : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M
  · exact ⟨y, rfl, h⟩
  · change ¬ ∀ e ∈ freeEnds β, _ → _ at h
    push Not at h
    obtain ⟨e, he, hp, -⟩ := h
    obtain ⟨y', h1, h2, h3⟩ := exists_of_mem_endDiscs hp
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
    obtain rfl := eq_of_heq h1
    have h4 : IsPreconnected ((D.φ e).symm '' Metric.ball 0 1) := ((convex_ball (0 : ℂ) 1).isPreconnected).image _ ((D.φ e).continuousOn_symm.mono fun z hz => mem_target_of_isDiscs D.discs he (mem_ball_zero_iff.1 hz))
    have h5 : ‖expPolar ((M / 2, 0) : ℝ × ℝ)‖ < 1 := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by change -2 * Real.pi * (M / 2) < 0; nlinarith [Real.pi_pos])
    refine ⟨_, ?_, polar_shallow he (z := (M / 2, 0)) (by change 0 < M / 2; linarith) (by change M / 2 < M; linarith)⟩
    have h6 : (β e.1).dom.polar (D.φ e) (M / 2, 0) ∈ connectedComponent y := h4.subset_connectedComponent ⟨_, mem_ball_zero_iff.2 h3, (D.φ e).left_inv h2⟩ ⟨_, mem_ball_zero_iff.2 h5, rfl⟩
    exact ((β e.1).dom.isClopen_piece ((β e.1).dom.pieceOf y)).connectedComponent_subset rfl h6

variable (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (h : α.IsMarked) {a : K} (hm : (β a).IsMarked)
include hD hL hρ h hm

/-- The points of the marked sphere of `β_a` have small depth and are mapped to the marked sphere of `α`. -/
theorem sphere_mem {y : (β a).dom.S} (hy : (β a).dom.pieceOf y = sphereIdx hm) (M : ℝ) : (⟨a, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M ∧ α.dom.pieceOf (D.Θ ⟨a, y⟩) = sphereIdx h := by
  obtain ⟨x, hx, -⟩ := hm.exists_sphere le_rfl (δ.δ 0).pos
  have h1 : y ∈ connectedComponent x := by rw [← connSet_sphereIdx hm hx]; exact hy
  refine ⟨fun e he hp => (notMem_disc_of_sphere hm hx h1 he hp).elim, ?_⟩
  have h2 : D.Θ ⟨a, x⟩ ∈ α.data.sphereMark := Decomposition.mem_sphereMark hD hL hρ hm hx
  have h3 : D.Θ ⟨a, y⟩ ∈ connectedComponent (D.Θ ⟨a, x⟩) := (image_sphere hD hL hm hx).subset ⟨y, h1, rfl⟩
  rw [← connSet_sphereIdx h h2] at h3
  exact h3

/-- **Only points of the marked sphere of `β_a` are mapped to the marked sphere of `α`**. -/
theorem of_sphere {p : Σ b, (β b).dom.S} (hp : p ∈ D.shallow (L + 4)) (h1 : α.dom.pieceOf (D.Θ p) = sphereIdx h) : ∃ y, (β a).dom.pieceOf y = sphereIdx hm ∧ p = ⟨a, y⟩ := by
  obtain ⟨x, hx, -⟩ := hm.exists_sphere le_rfl (δ.δ 0).pos
  have h2 : D.Θ ⟨a, x⟩ ∈ α.data.sphereMark := Decomposition.mem_sphereMark hD hL hρ hm hx
  have h3 : D.Θ p ∈ connectedComponent (D.Θ ⟨a, x⟩) := by rw [← connSet_sphereIdx h h2]; exact h1
  obtain ⟨y, hy, h4⟩ := (image_sphere hD hL hm hx).superset h3
  have h5 : (β a).dom.pieceOf y = sphereIdx hm := by rw [← connSet_sphereIdx hm hx] at hy; exact hy
  exact ⟨y, h5, (hD.shallow_injOn hL (sphere_mem hD hL hρ h hm h5 _).1 hp h4).symm⟩

section Parts

variable {K' : {i : α.dom.PieceIdx // i ≠ sphereIdx h} → Type} {f : ∀ i, K' i → K} {W : ∀ i k, Set (β (f i k)).dom.S} (P : ∀ i, D.PartOf (withSphere h i.1) (f i) (W i))
include P

/-- A point of small depth off the marked sphere belongs to exactly one part. -/
theorem existsUnique_part {p : Σ b, (β b).dom.S} (hp : p ∈ D.shallow (L + 4)) (h1 : ¬ ∃ y, (β a).dom.pieceOf y = sphereIdx hm ∧ p = ⟨a, y⟩) : ∃! i, ∃ k, ∃ y ∈ W i k, (⟨f i k, y⟩ : Σ b, (β b).dom.S) = p := by
  have h2 : α.dom.pieceOf (D.Θ p) ≠ sphereIdx h := fun h2 => h1 (of_sphere hD hL hρ h hm hp h2)
  refine ⟨⟨_, h2⟩, ((P _).shallow p hp).1 (Or.inl rfl), fun i hi => ?_⟩
  rcases ((P i).shallow p hp).2 hi with h3 | h3
  · exact Subtype.ext (Eq.symm h3)
  · exact absurd h3 h2

/-- **Every building `β_b`, `b ≠ a`, belongs to exactly one part.** -/
theorem exists_unique_part (hW : ∀ i k, f i k ≠ a → W i k = univ) {b : K} (hb : b ≠ a) : ∃! i, ∃ k, f i k = b := by
  obtain ⟨y, -, -⟩ := (β b).isBuilding.nontrivial 0 (Nat.zero_le _)
  obtain ⟨y', -, h1⟩ := exists_shallow_pieceOf (D := D) (M := L + 4) (by linarith) b y
  obtain ⟨i, ⟨k, z, -, h2⟩, h3⟩ := existsUnique_part hD hL hρ h hm P h1 fun ⟨_, _, h⟩ => hb (Sigma.mk.inj h).1
  refine ⟨i, ⟨k, (Sigma.mk.inj h2).1⟩, fun i' ⟨k', hk'⟩ => h3 i' ⟨k', ?_⟩⟩
  subst hk'
  exact ⟨y', by rw [hW i' k' hb]; exact mem_univ _, rfl⟩

/-- **Every component of `β_a` besides the sphere belongs to exactly one part.** -/
theorem exists_unique_comp {c : ∀ i, K' i} (hc : ∀ i, f i (c i) = a) (ht : (β a).data.top = 0) {j : (β a).dom.PieceIdx} (hj : j ≠ sphereIdx hm) :
    ∃! i, ∀ y, (β a).dom.pieceOf y = j → ∃ y' ∈ W i (c i), (⟨f i (c i), y'⟩ : Σ b, (β b).dom.S) = ⟨a, y⟩ := by
  obtain ⟨y₀, h0⟩ := (β a).exists_pieceOf j
  obtain ⟨y₁, h1, h2⟩ := exists_shallow_pieceOf (D := D) (M := L + 4) (by linarith) a y₀
  obtain ⟨i, ⟨k, z, hz, h3⟩, h4⟩ := existsUnique_part hD hL hρ h hm P h2 fun ⟨y, h5, h6⟩ => by
    obtain rfl := eq_of_heq (Sigma.mk.inj h6).2
    exact hj (h0.symm.trans (h1.symm.trans h5))
  refine ⟨i, fun y hy => ?_, fun i' h' => ?_⟩
  · obtain rfl : k = c i := (P i).inj ((Sigma.mk.inj h3).1.trans (hc i).symm)
    have key : ∀ b, ∀ hb : b = a, ∀ (z : (β b).dom.S) (W : Set (β b).dom.S), (β b).data.IsPart W 0 0 → z ∈ W → (⟨b, z⟩ : Σ b, (β b).dom.S) = ⟨a, y₁⟩ → ∃ y' ∈ W, (⟨b, y'⟩ : Σ b, (β b).dom.S) = ⟨a, y⟩ := by
      rintro b rfl z W hW hz h
      obtain rfl := eq_of_heq (Sigma.mk.inj h).2
      exact ⟨y, NodedSurface.mem_of_pieceOf_eq hW.clopen (node_of_isPart ht hW) ((h1.trans h0).trans hy.symm) hz, rfl⟩
    exact key _ (hc i) z _ ((P i).hW _) hz h3
  · obtain ⟨y', a1, a2⟩ := h' y₁ (h1.trans h0)
    exact h4 i' ⟨_, y', a1, a2⟩

/-- The marked points of the sphere of `β_a` belong to all parts. -/
theorem mark_mem_part {c : ∀ i, K' i} (hc : ∀ i, f i (c i) = a) (i) : ∀ x ∈ (β (f i (c i))).data.sphereMark, x ∈ W i (c i) := by
  intro x hx
  have key : ∀ b, b = a → ∀ x ∈ (β b).data.sphereMark, (⟨b, x⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) ∧ α.dom.pieceOf (D.Θ ⟨b, x⟩) = sphereIdx h := by
    rintro b rfl x hx
    exact sphere_mem hD hL hρ h hm (pieceOf_eq_sphereIdx hm hx) _
  obtain ⟨h1, h2⟩ := key _ (hc i) x hx
  obtain ⟨k, y, hy, h3⟩ := ((P i).shallow _ h1).1 (Or.inr h2)
  obtain ⟨h4, h5⟩ := Sigma.mk.inj h3
  obtain rfl := (P i).inj h4
  exact eq_of_heq h5 ▸ hy

end Parts

end Decomposition

/-! ## 2. The value -/

/-- The connected parts are finitely many. -/
local instance pieceIdxFintypeParts (X : NodedSurface) : Fintype X.PieceIdx := Fintype.ofFinite _

variable {𝒟 : Position × BClass H → ClassData δ}

open Classical in
/-- The value at a part of `β_a` is the product over the components in this part. -/
theorem value_at_block {K : Type} {β : K → Building H 3 (δ.δ 0).δ} {eb : ∀ b, (β b).Forms} {a b : K} (hb : b = a) (hm : (β a).IsMarked) (ht : (β a).data.top = 0) {W : Set (β b).dom.S} (hp : (β b).data.IsPart W 0 0) (hW : ∀ x ∈ (β b).data.sphereMark, x ∈ W) {Λ' : FormSpace δ → ℚ≥0}
    (hv : ∀ h' : (Building.part hp).IsMarked, IsBlockProductFor 𝒟 Λ' h' (Nat.sub_self _)) :
    (¬ SphereZero (eb a) → Λ' (formClass (Building.part hp) (resPart hp (eb b))) = 0) ∧ (SphereZero (eb a) → Λ' (formClass (Building.part hp) (resPart hp (eb b))) =
      ∏ j with j ≠ sphereIdx hm ∧ ∀ y, (β a).dom.pieceOf y = j → ∃ y' ∈ W, (⟨b, y'⟩ : Σ b, (β b).dom.S) = ⟨a, y⟩, compVal 𝒟 hm ht (eb a) j) := by
  subst hb
  have h' : (Building.part hp).IsMarked := hm.part _ hW fun x _ => hm.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x
  have h1 := hv h' (resPart hp (eb b))
  rw [sphereZero_resPart hp hW] at h1
  refine ⟨fun h2 => by rw [h1, if_neg h2], fun h2 => ?_⟩
  rw [h1, if_pos h2]
  refine (prod_compVal_part hm ht hp hW h' (Nat.sub_self _) (eb b)).trans (Finset.prod_congr (Finset.filter_congr fun j _ => and_congr_right fun _ => ?_) fun _ _ => rfl)
  exact ⟨fun h3 y hy => ⟨y, h3 hy, rfl⟩, fun h3 y hy => by
    obtain ⟨y', h4, h5⟩ := h3 y hy
    exact eq_of_heq (Sigma.mk.inj h5).2 ▸ h4⟩

/-- The value at a part which is everything. -/
theorem value_at_whole {K : Type} {β : K → Building H 3 (δ.δ 0).δ} {eb : ∀ b, (β b).Forms} {b : K} {W : Set (β b).dom.S} (hp : (β b).data.IsPart W 0 0) (hW : W = univ) : formClass (Building.part hp) (resPart hp (eb b)) = formClass (β b) (eb b) :=
  (formClass_part hp hW (eb b)).2

namespace Decomposition

variable {K : Type} [Fintype K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} {D : Decomposition ρ L d β α}

open Classical in
/-- **The collar formula for `α` from those for the parts `b_i ⊔ c`.** Let `Λ_a` be the product over the components at `β_a`, and `Λ'_i` at the part of `β_a` which belongs to `b_i ⊔ c`; for the other buildings `β_b` let the functions be the same. If the values at the parts `b_i ⊔ c` of `α` are given by the collar formula for the restricted decompositions, then the product of these values, and `0` if `e` does not vanish on the marked sphere, is the value of the collar formula at `(α, e)`. -/
theorem isCollarValue_parts (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hβ : ∀ b, (β b).IsPlain) (hα : α.IsPlain) (h : α.IsMarked) (ht : α.data.top = 0) {a : K} (hm : (β a).IsMarked) (hta : (β a).data.top = 0) (hne : ∃ i, i ≠ sphereIdx h)
    {K' : {i : α.dom.PieceIdx // i ≠ sphereIdx h} → Type} [∀ i, Fintype (K' i)] {f : ∀ i, K' i → K} {W : ∀ i k, Set (β (f i k)).dom.S} (P : ∀ i, D.PartOf (withSphere h i.1) (f i) (W i)) {d' : ∀ i, K' i → DiscFam δ} (hd : ∀ i, (P i).Discs (d' i))
    {c : ∀ i, K' i} (hc : ∀ i, f i (c i) = a) (hW : ∀ i k, f i k ≠ a → W i k = univ) {Λ : K → FormSpace δ → ℚ≥0} {Λ' : ∀ i, K' i → FormSpace δ → ℚ≥0} (hΛ : ∀ i k, f i k ≠ a → Λ' i k = Λ (f i k))
    (hv : IsBlockProductFor 𝒟 (Λ a) hm hta) (hv' : ∀ i, ∀ h' : ((P i).bld (c i)).IsMarked, IsBlockProductFor 𝒟 (Λ' i (c i)) h' (Nat.sub_self _)) {e : α.Forms}
    (h1 : ∀ i, ((P i).restr hβ hρ hα (hd i) hD hL).IsCollarValue (Λ' i) (resPart (P i).hS e) (compVal 𝒟 h ht e i.1)) :
    D.IsCollarValue Λ e (if SphereZero e then ∏ i : {i : α.dom.PieceIdx // i ≠ sphereIdx h}, compVal 𝒟 h ht e i.1 else 0) := by
  refine isCollarValue_of_cover P hβ hρ hα hd hD hL (fun x => ?_) (fun hz eb heb => ?_) (fun hz eb heb => ?_) h1
  · by_cases hx : α.dom.pieceOf x = sphereIdx h
    · obtain ⟨i, hi⟩ := hne
      exact ⟨⟨i, hi⟩, Or.inr hx⟩
    · exact ⟨⟨_, hx⟩, Or.inl rfl⟩
  · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    rw [hv (eb a), if_neg fun h2 => hz (sphereZero hD hL hρ hm h heb h2)]
  · have key := fun i => value_at_block (𝒟 := 𝒟) (eb := eb) (hc i) hm hta ((P i).hW (c i)) (mark_mem_part hD hL hρ h hm P hc i) (hv' i)
    by_cases h2 : SphereZero (eb a)
    · -- the buildings besides `β_a`
      have h3 : ∀ i, ∏ k, Λ' i k (formClass ((P i).bld k) (resPart ((P i).hW k) (eb (f i k)))) =
          (∏ j with j ≠ sphereIdx hm ∧ ∀ y, (β a).dom.pieceOf y = j → ∃ y' ∈ W i (c i), (⟨f i (c i), y'⟩ : Σ b, (β b).dom.S) = ⟨a, y⟩, compVal 𝒟 hm hta (eb a) j) * ∏ b with b ≠ a ∧ ∃ k, f i k = b, Λ b (formClass (β b) (eb b)) := fun i => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (c i)), (key i).2 h2]
        refine congrArg _ (Finset.prod_bij (fun k _ => f i k) (fun k hk => ?_) (fun k _ k' _ hkk => (P i).inj hkk) (fun b hb => ?_) fun k hk => ?_)
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h4 => (Finset.mem_erase.1 hk).1 ((P i).inj (h4.trans (hc i).symm)), k, rfl⟩
        · obtain ⟨-, h4, k, rfl⟩ := Finset.mem_filter.1 hb
          exact ⟨k, Finset.mem_erase.2 ⟨fun h5 => h4 (h5 ▸ hc i), Finset.mem_univ _⟩, rfl⟩
        · have h4 : f i k ≠ a := fun h4 => (Finset.mem_erase.1 hk).1 ((P i).inj (h4.trans (hc i).symm))
          rw [hΛ i k h4, value_at_whole ((P i).hW k) (hW i k h4)]
      rw [Finset.prod_congr rfl fun i _ => h3 i, Finset.prod_mul_distrib, prod_of_unique _ (fun j => j ≠ sphereIdx hm) (fun _ _ h => h.1), prod_of_unique _ (fun b => b ≠ a) (fun _ _ h => h.1), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      · refine congrArg₂ _ ?_ (Finset.prod_congr (by ext; simp) fun _ _ => rfl)
        rw [hv (eb a), if_pos h2]
        exact (Finset.prod_subtype (p := fun i => i ≠ sphereIdx hm) (Finset.univ.filter fun i => i ≠ sphereIdx hm) (fun i => by simp) (compVal 𝒟 hm hta (eb a))).symm
      · intro b hb
        obtain ⟨i, h4, h5⟩ := exists_unique_part hD hL hρ h hm P hW hb
        exact ⟨i, ⟨hb, h4⟩, fun i' h6 => h5 i' h6.2⟩
      · intro j hj
        obtain ⟨i, h4, h5⟩ := exists_unique_comp hD hL hρ h hm P hc hta hj
        exact ⟨i, ⟨hj, h4⟩, fun i' h6 => h5 i' h6.2⟩
    · obtain ⟨i, hi⟩ := hne
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hv (eb a), if_neg h2]), Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : {i : α.dom.PieceIdx // i ≠ sphereIdx h})) (Finset.prod_eq_zero (Finset.mem_univ (c ⟨i, hi⟩)) ((key ⟨i, hi⟩).1 h2))]

end Decomposition

end SFT
