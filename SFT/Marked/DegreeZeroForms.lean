import SFT.Marked.EvaluationForms
import SFT.Marked.SplitWords

/-!
# The forms `Ω_w` of degree zero

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 2.2. Let all letters of the word `w = i₁ … i_r` be functions `Θ_i` on `Q`. Then `Ω_w` is a function of the values at the marked points.

* `multValue φ w s = ∑_σ φ_{i₁}(q_{σ(1)}) ⋯ φ_{i_r}(q_{σ(r)})` for a multiset `s = {q_1, …, q_r}` of points and functions `φ_i`; `multValue_eq`: each numbering of `s` can be used.
* **`multValue_add`**: for `s = s₁ + s₂` it is the sum of the products `multValue φ (w|_S) s₂ · multValue φ (w|_{Sᶜ}) s₁` over the sets `S` of places of `w`.
* **`evalForm_zero`**: if `deg w = 0`, the value of `Ω_w` at a building is `multValue` of the values at its marked points.
* **`multValue_join`**: for a building with two floors it is the sum over the distributions of the letters over the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

/-! ## 1. The sums for a multiset of points -/

section Mult

variable {ι : Type*} {q : Type*} (φ : ι → q → ℝ)

/-- **The sum over the bijections** of the letters of `w` with the points of `s`. -/
def multValue (w : List ι) (s : Multiset q) : ℝ := wordSum (fun i (j : Fin s.toList.length) => φ i (s.toList.get j)) w Finset.univ

theorem multValue_eq (w : List ι) {r : ℕ} (e : Fin r → q) {s : Multiset q} (hs : s = Finset.univ.val.map e) : multValue φ w s = wordSum (fun i j => φ i (e j)) w Finset.univ := by
  have h1 : (Finset.univ.val.map s.toList.get : Multiset q) = s := by
    conv_rhs => rw [← Multiset.coe_toList s, ← List.map_get_finRange s.toList]
    rfl
  have h2 : s.toList.length = r := by
    have := congrArg Multiset.card hs
    simpa using this
  have key : ∀ {n : ℕ} (f : Fin n → q), n = r → (Finset.univ.val.map f : Multiset q) = Finset.univ.val.map e → wordSum (fun i j => φ i (f j)) w Finset.univ = wordSum (fun i j => φ i (e j)) w Finset.univ := by
    rintro n f rfl h
    obtain ⟨τ, hτ⟩ := exists_perm_of_map_eq h
    rw [wordSum_univ_equiv (fun i j => φ i (e j)) τ w]
    simp only [hτ]
  exact key _ h2 (h1.trans hs)

theorem shuffleExp_zero (w : List ι) (c : Fin w.length → Bool) : shuffleExp (fun _ : ι => 0) w c = 0 := by
  rw [Weyl.shuffleExp_eq_sum]; simp

/-- **The distribution of the points over two sets.** -/
theorem multValue_add (w : List ι) (s₁ s₂ : Multiset q) : multValue φ w (s₁ + s₂) =
    ∑ S : Finset (Fin w.length), multValue φ (Weyl.restrictWord w S) s₂ * multValue φ (Weyl.restrictWord w Sᶜ) s₁ := by
  classical
  obtain ⟨n₁, e₁, h₁⟩ : ∃ (n : ℕ) (e : Fin n → q), s₁ = Finset.univ.val.map e := ⟨_, s₁.toList.get, by
    conv_lhs => rw [← Multiset.coe_toList s₁, ← List.map_get_finRange s₁.toList]
    rfl⟩
  obtain ⟨n₂, e₂, h₂⟩ : ∃ (n : ℕ) (e : Fin n → q), s₂ = Finset.univ.val.map e := ⟨_, s₂.toList.get, by
    conv_lhs => rw [← Multiset.coe_toList s₂, ← List.map_get_finRange s₂.toList]
    rfl⟩
  have hU : (Finset.univ : Finset (Fin n₁ ⊕ Fin n₂)) = Finset.univ.map Embedding.inl ∪ Finset.univ.map Embedding.inr := by
    ext j; rcases j with j | j <;> simp
  have hdis : Disjoint (Finset.univ.map (Embedding.inl : Fin n₁ ↪ Fin n₁ ⊕ Fin n₂)) (Finset.univ.map Embedding.inr) := by
    refine Finset.disjoint_left.2 fun j h1 h2 => ?_
    obtain ⟨j1, -, rfl⟩ := Finset.mem_map.1 h1
    obtain ⟨j2, -, h3⟩ := Finset.mem_map.1 h2
    exact Sum.inr_ne_inl h3
  have h3 : s₁ + s₂ = Finset.univ.val.map (Sum.elim e₁ e₂ ∘ finSumFinEquiv.symm) := by
    rw [← Multiset.map_map, show (Finset.univ.val.map finSumFinEquiv.symm : Multiset (Fin n₁ ⊕ Fin n₂)) = Finset.univ.val from ?_, ← Finset.univ_disjSum_univ, h₁, h₂]
    · simp [Finset.disjSum, Multiset.disjSum]
    · rw [← Equiv.coe_toEmbedding, ← Finset.map_val, Finset.map_univ_equiv]
  rw [multValue_eq φ w _ h3]
  have h4 := wordSum_univ_equiv (fun i (j : Fin (n₁ + n₂)) => φ i ((Sum.elim e₁ e₂ ∘ finSumFinEquiv.symm) j)) finSumFinEquiv w
  simp only [Function.comp, Equiv.symm_apply_apply] at h4
  refine h4.trans ?_
  rw [hU, wordSum_union (d := fun _ => 0) (a := fun i j => φ i (Sum.elim e₁ e₂ j)) (fun i j y z => by simp [mul_comm]) w hdis]
  let ec : Finset (Fin w.length) ≃ (Fin w.length → Bool) := ⟨Weyl.placeColour, fun c => Finset.univ.filter fun i => c i = false, fun S => by ext i; simp [Weyl.placeColour], fun c => by funext i; simp [Weyl.placeColour]⟩
  rw [← Equiv.sum_comp ec]
  refine Finset.sum_congr rfl fun S _ => ?_
  change (-1 : ℝ) ^ shuffleExp (fun _ => 0) w (Weyl.placeColour S) • _ = _
  rw [shuffleExp_zero, pow_zero, one_smul, wordSum_map, wordSum_map, multValue_eq φ _ e₂ h₂, multValue_eq φ _ e₁ h₁, mul_comm, ← Weyl.subword_placeColour_false, ← Weyl.subword_placeColour_true]
  rfl

theorem multValue_eq_zero_of_card (w : List ι) (s : Multiset q) (h : w.length ≠ Multiset.card s) : multValue φ w s = 0 :=
  wordSum_eq_zero_of_length _ _ _ (by simpa using h)

end Mult

/-! ## 2. Forms of degree zero -/

section Alt

variable {ι : Type*} {d : ι → ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] {Y : Type*} [DecidableEq Y]

theorem ofAlt_eq_algebraMap {k : ℕ} (hk : k = 0) (a : M [⋀^Fin k]→ₗ[ℝ] ℝ) : ofAlt k a = algebraMap ℝ (AltAlg M) (a fun _ => 0) := by
  subst hk
  have h1 : a = (a fun _ => 0) • (altOne : M [⋀^Fin 0]→ₗ[ℝ] ℝ) := by
    ext v
    rw [Subsingleton.elim v fun _ => 0]
    exact (mul_one _).symm
  conv_lhs => rw [h1]
  rw [map_smul, ofAlt_altOne, Algebra.algebraMap_eq_smul_one]

theorem wordSum_eq_algebraMap (a : ∀ i, Y → M [⋀^Fin (d i)]→ₗ[ℝ] ℝ) : ∀ (w : List ι) (S : Finset Y), wordDeg d w = 0 →
    wordSum (fun i y => ofAlt (d i) (a i y)) w S = algebraMap ℝ (AltAlg M) (wordSum (fun i y => a i y fun _ => 0) w S)
  | [], S, _ => by rw [wordSum_nil, wordSum_nil]; split_ifs <;> simp
  | i :: w, S, h => by
    rw [wordDeg_cons] at h
    rw [wordSum_cons, wordSum_cons, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, ofAlt_eq_algebraMap (by omega), wordSum_eq_algebraMap a w _ (by omega)]

theorem altWord_zero (a : ∀ i, Y → M [⋀^Fin (d i)]→ₗ[ℝ] ℝ) (w : List ι) (S : Finset Y) (h : wordDeg d w = 0) : (altWord a w S fun _ => 0) = wordSum (fun i y => a i y fun _ => 0) w S := by
  have h1 := (ofAlt_altWord a w S).trans (wordSum_eq_algebraMap a w S h)
  rw [ofAlt_eq_algebraMap h, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← ofAlt_altOne, ← map_smul, ← map_smul] at h1
  have h2 := congrArg (fun f : M [⋀^Fin 0]→ₗ[ℝ] ℝ => f fun _ => 0) (ofAlt_injective 0 h1)
  exact (mul_one _).symm.trans (h2.trans (mul_one _))

end Alt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}
  {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i))

/-- The function `Θ_i` for a letter of degree `0`. (For a letter of positive degree it is `0`.) -/
def zeroPartOf (i : ι) (p : Q) : ℝ := Θ i p fun _ => 0

/-- **The value of `Ω_w` for a word of degree `0`** at the buildings with the values `markMultiset`. -/
theorem evalForm_zero (R : CRRep δ) {w : List ι} (hw : wordDeg d w = 0) {x : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    (evalForm R Θ w x fun _ => 0) = multValue (zeroPartOf Θ) w α.markMultiset := by
  classical
  obtain ⟨T⟩ := isFiniteValued_markValues R (R.S.A.X.PObj.levelVal 1 x)
  have h1 := T.values _ T.mem
  rw [markValues_eq R hx] at h1
  have h2 : α.markMultiset = Finset.univ.val.map fun j => (T.e j (R.S.A.X.PObj.levelVal 1 x)).down := by
    have := congrArg (Multiset.map ULift.down) h1
    rw [Multiset.map_map, Multiset.map_map] at this
    exact (Multiset.map_id' _).symm.trans this
  rw [evalForm, wordForm_eq _ _ _ T x T.mem, Numbering.form, altWord_zero _ _ _ hw, multValue_eq _ w _ h2]
  refine wordSum_congr _ _ fun i j _ => ?_
  have key : ∀ (y : (QPoly E Q).Level 1) (p : ULift.{1} Q), (QPoly E Q).levelVal 1 y = p → (formFamily Homeomorph.ulift.{1} (Θ i) y fun _ => 0) = zeroPartOf Θ i p.down := by
    rintro y _ rfl
    refine (AlternatingMap.compLinearMap_apply _ _ _).trans ?_
    simp only [map_zero]
    rfl
  refine Eq.trans ?_ (key _ _ (MPolyfold.levelVal_levelMk _ _ ((T.smooth j).mapsTo_levelSet 1 ⟨T.mem, levelVal_mem x⟩)))
  refine (AlternatingMap.compLinearMap_apply _ _ _).trans ?_
  simp only [map_zero]

/-- **Two floors.** The value at a joined building is the sum over the sets `S` of the letters on the lower floor `v`. -/
theorem multValue_join (φ : ι → Q → ℝ) (w : List ι) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : Building.PMatching v u) : multValue φ w (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).markMultiset =
    ∑ S : Finset (Fin w.length), multValue φ (Weyl.restrictWord w S) v.markMultiset * multValue φ (Weyl.restrictWord w Sᶜ) u.markMultiset := by
  rw [Building.markMultiset_join, multValue_add]

theorem wordDeg_restrictWord {w : List ι} (hw : wordDeg d w = 0) (S : Finset (Fin w.length)) : wordDeg d (Weyl.restrictWord w S) = 0 := by
  have h := wordDeg_subword_add (d := d) w (Weyl.placeColour S)
  rw [Weyl.subword_placeColour_false] at h
  omega

end SFT
