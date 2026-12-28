import SFT.MarkedInvariance.BlockLocalCount

/-!
# The product formula at a face with a block, with the distributions of the marked points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.4. On a face the form `τ ∧ Ω_w(b)` is a sum over the distributions of the letters of `w` on the two floors: `S` on the lower floor, the other letters on the upper floor. The factor `τ` has the degree `k` and belongs to the floor with the marked sphere.

* `splitSum w A gv gu`: the sum over `S` of `A(S) g_v(w|S) g_u(w|Sᶜ)`.
* `upperCoeff`: the signs `A(S)` for a block on the upper floor, `(-1)^{1 + k + deg w|Sᶜ} ε(S)`. `lowerCoeff`: the signs for a block on the lower floor, `(-1)^{1 + deg w|Sᶜ} (-1)^{k deg w|Sᶜ} ε(S)`. Here `ε(S)` is the sign of the distribution, and the number `1 + p`, where `p` is the degree of the form on the upper floor, comes from the orientation of the face. **`lowerCoeff_of_odd`**: if `k` is odd, the second one is `-ε(S)`.
* `splitSum_eq_sum_of_degrees`, `splitSum_eq_zero_of_degrees`: only the distributions with the degrees of the solutions on the two floors contribute.
* **`BlockGerm.product_split`**: the product formula, if the numbers of the two floors are measures near `[v]` and `[u]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open SFT.Perturbation

noncomputable section

namespace SFT

open Building

/-! ## 1. The sum over the distributions -/

section Split

variable {τ : Type*} {w : List τ} {A : Finset (Fin w.length) → ℝ} {gv gu : List τ → ℝ}

/-- The numbers `g_v`, `g_u` for the distributions `S` of the marked points, with the coefficients `A(S)`: `S` on the lower floor, the other marked points on the upper floor. -/
def splitSum (w : List τ) (A : Finset (Fin w.length) → ℝ) (gv gu : List τ → ℝ) : ℝ := ∑ S, A S * (gv (Weyl.restrictWord w S) * gu (Weyl.restrictWord w Sᶜ))

/-- The signs for a block on the upper floor. -/
def upperCoeff (d : τ → ℕ) (k : ℕ) (w : List τ) (S : Finset (Fin w.length)) : ℝ := (-1 : ℝ) ^ (1 + (k + wordDeg d (Weyl.restrictWord w Sᶜ))) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S)

/-- The signs for a block on the lower floor. -/
def lowerCoeff (d : τ → ℕ) (k : ℕ) (w : List τ) (S : Finset (Fin w.length)) : ℝ := (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * ((-1 : ℝ) ^ (k * wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S))

/-- **For an odd degree `k`** the block on the lower floor gives the sign `-ε(S)`. -/
theorem lowerCoeff_of_odd (d : τ → ℕ) {k : ℕ} (hk : Odd k) (w : List τ) (S : Finset (Fin w.length)) : lowerCoeff d k w S = -(-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) := by
  rw [lowerCoeff, pow_mul, hk.neg_one_pow, pow_add, pow_one, mul_assoc, ← mul_assoc (_ ^ _) (_ ^ _), ← mul_pow, neg_one_mul (-1 : ℝ), neg_neg, one_pow, one_mul, neg_one_mul]

/-- For an odd degree `k` the block on the upper floor gives the sign `(-1)^{deg w|Sᶜ} ε(S)`. -/
theorem upperCoeff_of_odd (d : τ → ℕ) {k : ℕ} (hk : Odd k) (w : List τ) (S : Finset (Fin w.length)) : upperCoeff d k w S = (-1 : ℝ) ^ wordDeg d (Weyl.restrictWord w Sᶜ) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) := by
  rw [upperCoeff, ← add_assoc, pow_add _ (1 + k), (odd_one.add_odd hk).neg_one_pow, one_mul]

theorem splitSum_zero (h0 : (∀ S : Finset (Fin w.length), gv (Weyl.restrictWord w S) = 0) ∨ ∀ S : Finset (Fin w.length), gu (Weyl.restrictWord w Sᶜ) = 0) : splitSum w A gv gu = 0 :=
  Finset.sum_eq_zero fun S _ => by rcases h0 with h0 | h0 <;> rw [h0 S] <;> ring

theorem splitSum_mul (c c' : ℝ) (g g' : List τ → ℝ) : splitSum w A (fun w' => c * g w') (fun w' => c' * g' w') = c * c' * splitSum w A g g' := by
  simp only [splitSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

variable {Dv Du : List τ → ℕ} {p q m : ℕ} (zv : ∀ w' : List τ, Dv w' ≠ q → gv w' = 0) (zu : ∀ w' : List τ, Du w' ≠ p → gu w' = 0)
include zv zu

open Classical in
/-- **The sum over the distributions with the degrees `p`, `q`** is the sum over all distributions. -/
theorem splitSum_eq_sum_of_degrees : splitSum w A gv gu = ∑ S, if Du (Weyl.restrictWord w Sᶜ) = p ∧ Dv (Weyl.restrictWord w S) = q then A S * (gv (Weyl.restrictWord w S) * gu (Weyl.restrictWord w Sᶜ)) else 0 := by
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · rfl
  · rcases not_and_or.1 hS with h1 | h1
    · rw [zu _ h1]; ring
    · rw [zv _ h1]; ring

theorem splitSum_eq_zero_of_degrees (hD : ∀ S : Finset (Fin w.length), Dv (Weyl.restrictWord w S) + Du (Weyl.restrictWord w Sᶜ) = m) (hpq : p + q ≠ m) : splitSum w A gv gu = 0 := Finset.sum_eq_zero fun S _ => by
  have h1 := hD S
  by_cases h2 : Dv (Weyl.restrictWord w S) = q
  · rw [zu _ (by omega)]; ring
  · rw [zv _ h2]; ring

end Split

/-! ## 2. The product formula -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {par : orbits H → ZMod 2} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ}
  {hN : H.IsNondegenerate} {Ω : BClass H → Type*} [∀ b, MeasurableSpace (Ω b)] {m : ∀ b, SignedMeasure (Ω b)} {p : ∀ b, Ω b → BldSpace δ} {B : Finset (BClass H)} {e : ℝ}
  {hv : v.data.top = 0} {hu : u.data.top = 0} {dv : Deco bp v} {du : Deco bp u} {τ : Type*} {w : List τ} {A : Finset (Fin w.length) → ℝ} {gv : List τ → Set (BldSpace δ) → ℝ} {gu : List τ → Deco bp u → Set (BldSpace δ) → ℝ}

theorem splitSum_rotated (hr : ∀ w' K', IsRotated v du fun d' => gu w' d' K') (g : List τ → ℝ) (K' : Set (BldSpace δ)) : IsRotated v du fun d' => splitSum w A g fun w' => gu w' d' K' := fun p _ j => by
  simp only [splitSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by
    have h1 := hr (Weyl.restrictWord w Sᶜ) K' p j
    simp only at h1
    rw [h1]; ring

open Classical in
/-- **The product formula near `(v, u)` with the distributions of the marked points.** The numbers `av w' K`, `au w' K'` are the measures of the two floors for the words `w'`. If the ends of `v` are good, and no odd orbit occurs twice at the ends of one sign, `av w' K` is `1/#Aut v` times the number `gv w' K` for `K` near `[v]`; otherwise it is `0`. The same holds for `u`. -/
theorem BlockGerm.product_split {odd : τ → Prop} {I : ClassIntegrals hN par odd ℝ} (hG : BlockGerm (par := par) hN Ω m p B e hv hu dv du fun K d' K' => splitSum w A (fun w' => gv w' K) fun w' => gu w' d' K')
    (hp : ∀ b (q : Ω b), ∃ α : Building H 3 (δ.δ 0).δ, p b q = buildingClass δ α ∧ α.cls = b ∧ α.HasSphere) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) {i : Invariants H} (b1 : AllGood i.2.1) (b2 : AllGood i.2.2)
    (hB : ∀ b ∈ B, b.inv = i) (hBM : ∀ M : PMatching v u, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = i → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls ∈ B)
    (wv : EndsGood v → goodWord v dv.N = I.LN v.cls ∧ goodWord v dv.P = I.LP v.cls) (wu : EndsGood u → goodWord u du.N = I.LN u.cls ∧ goodWord u du.P = I.LP u.cls) {av au : List τ → Set (BldSpace δ) → ℝ}
    (ev : GoodEnds par v.cls.1.2.2.1 ∧ GoodEnds par v.cls.1.2.2.2 → ∀ w', ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → (wt v : ℝ) * gv w' K = av w' K)
    (eu : GoodEnds par u.cls.1.2.2.1 ∧ GoodEnds par u.cls.1.2.2.2 → ∀ w', ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K' → (wt u : ℝ) * gu w' du K' = au w' K')
    (zv : ¬ (GoodEnds par v.cls.1.2.2.1 ∧ GoodEnds par v.cls.1.2.2.2) → ∀ w' K, av w' K = 0) (zu : ¬ (GoodEnds par u.cls.1.2.2.1 ∧ GoodEnds par u.cls.1.2.2.2) → ∀ w' K', au w' K' = 0) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
      (∀ b ∈ B, MeasurableSet (p b ⁻¹' floorJoinSet v.cls u.cls K K')) ∧
      ∑ b ∈ B, m b (p b ⁻¹' floorJoinSet v.cls u.cls K K') = e * ((∑ M : Weyl.PMatch (I.LP v.cls) (I.LN u.cls) with I.joinInv v.cls u.cls M = i, I.faceWeight v.cls u.cls M : ℚ) : ℝ) * splitSum w A (fun w' => av w' K) fun w' => au w' K' := by
  refine hG.product hp nv nu b1 b2 hB hBM wv wu (val := fun K K' => splitSum w A (fun w' => av w' K) fun w' => au w' K') (fun hg => ?_) fun hg K K' => ?_
  · choose Ev e1 e2 using ev hg.1
    choose Eu e3 e4 using eu hg.2
    refine ⟨⋂ S : Finset (Fin w.length), Ev (Weyl.restrictWord w S), iInter_mem.2 fun S => e1 _, ⋂ S : Finset (Fin w.length), Eu (Weyl.restrictWord w Sᶜ), iInter_mem.2 fun S => e3 _, fun K hK K' hK' mK mK' => ?_⟩
    refine (splitSum_mul _ _ _ _).symm.trans (Finset.sum_congr rfl fun S _ => ?_)
    beta_reduce
    rw [e2 _ K (hK.trans (iInter_subset _ S)) mK, e4 _ K' (hK'.trans (iInter_subset _ S)) mK']
  · rcases not_and_or.1 hg with h1 | h1
    · exact splitSum_zero (Or.inl fun S => zv h1 _ K)
    · exact splitSum_zero (Or.inr fun S => zu h1 _ K')

end SFT
