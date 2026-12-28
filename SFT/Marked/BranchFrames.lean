import SFT.Marked.FrameProduct
import SFT.Marked.BranchProduct

/-!
# The weighted oriented tangent spaces of the sheets of a face as products

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.8, 9.3.10 and Section 9.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 18.4.

* `exists_sheet_of_sum`: if the sums over the sheets through a point are the sums over the branches, every branch is the oriented tangent space of a sheet.
* **`sum_frames_eq_prod`**: let the weighted oriented branches at `x` be the products of those at `x₀` and `x₁` (`IsBranchProduct`), and let sheets through the three points be given whose weighted oriented tangent spaces are those of the branches. Then, read in charts at `x₀` and `x₁`,
  the weighted oriented tangent spaces of the sheets through `x` are the products of those of the sheets through `x₀` and through `x₁`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid Polyfold.SBLocalization Polyfold.Linearization15 Polyfold.StrongBundle
open scoped NNRat

noncomputable section

universe u

namespace SFT

variable {A : SEP.{u}} {f : A.Obj → A.W} {Λ : A.W → ℚ≥0}

/-- The operators at `x`. -/
abbrev OpAt (A : SEP.{u}) (x : A.X.PObj.Level 1) := A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}

open Classical in
/-- Every branch is the oriented tangent space of a sheet, if the sums of all functions agree. -/
theorem exists_sheet_of_sum {ι : Type*} [Fintype ι] {x : A.X.PObj.Level 1} {N : ι → Set A.Obj} {σ : ι → ℚ} {t : ι → A.X.PObj.OrTangent} {g : OpAt A x → A.X.PObj.OrTangent}
    (h : ∀ F : A.X.PObj.OrTangent → ℚ, (∑ i, if A.X.PObj.levelVal 1 x ∈ N i then σ i * F (t i) else 0) = (linearization f Λ x).sum fun L q => (q : ℚ) * F (g L)) {L : OpAt A x} (hL : L ∈ (linearization f Λ x).support) :
    ∃ i, A.X.PObj.levelVal 1 x ∈ N i ∧ t i = g L := by
  by_contra hc
  push Not at hc
  have h1 := h fun g' => if g' = g L then 1 else 0
  have h2 : (∑ i, if A.X.PObj.levelVal 1 x ∈ N i then σ i * (if t i = g L then (1 : ℚ) else 0) else 0) = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases hi : A.X.PObj.levelVal 1 x ∈ N i
    · rw [if_pos hi, if_neg (hc i hi), mul_zero]
    · rw [if_neg hi]
  refine (Finset.sum_pos' (fun L' _ => ?_) ⟨L, hL, ?_⟩).ne' (h1.symm.trans h2)
  · exact mul_nonneg (NNRat.cast_nonneg _) (by split_ifs <;> norm_num)
  · change (0 : ℚ) < ((linearization f Λ x L : ℚ≥0) : ℚ) * _
    rw [if_pos rfl, mul_one]
    exact NNRat.cast_pos.2 (pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hL))

/-- The images of the positive frames of an oriented space of dimension `n` under `T`. -/
def imFrames {G : Type*} (T : A.X.PObj.TangentSpace → G) (n : ℕ) (g : A.X.PObj.OrTangent) : Set (Fin n → G) := {w | ∃ (h : g.dim = n) (v : Fin g.dim → A.X.PObj.TangentSpace), v ∈ g.frames ∧ w = fun l => T (v (Fin.cast h.symm l))}

theorem imFrames_tangent {G : Type*} (T : A.X.PObj.TangentSpace → G) {n : ℕ} {N : Set A.Obj} (o : A.X.PObj.SubmanifoldOrientation N n) (y : A.Obj) :
    imFrames T n (o.tangent y) = (fun (v : Fin n → A.X.PObj.TangentSpace) l => T (v l)) '' o.frames y :=
  ext fun w => ⟨fun ⟨_, v, hv, hw⟩ => ⟨v, hv, hw.symm⟩, fun ⟨v, hv, hw⟩ => ⟨rfl, v, hv, hw.symm⟩⟩

variable {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {p q : ℕ} {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

open Classical in
/-- **The weighted oriented tangent spaces of the sheets through `x` are the products of those through `x₀` and `x₁`.** -/
theorem sum_frames_eq_prod {hf : A.B.IsScFredholmSection f} {x x₀ x₁ : A.X.PObj.Level 1} {τ₀ : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₀} {τ₁ : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₁}
    {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hx₀ : A.X.PObj.levelVal 1 x₀ ∈ A.X.PObj.smoothSet} {hx₁ : A.X.PObj.levelVal 1 x₁ ∈ A.X.PObj.smoothSet}
    {o : Orx f hf (A.X.PObj.levelVal 1 x) hx} {o₀ : Orx f hf (A.X.PObj.levelVal 1 x₀) hx₀} {o₁ : Orx f hf (A.X.PObj.levelVal 1 x₁) hx₁} {s : ℚ} (hs : (s : ℝ) = 1 ∨ (s : ℝ) = -1) (hB : IsBranchProduct hf Λ τ₀ τ₁ o o₀ o₁ s)
    {f₀ f₁ : A.Obj → A.Obj} {ψ : A.Obj → G} {ψ' : A.Obj → G'} {T : A.X.PObj.TangentSpace → G × G'} {Tψ : A.X.PObj.TangentSpace → G} {Tψ' : A.X.PObj.TangentSpace → G'}
    (h₀ : f₀ (A.X.PObj.levelVal 1 x) = A.X.PObj.levelVal 1 x₀) (h₁ : f₁ (A.X.PObj.levelVal 1 x) = A.X.PObj.levelVal 1 x₁) (hT : ∀ α : A.X.PObj.tangentFiber x, T α.1 = (Tψ (τ₀ α).1, Tψ' (τ₁ α).1))
    {N : ι → Set A.Obj} {c : ∀ i, A.X.PObj.GraphChart (p + q) (N i)} (h : ∀ i, IsSheetMap (c i) (fun a => (ψ (f₀ a), ψ' (f₁ a))) T) (oN : ∀ i, A.X.PObj.SubmanifoldOrientation (N i) (p + q)) {σ : ι → ℚ}
    {M : κ → Set A.Obj} {cM : ∀ j, A.X.PObj.GraphChart p (M j)} (hM : ∀ j, IsSheetMap (cM j) ψ Tψ) (oM : ∀ j, A.X.PObj.SubmanifoldOrientation (M j) p) {τ : κ → ℚ}
    {M' : κ' → Set A.Obj} {cM' : ∀ k, A.X.PObj.GraphChart q (M' k)} (hM' : ∀ k, IsSheetMap (cM' k) ψ' Tψ') (oM' : ∀ k, A.X.PObj.SubmanifoldOrientation (M' k) q) {ρ : κ' → ℚ}
    (sN : ∀ F : A.X.PObj.OrTangent → ℚ, (∑ i, if A.X.PObj.levelVal 1 x ∈ N i then σ i * F ((oN i).tangent (A.X.PObj.levelVal 1 x)) else 0) = (linearization f Λ x).sum fun L q => (q : ℚ) * F (A.X.PObj.boundaryOp (linOr hf hx o L)))
    (sM : ∀ F : A.X.PObj.OrTangent → ℚ, (∑ j, if A.X.PObj.levelVal 1 x₀ ∈ M j then τ j * F ((oM j).tangent (A.X.PObj.levelVal 1 x₀)) else 0) = (linearization f Λ x₀).sum fun L q => (q : ℚ) * F (linOr hf hx₀ o₀ L))
    (sM' : ∀ F : A.X.PObj.OrTangent → ℚ, (∑ k, if A.X.PObj.levelVal 1 x₁ ∈ M' k then ρ k * F ((oM' k).tangent (A.X.PObj.levelVal 1 x₁)) else 0) = (linearization f Λ x₁).sum fun L q => (q : ℚ) * F (linOr hf hx₁ o₁ L))
    (S : Set (Fin (p + q) → G × G')) :
    (∑ i, if A.X.PObj.levelVal 1 x ∈ N i ∧ (fun (v : Fin (p + q) → A.X.PObj.TangentSpace) l => T (v l)) '' (oN i).frames (A.X.PObj.levelVal 1 x) = S then (σ i : ℝ) else 0) =
      ∑ z : κ × κ', if (f₀ (A.X.PObj.levelVal 1 x) ∈ M z.1 ∧ f₁ (A.X.PObj.levelVal 1 x) ∈ M' z.2) ∧ prodFrames (s : ℝ) ((fun (v : Fin p → A.X.PObj.TangentSpace) l => Tψ (v l)) '' (oM z.1).frames (f₀ (A.X.PObj.levelVal 1 x)))
        ((fun (v : Fin q → A.X.PObj.TangentSpace) l => Tψ' (v l)) '' (oM' z.2).frames (f₁ (A.X.PObj.levelVal 1 x))) = S then (τ z.1 : ℝ) * (ρ z.2 : ℝ) else 0 := by
  obtain ⟨κ₀, hκ, hw⟩ := hB
  let φ₂ : A.X.PObj.OrTangent → A.X.PObj.OrTangent → ℚ := fun g g' => if prodFrames (s : ℝ) (imFrames Tψ p g) (imFrames Tψ' q g') = S then 1 else 0
  -- the branches at `x`
  have key : ∀ L ∈ (linearization f Λ x).support, (if imFrames T (p + q) (A.X.PObj.boundaryOp (linOr hf hx o L)) = S then (1 : ℚ) else 0) = φ₂ (linOr hf hx₀ o₀ (κ₀ L).1) (linOr hf hx₁ o₁ (κ₀ L).2) := fun L hL => by
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hκ L hL
    obtain ⟨i, hi, e⟩ := exists_sheet_of_sum sN hL
    obtain ⟨j, hj, e₀⟩ := exists_sheet_of_sum sM k1
    obtain ⟨k, hk, e₁⟩ := exists_sheet_of_sum sM' k2
    rw [← e, ← e₀, ← e₁] at k4
    have h5 := (h i).image_frames_eq (hM j) (hM' k) (oN i) (oM j) (oM' k) h₀ h₁ hi hj hk hT hs k4 k3
    simp only [φ₂]
    rw [← e, ← e₀, ← e₁, imFrames_tangent, imFrames_tangent, imFrames_tangent, h5]
  -- the sum over the sheets through `x`
  have e1 : (∑ i, if A.X.PObj.levelVal 1 x ∈ N i ∧ (fun (v : Fin (p + q) → A.X.PObj.TangentSpace) l => T (v l)) '' (oN i).frames (A.X.PObj.levelVal 1 x) = S then σ i else 0) =
      ∑ L ∈ (linearization f Λ x).support, ((linearization f Λ x L : ℚ≥0) : ℚ) * φ₂ (linOr hf hx₀ o₀ (κ₀ L).1) (linOr hf hx₁ o₁ (κ₀ L).2) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((sN fun g => if imFrames T (p + q) g = S then 1 else 0).trans (Finset.sum_congr rfl fun L hL => congrArg _ (key L hL)))
    rw [imFrames_tangent]
    by_cases h1 : A.X.PObj.levelVal 1 x ∈ N i <;> by_cases h2 : (fun (v : Fin (p + q) → A.X.PObj.TangentSpace) l => T (v l)) '' (oN i).frames (A.X.PObj.levelVal 1 x) = S <;> simp [h1, h2]
  -- the sum over the pairs
  have e2 : (∑ z : κ × κ', if (A.X.PObj.levelVal 1 x₀ ∈ M z.1 ∧ A.X.PObj.levelVal 1 x₁ ∈ M' z.2) ∧ prodFrames (s : ℝ) ((fun (v : Fin p → A.X.PObj.TangentSpace) l => Tψ (v l)) '' (oM z.1).frames (A.X.PObj.levelVal 1 x₀))
        ((fun (v : Fin q → A.X.PObj.TangentSpace) l => Tψ' (v l)) '' (oM' z.2).frames (A.X.PObj.levelVal 1 x₁)) = S then τ z.1 * ρ z.2 else 0) =
      ∑ K₀ ∈ (linearization f Λ x₀).support, ∑ K₁ ∈ (linearization f Λ x₁).support, ((linearization f Λ x₀ K₀ : ℚ≥0) : ℚ) * ((linearization f Λ x₁ K₁ : ℚ≥0) : ℚ) * φ₂ (linOr hf hx₀ o₀ K₀) (linOr hf hx₁ o₁ K₁) := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((sM fun g => (linearization f Λ x₁).sum fun K q => (q : ℚ) * φ₂ g (linOr hf hx₁ o₁ K)).trans (Finset.sum_congr rfl fun K₀ _ => ?_))
    · rw [← sM' fun g' => φ₂ ((oM j).tangent (A.X.PObj.levelVal 1 x₀)) g']
      by_cases h1 : A.X.PObj.levelVal 1 x₀ ∈ M j
      · rw [if_pos h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [φ₂]
        rw [imFrames_tangent, imFrames_tangent]
        by_cases h2 : A.X.PObj.levelVal 1 x₁ ∈ M' k
        · rw [if_pos h2, mul_ite, mul_one, mul_zero, mul_ite, mul_zero]
          exact if_congr ⟨fun h3 => h3.2, fun h3 => ⟨⟨h1, h2⟩, h3⟩⟩ rfl rfl
        · rw [if_neg h2, mul_zero, if_neg fun h3 => h2 h3.1.2]
      · rw [if_neg h1]
        exact Finset.sum_eq_zero fun k _ => if_neg fun h3 => h1 h3.1.1
    · change _ * Finset.sum _ _ = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K₁ _ => (mul_assoc _ _ _).symm
  -- the weights
  have e3 : (∑ L ∈ (linearization f Λ x).support, ((linearization f Λ x L : ℚ≥0) : ℚ) * φ₂ (linOr hf hx₀ o₀ (κ₀ L).1) (linOr hf hx₁ o₁ (κ₀ L).2)) =
      ∑ K₀ ∈ (linearization f Λ x₀).support, ∑ K₁ ∈ (linearization f Λ x₁).support, ((linearization f Λ x₀ K₀ : ℚ≥0) : ℚ) * ((linearization f Λ x₁ K₁ : ℚ≥0) : ℚ) * φ₂ (linOr hf hx₀ o₀ K₀) (linOr hf hx₁ o₁ K₁) := by
    have h1 : ∀ K₀ ∈ (linearization f Λ x₀).support, ∀ K₁ ∈ (linearization f Λ x₁).support, ((linearization f Λ x₀ K₀ : ℚ≥0) : ℚ) * ((linearization f Λ x₁ K₁ : ℚ≥0) : ℚ) * φ₂ (linOr hf hx₀ o₀ K₀) (linOr hf hx₁ o₁ K₁) =
        ∑ L ∈ (linearization f Λ x).support, if κ₀ L = (K₀, K₁) then ((linearization f Λ x L : ℚ≥0) : ℚ) * φ₂ (linOr hf hx₀ o₀ (κ₀ L).1) (linOr hf hx₁ o₁ (κ₀ L).2) else 0 := fun K₀ h0 K₁ h1 => by
      rw [← NNRat.cast_mul, ← hw K₀ h0 K₁ h1, NNRat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun L _ => ?_
      split_ifs with h2
      · rw [h2]
      · rw [NNRat.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl fun K₀ h0 => (Finset.sum_congr rfl fun K₁ h1' => h1 K₀ h0 K₁ h1').trans Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun L hL => ?_
    obtain ⟨⟨k1, k2⟩, -⟩ := hκ L hL
    rw [Finset.sum_eq_single_of_mem _ k1 fun K₀ _ hne => Finset.sum_eq_zero fun K₁ _ => if_neg fun h2 => hne (congrArg Prod.fst h2).symm,
      Finset.sum_eq_single_of_mem _ k2 fun K₁ _ hne => if_neg fun h2 => hne (congrArg Prod.snd h2).symm, if_pos rfl]
  have e4 := congrArg (fun t : ℚ => (t : ℝ)) (e1.trans (e3.trans e2.symm))
  simp only [Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_mul, Rat.cast_zero] at e4
  rw [h₀, h₁]
  exact e4

end SFT
