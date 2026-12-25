import SFT.Filler.NeckReading
import SFT.Fredholm.LoopNeck

/-!
# Uniform parametrices for operators on pairs, near the ends of the half-cylinders

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–§4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11.

* `HalfPar`: a family of operators on pairs of functions on the half-cylinders with parametrices, whose bounds are uniform in the family.
* `IsReading`: a family of operators `T_l : H^{ℓ+1+m} → H^{ℓ+m}` of pairs on the two half-cylinders is given, for `s ≥ σ + 1` and in frames along the loops at the ends, by the family `HalfPar`.
* **`exists_neckPar`**: then there are operators `N_l`, bounded on the levels `m` and `m + 1` by constants which do not depend on `l`, with `N_l T_l = c + K_l`, `T_l N_l = c' + R_l`; here
  `c`, `c'` multiply with the cut-off function `θ(s - σ)`, `θ = 0` for `s ≤ 3` and `θ = 1` for `s ≥ 4`, and `K_l`, `R_l` are bounded with values in the next level.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General GWMemoir.Neck

noncomputable section

namespace SFT.Filler

/-! ## 1. Lifts to the next level -/

/-- Operators whose values lie in bounded sets of the next level are operators into the next level. -/
theorem exists_lift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {E : ScBanach} {m : ℕ} {Λ : Type*} (A : Λ → X →L[ℝ] E m) {C : ℝ}
    (h : ∀ l x, ‖x‖ ≤ 1 → ∃ y : E (m + 1), E.incl m y = A l x ∧ ‖y‖ ≤ C) :
    ∃ K : Λ → X →L[ℝ] E (m + 1), (∃ C, ∀ l, ‖K l‖ ≤ C) ∧ ∀ l x, E.incl m (K l x) = A l x := by
  have h1 : ∀ l x, ∃ y : E (m + 1), E.incl m y = A l x ∧ ‖y‖ ≤ |C| * ‖x‖ := fun l x => by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx], by simp [hx]⟩
    · obtain ⟨y, hy, hy'⟩ := h l (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)])
      refine ⟨‖x‖ • y, by rw [map_smul, hy, map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul], ?_⟩
      rw [norm_smul, norm_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hy'.trans (le_abs_self C)) (norm_nonneg _)
  choose y hy hy' using h1
  have hi := E.incl_injective m
  let L : Λ → X →ₗ[ℝ] E (m + 1) := fun l =>
    { toFun := y l
      map_add' := fun a b => hi (by rw [map_add, hy, hy, hy, map_add])
      map_smul' := fun r a => hi (by rw [RingHom.id_apply, map_smul, hy, hy, map_smul]) }
  exact ⟨fun l => (L l).mkContinuous |C| (hy' l), ⟨|C|, fun l => LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _⟩, hy⟩

/-! ## 2. Families of operators with parametrices -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Type}

variable (Λ E) in
/-- **A family of operators on pairs of functions with parametrices**, on the levels `(k, δ)` and `(k + 1, δ')`, with uniform bounds. -/
structure HalfPar (k : ℕ) (δ δ' : ℝ) where
  /-- the operators -/
  op : Λ → (Bool → ℝ × ℝ → E) → Bool → ℝ × ℝ → E
  /-- the parametrices -/
  par : Λ → (Bool → ℝ × ℝ → E) → Bool → ℝ × ℝ → E
  bound : ∀ (κ : Type) (e : κ → Λ) (ξ : κ × Bool → ℝ × ℝ → E), UniCyl k δ ξ → UniHalf (k + 1) δ fun i : κ × Bool => par (e i.1) (fun b => ξ (i.1, b)) i.2
  bound' : ∀ (κ : Type) (e : κ → Λ) (ξ : κ × Bool → ℝ × ℝ → E), UniCyl (k + 1) δ' ξ → UniHalf (k + 2) δ' fun i : κ × Bool => par (e i.1) (fun b => ξ (i.1, b)) i.2
  right : ∀ (κ : Type) (e : κ → Λ) (ξ : κ × Bool → ℝ × ℝ → E), UniCyl k δ ξ →
    UniHalf (k + 1) δ' fun (i : κ × Bool) x => op (e i.1) (par (e i.1) fun b => ξ (i.1, b)) i.2 x - ξ i x
  left : ∀ (κ : Type) (e : κ → Λ) (h : κ × Bool → ℝ × ℝ → E), (∀ i x, x.1 ≤ 2 → h i x = 0) → UniCyl (k + 1) δ h →
    UniCyl k δ (fun i : κ × Bool => op (e i.1) (fun b => h (i.1, b)) i.2) → UniHalf (k + 2) δ' fun (i : κ × Bool) x => par (e i.1) (op (e i.1) fun b => h (i.1, b)) i.2 x - h i x
  lin : ∀ l (ξ ξ' : Bool → ℝ × ℝ → E), UniCyl k δ ξ → UniCyl k δ ξ' → ∀ (r : ℝ) b x, par l (fun b x => r • ξ b x + ξ' b x) b x = r • par l ξ b x + par l ξ' b x
  diff : ∀ l (ξ : Bool → ℝ × ℝ → E), UniCyl k δ ξ → ∀ b, Differentiable ℝ (par l ξ b)
  mul : ∀ l (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → (∀ s, 5 ≤ s → θ s = 1) → ∀ h : Bool → ℝ × ℝ → E, (∀ b x, 0 < x.1 → DifferentiableAt ℝ (h b) x) → ∀ b (x : ℝ × ℝ), 0 < x.1 →
    op l (fun b x => θ x.1 • h b x) b x = θ x.1 • op l h b x + ((1 / 2 : ℝ) * deriv θ x.1) • h b x
  zero : ∀ l (h : Bool → ℝ × ℝ → E), (∀ b x, x.1 < 2 → h b x = 0) → ∀ b (x : ℝ × ℝ), x.1 < 2 → op l h b x = 0

/-! ## 3. The parametrix of operators which are read in frames -/

variable {ι : Type} [Fintype ι]

/-- The frames at the ends, bounded with all derivatives. -/
structure EndFrames (Λ E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Type) [Fintype ι] where
  /-- the frames -/
  G : Λ × Bool → ℝ → E →L[ℝ] SFT.Orbit.Tgt ι
  /-- the inverses -/
  L : Λ × Bool → ℝ → SFT.Orbit.Tgt ι →L[ℝ] E
  smooth_G : UniSmooth (fun _ _ => 1) fun i (x : ℝ × ℝ) => G i x.2
  smooth_L : UniSmooth (fun _ _ => 1) fun i (x : ℝ × ℝ) => L i x.2
  L_G : ∀ i t u, L i t (G i t u) = u
  G_L : ∀ i t u, G i t (L i t u) = u

/-- The sign of the coordinates `(s, t)` and `(-s, -t)`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_mul_sgn (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ}

/-- **The operators `T_l`, read in the frames `L` and in the coordinate `s - σ`**, are the operators `op` of the family `D` for `s > σ + 1`; for `s ≤ σ + 1` they are local operators. -/
structure IsReading (hk : 2 ≤ ℓ + m) (T : Λ → (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m) (σ : ℝ) (Φ : EndFrames Λ E ι)
    (op : Λ → (Bool → ℝ × ℝ → E) → Bool → ℝ × ℝ → E) : Prop where
  bdd : ∃ C, ∀ l, ‖T l‖ ≤ C
  eq : ∀ l x f g, IsRep (by omega : 2 ≤ ℓ + 1 + m) x f → IsRep hk (T l x) g → ∀ b (y : ℝ × ℝ), 1 < y.1 →
    sgn b • Φ.L (l, b) y.2 (g b (y + (σ, 0))) = op l (fun b y => Φ.L (l, b) y.2 (f b (y + (σ, 0)))) b y
  zero : ∀ l x f g, IsRep (by omega : 2 ≤ ℓ + 1 + m) x f → IsRep hk (T l x) g → (∀ b (y : ℝ × ℝ), y.1 < σ + 2 → f b y = 0) →
    ∀ b (y : ℝ × ℝ), 0 < y.1 → y.1 ≤ σ + 1 → g b y = 0

section Bounds

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {I : Type*} {k : ℕ} {d : ℝ}

/-- Translations in `s`. -/
lemma uniCyl_shift {F : I → ℝ × ℝ → V} (hF : UniCyl k d F) (hd : 0 ≤ d) (σ : ℝ) : UniCyl k d fun i y => F i (y + (σ, 0)) := by
  refine (hF.smul_affine hd (ε := 1) (Or.inl rfl) (fun _ => (σ, 0)) refl_uniSmooth (fun _ _ => zero_le_one) (K := Real.exp (d * |σ|)) fun i x => ?_).congr fun i x => ?_
  · rw [one_mul, wt, wt, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : |x.1| ≤ |σ| + |((σ, (0 : ℝ)) + (1 : ℝ) • x).1| := by
      have := abs_sub (σ + x.1) σ
      simp only [Prod.fst_add, one_smul]
      rw [show σ + x.1 - σ = x.1 by ring] at this; linarith
    nlinarith
  · simp [add_comm]

/-- Multiplication with bounded functions. -/
lemma uniCyl_mul_one {F : I → ℝ × ℝ → V} (hF : UniCyl k d F) (hd : 0 ≤ d) {A : I → ℝ × ℝ → V →L[ℝ] W} (hA : UniSmooth (fun _ _ => 1) A) :
    UniCyl k d fun i y => A i y (F i y) :=
  hF.mul hd hA (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl

end Bounds

section Par

variable (hk : 2 ≤ ℓ + m) {T : Λ → (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m} {σ : ℝ} (hσ : 0 ≤ σ) (Φ : EndFrames Λ E ι)
  (D : HalfPar E Λ (ℓ + m) (δ m) (δ (m + 1)))

/-- The outputs in the frame, cut off. -/
def rdOut (σ : ℝ) (l : Λ) (g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) (b : Bool) (y : ℝ × ℝ) : E := (cutAt 3 y.1 * sgn b) • Φ.L (l, b) y.2 (g b (y + (σ, 0)))

/-- Functions in the frame. -/
def wrt (σ : ℝ) (l : Λ) (h : Bool → ℝ × ℝ → E) (b : Bool) (y : ℝ × ℝ) : SFT.Orbit.Tgt ι := Φ.G (l, b) y.2 (h b (y - (σ, 0)))

variable {κ : Type} {k : ℕ} {d : ℝ}

lemma uniSmooth_cut3 {I : Type*} (s : I → ℝ) (hs : ∀ i, |s i| = 1) : UniSmooth (fun (_ : I) _ => 1) fun i (x : ℝ × ℝ) => cutAt 3 x.1 * s i := by
  have h1 : UniSmooth (fun (_ : I) _ => 1) fun _ (x : ℝ × ℝ) => cutAt 3 x.1 := by
    have := uniSmooth_cut (ι := I) (contDiff_cutAt 3) (S := univ) isClosed_univ (fun s hs => absurd (mem_univ s) hs) (a₁ := 3) (a₂ := 4) (c₁ := 0) (c₂ := 1)
      (fun s hs => cutAt_zero hs) (fun s hs => cutAt_one (by linarith)) fun _ => 0
    simpa only [sub_zero, indicator_univ] using this
  have h2 : UniSmooth (fun (_ : I) (_ : ℝ × ℝ) => 1) fun i _ => s i := .const (C := 1) fun i => (hs i).le
  simpa using h1.bilin h2 (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (ContinuousLinearMap.mul ℝ ℝ)

lemma uniCyl_rdOut (hd : 0 ≤ d) (e : κ → Λ) {g : κ × Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hg : UniCyl k d g) : UniCyl k d fun i : κ × Bool => rdOut Φ σ (e i.1) (fun b => g (i.1, b)) i.2 := by
  have h1 := uniCyl_mul_one (uniCyl_shift hg hd σ) hd (Φ.smooth_L.reindex fun i : κ × Bool => (e i.1, i.2))
  exact h1.smul hd (uniSmooth_cut3 (fun i : κ × Bool => sgn i.2) fun i => abs_sgn _) (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl

lemma uniCyl_rdIn (hd : 0 ≤ d) (e : κ → Λ) {f : κ × Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : UniCyl k d f) :
    UniCyl k d fun (i : κ × Bool) y => Φ.L (e i.1, i.2) y.2 (f i (y + (σ, 0))) :=
  uniCyl_mul_one (uniCyl_shift hf hd σ) hd (Φ.smooth_L.reindex fun i : κ × Bool => (e i.1, i.2))

lemma uniCyl_wrt (hd : 0 ≤ d) (e : κ → Λ) {h : κ × Bool → ℝ × ℝ → E} (hh : UniCyl k d h) : UniCyl k d fun i : κ × Bool => wrt Φ σ (e i.1) (fun b => h (i.1, b)) i.2 := by
  refine (uniCyl_mul_one (uniCyl_shift hh hd (-σ)) hd (Φ.smooth_G.reindex fun i : κ × Bool => (e i.1, i.2))).congr fun i y => ?_
  rw [wrt]; congr 2; ext <;> simp [sub_eq_add_neg]

lemma rd_wrt (l : Λ) (h : Bool → ℝ × ℝ → E) (b : Bool) (y : ℝ × ℝ) : Φ.L (l, b) y.2 (wrt Φ σ l h b (y + (σ, 0))) = h b y := by
  rw [wrt, add_sub_cancel_right, show (y + (σ, (0 : ℝ))).2 = y.2 from add_zero _, Φ.L_G]

/-- The sections over `Bool` of a bounded family. -/
lemma uniCyl_sec {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : κ × Bool → ℝ × ℝ → V} (h : UniCyl k d F) (i : κ) : UniCyl k d fun b => F (i, b) := h.reindex fun b => (i, b)

lemma cut23 (s : ℝ) : cutAt 2 s * cutAt 3 s = cutAt 3 s := by
  rcases le_total s 3 with h | h
  · rw [cutAt_zero h, mul_zero]
  · rw [cutAt_one (a := 2) (by linarith), one_mul]

lemma smooth_halfDeriv (a : ℝ) : ContDiff ℝ ∞ fun s => (1 / 2 : ℝ) * deriv (cutAt a) s := contDiff_const.mul (contDiff_deriv_cutAt a)

lemma halfDeriv_zero {a s : ℝ} (hs : s < a ∨ a + 1 < s) : (1 / 2 : ℝ) * deriv (cutAt a) s = 0 := by rw [deriv_cutAt_zero hs, mul_zero]

/-- The multiplication with the cut-off function. -/
theorem exists_cutOp (ℓ : ℕ) (hk : 2 ≤ ℓ + m) (σ : ℝ) : ∃ c : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m,
    ∀ x f, IsRep hk x f → IsRep hk (c x) fun b y => cutAt 3 (y.1 - σ) • f b y := by
  obtain ⟨T, -, h⟩ := exists_opFamily (ι := ι) (Λ := Unit) (h0 := h0) (h0' := h0) (hmono := hmono) (hmono' := hmono) hk hk (fun _ f b y => cutAt 3 (y.1 - σ) • f b y)
    (fun κ e f hf => by
      have h1 : UniSmooth (fun (_ : κ × Bool) _ => 1) fun _ (x : ℝ × ℝ) => cutAt 3 (x.1 - σ) := by
        have := uniSmooth_cut (ι := κ × Bool) (contDiff_cutAt 3) (S := univ) isClosed_univ (fun s hs => absurd (mem_univ s) hs) (a₁ := 3) (a₂ := 4) (c₁ := 0) (c₂ := 1)
          (fun s hs => cutAt_zero hs) (fun s hs => cutAt_one (by linarith)) fun _ => σ
        simpa only [indicator_univ] using this
      exact hf.smul (δ_nonneg δ h0 hmono m) h1 (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl)
    (fun _ r f f' _ _ b y _ => by module) (fun _ f f' e b y hy => by rw [e b y hy])
  exact ⟨T (), h ()⟩

/-- `wrt` of bounded families gives bounded elements. -/
lemma exists_wrt {ℓ : ℕ} {m : ℕ} (hk : 2 ≤ ℓ + m) (e : κ → Λ) {h : κ × Bool → ℝ × ℝ → E} (hh : UniCyl (ℓ + m) (δ m) h) :
    ∃ C, ∀ i, ∃ x : (pairSc ℓ δ h0 hmono (Option ι)) m, IsRep hk x (wrt Φ σ (e i) fun b => h (i, b)) ∧ ‖x‖ ≤ C :=
  exists_isRep hk (uniCyl_wrt Φ (δ_nonneg δ h0 hmono m) e hh)

include hσ in
lemma rdOut_congr {l : Λ} {g g' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (e : ∀ b (y : ℝ × ℝ), 0 < y.1 → g b y = g' b y) : rdOut Φ σ l g = rdOut Φ σ l g' := by
  funext b y
  rcases le_total y.1 3 with h | h
  · rw [rdOut, rdOut, cutAt_zero h, zero_mul, zero_smul, zero_smul]
  · rw [rdOut, rdOut, e b _ (by simp only [Prod.fst_add]; linarith)]

set_option maxHeartbeats 400000 in
include hσ in
/-- **Uniform parametrices near the ends.** -/
theorem exists_neckPar (H : IsReading hk T σ Φ D.op) {c : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m}
    (hc : ∀ x f, IsRep (by omega : 2 ≤ ℓ + 1 + m) x f → IsRep (by omega : 2 ≤ ℓ + 1 + m) (c x) fun b y => cutAt 3 (y.1 - σ) • f b y)
    {c' : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m} (hc' : ∀ x f, IsRep hk x f → IsRep hk (c' x) fun b y => cutAt 3 (y.1 - σ) • f b y) :
    ∃ (N : Λ → (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m)
      (N' : Λ → (pairSc ℓ δ h0 hmono (Option ι)) (m + 1) →L[ℝ] (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (m + 1))
      (K : Λ → (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (m + 1))
      (R : Λ → (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) (m + 1)),
      (∃ C, ∀ l, ‖N l‖ ≤ C ∧ ‖N' l‖ ≤ C ∧ ‖K l‖ ≤ C ∧ ‖R l‖ ≤ C) ∧
      (∀ l y, (pairSc (ℓ + 1) δ h0 hmono (Option ι)).incl m (N' l y) = N l ((pairSc ℓ δ h0 hmono (Option ι)).incl m y)) ∧
      (∀ l x, N l (T l x) = c x + (pairSc (ℓ + 1) δ h0 hmono (Option ι)).incl m (K l x)) ∧
      ∀ l y, T l (N l y) = c' y + (pairSc ℓ δ h0 hmono (Option ι)).incl m (R l y) := by
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  have hk2 : 2 ≤ ℓ + (m + 1) := by omega
  have hk3 : 2 ≤ ℓ + 1 + (m + 1) := by omega
  have hd := δ_nonneg δ h0 hmono m
  have hd' := δ_nonneg δ h0 hmono (m + 1)
  have t2 : NeckTheta (cutAt 2) := neckTheta_cutAt le_rfl (by norm_num)
  have h51 : ∀ s, (5 : ℝ) ≤ s → cutAt 2 s = 1 := fun s hs => cutAt_one (by linarith)
  have h51' : ∀ s, (5 : ℝ) ≤ s → cutAt 3 s = 1 := fun s hs => cutAt_one (by linarith)
  have hs2 : ∀ s, s < 2 ∨ 6 < s → (1 / 2 : ℝ) * deriv (cutAt 2) s = 0 := fun s hs => halfDeriv_zero (hs.imp id fun h => by linarith)
  have hs3 : ∀ s, s < 2 ∨ 6 < s → (1 / 2 : ℝ) * deriv (cutAt 3) s = 0 := fun s hs => halfDeriv_zero (hs.imp (fun h => by linarith) fun h => by linarith)
  have single : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {d : ℝ} {F : Bool → ℝ × ℝ → V}, (∀ b, CylClass k d (F b)) → UniCyl k d fun i : Unit × Bool => F i.2 :=
    fun {V} _ _ k d F h => uniCyl_bool (F := fun _ : Unit => F) (h false).uni (h true).uni
  -- the operators `N_l`
  obtain ⟨N, ⟨CN, hCN⟩, hN⟩ := exists_opFamily (ι := ι) (Λ := Λ) (h0 := h0) (h0' := h0) (hmono := hmono) (hmono' := hmono) hk hk1
    (fun l g => wrt Φ σ l fun b y => cutAt 2 y.1 • D.par l (rdOut Φ σ l g) b y)
    (fun κ e g hg => uniCyl_wrt Φ hd e (((D.bound κ e _ (uniCyl_rdOut Φ (σ := σ) hd e hg)).cut hd t2).mono (by omega) hd le_rfl))
    (fun l r g g' hg hg' b y _ => by
      have h1 := uniCyl_sec (uniCyl_rdOut Φ (σ := σ) hd (fun _ : Unit => l) (single hg)) ()
      have h2 := uniCyl_sec (uniCyl_rdOut Φ (σ := σ) hd (fun _ : Unit => l) (single hg')) ()
      have h3 : rdOut Φ σ l (fun b y => r • g b y + g' b y) = fun b y => r • rdOut Φ σ l g b y + rdOut Φ σ l g' b y := by
        funext b y; simp only [rdOut, map_add, map_smul]; module
      simp only [wrt]
      rw [h3, D.lin l _ _ h1 h2, ← map_smul, ← map_add]; congr 1; module)
    (fun l g g' e b y _ => by rw [rdOut_congr hσ Φ e])
  -- the same on the next level
  obtain ⟨F1, hF1, hF1'⟩ := exists_repFamily (ι := ι) (h0 := h0) (hmono := hmono) hk2
  obtain ⟨F, hF, hF'⟩ := exists_repFamily (ι := ι) (h0 := h0) (hmono := hmono) hk
  obtain ⟨F2, hF2, hF2'⟩ := exists_repFamily (ι := ι) (h0 := h0) (hmono := hmono) hk1
  obtain ⟨C1, h1⟩ : ∃ C, ∀ l x, ‖x‖ ≤ 1 → ∃ y : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (m + 1),
      (pairSc (ℓ + 1) δ h0 hmono (Option ι)).incl m y = ((N l).comp ((pairSc ℓ δ h0 hmono (Option ι)).incl m)) x ∧ ‖y‖ ≤ C := by
    let κ := Λ × Metric.closedBall (0 : (pairSc ℓ δ h0 hmono (Option ι)) (m + 1)) 1
    let e : κ → Λ := fun i => i.1
    have hx1 : ∀ i : κ, ‖(i.2.1 : (pairSc ℓ δ h0 hmono (Option ι)) (m + 1))‖ ≤ 1 := fun i => mem_closedBall_zero_iff.1 i.2.2
    let g : κ × Bool → ℝ × ℝ → SFT.Orbit.Tgt ι := fun i => F1 i.1.2.1 i.2
    have hg : UniCyl (ℓ + (m + 1)) (δ (m + 1)) g := hF1' _ (fun i : κ => i.2.1) 1 hx1
    let ξ : κ × Bool → ℝ × ℝ → E := fun i => rdOut Φ σ (e i.1) (fun b => g (i.1, b)) i.2
    have hξ : UniCyl (ℓ + m + 1) (δ (m + 1)) ξ := (uniCyl_rdOut Φ hd' e hg).mono (by omega) hd' le_rfl
    have k1 := (D.bound' κ e ξ hξ).cut hd' t2
    obtain ⟨C, hC⟩ := exists_wrt (ι := ι) (h0 := h0) (hmono := hmono) (σ := σ) Φ hk3 e (k1.mono (by omega) hd' le_rfl)
    refine ⟨C, fun l x hx => ?_⟩
    obtain ⟨y, hy, hy'⟩ := hC (l, ⟨x, mem_closedBall_zero_iff.2 hx⟩)
    exact ⟨y, (hy.incl (hk := hk1)).unique (hN l _ _ ((hF1 x).incl (hk := hk))) fun _ _ _ => rfl, hy'⟩
  obtain ⟨N', ⟨CN', hCN'⟩, hN'⟩ := exists_lift (E := pairSc (ℓ + 1) δ h0 hmono (Option ι)) (m := m) (fun l => (N l).comp ((pairSc ℓ δ h0 hmono (Option ι)).incl m)) h1
  -- the left remainder
  obtain ⟨CT, hCT⟩ := H.bdd
  obtain ⟨C2, h2⟩ : ∃ C, ∀ l x, ‖x‖ ≤ 1 → ∃ y : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (m + 1), (pairSc (ℓ + 1) δ h0 hmono (Option ι)).incl m y = ((N l).comp (T l) - c) x ∧ ‖y‖ ≤ C := by
    let κ := Λ × Metric.closedBall (0 : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) 1
    let e : κ → Λ := fun i => i.1
    have hx1 : ∀ i : κ, ‖(i.2.1 : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m)‖ ≤ 1 := fun i => mem_closedBall_zero_iff.1 i.2.2
    let f : κ × Bool → ℝ × ℝ → SFT.Orbit.Tgt ι := fun i => F2 i.1.2.1 i.2
    have hf : UniCyl (ℓ + 1 + m) (δ m) f := hF2' _ (fun i : κ => i.2.1) 1 hx1
    let g : κ × Bool → ℝ × ℝ → SFT.Orbit.Tgt ι := fun i => F (T i.1.1 i.1.2.1) i.2
    have hg : UniCyl (ℓ + m) (δ m) g := hF' _ (fun i : κ => T i.1 i.2.1) (|CT| * 1) fun i =>
      ((T i.1).le_opNorm _).trans (mul_le_mul ((hCT _).trans (le_abs_self _)) (hx1 i) (norm_nonneg _) (abs_nonneg _))
    let η : κ × Bool → ℝ × ℝ → E := fun i y => Φ.L (e i.1, i.2) y.2 (f i (y + (σ, 0)))
    have hη : UniCyl (ℓ + m + 1) (δ m) η := (uniCyl_rdIn Φ hd e hf).mono (by omega) hd le_rfl
    let ξ : κ × Bool → ℝ × ℝ → E := fun i => rdOut Φ σ (e i.1) (fun b => g (i.1, b)) i.2
    have hξ : UniCyl (ℓ + m) (δ m) ξ := uniCyl_rdOut Φ hd e hg
    let ζ : κ × Bool → ℝ × ℝ → E := fun i y => ((1 / 2 : ℝ) * deriv (cutAt 3) y.1) • η i y
    have hζ : ∀ d, 0 ≤ d → UniCyl (ℓ + m + 1) d ζ := fun d hd1 => (hη.toHalf hd).raise hd hd1 (smooth_halfDeriv 3) hs3
    let h : κ × Bool → ℝ × ℝ → E := fun i y => cutAt 3 y.1 • η i y
    have hh : UniCyl (ℓ + m + 1) (δ m) h := (hη.toHalf hd).cut hd (neckTheta_cutAt (by norm_num) (by norm_num))
    have hop : ∀ i b y, D.op (e i) (fun b => h (i, b)) b y = ξ (i, b) y + ζ (i, b) y := fun i b y => by
      rcases lt_or_ge y.1 2 with h2 | h2
      · rw [D.zero (e i) (fun b => h (i, b)) (fun b x hx => by change cutAt 3 x.1 • _ = _; rw [cutAt_zero (by linarith), zero_smul]) b y h2]
        change 0 = (cutAt 3 y.1 * _) • _ + ((1 / 2 : ℝ) * deriv (cutAt 3) y.1) • _
        rw [cutAt_zero (by linarith), hs3 _ (Or.inl h2), zero_mul, zero_smul, zero_smul, add_zero]
      · have h3 := D.mul (e i) (cutAt 3) (contDiff_cutAt 3) h51' (fun b => η (i, b)) (fun b x _ => ((hη.member (i, b)).contDiff_one (by omega)).differentiable (by simp) x) b y (by linarith)
        refine h3.trans (congrArg (· + _) ?_)
        rw [← H.eq i.1 i.2.1 (F2 i.2.1) (F (T i.1 i.2.1)) (hF2 _) (hF _) b y (by linarith), smul_smul]; rfl
    have hop' : ∀ i, D.op (e i) (fun b => h (i, b)) = fun b y => ξ (i, b) y + ζ (i, b) y := fun i => funext fun b => funext fun y => hop i b y
    have k1 : UniCyl (ℓ + m) (δ m) fun i : κ × Bool => D.op (e i.1) (fun b => h (i.1, b)) i.2 :=
      (hξ.add ((hζ _ hd).mono (by omega) hd le_rfl)).congr fun i y => (hop i.1 i.2 y).symm
    have k2 := (D.left κ e h (fun i x hx => by change cutAt 3 x.1 • _ = _; rw [cutAt_zero (by linarith), zero_smul]) hh k1).cut hd' t2
    have k3 := (D.bound' κ e ζ (hζ _ hd')).cut hd' t2
    have k4 := k2.add (k3.const_smul (-1))
    obtain ⟨C, hC⟩ := exists_wrt (ι := ι) (h0 := h0) (hmono := hmono) (σ := σ) Φ hk3 e (k4.mono (by omega) hd' le_rfl)
    refine ⟨C, fun l x hx => ?_⟩
    let i : κ := (l, ⟨x, mem_closedBall_zero_iff.2 hx⟩)
    obtain ⟨y, hy, hy'⟩ := hC i
    refine ⟨y, ?_, hy'⟩
    have r1 := hN l (T l x) (F (T l x)) (hF _)
    have r2 := (hc x (F2 x) (hF2 x)).lin r1 (-1)
    have r3 : ((N l).comp (T l) - c) x = (-1 : ℝ) • c x + N l (T l x) := by simp [sub_eq_neg_add]
    rw [r3]
    refine (hy.incl (hk := hk1)).unique r2 fun b y hy => ?_
    have l1 : D.par l (rdOut Φ σ l (F (T l x))) = fun b y => D.par l (D.op l fun b => h (i, b)) b y + (-1 : ℝ) • D.par l (fun b => ζ (i, b)) b y := by
      funext b y
      have a1 := D.lin l (fun b => ζ (i, b)) (D.op l fun b => h (i, b)) (uniCyl_sec ((hζ _ hd).mono (by omega) hd le_rfl) i) (uniCyl_sec k1 i) (-1) b y
      have a3 : rdOut Φ σ l (F (T l x)) = fun b y => (-1 : ℝ) • ζ (i, b) y + D.op l (fun b => h (i, b)) b y := by
        funext b y
        have a2 : D.op l (fun b => h (i, b)) b y = rdOut Φ σ l (F (T l x)) b y + ζ (i, b) y := hop i b y
        rw [a2]; module
      rw [a3]
      exact a1.trans (add_comm _ _)
    change Φ.G (l, b) y.2 (cutAt 2 (y - (σ, 0)).1 • (D.par l (D.op l fun b => h (i, b)) b (y - (σ, 0)) - h (i, b) (y - (σ, 0))) +
      (-1 : ℝ) • cutAt 2 (y - (σ, 0)).1 • D.par l (fun b => ζ (i, b)) b (y - (σ, 0))) =
      (-1 : ℝ) • cutAt 3 (y.1 - σ) • F2 x b y + Φ.G (l, b) y.2 (cutAt 2 (y - (σ, 0)).1 • D.par l (rdOut Φ σ l (F (T l x))) b (y - (σ, 0)))
    have l2 : cutAt 3 (y.1 - σ) • F2 x b y = Φ.G (l, b) y.2 (cutAt 2 (y - (σ, 0)).1 • h (i, b) (y - (σ, 0))) := by
      change _ = Φ.G (l, b) y.2 (cutAt 2 (y.1 - σ) • cutAt 3 (y.1 - σ) • Φ.L (l, b) (y - (σ, 0)).2 (F2 x b (y - (σ, 0) + (σ, 0))))
      rw [smul_smul, cut23, sub_add_cancel, map_smul, show (y - (σ, (0 : ℝ))).2 = y.2 from sub_zero _, Φ.G_L]
    rw [l2, l1, ← map_smul, ← map_add]
    congr 1; module
  obtain ⟨K, ⟨CK, hCK⟩, hK⟩ := exists_lift (E := pairSc (ℓ + 1) δ h0 hmono (Option ι)) (m := m) (fun l => (N l).comp (T l) - c) h2
  -- the right remainder
  obtain ⟨C3, h3⟩ : ∃ C, ∀ l x, ‖x‖ ≤ 1 → ∃ y : (pairSc ℓ δ h0 hmono (Option ι)) (m + 1), (pairSc ℓ δ h0 hmono (Option ι)).incl m y = ((T l).comp (N l) - c') x ∧ ‖y‖ ≤ C := by
    let κ := Λ × Metric.closedBall (0 : (pairSc ℓ δ h0 hmono (Option ι)) m) 1
    let e : κ → Λ := fun i => i.1
    have hx1 : ∀ i : κ, ‖(i.2.1 : (pairSc ℓ δ h0 hmono (Option ι)) m)‖ ≤ 1 := fun i => mem_closedBall_zero_iff.1 i.2.2
    let g : κ × Bool → ℝ × ℝ → SFT.Orbit.Tgt ι := fun i => F i.1.2.1 i.2
    have hg : UniCyl (ℓ + m) (δ m) g := hF' _ (fun i : κ => i.2.1) 1 hx1
    let ξ : κ × Bool → ℝ × ℝ → E := fun i => rdOut Φ σ (e i.1) (fun b => g (i.1, b)) i.2
    have hξ : UniCyl (ℓ + m) (δ m) ξ := uniCyl_rdOut Φ hd e hg
    let q : κ → Bool → ℝ × ℝ → E := fun i => D.par (e i) fun b => ξ (i, b)
    have k1 := (D.right κ e ξ hξ).cut hd' t2
    have k2 := (D.bound κ e ξ hξ).raise hd hd' (smooth_halfDeriv 2) hs2
    have k3 := k1.add k2
    have hs := uniSmooth_cut3 (I := κ × Bool) (fun i => sgn i.2) fun i => abs_sgn _
    have hs' : UniSmooth (fun (_ : κ × Bool) (_ : ℝ × ℝ) => 1) fun i _ => sgn i.2 := .const (C := 1) fun i => (abs_sgn _).le
    have k4 := k3.smul hd' hs' (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl
    obtain ⟨C, hC⟩ := exists_wrt (ι := ι) (h0 := h0) (hmono := hmono) (σ := σ) Φ hk2 e (k4.mono (by omega) hd' le_rfl)
    refine ⟨C, fun l x hx => ?_⟩
    let i : κ := (l, ⟨x, mem_closedBall_zero_iff.2 hx⟩)
    obtain ⟨y, hy, hy'⟩ := hC i
    refine ⟨y, ?_, hy'⟩
    have r1 := hN l x (F x) (hF _)
    have r4 := hF (T l (N l x))
    have r2 := (hc' x (F x) (hF x)).lin r4 (-1)
    have r3 : ((T l).comp (N l) - c') x = (-1 : ℝ) • c' x + T l (N l x) := by simp [sub_eq_neg_add]
    rw [r3]
    refine (hy.incl (hk := hk)).unique r2 fun b y hy => ?_
    change Φ.G (l, b) y.2 (sgn b • (cutAt 2 (y - (σ, 0)).1 • (D.op l (q i) b (y - (σ, 0)) - ξ (i, b) (y - (σ, 0))) +
      ((1 / 2 : ℝ) * deriv (cutAt 2) (y - (σ, 0)).1) • q i b (y - (σ, 0)))) = (-1 : ℝ) • cutAt 3 (y.1 - σ) • F x b y + F (T l (N l x)) b y
    have l2 : cutAt 3 (y.1 - σ) • F x b y = Φ.G (l, b) y.2 (sgn b • cutAt 2 (y - (σ, 0)).1 • ξ (i, b) (y - (σ, 0))) := by
      change _ = Φ.G (l, b) y.2 (sgn b • cutAt 2 (y.1 - σ) • (cutAt 3 (y.1 - σ) * sgn b) • Φ.L (l, b) (y - (σ, 0)).2 (F x b (y - (σ, 0) + (σ, 0))))
      rw [smul_smul, smul_smul, show sgn b * cutAt 2 (y.1 - σ) * (cutAt 3 (y.1 - σ) * sgn b) = (cutAt 2 (y.1 - σ) * cutAt 3 (y.1 - σ)) * (sgn b * sgn b) by ring, cut23, sgn_mul_sgn,
        mul_one, sub_add_cancel, map_smul, show (y - (σ, (0 : ℝ))).2 = y.2 from sub_zero _, Φ.G_L]
    have hrd : (fun b y => Φ.L (l, b) y.2 (wrt Φ σ l (fun b y => cutAt 2 y.1 • D.par l (rdOut Φ σ l (F x)) b y) b (y + (σ, 0)))) = fun b y => cutAt 2 y.1 • q i b y := by
      funext b y; exact rd_wrt Φ l _ b y
    rcases le_or_gt y.1 (σ + 1) with h1 | h1
    · have a1 := H.zero l (N l x) _ (F (T l (N l x))) r1 r4 (fun b y hy => by
        rw [wrt, cutAt_zero (by simp only [Prod.fst_sub]; linarith), zero_smul, map_zero]) b y hy h1
      rw [a1, l2, cutAt_zero (by simp only [Prod.fst_sub]; linarith), hs2 _ (Or.inl (by simp only [Prod.fst_sub]; linarith))]
      simp
    · have a1 := H.eq l (N l x) _ (F (T l (N l x))) r1 r4 b (y - (σ, 0)) (by simp only [Prod.fst_sub]; linarith)
      have a2 := D.mul l (cutAt 2) (contDiff_cutAt 2) h51 (q i) (fun b y _ => D.diff l _ (uniCyl_sec hξ i) b y) b (y - (σ, 0)) (by simp only [Prod.fst_sub]; linarith)
      rw [hrd, a2, sub_add_cancel, show (y - (σ, (0 : ℝ))).2 = y.2 from sub_zero _] at a1
      have a3 : F (T l (N l x)) b y = Φ.G (l, b) y.2 (sgn b • (cutAt 2 (y - (σ, 0)).1 • D.op l (q i) b (y - (σ, 0)) + ((1 / 2 : ℝ) * deriv (cutAt 2) (y - (σ, 0)).1) • q i b (y - (σ, 0)))) := by
        rw [← a1, smul_smul, sgn_mul_sgn, one_smul, Φ.G_L]
      rw [a3, l2, ← map_smul, ← map_add]
      congr 1; module
  obtain ⟨R, ⟨CR, hCR⟩, hR⟩ := exists_lift (E := pairSc ℓ δ h0 hmono (Option ι)) (m := m) (fun l => (T l).comp (N l) - c') h3
  refine ⟨N, N', K, R, ⟨max (max CN CN') (max CK CR), fun l => ⟨(hCN l).trans ((le_max_left _ _).trans (le_max_left _ _)), (hCN' l).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (hCK l).trans ((le_max_left _ _).trans (le_max_right _ _)), (hCR l).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩, hN', fun l x => ?_, fun l x => ?_⟩
  · rw [hK]; simp
  · rw [hR]; simp

end Par

end SFT.Filler
