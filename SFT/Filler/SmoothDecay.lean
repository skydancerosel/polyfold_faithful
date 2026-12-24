import SFT.Fredholm.EndLimit
import SFT.Building.CRFirstOrder
import SFT.Orbit.CauchyRiemannGluedLin
import GWMemoir.General.ContractionFormReadings

/-!
# The derivatives of the smooth points of the spaces on the half-cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), §3.8.  A smooth point of the
sc-Banach space with the levels `H^{ℓ+m,δ_m}(I × S¹)` is an element of all levels.  By the Sobolev embedding theorem it is a smooth function on `I × ℝ`, and for every `m`
all its derivatives are bounded by multiples of `e^{-δ_m|s|}`.

* **`exists_endLim`**: for a scale `SobModel I E` with orders which tend to infinity, an element `w` of all levels, and a cut-off function `χ(s)` with support in `I`: `χ w` is
  given by a smooth function `f` on `ℝ × ℝ`, periodic in `t`, with `EndLim δ univ f 0`: all derivatives are `O(e^{-δ_m|s|})`, for every `m`.
* `exists_endLim_vec`: the same for tuples, with values in `ℝ × ℝ^ι`.
* **`exists_endLim_pair`**: the same for the pairs `(h^x, h^y)` on the two half-cylinders.
* `IsSideCut`: the cut-off functions; `exists_isSideCut` gives them, for every position of the cut.

The estimates are not uniform in `m`: the constants depend on `m` and on the order of the derivative.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General GWMemoir.Neck SFT.Fredholm
open SFT.Orbit (SobModel vecE)

noncomputable section

namespace SFT.Filler

/-- **Cut-off functions of `s` with support in `I`**, constant for large `|s|`. -/
structure IsSideCut (I : Set ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  zero : ∀ s, s ∉ I → χ s = 0
  bot : ∃ a c, ∀ s ≤ a, χ s = c
  top : ∃ a c, ∀ s, a ≤ s → χ s = c

/-- On `ℝ⁺`: `χ = 0` for `s ≤ r`, `χ = 1` for `s ≥ r + 1`, `0 ≤ χ ≤ 1`, for every `r ≥ 0`. -/
theorem exists_isSideCut {r : ℝ} (hr : 0 ≤ r) : ∃ χ : ℝ → ℝ, IsSideCut (Ioi 0) χ ∧ (∀ s ≤ r, χ s = 0) ∧ (∀ s, r + 1 ≤ s → χ s = 1) ∧ ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := by
  have h0 : ∀ s ≤ r, Real.smoothTransition (s - r) = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ s, r + 1 ≤ s → Real.smoothTransition (s - r) = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
  exact ⟨fun s => Real.smoothTransition (s - r), ⟨Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const),
    fun s hs => h0 s ((not_lt.1 hs).trans hr), ⟨r, 0, h0⟩, ⟨r + 1, 1, h1⟩⟩, h0, h1,
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

/-- The reflection of a cut-off function on `ℝ⁺` is one on `ℝ⁻`. -/
theorem IsSideCut.refl {χ : ℝ → ℝ} (h : IsSideCut (Ioi 0) χ) : IsSideCut (Iio 0) fun s => χ (-s) where
  smooth := h.smooth.comp contDiff_neg
  zero s hs := h.zero _ fun h' => hs (by simpa using h')
  bot := let ⟨a, c, H⟩ := h.top; ⟨-a, c, fun s hs => H _ (by linarith)⟩
  top := let ⟨a, c, H⟩ := h.bot; ⟨-a, c, fun s hs => H _ (by linarith)⟩

section Scale

variable {I : Set ℝ} {E : ScBanach} (M : SobModel I E) {χ : ℝ → ℝ}

/-- **The smooth points have pointwise rates.**  Let the orders `k_m` tend to infinity, let the weights `δ_m` be positive and increasing, and let `w ∈ E₀` be in all levels.
Then `χ w` is given by a smooth periodic function all derivatives of which are `O(e^{-δ_m|s|})`, for every `m`. -/
theorem exists_endLim (hk : ∀ n, ∃ m₀, ∀ m, m₀ ≤ m → n ≤ M.k m) (hδ : ∀ m, 0 < M.δ m) (hmono : Monotone M.δ) (hχ : IsSideCut I χ) {w : E 0}
    (hw : ∀ m, w ∈ range (E.toBase m)) :
    ∃ f : ℝ × ℝ → ℝ, EndLim M.δ univ f (fun _ => 0) ∧ (∀ s t, f (s, t + 1) = f (s, t)) ∧ ∀ᵐ y ∂cyl, y.1 ∈ I → f y = χ y.1 * M.fn w y := by
  obtain ⟨a₁, c₁, h1⟩ := hχ.bot
  obtain ⟨a₂, c₂, h2⟩ := hχ.top
  choose v hv using hw
  -- the representatives on the levels
  obtain ⟨m₀, hm₀⟩ := hk 2
  let u : ∀ m, H (M.k m) (M.δ_nonneg m) := fun m => M.lift (v m)
  have hA : UniSmooth (fun (_ : Unit) _ => 1) fun _ (x : ℝ × ℝ) => χ x.1 := by
    refine (uniSmooth_cut (ι := Unit) hχ.smooth isClosed_univ (fun s hs => absurd (mem_univ s) hs) (a₁ := a₁) (a₂ := a₂) (c₁ := c₁) (c₂ := c₂) (fun s hs => h1 s hs)
      (fun s hs => h2 s hs) fun _ => 0).mono (w' := fun _ _ => 1) (fun _ _ => indicator_one_nonneg _ _) (K := 1) (fun i x => by simp) |> fun h => ?_
    simpa using h
  let F : ∀ m, m₀ ≤ m → ℝ × ℝ → ℝ := fun m hm x => χ x.1 * evC (hm₀ m hm) (u m) x
  have hF : ∀ m hm, CylClass (M.k m) (M.δ m) (F m hm) := fun m hm => by
    have g1 : UniCyl (M.k m) (M.δ m) fun (_ : Unit) => evC (hm₀ m hm) (u m) := by
      have := (cylClass_evC (hm₀ m hm) (u m)).uni
      exact this
    exact (g1.smul (M.δ_nonneg m) hA (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl).member ()
  have hae : ∀ m hm, ∀ᵐ y ∂cyl, F m hm y = χ y.1 * M.fn w y := fun m hm => by
    have g1 := (M.eq_iff m 0 (u m) (M.lift w)).1 (by rw [M.π_lift, M.π_lift, hv m]; rfl)
    filter_upwards [g1, evC_ae (hm₀ m hm) (u m)] with y e1 e2
    by_cases hy : y.1 ∈ I
    · change χ y.1 * evC _ (u m) y = _
      rw [← e2, e1 hy]; rfl
    · change χ y.1 * _ = _
      rw [hχ.zero _ hy, zero_mul, zero_mul]
  have heq : ∀ m hm, F m hm = F m₀ le_rfl := fun m hm =>
    gwIsoQ_rep_unique (hF m hm).cont (hF m₀ le_rfl).cont (hF m hm).per (hF m₀ le_rfl).per (by
      filter_upwards [hae m hm, hae m₀ le_rfl] with y e1 e2 using e1.trans e2.symm)
  set f := F m₀ le_rfl
  have hall : ∀ n k, CylClass k (M.δ n) f := fun n k => by
    obtain ⟨m₁, hm₁⟩ := hk k
    let m := max m₀ (max n m₁)
    have g := hF m (le_max_left m₀ (max n m₁))
    rw [heq m (le_max_left m₀ (max n m₁))] at g
    exact g.mono (hm₁ _ ((le_max_right _ _).trans (le_max_right _ _))) (M.δ_nonneg n) (hmono ((le_max_left _ _).trans (le_max_right _ _)))
  have hs : ContDiff ℝ ∞ f := contDiff_of_cylClass (hall 0)
  refine ⟨f, ⟨hδ, hs, contDiff_const, fun m => ⟨by simpa using hs, fun k => ?_⟩⟩, (hall 0 0).per, (hae m₀ le_rfl).mono fun y h _ => h⟩
  obtain ⟨C, hC⟩ := (uniSmooth_of_uniCyl (ι := Unit) (F := fun _ => f) (M.δ_nonneg m) fun k => (hall m k).uni).bound k
  refine ⟨|C|, abs_nonneg _, fun x _ => ?_⟩
  have e : wt (-(M.δ m)) x = expW (M.δ m) x := by rw [wt, expW, neg_mul]
  have h5 := hC () x
  rw [e] at h5
  simp only [sub_zero]
  exact h5.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (expW_pos _ _).le)

end Scale

/-! ## Tuples and pairs -/

section Vec

variable {ι : Type} [Fintype ι] {I : Set ℝ} {E : ScBanach} (M : SobModel I E) {χ : ℝ → ℝ}

lemma _root_.SFT.Fredholm.EndLim.sum {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {δ : ℕ → ℝ} (hδ : ∀ m, 0 < δ m) {I : Set ℝ} (s : Finset κ)
    {f : κ → ℝ × ℝ → X} (h : ∀ i ∈ s, EndLim δ I (f i) fun _ => 0) : EndLim δ I (fun x => ∑ i ∈ s, f i x) fun _ => 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EndLim.const (I := I) hδ (0 : X)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simpa using (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **The smooth points have pointwise rates**, for tuples with values in `ℝ × ℝ^ι`. -/
theorem exists_endLim_vec (hk : ∀ n, ∃ m₀, ∀ m, m₀ ≤ m → n ≤ M.k m) (hδ : ∀ m, 0 < M.δ m) (hmono : Monotone M.δ) (hχ : IsSideCut I χ) {w : Option ι → E 0}
    (hw : ∀ m o, w o ∈ range (E.toBase m)) :
    ∃ f : ℝ × ℝ → SFT.Orbit.Tgt ι, EndLim M.δ univ f (fun _ => 0) ∧ (∀ s t, f (s, t + 1) = f (s, t)) ∧
      ∀ᵐ y ∂cyl, y.1 ∈ I → f y = χ y.1 • M.vfn w y := by
  classical
  choose f h1 h2 h3 using fun o => exists_endLim M hk hδ hmono hχ (w := w o) fun m => hw m o
  have e : ∀ x, vecE ι (fun o => f o x) = ∑ o, f o x • vecE ι (Pi.single o 1) := fun x => by
    conv_lhs => rw [show (fun o => f o x) = ∑ o, f o x • (Pi.single o (1 : ℝ) : Option ι → ℝ) from by
      funext l; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul]
  refine ⟨fun x => vecE ι fun o => f o x, ?_, fun s t => by simp only [h2], ?_⟩
  · simp only [e]
    refine EndLim.sum hδ _ fun o _ => ?_
    exact ((h1 o).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (vecE ι (Pi.single o 1)))).congr rfl (by funext t; simp)
  · filter_upwards [ae_all_iff.2 h3] with y e1 hy
    rw [SobModel.vfn, ← map_smul]
    exact congrArg (vecE ι) (funext fun o => e1 o hy)

end Vec

section Pair

variable {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ}

lemma weight_pos (h0 : 0 < δ 0) (hmono : StrictMono δ) (m : ℕ) : 0 < δ m := h0.trans_le (hmono.monotone (Nat.zero_le m))

lemma pair_toBase {h0 : 0 ≤ δ 0} (m : ℕ) (v : (pairSc ℓ δ h0 hmono (Option ι)) m) : (pairSc ℓ δ h0 hmono (Option ι)).toBase m v =
    (fun o => (scHalfPosOff ℓ δ h0 hmono).toBase m (v.1 o), fun o => (scHalfNegOff ℓ δ h0 hmono).toBase m (v.2 o)) :=
  (ScBanach.prod_toBase _ _ m v).trans (Prod.ext (finPiScale_toBase (fun _ : Option ι => (scHalfPosOff ℓ δ h0 hmono).toScScale) m v.1)
    (finPiScale_toBase (fun _ : Option ι => (scHalfNegOff ℓ δ h0 hmono).toScScale) m v.2))

/-- **The smooth pairs `(h^x, h^y)`** on the two half-cylinders have pointwise rates: `χ h^x` and `χ(-s) h^y` are given by smooth functions with all derivatives
`O(e^{-δ_m|s|})`, for every `m`. -/
theorem exists_endLim_pair {χ : ℝ → ℝ} (hχ : IsSideCut (Ioi 0) χ) {h : (pairSc ℓ δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h ∈ range ((pairSc ℓ δ h0.le hmono (Option ι)).toBase m)) :
    ∃ f g : ℝ × ℝ → SFT.Orbit.Tgt ι, EndLim δ univ f (fun _ => 0) ∧ EndLim δ univ g (fun _ => 0) ∧ (∀ s t, f (s, t + 1) = f (s, t)) ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      (∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) → f y = χ y.1 • (SFT.Orbit.modP ℓ δ h0.le hmono).vfn (m := 0) h.1 y) ∧
      ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → g y = χ (-y.1) • (SFT.Orbit.modN ℓ δ h0.le hmono).vfn (m := 0) h.2 y := by
  have hk : ∀ n, ∃ m₀, ∀ m, m₀ ≤ m → n ≤ ℓ + m := fun n => ⟨n, fun m hm => by omega⟩
  have hx : ∀ m o, h.1 o ∈ range ((scHalfPosOff ℓ δ h0.le hmono).toBase m) := fun m o => by
    obtain ⟨v, rfl⟩ := hh m
    exact ⟨v.1 o, (congrArg (fun k => k.1 o) (pair_toBase m v)).symm⟩
  have hy : ∀ m o, h.2 o ∈ range ((scHalfNegOff ℓ δ h0.le hmono).toBase m) := fun m o => by
    obtain ⟨v, rfl⟩ := hh m
    exact ⟨v.2 o, (congrArg (fun k => k.2 o) (pair_toBase m v)).symm⟩
  obtain ⟨f, f1, f2, f3⟩ := exists_endLim_vec (SFT.Orbit.modP ℓ δ h0.le hmono) hk (weight_pos h0 hmono) hmono.monotone hχ hx
  obtain ⟨g, g1, g2, g3⟩ := exists_endLim_vec (SFT.Orbit.modN ℓ δ h0.le hmono) hk (weight_pos h0 hmono) hmono.monotone hχ.refl hy
  exact ⟨f, g, f1, g1, f2, g2, f3, g3⟩

end Pair

end SFT.Filler
