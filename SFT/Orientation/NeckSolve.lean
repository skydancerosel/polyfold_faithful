import SFT.Orientation.NeckFrameModel
import SFT.Orientation.NeckNear

/-!
# The total gluing map on the cylinder, by its values

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4.

The total gluing map `(ξ, b) ↦ (⊕ξ, ⊖ξ)` with asymptotic constants is given by a matrix of cut-off functions in the middle of the neck. Here `ξ = (ξ₁, ξ₂)`, `y₁(s, t) = ξ₁(s + R, t)`, `y₂(s, t) = ξ₂(s - R, t)`.

* `val_mulM`, `val_totL_fst`, `val_totL_snd`: the values.
* `avP_congr`: the mean value depends only on the values for `|s| < 3`.
* **`totL_loc`**: if `⊖(ξ, b) = 0` and `⊕(ξ, b) = 0` for `|s| < 3`, then `b = 0`, `y₁ = 0` for `s > -3` and `y₂ = 0` for `s < 3`.
* `totL_snd_congr`, `totL_fst_congr`: the two parts depend only on the values of `y₁`, `y₂` where they enter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : SmLoop V} [FiniteDimensional ℝ (kerLoops J S.1)]
  {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} {hδ : 0 ≤ δ} {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ)

theorem val_B (R : ℝ) (u : P (finrank ℝ V) k hδ) (p : ℝ × ℝ) : Mdl.val hk (B _ k hδ R u).1 p = Mdl.val hk u.1 (p.1 + R, p.2) ∧ Mdl.val hk (B _ k hδ R u).2 p = Mdl.val hk u.2 (p.1 - R, p.2) := by
  rw [B_apply]
  exact ⟨by rw [val_shN, sub_neg_eq_add], val_shN hk R _ p⟩

theorem val_mulM (y : P (finrank ℝ V) k hδ) (p : ℝ × ℝ) : Mdl.val hk (mulM _ k hδ h y).1 p = mC ρ θ 1 p.1 • Mdl.val hk y.1 p + mS ρ θ 1 p.1 • Mdl.val hk y.2 p ∧
    Mdl.val hk (mulM _ k hδ h y).2 p = mC ρ θ 1 p.1 • Mdl.val hk y.2 p - mS ρ θ 1 p.1 • Mdl.val hk y.1 p := by
  rw [mulM_apply, matL_apply]
  exact ⟨(map_add (Mdl.valL hk p) _ _).trans (congrArg₂ (· + ·) (val_cutN hk _ _ p) (val_cutN hk _ _ p)), (map_sub (Mdl.valL hk p) _ _).trans (congrArg₂ (· - ·) (val_cutN hk _ _ p) (val_cutN hk _ _ p))⟩

/-- The matrix is invertible at every point. -/
theorem eq_zero_of_mat (s : ℝ) {u v : V} (h1 : mC ρ θ 1 s • u + mS ρ θ 1 s • v = 0) (h2 : mC ρ θ 1 s • v - mS ρ θ 1 s • u = 0) : u = 0 ∧ v = 0 := by
  have e := fe_mul (ρ := ρ) (θ := θ) s
  constructor
  · calc u = ((mC ρ θ 1 s * mC ρ θ 1 s + mS ρ θ 1 s * mS ρ θ 1 s) * fe ρ s) • u := by rw [e, one_smul]
      _ = fe ρ s • (mC ρ θ 1 s • (mC ρ θ 1 s • u + mS ρ θ 1 s • v) - mS ρ θ 1 s • (mC ρ θ 1 s • v - mS ρ θ 1 s • u)) := by module
      _ = 0 := by rw [h1, h2]; simp
  · calc v = ((mC ρ θ 1 s * mC ρ θ 1 s + mS ρ θ 1 s * mS ρ θ 1 s) * fe ρ s) • v := by rw [e, one_smul]
      _ = fe ρ s • (mS ρ θ 1 s • (mC ρ θ 1 s • u + mS ρ θ 1 s • v) + mC ρ θ 1 s • (mC ρ θ 1 s • v - mS ρ θ 1 s • u)) := by module
      _ = 0 := by rw [h1, h2]; simp

/-- Two pairs with the same values of the second part and of the first part near `s = 0` agree on the two half-cylinders. -/
theorem mulM_loc {y : P (finrank ℝ V) k hδ} (h2 : (mulM _ k hδ h y).2 = 0) (h1 : ∀ p : ℝ × ℝ, |p.1| < 3 → Mdl.val hk (mulM _ k hδ h y).1 p = 0) :
    (∀ p : ℝ × ℝ, -3 < p.1 → Mdl.val hk y.1 p = 0) ∧ ∀ p : ℝ × ℝ, p.1 < 3 → Mdl.val hk y.2 p = 0 := by
  have e2 : ∀ p, mC ρ θ 1 p.1 • Mdl.val hk y.2 p - mS ρ θ 1 p.1 • Mdl.val hk y.1 p = 0 := fun p => by
    rw [← (val_mulM hk h y p).2, h2]; exact map_zero (Mdl.valL hk p)
  have mid : ∀ p : ℝ × ℝ, |p.1| < 3 → Mdl.val hk y.1 p = 0 ∧ Mdl.val hk y.2 p = 0 := fun p hp => eq_zero_of_mat p.1 (by rw [← (val_mulM hk h y p).1]; exact h1 p hp) (e2 p)
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · by_cases h3 : p.1 < 3
    · exact (mid p (abs_lt.2 ⟨hp, h3⟩)).1
    · have := e2 p
      rwa [fc_right h (by linarith), fs_right h (by linarith), zero_smul, one_smul, zero_sub, neg_eq_zero] at this
  · by_cases h3 : -3 < p.1
    · exact (mid p (abs_lt.2 ⟨h3, hp⟩)).2
    · have := e2 p
      rwa [fc_left h (by linarith), fs_left h (by linarith), zero_smul, one_smul, sub_zero] at this

section Const

variable {lam : Mdl.Sp V k hδ →L[ℝ] kerLoops J S.1} {μ : (ℝ → ℝ) → ℝ} (hl : IsAverage (b := Mdl.bas V) S.2.2 lam μ)

include hl in
/-- **The mean value depends only on the values near `s = 0`.** -/
theorem avP_congr {y y' : P (finrank ℝ V) k hδ} (e : ∀ p : ℝ × ℝ, |p.1| < 3 → Mdl.val hk y.1 p + Mdl.val hk y.2 p = Mdl.val hk y'.1 p + Mdl.val hk y'.2 p) : avP lam y = avP lam y' := by
  have e1 : cutN _ k hδ psi mult_psi (y.1 + y.2) = cutN _ k hδ psi mult_psi (y'.1 + y'.2) := Mdl.val_injective hk fun p => by
    rw [val_cutN, val_cutN]
    by_cases hp : |p.1| < 3
    · exact congrArg _ ((map_add (Mdl.valL hk p) _ _).trans ((e p hp).trans (map_add (Mdl.valL hk p) _ _).symm))
    · rcases (not_lt.1 hp).lt_or_eq with h1 | h1
      · rw [psi_zero p.1 h1, zero_smul, zero_smul]
      · rw [show psi p.1 = 0 from theta_eq_zero isCutoff_stdCutoff 1 (by linarith), zero_smul, zero_smul]
  have h2 := congrArg lam e1
  rw [hl.loc mult_psi fun s => psi_one, hl.loc mult_psi fun s => psi_one] at h2
  exact congrArg (fun a => (1 / 2 : ℝ) • a) h2

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] (lam)

theorem val_totL_fst (R : ℝ) (x : P (finrank ℝ V) k hδ × (kerLoops J S.1 × U)) (p : ℝ × ℝ) : Mdl.val hk (totL lam S.2.2 (Mdl.bas V) U h R x).1.1 p =
    Mdl.val hk (mulM _ k hδ h (B _ k hδ R x.1)).1 p + (w₀ ρ θ p.1 • (avP lam (B _ k hδ R x.1)).1 (p.2 : S¹) + kR ρ θ R p.1 • x.2.1.1 (p.2 : S¹)) := by
  rw [totL_apply]
  exact (map_add (Mdl.valL hk p) _ _).trans (congrArg _ ((map_add (Mdl.valL hk p) _ _).trans (congrArg₂ (· + ·) (Filler.val_cutL' hk _ _ p) (Filler.val_cutL' hk _ _ p))))

theorem val_totL_snd (R : ℝ) (x : P (finrank ℝ V) k hδ × (kerLoops J S.1 × U)) (p : ℝ × ℝ) : Mdl.val hk (totL lam S.2.2 (Mdl.bas V) U h R x).2.1 p =
    Mdl.val hk (mulM _ k hδ h (B _ k hδ R x.1)).2 p - w₁ ρ θ p.1 • (avP lam (B _ k hδ R x.1)).1 (p.2 : S¹) := by
  rw [totL_apply, sub_eq_add_neg]
  exact (map_add (Mdl.valL hk p) _ _).trans (congrArg _ ((map_neg (Mdl.valL hk p) _).trans (congrArg _ (Filler.val_cutL' hk _ _ p))))

theorem totL_snd_snd (R : ℝ) (x : P (finrank ℝ V) k hδ × (kerLoops J S.1 × U)) : (totL lam S.2.2 (Mdl.bas V) U h R x).2.2 = avP lam (B _ k hδ R x.1) := by rw [totL_apply]

variable {lam}

include hl in
/-- **The total gluing map can be solved locally.** -/
theorem totL_loc {R : ℝ} (hR : 4 ≤ R) {x : P (finrank ℝ V) k hδ × (kerLoops J S.1 × U)} (h2 : (totL lam S.2.2 (Mdl.bas V) U h R x).2 = 0) (h1 : ∀ p : ℝ × ℝ, |p.1| < 3 → Mdl.val hk (totL lam S.2.2 (Mdl.bas V) U h R x).1.1 p = 0) :
    x.2.1 = 0 ∧ (∀ p : ℝ × ℝ, -3 < p.1 → Mdl.val hk (B _ k hδ R x.1).1 p = 0) ∧ ∀ p : ℝ × ℝ, p.1 < 3 → Mdl.val hk (B _ k hδ R x.1).2 p = 0 := by
  set f := (totL lam S.2.2 (Mdl.bas V) U h R x).1.1 with hf
  set y'' := (mulM _ k hδ h).symm (f, 0) with hy
  have e0 : mulM _ k hδ h y'' = (f, 0) := (mulM _ k hδ h).apply_symm_apply _
  have hy0 := mulM_loc hk h (y := y'') (by rw [e0]) (by rw [e0]; exact h1)
  have a0 : avP lam y'' = 0 := by
    have e : avP lam (0 : P (finrank ℝ V) k hδ) = 0 := by rw [← avC_apply, map_zero]
    rw [← e]
    refine avP_congr hk hl fun p hp => ?_
    rw [hy0.1 p (abs_lt.1 hp).1, hy0.2 p (abs_lt.1 hp).2]
    exact congrArg₂ (· + ·) (map_zero (Mdl.valL hk p)).symm (map_zero (Mdl.valL hk p)).symm
  have e1 : totL lam S.2.2 (Mdl.bas V) U h R ((B _ k hδ R).symm y'', (0, x.2.2)) = totL lam S.2.2 (Mdl.bas V) U h R x := by
    have e2 : (totL lam S.2.2 (Mdl.bas V) U h R x).1.2 = x.2.2 := by rw [totL_apply]
    have e3 : totL lam S.2.2 (Mdl.bas V) U h R x = ((f, x.2.2), 0) := Prod.ext (Prod.ext rfl e2) h2
    rw [e3, totL_apply]
    change ((_ + (_ + _), _), (_, _)) = _
    rw [(B _ k hδ R).apply_symm_apply, a0, e0]
    simp only [map_zero, add_zero, neg_zero]
    rfl
  have e4 := totL_injective S.2.2 h hl hR e1
  have b0 : x.2.1 = 0 := (congrArg (fun z => z.2.1) e4).symm
  have y0 : B _ k hδ R x.1 = y'' := by rw [← e4]; exact (B _ k hδ R).apply_symm_apply _
  exact ⟨b0, by rw [y0]; exact hy0.1, by rw [y0]; exact hy0.2⟩

include hl in
/-- **The second part depends only on `y₁` for `s > -3` and on `y₂` for `s < 3`.** -/
theorem totL_snd_congr {R : ℝ} {x x' : P (finrank ℝ V) k hδ × (kerLoops J S.1 × U)} (h1 : ∀ p : ℝ × ℝ, -3 < p.1 → Mdl.val hk (B _ k hδ R x.1).1 p = Mdl.val hk (B _ k hδ R x'.1).1 p)
    (h2 : ∀ p : ℝ × ℝ, p.1 < 3 → Mdl.val hk (B _ k hδ R x.1).2 p = Mdl.val hk (B _ k hδ R x'.1).2 p) : (totL lam S.2.2 (Mdl.bas V) U h R x).2 = (totL lam S.2.2 (Mdl.bas V) U h R x').2 := by
  have a : avP lam (B _ k hδ R x.1) = avP lam (B _ k hδ R x'.1) := avP_congr hk hl fun p hp => by rw [h1 p (abs_lt.1 hp).1, h2 p (abs_lt.1 hp).2]
  refine Prod.ext (Mdl.val_injective hk fun p => ?_) (by rw [totL_snd_snd, totL_snd_snd, a])
  rw [val_totL_snd, val_totL_snd, a, (val_mulM hk h _ p).2, (val_mulM hk h _ p).2]
  congr 2
  · by_cases hp : p.1 < 3
    · rw [h2 p hp]
    · rw [fc_right h (by linarith), zero_smul, zero_smul]
  · by_cases hp : -3 < p.1
    · rw [h1 p hp]
    · rw [fs_left h (by linarith), zero_smul, zero_smul]

include hl in
/-- The first part near `s = 0`. -/
theorem totL_fst_congr {R : ℝ} {x x' : P (finrank ℝ V) k hδ × (kerLoops J S.1 × U)} (h0 : x.2.1 = x'.2.1) (h1 : ∀ p : ℝ × ℝ, -3 < p.1 → Mdl.val hk (B _ k hδ R x.1).1 p = Mdl.val hk (B _ k hδ R x'.1).1 p)
    (h2 : ∀ p : ℝ × ℝ, p.1 < 3 → Mdl.val hk (B _ k hδ R x.1).2 p = Mdl.val hk (B _ k hδ R x'.1).2 p) {p : ℝ × ℝ} (hp : |p.1| < 3) :
    Mdl.val hk (totL lam S.2.2 (Mdl.bas V) U h R x).1.1 p = Mdl.val hk (totL lam S.2.2 (Mdl.bas V) U h R x').1.1 p := by
  have a : avP lam (B _ k hδ R x.1) = avP lam (B _ k hδ R x'.1) := avP_congr hk hl fun p hp => by rw [h1 p (abs_lt.1 hp).1, h2 p (abs_lt.1 hp).2]
  rw [val_totL_fst, val_totL_fst, a, h0, (val_mulM hk h _ p).1, (val_mulM hk h _ p).1, h1 p (abs_lt.1 hp).1, h2 p (abs_lt.1 hp).2]

/-- The first part for `-6 < s < -1` is `y₁ + b`, and for `1 < s < 6` it is `y₂ + b`. -/
theorem val_totL_left {R : ℝ} (hR : 7 ≤ R) (x : P (finrank ℝ V) k hδ × (kerLoops J S.1 × U)) {p : ℝ × ℝ} (h1 : -6 < p.1) (h2 : p.1 < -1) :
    Mdl.val hk (totL lam S.2.2 (Mdl.bas V) U h R x).1.1 p = Mdl.val hk (B _ k hδ R x.1).1 p + x.2.1.1 (p.2 : S¹) := by
  rw [val_totL_fst, (val_mulM hk h _ p).1, w₀, kR_one h (by linarith) (by linarith), fc_left h h2.le, fs_left h h2.le]
  simp

theorem val_totL_right {R : ℝ} (hR : 7 ≤ R) (x : P (finrank ℝ V) k hδ × (kerLoops J S.1 × U)) {p : ℝ × ℝ} (h1 : 1 < p.1) (h2 : p.1 < 6) :
    Mdl.val hk (totL lam S.2.2 (Mdl.bas V) U h R x).1.1 p = Mdl.val hk (B _ k hδ R x.1).2 p + x.2.1.1 (p.2 : S¹) := by
  rw [val_totL_fst, (val_mulM hk h _ p).1, w₀, kR_one h (by linarith) (by linarith), fc_right h h1.le, fs_right h h1.le]
  simp

end Const

end SFT.Orientation
