import SFT.Building.BuildingShear
import SFT.Filler.ShearReading

/-!
# The values of the shears of sections and forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

The shears act on the necks only, and only on the second half of a neck. There the value of the sheared section at `(s, t)` is the value of the section at `(s, t - θ χ(-s))`, in the trivialization of the neck.

* `shPt χ θ b (s, t)`: the point `(s, t)` for `b = true`, `(s, t - θ χ(-s))` for `b = false`.
* **`NeckSystem.sev_secShear`**, **`NeckSystem.ev_formShear`**: the values on the discs of the necks; `sev_secShear_off`, `ev_formShear_off`: away from the necks nothing changes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Filler (IsRep sgn exists_isRep_one sgn_mul_sgn isRep_pairShear)
open SFT.Fredholm

noncomputable section

namespace SFT

/-- **The shift of a point of a neck**: on the second half, `(s, t) ↦ (s, t - θ χ(-s))`. -/
def shPt (χ : ℝ → ℝ) (θ : ℝ) : Bool → ℝ × ℝ → ℝ × ℝ
  | true, y => y
  | false, y => (y.1, y.2 - θ * χ (-y.1))

@[simp] lemma shPt_fst (χ : ℝ → ℝ) (θ : ℝ) (b : Bool) (y : ℝ × ℝ) : (shPt χ θ b y).1 = y.1 := by cases b <;> rfl

lemma shPt_neg (χ : ℝ → ℝ) (θ : ℝ) (b : Bool) (y : ℝ × ℝ) : shPt χ (-θ) b (shPt χ θ b y) = y := by
  cases b
  · exact Prod.ext rfl (by simp [shPt])
  · rfl

lemma shPt_of_zero {χ : ℝ → ℝ} (θ : ℝ) (b : Bool) {y : ℝ × ℝ} (h : χ (-y.1) = 0) : shPt χ θ b y = y := by
  cases b
  · exact Prod.ext rfl (by simp [shPt, h])
  · rfl

namespace NeckSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] {ℓ : ℕ} (𝒮 : NeckSystem B A 𝒩 ι) {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n))
  {χ : 𝒩 → ℝ → ℝ} (hχ : ∀ n, IsNeckProfile (𝒮.𝒯 n).s₀ (χ n))

/-- Away from the necks the sheared section has the same values. -/
theorem sev_secShear_off (θ : 𝒩 → ℝ) {m : ℕ} (x : (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) {z : X.S} (hz : z ∉ W.pts) (hO : ∀ n, (𝒮.𝓔 n).Off z) :
    EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (𝒮.secShear M χ θ m x) = EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z x := by
  rw [secShear, patchAct_apply, map_add, map_sum, Finset.sum_eq_zero, add_zero]
  intro n _
  obtain ⟨f, hf⟩ := exists_isRep_one (show 2 ≤ ℓ + 1 + m by omega) (pairShear (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι) (χ n) (θ n) m ((M n).ρ m x) - (M n).ρ m x)
  exact ((M n).η_spec m _ _ f hf).2 z hz (hO n)

/-- Away from the necks the sheared form has the same values. -/
theorem ev_formShear_off (θ : 𝒩 → ℝ) {m : ℕ} (x : (B.sp ℓ hℓ) m) {z : X.S} (hz : z ∉ W.pts) (hO : ∀ n, (𝒮.𝓔 n).Off z) : B.ev hℓ m z (𝒮.formShear M χ θ m x) = B.ev hℓ m z x := by
  rw [formShear, patchAct_apply, map_add, map_sum, Finset.sum_eq_zero, add_zero]
  intro n _
  obtain ⟨f, hf⟩ := exists_isRep_one (show 2 ≤ ℓ + m by omega) (pairShear ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι) (χ n) (θ n) m ((M n).ρ' m x) - (M n).ρ' m x)
  exact ((M n).η'_spec m _ _ f hf).2 z hz (hO n)

/-- The difference of a sheared element and the element itself. -/
lemma isRep_shear_sub {ℓ' m : ℕ} {d : ℕ → ℝ} {h0 : 0 ≤ d 0} {hmono : StrictMono d} {hk : 2 ≤ ℓ' + m} {x : (pairSc ℓ' d h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} {χ : ℝ → ℝ} (hχ : IsShearProfile χ) (hf : IsRep hk x f) (θ : ℝ) :
    ∃ g, IsRep hk (pairShear ℓ' d h0 hmono (Option ι) χ θ m x - x) g ∧ ∀ b (y : ℝ × ℝ), 0 < y.1 → g b y = f b (shPt χ θ b y) - f b y := by
  obtain ⟨f', hf', h1⟩ := isRep_pairShear hχ hf θ
  have h2 := hf.lin hf' (-1)
  rw [neg_one_smul, neg_add_eq_sub] at h2
  refine ⟨_, h2, fun b y hy => ?_⟩
  cases b
  · rw [(h1 y hy).2, neg_one_smul, neg_add_eq_sub]; rfl
  · rw [(h1 y hy).1, neg_one_smul, neg_add_eq_sub]; rfl

include hχ in
/-- **The values of the sheared section** on the disc `b` of the neck `n`. -/
theorem sev_secShear (θ : 𝒩 → ℝ) {m : ℕ} (x : (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (n : 𝒩) (b : Bool) {y : ℝ × ℝ} (hy : 0 < y.1) :
    EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar ((𝒮.𝓔 n).φ b) y) (𝒮.secShear M χ θ m x) = EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar ((𝒮.𝓔 n).φ b) y) x +
      ((𝒮.𝒯 n).κ y.1 * (𝒮.𝒯 n).κ y.1) • ((𝒮.𝒯 n).T b).L' (X.polar ((𝒮.𝓔 n).φ b) y)
        (((𝒮.𝒯 n).T b).L (X.polar ((𝒮.𝓔 n).φ b) (shPt (χ n) (θ n) b y)) (EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar ((𝒮.𝓔 n).φ b) (shPt (χ n) (θ n) b y)) x) -
          ((𝒮.𝒯 n).T b).L (X.polar ((𝒮.𝓔 n).φ b) y) (EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar ((𝒮.𝓔 n).φ b) y) x)) := by
  have hz : X.polar ((𝒮.𝓔 n).φ b) y ∉ W.pts := ((𝒮.𝓔 n).disk b).polar_notMem hy.le
  have hk : 2 ≤ ℓ + 1 + m := by omega
  rw [secShear, patchAct_apply, map_add, map_sum, Finset.sum_eq_single n (fun k _ hkn => ?_) (by simp)]
  · obtain ⟨f, hf, h1⟩ := (M n).ρ_spec m hk x
    obtain ⟨g, hg, h2⟩ := isRep_shear_sub (hχ n).prof hf (θ n)
    rw [((M n).η_spec m hk _ g hg).1 b y hy, h2 b y hy, h1 b y hy, h1 b _ (by rwa [shPt_fst]), shPt_fst, ← smul_sub, map_smul, smul_smul]
  · obtain ⟨f, hf⟩ := exists_isRep_one hk (pairShear (ℓ + 1) (𝒮.δ k) (𝒮.h0 k) (𝒮.hmono k) (Option ι) (χ k) (θ k) m ((M k).ρ m x) - (M k).ρ m x)
    exact ((M k).η_spec m _ _ f hf).2 _ hz (𝒮.off_polar hkn.symm b hy.le)

include hχ in
/-- **The values of the sheared form** on `∂_s`, on the disc `b` of the neck `n`. -/
theorem ev_formShear (θ : 𝒩 → ℝ) {m : ℕ} (x : (B.sp ℓ hℓ) m) (n : 𝒩) (b : Bool) {y : ℝ × ℝ} (hy : 0 < y.1) :
    B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) y) (𝒮.formShear M χ θ m x) (X.ds ((𝒮.𝓔 n).φ b) (X.polar ((𝒮.𝓔 n).φ b) y)) = B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) y) x (X.ds ((𝒮.𝓔 n).φ b) (X.polar ((𝒮.𝓔 n).φ b) y)) +
      ((𝒮.𝒯 n).κ y.1 * (𝒮.𝒯 n).κ y.1) • ((𝒮.𝒯 n).T b).L' (X.polar ((𝒮.𝓔 n).φ b) y)
        (((𝒮.𝒯 n).T b).L (X.polar ((𝒮.𝓔 n).φ b) (shPt (χ n) (θ n) b y)) (B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) (shPt (χ n) (θ n) b y)) x (X.ds ((𝒮.𝓔 n).φ b) (X.polar ((𝒮.𝓔 n).φ b) (shPt (χ n) (θ n) b y)))) -
          ((𝒮.𝒯 n).T b).L (X.polar ((𝒮.𝓔 n).φ b) y) (B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) y) x (X.ds ((𝒮.𝓔 n).φ b) (X.polar ((𝒮.𝓔 n).φ b) y)))) := by
  have hz : X.polar ((𝒮.𝓔 n).φ b) y ∉ W.pts := ((𝒮.𝓔 n).disk b).polar_notMem hy.le
  have hk : 2 ≤ ℓ + m := by omega
  rw [formShear, patchAct_apply, map_add, map_sum, add_apply, Finset.sum_eq_single n (fun k _ hkn => ?_) (by simp)]
  · obtain ⟨f, hf, h1⟩ := (M n).ρ'_spec m hk x
    obtain ⟨g, hg, h2⟩ := isRep_shear_sub (hχ n).prof hf (θ n)
    rw [((M n).η'_spec m hk _ g hg).1 b y hy, h2 b y hy, h1 b y hy, h1 b _ (by rwa [shPt_fst]), shPt_fst, ← smul_sub, map_smul, smul_smul, mul_mul_mul_comm, sgn_mul_sgn, one_mul]
  · obtain ⟨f, hf⟩ := exists_isRep_one hk (pairShear ℓ (𝒮.δ k) (𝒮.h0 k) (𝒮.hmono k) (Option ι) (χ k) (θ k) m ((M k).ρ' m x) - (M k).ρ' m x)
    exact ((M k).η'_spec m _ _ f hf).2 _ hz (𝒮.off_polar hkn.symm b hy.le)

end NeckSystem

end SFT
