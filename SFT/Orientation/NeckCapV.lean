import SFT.Orientation.TotPath
import SFT.Orientation.OrbitFrames
import SFT.Orientation.GlueHat
import SFT.Orientation.NeckFrameModel
import SFT.Orientation.SurfaceOr

/-!
# The two caps of an orbit, glued with a neck of any length

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15.

`C_S` is the operator of a positive end with the loop `S` on the contact plane, `C_{S~}` the one of a negative end. The orientation `o⁻ = negOr o` of `C_{S~}` is defined by the gluing of the two with a neck of a fixed length.

* `near_shift`, `glue_shift`: the shift takes `C_S` to itself up to a compact operator, and it preserves the orientations.
* `capHat`: the total gluing map `(y, x) ↦ M B_R (x, y~)`, `y~` the reflected map.
* **`glue_capHat`**: for the rotation as matrix of cut-off functions and every length `R` it takes `o⁻ ⊕ o` to `o_ℂ ⊕ (1 ⊗ 1*)`, `o_ℂ` the complex orientation of `C_0`. There is no sign.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {k : ℕ} {d : ℝ} {S : SmLoop V}

/-! ## 1. The shift -/

theorem near_shift (a : CapGap J₀ S d) (k : ℕ) (c : ℝ) : Near (shN (finrank ℝ V) (k + 1) a.pos.le c) (shN (finrank ℝ V) k a.pos.le c) (capF a k) (capF a k) := by
  refine near_of_isCompact ?_
  have h1 : IsCompactOperator ((capAt a k c).1 - (capF a k).1) := cpt_capAt a k c
  refine (congrArg (fun f : Mdl.Sp V (k + 1) a.pos.le → Mdl.Sp V k a.pos.le => IsCompactOperator f) (funext fun v => ?_)).mp ((h1.comp_clm (shN (finrank ℝ V) (k + 1) a.pos.le c : _ →L[ℝ] _)).neg)
  change -((capAt a k c).1 (shN (finrank ℝ V) (k + 1) a.pos.le c v) - (capF a k).1 (shN (finrank ℝ V) (k + 1) a.pos.le c v)) = (capF a k).1 (shN (finrank ℝ V) (k + 1) a.pos.le c v) - shN (finrank ℝ V) k a.pos.le c ((capF a k).1 v)
  rw [capAt_shift, neg_sub]

/-- **The shift preserves the orientations** of `C_S`. -/
theorem glue_shift (a : CapGap J₀ S d) (k : ℕ) (c : ℝ) (r : Or (capF a k)) : glue (near_shift a k c) r = r := by
  have n1 := near_of_eq (capAt_shift a k c)
  have n2 : Near (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (capF a k) (capAt a k c) := near_refl (cpt_capAt a k c)
  refine glue_injective n2 ?_
  rw [glue_glue (near_shift a k c) n2 ((near_shift a k c).trans n2), glue_refl_eq_tr (cpt_capAt a k c), ← shift_capF a k c r, ← glue_eq_conjOr n1 (capAt_shift a k c)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) r

theorem reflE_apply' {n m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (u : Fin n → H m hδ) (i : Fin n) : reflE n m hδ u i = reflH 0 0 (u i) := rfl

theorem reflE_shN {n m : ℕ} (hm : 2 ≤ m) {δ : ℝ} {hδ : 0 ≤ δ} (c : ℝ) (u : Fin n → H m hδ) : reflE n m hδ (shN n m hδ c u) = shN n m hδ (-c) (reflE n m hδ u) := funext fun i => by
  refine evC_injective hm (funext fun p => ?_)
  rw [reflE_apply', shN_apply, evC_reflH hm, evC_shH hm, shN_apply, evC_shH hm, reflE_apply', evC_reflH hm]
  congr 1; exact Prod.ext (by change -p.1 - c = -(p.1 - -c); ring) rfl

/-! ## 2. The gluing of the two caps -/

/-- **The total gluing map of the two caps**, `(y, x) ↦ M B_R (x, y~)`. -/
def capHat (n m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) (e : (Fin n → H m hδ) ≃L[ℝ] (Fin n → H m hδ)) (R : ℝ) : ((Fin n → H m hδ) × (Fin n → H m hδ)) ≃L[ℝ] ((Fin n → H m hδ) × (Fin n → H m hδ)) :=
  ((ContinuousLinearEquiv.prodComm ℝ (Fin n → H m hδ) (Fin n → H m hδ)).trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr e)).trans ((B n m hδ R).trans (mulM n m hδ hM))

theorem capHat_apply {n m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) (e : (Fin n → H m hδ) ≃L[ℝ] (Fin n → H m hδ)) (R : ℝ) (q : (Fin n → H m hδ) × (Fin n → H m hδ)) : capHat n m hδ hM e R q = mulM n m hδ hM (B n m hδ R (q.2, e q.1)) := rfl

/-- The maps of the splicing are the gluing with the matrix `neckMatrix_rot`. -/
theorem neckS_hat {n m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (R : ℝ) (u : P n m hδ) : (neckS n m hδ 1 R).hat u = mulM n m hδ neckMatrix_rot (B n m hδ R u) := by
  have hc : ∀ s, mC (fun _ => 0) rotAng 1 s = csA 1 s := fun s => by rw [mC, mul_zero, Real.exp_zero, one_mul]; rfl
  have hσ : ∀ s, mS (fun _ => 0) rotAng 1 s = snA 1 s := fun s => by rw [mS, mul_zero, Real.exp_zero, one_mul]; rfl
  rw [Splice.hat_apply]
  refine Prod.ext (ext_ev fun i => ?_) (ext_ev fun i => ?_)
  · filter_upwards [ev_matL (neckMatrix_rot.mult_mC 1) (neckMatrix_rot.mult_mS 1) (B n m hδ R u) i, ev_add (cutN n m hδ _ (mult_csA 1) (shN n m hδ (-R) u.1)) (cutN n m hδ _ (mult_snA 1) (shN n m hδ R u.2)) i, ev_cutN (mult_csA 1) (shN n m hδ (-R) u.1) i, ev_cutN (mult_snA 1) (shN n m hδ R u.2) i] with x a1 a2 a3 a4
    refine (a2.trans ?_).trans a1.1.symm
    rw [a3, a4, hc, hσ]; rfl
  · filter_upwards [ev_matL (neckMatrix_rot.mult_mC 1) (neckMatrix_rot.mult_mS 1) (B n m hδ R u) i, ev_sub (cutN n m hδ _ (mult_csA 1) (shN n m hδ R u.2)) (cutN n m hδ _ (mult_snA 1) (shN n m hδ (-R) u.1)) i, ev_cutN (mult_csA 1) (shN n m hδ R u.2) i, ev_cutN (mult_snA 1) (shN n m hδ (-R) u.1) i] with x a1 a2 a3 a4
    refine (a2.trans ?_).trans a1.2.symm
    rw [a3, a4, hc, hσ]; rfl

variable (hk : 2 ≤ k) (a : CapGap J₀ S d) (b : CapGap J₀ S.neg d) (z : CapGap J₀ (Mdl.zeroLoop V) d) (h : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), d < |μ|)

theorem exists_capHat_two : ∃ hn : Near (capHat (finrank ℝ V) (k + 1) a.pos.le neckMatrix_rot (reflE _ _ _) 2) (capHat (finrank ℝ V) k a.pos.le neckMatrix_rot (reflE' _ _ _) 2) (prodOp (capF b k) (capF a k)) (prodOp (capF z k) (midF J₀ S k a.pos h)),
    ∀ o, glue hn (sumRay (negOr hk a b z h o) o) = sumRay (zeroOr hk z) (unitOr (isIso_midF a.pos h)) := by
  have n1 := near_of_eq (swap_sum₀ (capF a k) (capF b k))
  have n2 := (near_id (capF a k)).sum (near_of_eq (revF_refl hk b))
  have n3 := (spliceCpt_cap hk a b z h).near_hat
  have n12 := n1.trans n2
  have n := n12.trans n3
  have hn : Near (capHat (finrank ℝ V) (k + 1) a.pos.le neckMatrix_rot (reflE _ _ _) 2) (capHat (finrank ℝ V) k a.pos.le neckMatrix_rot (reflE' _ _ _) 2) (prodOp (capF b k) (capF a k)) (prodOp (capF z k) (midF J₀ S k a.pos h)) :=
    Orientation.Near.congr n (fun v => neckS_hat 2 _) (fun v => neckS_hat 2 _)
  refine ⟨hn, fun o => ?_⟩
  have e : glue hn (sumRay (negOr hk a b z h o) o) = glue n (sumRay (negOr hk a b z h o) o) := glue_congr _ _ (fun v => (neckS_hat 2 _).symm) (fun v => (neckS_hat 2 _).symm) _
  rw [e, ← glue_glue n12 n3 n, ← glue_glue n1 n2 n12, glue_eq_conjOr n1 (swap_sum₀ (capF a k) (capF b k))]
  have s1 := sumRay_swap (swap_sum₀ (capF a k) (capF b k)) (negOr hk a b z h o) o
  refine (congrArg (fun q => glue n3 (glue n2 q)) s1).trans ?_
  rw [glue_sgn, glue_sgn, glue_sum (near_id (capF a k)) (near_of_eq (revF_refl hk b)) n2, glue_refl, glue_hat _ (isIso_midF a.pos h)]
  have s2 := negOr_spec hk a b z h o
  rw [capStack, stackOr] at s2
  rw [← s2, sumRay_sgn_left, glue_eq_conjOr _ (revF_refl hk b)]
  refine sgn_congr ?_ _
  have hp := Near.even_par (near_of_eq (revF_refl hk b))
  have e3 : par (capF b k) * par (capF a k) + par (revF hk b) * par (capF a k) = (par (revF hk b) + par (capF b k)) * par (capF a k) := by ring
  rw [e3]; exact hp.mul_right _

/-- **The two caps with a neck of any length**: the total gluing takes `o⁻ ⊕ o` to the complex orientation and `1 ⊗ 1*`. -/
theorem glue_capHat (R : ℝ) : ∃ hn : Near (capHat (finrank ℝ V) (k + 1) a.pos.le neckMatrix_rot (reflE _ _ _) R) (capHat (finrank ℝ V) k a.pos.le neckMatrix_rot (reflE' _ _ _) R) (prodOp (capF b k) (capF a k)) (prodOp (capF z k) (midF J₀ S k a.pos h)),
    ∀ o, glue hn (sumRay (negOr hk a b z h o) o) = sumRay (zeroOr hk z) (unitOr (isIso_midF a.pos h)) := by
  obtain ⟨n2, e2⟩ := exists_capHat_two hk a b z h
  have n1 := (near_shift b k (2 - R)).sum (near_shift a k (2 - R))
  have n := n1.trans n2
  have sq : ∀ {m : ℕ} (e : Mdl.Sp V m a.pos.le ≃L[ℝ] Mdl.Sp V m a.pos.le) (_ : ∀ c u, e (shN _ m a.pos.le c u) = shN _ m a.pos.le (-c) (e u)) (q : Mdl.Sp V m a.pos.le × Mdl.Sp V m a.pos.le),
      capHat (finrank ℝ V) m a.pos.le neckMatrix_rot e 2 (shN _ m a.pos.le (2 - R) q.1, shN _ m a.pos.le (2 - R) q.2) = capHat (finrank ℝ V) m a.pos.le neckMatrix_rot e R q := fun {m} e he q => by
    rw [capHat_apply, capHat_apply]
    refine congrArg _ (Prod.ext ?_ ?_)
    · change shN _ m a.pos.le (-2) (shN _ m a.pos.le (2 - R) q.2) = shN _ m a.pos.le (-R) q.2
      rw [shN_shN]; congr 1; ring
    · change shN _ m a.pos.le 2 (e (shN _ m a.pos.le (2 - R) q.1)) = shN _ m a.pos.le R (e q.1)
      rw [he, shN_shN]; congr 1; ring
  have r1 := sq (m := k + 1) (reflE _ _ _) (reflE_shN (by omega))
  have r2 := sq (m := k) (reflE' _ _ _) fun c u => (congrArg (fun q => -q) (reflE_shN hk c u)).trans (map_neg (shN _ k a.pos.le (-c)) _).symm
  have hn : Near (capHat (finrank ℝ V) (k + 1) a.pos.le neckMatrix_rot (reflE _ _ _) R) (capHat (finrank ℝ V) k a.pos.le neckMatrix_rot (reflE' _ _ _) R) (prodOp (capF b k) (capF a k)) (prodOp (capF z k) (midF J₀ S k a.pos h)) := Orientation.Near.congr n r1 r2
  refine ⟨hn, fun o => ?_⟩
  have e : glue hn (sumRay (negOr hk a b z h o) o) = glue n (sumRay (negOr hk a b z h o) o) := glue_congr _ _ (fun v => (r1 v).symm) (fun v => (r2 v).symm) _
  rw [e, ← glue_glue n1 n2 n, glue_sum (near_shift b k (2 - R)) (near_shift a k (2 - R)) n1, glue_shift, glue_shift, e2]

end SFT.Orientation
