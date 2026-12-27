import SFT.Orientation.ConstTrace
import SFT.Filler.AntiGluing

/-!
# The total gluing of the splicing and the rotation of the pairs

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and (4.15); Fish–Hofer, *Polyfold and SFT Notes II*, §3.6.

The splicing uses, for a neck of length `R` with the twist `ϑ`, the total hat gluing `(h^x, h^y) ↦ (β_a h^x + (1 - β_a) h^y(s - R, t - ϑ), -(1 - β_a) h^x + β_a h^y(s - R, t - ϑ))`, `β_a(s) = β(s - R/2)`, and the coefficients
`λ_i = ½ [∮ ⟨Y_i, h^x(R/2, ·)⟩ + ∮ ⟨Y_i, h^y(-R/2, ·)⟩]` of the asymptotic constant. The orientations are computed with the matrix `mulM` of a pair `ρ, θ` after the shift `B` to the middle of the neck, and with the average `avP`. Here the two are compared.

* **`phiHat_pr`**: for the matrix of the cut-off function `β` (`neckMatrix_cut`) and the half length `R/2`, the hat gluing of a pair is `mulM ∘ B`, read in the coordinate `s ∈ [0, R]`, of the pair whose second map is rotated by `ϑ`. There is no sign.
* `antiL_pr_eq`: the same for vector-valued pairs and the anti-gluing `antiL`.
* **`lam_pr_eq`**: the numbers `λ_i` are the coefficients of `avP (mean) ∘ B` of this pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm SFT.Filler SFT.Orbit
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

section Values

variable {n m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

variable (n m hδ) in
/-- The rotation by `ϑ` of all components. -/
def rotV (ϑ : ℝ) (v : Fin n → H m hδ) : Fin n → H m hδ := fun i => shH 0 ϑ (v i)

/-- A cut-off function in the middle of the neck, read from the end. -/
theorem shH_cutN {f : ℝ → ℝ} (hf : ∀ l, Mult l f) {g : ℝ → ℝ} (hg : Mult m g) (r : ℝ) (hfg : ∀ s, g s = f (s - r)) (u : Fin n → H m hδ) (i : Fin n) : shH r 0 (cutN n m hδ f hf u i) = mulHL g hg (shH r 0 (u i)) := by
  refine (shH_mulF r (isCoef_of_s hf) (u i)).trans (H.ext_ae ?_)
  filter_upwards [val_mulF (isCoef_shift r (isCoef_of_s hf)) (shH r 0 (u i)), val_mulHL g hg (shH r 0 (u i))] with x h1 h2
  rw [h1, h2, hfg]

/-- **The gluing** `β_a u + (1 - β_a) v(· - R, · - ϑ)`. -/
theorem mulM_fst (R ϑ : ℝ) (u v : Fin n → H m hδ) (i : Fin n) :
    shH (R / 2) 0 ((mulM n m hδ (neckMatrix_cut hβ) (B n m hδ (R / 2) (u, rotV n m hδ ϑ v))).1 i) = mulHL _ (m1 hβ R m) (u i) + mulHL _ (m2 hβ R m) (shH R ϑ (v i)) := by
  have e1 : shH (R / 2) 0 (shH (-(R / 2)) 0 (u i)) = u i := by rw [shH_comp_shH, add_neg_cancel, add_zero, shH_zero_zero]
  have e2 : shH (R / 2) 0 (shH (R / 2) 0 (shH 0 ϑ (v i))) = shH R ϑ (v i) := by rw [shH_comp_shH, shH_comp_shH]; congr 2 <;> ring
  refine (map_add (shH (R / 2) 0) _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact (shH_cutN ((neckMatrix_cut hβ).mult_mC 1) (m1 hβ R m) (R / 2) (fun s => (mC_mS_cut (β := β) (s - R / 2)).1.symm) _ i).trans (congrArg _ e1)
  · exact (shH_cutN ((neckMatrix_cut hβ).mult_mS 1) (m2 hβ R m) (R / 2) (fun s => (mC_mS_cut (β := β) (s - R / 2)).2.symm) _ i).trans (congrArg _ e2)

/-- **The anti-gluing** `-(1 - β_a) u + β_a v(· - R, · - ϑ)`. -/
theorem mulM_snd (R ϑ : ℝ) (u v : Fin n → H m hδ) (i : Fin n) :
    shH (R / 2) 0 ((mulM n m hδ (neckMatrix_cut hβ) (B n m hδ (R / 2) (u, rotV n m hδ ϑ v))).2 i) = mulHL _ (m5 hβ R m) (u i) + mulHL _ (m1 hβ R m) (shH R ϑ (v i)) := by
  have e1 : shH (R / 2) 0 (shH (-(R / 2)) 0 (u i)) = u i := by rw [shH_comp_shH, add_neg_cancel, add_zero, shH_zero_zero]
  have e2 : shH (R / 2) 0 (shH (R / 2) 0 (shH 0 ϑ (v i))) = shH R ϑ (v i) := by rw [shH_comp_shH, shH_comp_shH]; congr 2 <;> ring
  have e3 : mulHL _ (m5 hβ R m) (u i) = -mulHL _ (m2 hβ R m) (u i) := H.ext_ae (by
    have h0 := Lp.coeFn_neg (valCLM m hδ (mulHL _ (m2 hβ R m) (u i)))
    filter_upwards [val_mulHL _ (m5 hβ R m) (u i), val_mulHL _ (m2 hβ R m) (u i), h0] with x h1 h2 h3
    rw [h1, map_neg, h3, Pi.neg_apply, h2]; ring)
  rw [e3, neg_add_eq_sub]
  refine (map_sub (shH (R / 2) 0) _ _).trans (congrArg₂ (· - ·) ?_ ?_)
  · exact (shH_cutN ((neckMatrix_cut hβ).mult_mC 1) (m1 hβ R m) (R / 2) (fun s => (mC_mS_cut (β := β) (s - R / 2)).1.symm) _ i).trans (congrArg _ e2)
  · exact (shH_cutN ((neckMatrix_cut hβ).mult_mS 1) (m2 hβ R m) (R / 2) (fun s => (mC_mS_cut (β := β) (s - R / 2)).2.symm) _ i).trans (congrArg _ e1)

end Values

/-! ## 1. The hat gluing -/

section Hat

variable {n : ℕ} {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (m : ℕ)

/-- The pair in the middle of the neck: `mulM (B (u, v rotated by ϑ))`. -/
def midPair (R : ℝ) (u v : Cyl ℓ δ h0 hmono (Fin n) m) : P n (ℓ + m) (δ_nonneg δ h0 hmono m) := mulM n (ℓ + m) (δ_nonneg δ h0 hmono m) (neckMatrix_cut hβ) (B n (ℓ + m) (δ_nonneg δ h0 hmono m) (R / 2) (u, rotV n (ℓ + m) (δ_nonneg δ h0 hmono m) ϑ v))

/-- **The total hat gluing is the matrix `mulM` in the middle of the neck**, with the first component restricted to `(0, R) × S¹`. -/
theorem phiHat_pr (u v : Cyl ℓ δ h0 hmono (Fin n) m) (i : Fin n) :
    PhiHat ℓ δ h0 hmono hβ hR2 ϑ m (qPo ℓ δ h0 hmono m (u i), qNo ℓ δ h0 hmono m (v i)) =
      ((LZo ℓ δ h0 hmono R m).mkQL (shH (R / 2) 0 ((midPair hβ ϑ m R u v).1 i)), shH (R / 2) 0 ((midPair hβ ϑ m R u v).2 i)) := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (congrArg (LZo ℓ δ h0 hmono R m).mkQL (mulM_fst hβ R ϑ u v i)).symm
    exact (map_add (LZo ℓ δ h0 hmono R m).mkQL _ _).symm
  · exact (mulM_snd hβ R ϑ u v i).symm

/-- The anti-gluing of vector-valued pairs. -/
theorem antiL_pr_eq (u v : Cyl ℓ δ h0 hmono (Fin n) m) : antiL hβ hR2 ϑ m (pr m u v) = shN n (ℓ + m) (δ_nonneg δ h0 hmono m) (R / 2) (midPair hβ ϑ m R u v).2 :=
  funext fun i => (antiL_pr hβ hR2 ϑ m u v i).trans (mulM_snd hβ R ϑ u v i).symm

end Hat

/-! ## 2. The asymptotic constant -/

section Lam

universe v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n d : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)} (w : LoopWeights b J S d)
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- The pairing with the loops `Y_i` in the notation of the splicing. -/
theorem trH_mulT {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hm : 2 ≤ m) (Y : LoopMat Q (Fin d) (Fin n)) (p : Q) (hY : ∀ i l t, Y.B i l (p, t) = w.Y i l (0, t)) (r : ℝ) (u : Fin n → H m hδ) (i : Fin d) :
    trH (by omega : 1 ≤ m) r (mulT hm Y p u i) = w.pairAt (by omega) r i u := by
  have e : mulT hm Y p u i = ∑ l, mulF m hδ (w.Y i l) (w.coef i l) (u l) := H.ext_ae (by
    have h1 : ∀ᵐ x ∂cyl, ∀ l, valCLM m hδ (mulF m hδ (w.Y i l) (w.coef i l) (u l)) x = w.Y i l x * valCLM m hδ (u l) x := ae_all_iff.2 fun l => val_mulF (w.coef i l) (u l)
    have h2 := Lp.coeFn_finsetSum (μ := cyl) Finset.univ fun l => valCLM m hδ (mulF m hδ (w.Y i l) (w.coef i l) (u l))
    filter_upwards [val_mulT hm Y p u i, h1, h2] with x a1 a2 a3
    refine a1.trans (Eq.trans ?_ (((congrArg (fun q : Lp ℝ 2 cyl => q x) (map_sum (valCLM m hδ) _ _)).trans a3).symm))
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [a2 l, hY, w.const i l x.1 x.2]; rfl)
  rw [e, map_sum, w.pairAt_apply]

/-- The pairing after a shift. -/
theorem LoopWeights.pairAt_shN {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hm : 1 ≤ m) (r r' : ℝ) (i : Fin d) (u : Fin n → H m hδ) : w.pairAt hm r' i (shN n m hδ r u) = w.pairAt hm (r' - r) i u := by
  rw [w.pairAt_apply, w.pairAt_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : mulF m hδ (w.Y i l) (w.coef i l) (shN n m hδ r u l) = shH r 0 (mulF m hδ (w.Y i l) (w.coef i l) (u l)) := by
    rw [shH_mulF r (w.coef i l) (u l)]
    refine H.ext_ae ?_
    filter_upwards [val_mulF (w.coef i l) (shH r 0 (u l)), val_mulF (isCoef_shift r (w.coef i l)) (shH r 0 (u l))] with x h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [w.const i l x.1 x.2, w.const i l (x.1 - r) x.2]
  rw [e, trH_shH]

/-- **The coefficients `λ_i` of the splicing are those of the average `avP`** in the middle of the neck, if the loops `Y_i` of the splicing at the parameter `p` are those of the weights. -/
theorem lam_pr_eq (N : NeckData Q (Fin n) (Fin d)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {p : Q} (hp : p ∈ N.D ∩ N.C) (ha : N.a p ≠ 0) (hY : ∀ i l t, N.Yx.B i l (p, t) = w.Y i l (0, t)) (m : ℕ) (u v : Cyl ℓ δ h0 hmono (Fin n) m) (i : Fin d) :
    N.lam hℓ δ h0 hmono p m (pr m u v) i =
      w.X.repr (avP (w.mean (hδ := δ_nonneg δ h0 hmono m) (by omega : 1 ≤ ℓ + m)) (B n (ℓ + m) (δ_nonneg δ h0 hmono m) (glLength (N.a p) / 2) (u, rotV n (ℓ + m) (δ_nonneg δ h0 hmono m) (glTwist (N.a p)) v))) i := by
  have e : (fun i => shH (glLength (N.a p)) (glTwist (N.a p)) (v i)) = shN n (ℓ + m) (δ_nonneg δ h0 hmono m) (glLength (N.a p)) (rotV n (ℓ + m) (δ_nonneg δ h0 hmono m) (glTwist (N.a p)) v) := funext fun i => by
    rw [shN_apply, rotV, shH_comp_shH, add_zero, zero_add]
  rw [N.lam_pr hℓ hp ha, w.avP_mean, trH_mulT w _ N.Yx p hY, trH_mulT w _ N.Yx p hY, e, w.pairAt_shN, w.X.repr_sum_self]
  rw [show glLength (N.a p) / 2 - glLength (N.a p) = -(glLength (N.a p) / 2) by ring]

end Lam

end SFT.Orientation
