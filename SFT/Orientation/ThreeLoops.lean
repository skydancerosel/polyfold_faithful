import SFT.Orientation.NeckTransport
import SFT.Orientation.StabFamily
import SFT.Fredholm.Examples

/-!
# Three loops on the cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, 15.4, and Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*: the orientations of the determinants of `∂_s + J ∂_t + S(s,t)` on `ℝ × S¹` are compatible with the gluing at a
nondegenerate loop. Here this is proved for the orientation of the determinant along the filled operators of polyfold theory, when the length of the neck goes to infinity.

`S₀`, `S₁`, `S₂` are three loops of symmetric matrices, `A_i = -J ∂_t - S_i`; `A_1` has no eigenvalue in `[-δ, δ]`, `δ > 0`.

* `isBijective_loop`: `∂_s + J ∂_t + S₁(t)` is an isomorphism with the weight `e^{δ|s|}`.
* `ThreeLoops`: two coefficients, `Z₁` from `S₀` to `S₁` and `Z₂` from `S₁` to `S₂`, equal to `S₁` for `s ≥ 1` and for `s ≤ -1`; `ThreeLoops.hasEnds`: the glued coefficient goes from `S₀` to `S₂`.
* **`ThreeLoops.transport`**: the transport of `r₁ ⊕ r₂` to the glued operator is `glueOr r₁ r₂ ⊕ (1 ⊗ 1*)`, for every stabilization and all large `R`.
* `ThreeLoops.exists_stab`: a stabilization exists. `threeLoops_std`, `threeLoops_example`: examples with different loops.
* `splicePath_rot`: an example of a path of cut-off maps, the rotations by the angles `t θ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V}

/-- **The operator of one loop is an isomorphism** if `A = -J ∂_t - S` has no eigenvalue in `[-δ, δ]`. -/
theorem isBijective_loop {S : C(S¹, V →L[ℝ] V)} (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ μ ∈ specSet (asymOp J S), δ < |μ|) (hS : IsSymm S) (hs : IsLoopSmooth S) :
    Function.Bijective (dOp k hδ.le (matJ b J) (matS b S) (isCoef_matS hs)) := dOp_bijective hδ.le h0 hS hs

/-- **Three loops**: `Z₁` goes from `S₀` to `S₁` and `Z₂` from `S₁` to `S₂`. -/
structure ThreeLoops (b : OrthonormalBasis (Fin n) ℝ V) (J : ComplexStr V) (δ Δ : ℝ) (S₀ S₁ S₂ : C(S¹, V →L[ℝ] V)) (Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ) : Prop where
  pos : 0 < δ
  lt : δ < Δ
  ends₁ : HasEnds b S₀ S₁ Z₁
  ends₂ : HasEnds b S₁ S₂ Z₂
  gap₁ : GapEnds J Δ S₀ S₁
  gap₂ : GapEnds J Δ S₁ S₂
  /-- The middle loop: no eigenvalue in `[-δ, δ]`. -/
  mid : ∀ μ ∈ specSet (asymOp J S₁), δ < |μ|
  right : ∀ i l x, 1 ≤ x.1 → Z₁ i l x = matS b S₁ i l x
  left : ∀ i l x, x.1 ≤ -1 → Z₂ i l x = matS b S₁ i l x

namespace ThreeLoops

variable {δ Δ : ℝ} {S₀ S₁ S₂ : C(S¹, V →L[ℝ] V)} {Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ} (D : ThreeLoops b J δ Δ S₀ S₁ S₂ Z₁ Z₂)
include D

theorem coef : NeckCoef Z₁ Z₂ (matS b S₁) := ⟨D.ends₁.coef, D.ends₂.coef, isCoef_matS D.gap₁.smooth_p, D.right, D.left, fun _ _ _ _ _ => rfl⟩

theorem gap₃ : GapEnds J Δ S₀ S₂ := ⟨D.gap₁.symm_m, D.gap₂.symm_p, D.gap₁.smooth_m, D.gap₂.smooth_p, D.gap₁.gap_m, D.gap₂.gap_p⟩

omit D in
theorem pD_add₃ {A A' A'' : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ A) (h' : ContDiff ℝ ∞ A') (e : ∀ x, A'' x = A x + A' x) (a a' : ℕ) (x : ℝ × ℝ) : pD a a' A'' x = pD a a' A x + pD a a' A' x := by
  obtain rfl : A'' = A + A' := funext e
  exact congrFun (pD_add_fun h h' a a') x

/-- **The glued coefficient goes from `S₀` to `S₂`.** -/
theorem hasEnds (R : ℝ) : HasEnds b S₀ S₂ (glZ Z₁ Z₂ (matS b S₁) R) := by
  have c := D.coef
  have z₀ := c.h₀
  have m0 := isCoef_matS (b := b) D.gap₁.smooth_m
  have m2 := isCoef_matS (b := b) D.gap₂.smooth_p
  refine ⟨c.isCoef_glZ R, fun k ε hε => ?_, fun k ε hε => ?_⟩
  · obtain ⟨r, hr⟩ := D.ends₂.end_p k ε hε
    refine ⟨max (r + R) (2 - R), fun i l x hx a a' ha => ?_⟩
    have h1 : r ≤ x.1 - R := by linarith [(le_max_left (r + R) (2 - R)).trans hx]
    have h2 : 1 - R < x.1 := by linarith [(le_max_right (r + R) (2 - R)).trans hx]
    have f1 := (isCoef_shift R ((D.ends₂.coef i l).add ((IsCoef.const (-1)).mul (m2 i l)))).smPer.1
    have f2 := ((isCoef_shZ (-R) D.ends₁.coef i l).add ((IsCoef.const (-1)).mul (z₀ i l))).smPer.1
    rw [pD_add₃ f1 f2 (fun y => by change _ = (Z₂ i l (y.1 - R, y.2) + -1 * matS b S₂ i l y) + _; rw [glZ, shZ, shZ]; ring) a a' x, pD_shift R (fun y => Z₂ i l y + -1 * matS b S₂ i l y),
      pD_eq_zero_of_isOpen (U := {y : ℝ × ℝ | 1 - R < y.1}) (isOpen_lt continuous_const continuous_fst) (fun y hy => by
        have hy' : 1 - R < y.1 := hy
        rw [c.shZ₁ i l (by linarith)]; ring) a a' h2, add_zero]
    exact hr i l (x.1 - R, x.2) h1 a a' ha
  · obtain ⟨r, hr⟩ := D.ends₁.end_m k ε hε
    refine ⟨max (r + R) (2 - R), fun i l x hx a a' ha => ?_⟩
    have h1 : x.1 - -R ≤ -r := by linarith [le_max_left (r + R) (2 - R)]
    have h2 : x.1 < R - 1 := by linarith [le_max_right (r + R) (2 - R)]
    have f1 := (isCoef_shift (-R) ((D.ends₁.coef i l).add ((IsCoef.const (-1)).mul (m0 i l)))).smPer.1
    have f2 := ((isCoef_shZ R D.ends₂.coef i l).add ((IsCoef.const (-1)).mul (z₀ i l))).smPer.1
    rw [pD_add₃ f1 f2 (fun y => by change _ = (Z₁ i l (y.1 - -R, y.2) + -1 * matS b S₀ i l y) + _; rw [glZ, shZ, shZ]; ring) a a' x, pD_shift (-R) (fun y => Z₁ i l y + -1 * matS b S₀ i l y),
      pD_eq_zero_of_isOpen (U := {y : ℝ × ℝ | y.1 < R - 1}) (isOpen_lt continuous_fst continuous_const) (fun y hy => by
        have hy' : y.1 < R - 1 := hy
        rw [c.shZ₂ i l (by linarith)]; ring) a a' h2, add_zero]
    exact hr i l (x.1 - -R, x.2) h1 a a' ha

/-! ### The operators -/

variable (k : ℕ)

/-- `D_{Z₁}`. -/
def op₁ : FredholmOp (Fin n → H (k + 1) D.pos.le) (Fin n → H k D.pos.le) := ⟨dOp k D.pos.le (matJ b J) Z₁ D.coef.h₁, (D.ends₁.fredholm D.gap₁ k k D.pos D.lt D.pos D.lt).1⟩

/-- `D_{Z₂}`. -/
def op₂ : FredholmOp (Fin n → H (k + 1) D.pos.le) (Fin n → H k D.pos.le) := ⟨dOp k D.pos.le (matJ b J) Z₂ D.coef.h₂, (D.ends₂.fredholm D.gap₂ k k D.pos D.lt D.pos D.lt).1⟩

/-- `D_{S₁}`, the operator of the middle loop. -/
def op₀ : FredholmOp (Fin n → H (k + 1) D.pos.le) (Fin n → H k D.pos.le) := ⟨dOp k D.pos.le (matJ b J) (matS b S₁) D.coef.h₀,
  isFredholm_of_surjective_of_finite_ker (isBijective_loop k D.pos D.mid D.gap₁.symm_p D.gap₁.smooth_p).2 (by
    rw [LinearMap.ker_eq_bot.2 (isBijective_loop k D.pos D.mid D.gap₁.symm_p D.gap₁.smooth_p).1]; infer_instance)⟩

theorem isIso_op₀ : IsIso (D.op₀ k) := isBijective_loop k D.pos D.mid D.gap₁.symm_p D.gap₁.smooth_p

/-- **The glued operator** on the cylinder with a neck of length `2R`. -/
def op₃ (R : ℝ) : FredholmOp (Fin n → H (k + 1) D.pos.le) (Fin n → H k D.pos.le) := ⟨dOp k D.pos.le (matJ b J) (glZ Z₁ Z₂ (matS b S₁) R) (D.coef.isCoef_glZ R), ((D.hasEnds R).fredholm D.gap₃ k k D.pos D.lt D.pos D.lt).1⟩

/-- The filled operator. -/
def fill (R : ℝ) : FredholmOp (P n (k + 1) D.pos.le) (P n k D.pos.le) := fillOp D.coef R (D.op₃ k R).2 (D.op₀ k).2

/-- **The gluing of orientations at the middle loop is the limit `R → ∞` of the transport along the filled operators, without a sign.** -/
theorem transport {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (𝒮 : Stab (P n (k + 1) D.pos.le) (P n k D.pos.le) C K) (h : 𝒮.Good (prodOp (D.op₁ k) (D.op₂ k))) :
    ∀ᶠ R in atTop, ∃ (hs : SpliceCpt (neckS n (k + 1) D.pos.le 1 R) (neckS n k D.pos.le 1 R) (D.op₁ k) (D.op₂ k) (D.op₃ k R) (D.op₀ k)) (h' : 𝒮.Good (D.fill k R)), ∀ (r₁ : Or (D.op₁ k)) (r₂ : Or (D.op₂ k)),
      conjOr (neckS n (k + 1) D.pos.le 1 R).hat (neckS n k D.pos.le 1 R).hat (fillOp_hat D.coef R (D.op₃ k R).2 (D.op₀ k).2) (Stab.move h h' (sumRay r₁ r₂)) = sumRay (glueOr hs (D.isIso_op₀ k) r₁ r₂) (unitOr (D.isIso_op₀ k)) :=
  (neck_transport D.coef D.pos (D.op₁ k).2 (D.op₂ k).2 (D.op₀ k).2 (D.isIso_op₀ k) 𝒮 h).mono fun R hR => hR (D.op₃ k R).2

/-- A stabilization exists. -/
theorem exists_stab : ∃ (m : ℕ) (𝒮 : Stab (P n (k + 1) D.pos.le) (P n k D.pos.le) (Fin m → ℝ) (Ker (prodOp (D.op₁ k) (D.op₂ k)))), 𝒮.Good (prodOp (D.op₁ k) (D.op₂ k)) := Stab.exists_good _

end ThreeLoops

/-! ## Examples -/

/-- `β(s) S(t) + (1 - β(s)) S'(t)`: from `S` to `S'`. -/
def stdZ (b : OrthonormalBasis (Fin n) ℝ V) (S S' : C(S¹, V →L[ℝ] V)) (i l : Fin n) (x : ℝ × ℝ) : ℝ := stdCutoff x.1 * (matS b S i l x + -1 * matS b S' i l x) + matS b S' i l x

theorem stdZ_left (S S' : C(S¹, V →L[ℝ] V)) (i l : Fin n) {x : ℝ × ℝ} (h : x.1 ≤ -1) : stdZ b S S' i l x = matS b S i l x := by rw [stdZ, isCutoff_stdCutoff.one_of_le _ h]; ring
theorem stdZ_right (S S' : C(S¹, V →L[ℝ] V)) (i l : Fin n) {x : ℝ × ℝ} (h : 1 ≤ x.1) : stdZ b S S' i l x = matS b S' i l x := by rw [stdZ, isCutoff_stdCutoff.zero_of_ge h]; ring

theorem hasEnds_stdZ {S S' : C(S¹, V →L[ℝ] V)} (hs : IsLoopSmooth S) (hs' : IsLoopSmooth S') : HasEnds b S S' (stdZ b S S') := by
  have hm : ∀ l, Mult l stdCutoff := fun l => by
    have := mult_cutM isCutoff_stdCutoff 0 l
    simpa using this
  exact hasEnds_of_eq (L := 1) (fun i l => ((isCoef_of_s hm).mul ((isCoef_matS hs i l).add ((IsCoef.const (-1)).mul (isCoef_matS hs' i l)))).add (isCoef_matS hs' i l)) (fun i l _ h => stdZ_left S S' i l h.le) fun i l _ h => stdZ_right S S' i l h.le

/-- **Any three loops with the gaps** give an example. -/
theorem threeLoops_std {δ Δ : ℝ} (pos : 0 < δ) (lt : δ < Δ) {S₀ S₁ S₂ : C(S¹, V →L[ℝ] V)} (g₁ : GapEnds J Δ S₀ S₁) (g₂ : GapEnds J Δ S₁ S₂) (mid : ∀ μ ∈ specSet (asymOp J S₁), δ < |μ|) : ThreeLoops b J δ Δ S₀ S₁ S₂ (stdZ b S₀ S₁) (stdZ b S₁ S₂) where
  pos := pos
  lt := lt
  ends₁ := hasEnds_stdZ g₁.smooth_m g₁.smooth_p
  ends₂ := hasEnds_stdZ g₂.smooth_m g₂.smooth_p
  gap₁ := g₁
  gap₂ := g₂
  mid := mid
  right i l _ h := stdZ_right S₀ S₁ i l h
  left i l _ h := stdZ_left S₁ S₂ i l h

/-- The eigenvalues of `-i ∂_t - c` are the numbers `2πn - c`. -/
theorem spec_constS {c μ : ℝ} (h : μ ∈ specSet (asymOp iStr (constS c))) : ∃ n : ℤ, c + μ = n * (2 * Real.pi) := by
  by_contra hne
  push Not at hne
  refine zero_not_mem_specSet_constS hne ?_
  obtain ⟨u, hu0, hu⟩ := mem_specSet_iff_loop.1 h
  refine mem_specSet_iff_loop.2 ⟨u, hu0, fun t => (hu t).congr_deriv ?_⟩
  rw [constS_apply, constS_apply, zero_smul, add_zero, add_smul]

theorem spec_constS_abs {c μ : ℝ} (hc : |c| = 1) (h : μ ∈ specSet (asymOp iStr (constS c))) : 1 ≤ |μ| := by
  obtain ⟨n, hn⟩ := spec_constS h
  have hpi := Real.pi_gt_three
  by_contra hlt
  have h1 := abs_lt.1 (not_le.1 hlt)
  rcases (abs_eq zero_le_one).1 hc with rfl | rfl
  · have a1 : (0 : ℝ) < n := by by_contra h; nlinarith [not_lt.1 h]
    have a2 : (1 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast a1 : (0 : ℤ) < n)
    nlinarith
  · have a1 : (n : ℝ) < 0 := by by_contra h; nlinarith [not_lt.1 h]
    have a3 : n < 0 := by exact_mod_cast a1
    have a4 : n ≤ -1 := by omega
    have a2 : (n : ℝ) ≤ -1 := by exact_mod_cast a4
    nlinarith

theorem gapEnds_constS {c c' : ℝ} (hc : |c| = 1) (hc' : |c'| = 1) : GapEnds iStr 1 (constS c) (constS c') :=
  ⟨isSymm_constS c, isSymm_constS c', isLoopSmooth_constS c, isLoopSmooth_constS c', fun μ hμ h => by
    have := spec_constS_abs hc hμ
    rw [abs_of_pos h.1] at this; linarith [h.2], fun μ hμ h => by
    have := spec_constS_abs hc' hμ
    rw [abs_of_neg h.2] at this; linarith [h.1]⟩

/-- **An example** in `ℂ`: the loops `1`, `-1`, `1`. Between `1` and `-1` the eigenvalue `0` is crossed. -/
theorem threeLoops_example : ThreeLoops Complex.orthonormalBasisOneI iStr (1 / 2) 1 (constS 1) (constS (-1)) (constS 1) (stdZ Complex.orthonormalBasisOneI (constS 1) (constS (-1))) (stdZ Complex.orthonormalBasisOneI (constS (-1)) (constS 1)) :=
  threeLoops_std (by norm_num) (by norm_num) (gapEnds_constS (by norm_num) (by norm_num)) (gapEnds_constS (by norm_num) (by norm_num)) fun μ hμ => by linarith [spec_constS_abs (c := -1) (by norm_num) hμ]

/-- **An example of a path of cut-off maps**: the rotations by the angles `t θ`. -/
theorem splicePath_rot (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (θ : ℝ) : SplicePath fun t : I => Splice.rot X (t * θ) := by
  have hc : Continuous fun t : I => Real.cos (t * θ) • ContinuousLinearMap.id ℝ X := (Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const)).smul continuous_const
  have hs : Continuous fun t : I => Real.sin (t * θ) • ContinuousLinearMap.id ℝ X := (Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const)).smul continuous_const
  exact ⟨hc, hs, hs, hc, hc, hs, hs, hc⟩

end SFT.Orientation
