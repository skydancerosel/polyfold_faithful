import SFT.Orientation.LineCylinder

/-!
# The orientation of a trivial cylinder is `1 ⊗ 1*`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*.

A sphere with two punctures `p` (positive) and `n` (negative) and frames `ℂ ⊕ ξ` which come from one frame on the cylinder. The operator is `∂_s + J ∂_t + S(t)` with `S = 0 ⊕ S₀`; at the ends one has the orientations `o` of the orbit and `o⁻`.

**`CylFrames.glue_unit`**: together with the complex orientation of the constants which are opposite at the two ends, the orientation for the order `(p, n)` is `1 ⊗ 1*`, for even and for odd orbits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Fredholm
open SFT.EndSystem SFT.EndSystem.EndBundle

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

namespace CylFrames

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {𝓕 : B.PunctureFrames A} {p n : W.Γ} {J₀ : ComplexStr V} {S : SmLoop V} (c : CylFrames 𝓕 p n (sumCS J₀) (sumSmLoop S))
  {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} [DecidableEq W.Γ] [Fintype W.Γ] (𝒞 : Cuts 𝓕 hB hℓ m)
  [FiniteDimensional ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1)] [CompleteSpace (kerLoops (sumCS J₀) (sumSmLoop S).1)]
  (hk : 2 ≤ ℓ + m) (a : CapGap J₀ S (W.w m (𝓕.Φ p).x)) (b : CapGap J₀ S.neg (W.w m (𝓕.Φ p).x)) (z : CapGap J₀ (Mdl.zeroLoop V) (W.w m (𝓕.Φ p).x)) (hg : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), W.w m (𝓕.Φ p).x < |μ|)
  (a' : CapGap (sumCS J₀) (sumSmLoop S) (W.w m (𝓕.Φ p).x)) (b'' : CapGap (sumCS J₀) (sumSmLoop S.neg) (W.w m (𝓕.Φ p).x)) (b' : CapGap (sumCS J₀) (sumSmLoop S).neg (W.w m (𝓕.Φ p).x))
  (hS : ∀ ν ∈ specSet (Fredholm.asymOp (sumCS J₀) (sumSmLoop S).1), |ν| ≤ W.w m (𝓕.Φ p).x → ν = 0) (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1))

set_option maxHeartbeats 1600000 in
include 𝒞 in
/-- **The orientation of a trivial cylinder**: `E`, `E'` are the coordinates on the cylinder, `D` is the operator there, `n0` puts the constants which are opposite at the two ends beside it. The orientation for the order `(p, n)`, with `o` at `p` and `o⁻` at `n`, is taken to `1 ⊗ 1*`. -/
theorem glue_unit (h : IsCxMatched B) (hA : B.IsZeroOrder A) (hF : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (o : Or (capF a (ℓ + m))) {u : EndOrs 𝓕 m ℓ} (hp : u p = glue (c.nearU_p hk a') (sumOr hk a a' o))
    (hn : u n = glue (c.nearU_n hk a' b') (loopOr b'' b' rfl (sumSmLoop_neg S) (sumOr hk b b'' (negOr hk a b z hg o)))) {rX : Or (crF m hB hℓ hA hF)} (hr : IsSurfOr 𝒞 h hA hF u [n, p] rX) :
    ∃ (E : Mdl.Sp (SumV V) (ℓ + m + 1) a'.pos.le ≃L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (E' : Mdl.Sp (SumV V) (ℓ + m) a'.pos.le ≃L[ℝ] (B.sp ℓ hℓ) m) (D : FredholmOp (Mdl.Sp (SumV V) (ℓ + m + 1) a'.pos.le) (Mdl.Sp (SumV V) (ℓ + m) a'.pos.le))
      (N : Near E E' D (crF m hB hℓ hA hF)) (n0 : Near (ContinuousLinearEquiv.prodComm ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1) (Mdl.Sp (SumV V) (ℓ + m + 1) a'.pos.le)) (punitE (Mdl.Sp (SumV V) (ℓ + m) a'.pos.le)).symm
        (prodOp (zK (kerLoops (sumCS J₀) (sumSmLoop S).1)) D) (antiOp (Mdl.bas (SumV V)) (ℓ + m) a'.pos.le (sumSmLoop S).2.2 a'.pos hS (sumSmLoop S).2.1)) (r : Or D),
      (∀ v q, sev hB (hℓ.trans (Nat.le_succ ℓ)) m (X.polar (𝓕.Φ p).φ q) (E v) = (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) v q))) ∧
      (∀ v q, B.ev hℓ m (X.polar (𝓕.Φ p).φ q) (E' v) (X.ds (𝓕.Φ p).φ (X.polar (𝓕.Φ p).φ q)) = (1 / 2 : ℝ) • (𝓕.Φ p).Λ (X.polar (𝓕.Φ p).φ q) (c.γp (Mdl.val hk v q))) ∧
      (∀ v, (crF m hB hℓ hA hF).1 (E v) = E' (D.1 v)) ∧ rX = glue N r ∧
      glue n0 (sumRay (cstOr h0) r) = unitOr (isIso_antiOp (b := Mdl.bas (SumV V)) (k := ℓ + m) (hδ := a'.pos.le) (sumSmLoop S).2.2 a'.pos hS (sumSmLoop S).2.1) := by
  have zS : CapGap (sumCS J₀) (Mdl.zeroLoop (SumV V)) (W.w m (𝓕.Φ p).x) := capGap_zero a'.pos a'.lt
  obtain ⟨E, hE⟩ := c.exists_secE m hB hℓ
  obtain ⟨E', hE'⟩ := c.exists_formE m hℓ
  let D : FredholmOp (Mdl.Sp (SumV V) (ℓ + m + 1) a'.pos.le) (Mdl.Sp (SumV V) (ℓ + m) a'.pos.le) := conjOp E.symm E'.symm (crF m hB hℓ hA hF)
  have eD : ∀ v, (crF m hB hℓ hA hF).1 (E v) = E' (D.1 v) := fun v => (E'.apply_symm_apply _).symm
  have hD : IsLnOp hk (sumCS J₀) D.1 fun q => (sumSmLoop S).1 (q.2 : S¹) := by
    have h1 := c.isLnOp hE hE' 𝒞 hA hF Finset.univ
    have e1 : crF m hB hℓ (𝒞.isZeroOrder hA Finset.univ) (𝒞.hasFrame hF Finset.univ) = crF m hB hℓ hA hF := surfEx_univ 𝒞 hA hF
    have e2 : (fun q : ℝ × ℝ => fac 𝒞 p n Finset.univ q • (sumSmLoop S).1 (q.2 : S¹)) = fun q => (sumSmLoop S).1 (q.2 : S¹) := funext fun q => by
      rw [fac, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), sub_zero, sub_zero, one_smul]
    rw [e1, e2] at h1
    exact h1
  have N : Near E E' D (crF m hB hℓ hA hF) := near_of_eq eD
  obtain ⟨L, hL⟩ := anti_eq hk a hS hD
  have n0 := near_right hL
  have hK : Even (finrank ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1)) := by
    have h1 := even_par_of_complex (T := zK (kerLoops (sumCS J₀) (sumSmLoop S).1)) (cstJ_sq h0) (fun _ => rfl) (zK_complex (cstJ h0))
    rwa [par_zK] at h1
  have hpD : Even (par D) := by
    have h1 := n0.even_par
    rw [par_sum, par_zK, (isIso_antiOp (b := Mdl.bas (SumV V)) (k := ℓ + m) (hδ := a'.pos.le) (sumSmLoop S).2.2 a'.pos hS (sumSmLoop S).2.1).par] at h1
    rw [Nat.even_iff] at *; omega
  obtain ⟨r, hr', -⟩ := exists_unique_sumRay_right (zeroOr hk zS) (glue (near_capHat₀ hk zS a' b' hD) (sumRay (loopOr b'' b' rfl (sumSmLoop_neg S) (sumOr hk b b'' (negOr hk a b z hg o))) (sumOr hk a a' o)))
  exact ⟨E, E', D, N, n0, r, hE, hE', eD, hr.unique (c.isSurfOr hE hE' 𝒞 hk a' b' zS h hA hF hD hpD _ _ hr'.symm N hp hn), glue_lineUnit hk a b z hg a' b'' b' zS hS hD h0 hK n0 o hr'.symm⟩

end CylFrames

end SFT.Orientation
