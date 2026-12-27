import SFT.Orientation.MarkerSign
import SFT.Orientation.ComplexSign
import SFT.Orientation.GlueFamily
import SFT.Orientation.StabFamily
import SFT.Orientation.CylinderRotation
import SFT.Orientation.SpliceLaws

/-!
# The operator of one end in different frames

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15 (orientations of the operators at periodic orbits).

A frame at an end is changed by a function `Ψ` on the cylinder with values in the complex linear isomorphisms of `V`. If `Ψ` is constant for `s → -∞` and equal to `U(t)` for `s → +∞`, the multiplication by `Ψ` takes `C_S` to `C_{S'}`, `J U' + S' U = U S`, up to a compact operator.

* `Gauge J₀`: these functions; `Gauge.equiv`: the multiplication operator on `H^{k,d}`, for every weight `d ≥ 0`; `Gauge.Ends S S'`: the condition for `s → ∞`.
* `frameOr`: the map from the orientations of `C_S` to those of `C_{S'}`.
* `glue_complex`: a complex linear change of coordinates preserves the complex orientations.
* **`frameOr_self`**: if `Ψ = 1` for large `s`, the orientations of `C_S` are preserved.
* **`frameOr_indep`**: `frameOr` depends only on `U`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped ContDiff Topology Manifold RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. Complex orientations -/

section Complex

variable {E F G K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
variable {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} {JG : G →L[ℝ] G} {JK : K →L[ℝ] K}

/-- **The complex orientation** of a complex linear Fredholm operator. -/
def cxOr {T : FredholmOp E F} (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hT : ∀ v, T.1 (JE v) = JF (T.1 v)) : Or T := GWMemoir.p1ohDet hJE hJF T.2 hT

/-- The transport between complex linear operators preserves the complex orientation. -/
theorem tr_cxOr {T S : FredholmOp E F} (h : Cpt T S) (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hT : ∀ v, T.1 (JE v) = JF (T.1 v)) (hS : ∀ v, S.1 (JE v) = JF (S.1 v)) : tr h (cxOr hJE hJF hT) = cxOr hJE hJF hS := by
  let C : Set (E →L[ℝ] F) := {R | R ∈ GWMemoir.General.compactClass T.1 ∧ ∀ v, R (JE v) = JF (R v)}
  have hC : ∀ R ∈ C, R.IsFredholm := fun R hR => GWMemoir.General.isFredholm_of_mem_compactClass T.2 R hR.1
  have hCc : Convex ℝ C := fun R hR R' hR' a b ha hb hab => ⟨GWMemoir.General.convex_compactClass T.1 hR.1 hR'.1 ha hb hab, fun v => by
    simp only [_root_.add_apply, _root_.smul_apply, hR.2, hR'.2, map_add, map_smul]⟩
  have : PreconnectedSpace C := Subtype.preconnectedSpace hCc.isPreconnected
  let o := GWMemoir.p1ordLineOri hJE hJF C hC fun R hR => hR.2
  have ho : IsOrn (fredholmIncl hC) o.1 := (isOrn_iff (fredholmIncl hC) o.1).1 o.2
  exact tr_eq_of_isOrn (f := fredholmIncl hC) (fredholmIncl hC).continuous ho ⟨T.1, GWMemoir.General.self_mem_compactClass T.1, hT⟩ ⟨S.1, h, hS⟩ fun R => R.2.1

/-- **A complex linear change of coordinates preserves the complex orientations.** -/
theorem glue_complex {T : FredholmOp E F} {S : FredholmOp G K} {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] K} (h : Near A Γ T S) (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hJG : ∀ v, JG (JG v) = -v) (hJK : ∀ v, JK (JK v) = -v)
    (hT : ∀ v, T.1 (JE v) = JF (T.1 v)) (hS : ∀ v, S.1 (JG v) = JK (S.1 v)) (hA : ∀ v, A (JE v) = JG (A v)) (hΓ : ∀ v, Γ (JF v) = JK (Γ v)) : glue h (cxOr hJE hJF hT) = cxOr hJG hJK hS := by
  have h1 : ∀ v, (conjOp A Γ T).1 (JG v) = JK ((conjOp A Γ T).1 v) := fun v => by
    obtain ⟨w, rfl⟩ := A.surjective v
    rw [← hA, conjOp_spec, conjOp_spec, hT, hΓ]
  have h2 : conjOr A Γ (conjOp_spec A Γ T) (cxOr hJE hJF hT) = cxOr hJG hJK h1 := GWMemoir.p1oh_ordDet_conj hJE hJF hJG hJK T.2 (conjOp A Γ T).2 hT h1 hA hΓ (conjOp_spec A Γ T)
  rw [glue, h2]
  exact tr_cxOr h hJG hJK h1 hS

/-- So for a complex linear operator the change of coordinates acts trivially on both orientations. -/
theorem glue_complex_self {T : FredholmOp E F} {A : E ≃L[ℝ] E} {Γ : F ≃L[ℝ] F} (h : Near A Γ T T) (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hT : ∀ v, T.1 (JE v) = JF (T.1 v)) (hA : ∀ v, A (JE v) = JE (A v)) (hΓ : ∀ v, Γ (JF v) = JF (Γ v)) (r : Or T) : glue h r = r := by
  have h1 := glue_complex h hJE hJF hJE hJF hT hT hA hΓ
  rcases eq_or_eq_sgn (cxOr hJE hJF hT) r with rfl | rfl
  · exact h1
  · rw [glue_sgn, h1]

/-- Two orientations with the same sum with a third one are equal. -/
theorem sumRay_right_cancel {T : FredholmOp E F} {S : FredholmOp G K} {r : Or T} {a b : Or S} (h : sumRay r a = sumRay r b) : a = b := by
  rcases eq_or_eq_sgn b a with e | e
  · exact e
  · rw [e, sumRay_sgn_right] at h
    exact absurd h (sgn_one_ne _)

end Complex

/-! ## 2. The multiplication by a function with values in the linear maps -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- The matrix of `F(s, t)` in the basis. -/
def matG (F : ℝ × ℝ → V →L[ℝ] V) (i l : Fin (finrank ℝ V)) (x : ℝ × ℝ) : ℝ := ⟪Mdl.bas V i, F x (Mdl.bas V l)⟫

/-- **The multiplication** `u ↦ F u`. -/
def mulG (k : ℕ) (hd : 0 ≤ d) (F : ℝ × ℝ → V →L[ℝ] V) (hF : IsCoefMat (matG F)) : Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd := mulMat k hd _ hF

theorem val_mulG (hk : 2 ≤ k) {F : ℝ × ℝ → V →L[ℝ] V} (hF : IsCoefMat (matG F)) (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (mulG k hd F hF u) p = F p (Mdl.val hk u p) := by
  refine Mdl.ext_inner fun i => ?_
  rw [Mdl.inner_val, mulG, mulMat_apply, Mdl.evC_sum, Mdl.inner_clm (F p)]
  exact Finset.sum_congr rfl fun l _ => by rw [Mdl.evC_mulF, Mdl.inner_val]; rfl

theorem isCoef_sum {ι : Type*} (t : Finset ι) {f : ι → ℝ × ℝ → ℝ} (h : ∀ m, IsCoef (f m)) : IsCoef fun p => ∑ m ∈ t, f m p := by
  classical
  induction t using Finset.induction_on with
  | empty => exact cast (congrArg IsCoef (funext fun p => (Finset.sum_empty (f := fun m => f m p)).symm)) (IsCoef.const (0 : ℝ))
  | insert a t ha ih => exact cast (congrArg IsCoef (funext fun p => (Finset.sum_insert (f := fun m => f m p) ha).symm)) ((h a).add ih)

/-- **A change of the frame at one end**: a function with values in the complex linear isomorphisms, bounded with all derivatives and constant for `s < -L`. -/
structure Gauge (J₀ : ComplexStr V) where
  /-- the function -/
  F : ℝ × ℝ → V →L[ℝ] V
  /-- the inverse -/
  G : ℝ × ℝ → V →L[ℝ] V
  FG : ∀ p v, F p (G p v) = v
  GF : ∀ p v, G p (F p v) = v
  smooth : ContDiff ℝ ∞ F
  smooth' : ContDiff ℝ ∞ G
  coef : IsCoefMat (matG F)
  coef' : IsCoefMat (matG G)
  comm : ∀ p v, F p (J₀.J v) = J₀.J (F p v)
  L : ℝ
  A : V →L[ℝ] V
  left : ∀ p : ℝ × ℝ, p.1 < -L → F p = A

namespace Gauge

variable (g : Gauge J₀)

theorem comm' (p : ℝ × ℝ) (v : V) : g.G p (J₀.J v) = J₀.J (g.G p v) := by
  conv_lhs => rw [← g.FG p v, ← g.comm, g.GF]

/-- The multiplication as an isomorphism of `H^{k,d}`. -/
def equiv (k : ℕ) (hk : 2 ≤ k) (hd : 0 ≤ d) : Mdl.Sp V k hd ≃L[ℝ] Mdl.Sp V k hd :=
  ContinuousLinearEquiv.equivOfInverse (mulG k hd g.F g.coef) (mulG k hd g.G g.coef') (fun u => Mdl.val_injective hk fun p => by rw [val_mulG hk, val_mulG hk, g.GF])
    fun u => Mdl.val_injective hk fun p => by rw [val_mulG hk, val_mulG hk, g.FG]

theorem val_equiv (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (g.equiv k hk hd u) p = g.F p (Mdl.val hk u p) := val_mulG hk g.coef u p

/-- **The condition at the end**: `Ψ = U(t)` for `s > L`, and `J U' + S' U = U S`. -/
def Ends (S S' : SmLoop V) : Prop := ∃ U : ℝ → V →L[ℝ] V, (∀ p : ℝ × ℝ, g.L < p.1 → g.F p = U p.2) ∧ ∀ t v, J₀.J (deriv U t v) + S'.1 (t : S¹) (U t v) = U t (S.1 (t : S¹) v)

variable {g}

/-- **The multiplication takes `C_S` to `C_{S'}` up to a compact operator.** -/
theorem isCompact_comm (hk : 2 ≤ k) {S S' : SmLoop V} (h : g.Ends S S') : IsCompactOperator (Mdl.capOp J₀ S' k hd ∘L (g.equiv (k + 1) (by omega) hd : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V (k + 1) hd) - (g.equiv k hk hd : Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd) ∘L Mdl.capOp J₀ S k hd) := by
  obtain ⟨U, hU, hU'⟩ := h
  let N : ℝ × ℝ → V →L[ℝ] V := fun p => fderiv ℝ g.F p (1, 0) + J₀.J ∘L fderiv ℝ g.F p (0, 1) + stdCutoff (0 - p.1) • (S'.1 (p.2 : S¹) ∘L g.F p - g.F p ∘L S.1 (p.2 : S¹))
  have hdF : ∀ p, DifferentiableAt ℝ g.F p := fun p => g.smooth.differentiable (by simp) p
  have mD : ∀ (w : ℝ × ℝ) i l p, fderiv ℝ (matG g.F i l) p w = ⟪Mdl.bas V i, fderiv ℝ g.F p w (Mdl.bas V l)⟫ := fun w i l p => by
    have h1 : HasFDerivAt (matG g.F i l) ((innerSL ℝ (Mdl.bas V i)) ∘L (ContinuousLinearMap.apply ℝ V (Mdl.bas V l)) ∘L fderiv ℝ g.F p) p :=
      ((innerSL ℝ (Mdl.bas V i)) ∘L (ContinuousLinearMap.apply ℝ V (Mdl.bas V l))).hasFDerivAt.comp p (hdF p).hasFDerivAt
    rw [h1.fderiv]; rfl
  have hZ : IsCoefMat (matG N) := fun i l => by
    have c2 := isCoef_of_s (mult_cutP isCutoff_stdCutoff (0 : ℝ))
    have j1 : IsCoef fun p => ∑ m, ⟪Mdl.bas V i, J₀.J (Mdl.bas V m)⟫ * Dt (matG g.F m l) p := isCoef_sum _ fun m => (IsCoef.const _).mul (g.coef m l).dt
    have j2 : IsCoef fun p => ∑ m, matS (Mdl.bas V) S'.1 i m p * matG g.F m l p := isCoef_sum _ fun m => (isCoef_matS S'.2.2 i m).mul (g.coef m l)
    have j3 : IsCoef fun p => ∑ m, matG g.F i m p * matS (Mdl.bas V) S.1 m l p := isCoef_sum _ fun m => (g.coef i m).mul (isCoef_matS S.2.2 m l)
    have h := ((g.coef i l).ds.add j1).add (c2.mul (j2.add ((IsCoef.const (-1)).mul j3)))
    refine cast (congrArg IsCoef (funext fun p => ?_)) h
    have e1 : ∑ m, ⟪Mdl.bas V i, J₀.J (Mdl.bas V m)⟫ * Dt (matG g.F m l) p = ⟪Mdl.bas V i, J₀.J (fderiv ℝ g.F p (0, 1) (Mdl.bas V l))⟫ := by
      rw [Mdl.inner_clm J₀.J]; exact Finset.sum_congr rfl fun m _ => by rw [Dt, mD]
    have e2 : ∑ m, matS (Mdl.bas V) S'.1 i m p * matG g.F m l p = ⟪Mdl.bas V i, S'.1 (p.2 : S¹) (g.F p (Mdl.bas V l))⟫ := (Mdl.inner_clm (S'.1 (p.2 : S¹)) _ i).symm
    have e3 : ∑ m, matG g.F i m p * matS (Mdl.bas V) S.1 m l p = ⟪Mdl.bas V i, g.F p (S.1 (p.2 : S¹) (Mdl.bas V l))⟫ := (Mdl.inner_clm (g.F p) _ i).symm
    rw [e1, e2, e3, Ds, mD]
    simp only [matG, N, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, inner_add_right, inner_sub_right, inner_smul_right]
    ring
  have h0 : ∀ i l (p : ℝ × ℝ), max g.L 1 < |p.1| → matG N i l p = 0 := fun i l p h => by
    have : N p (Mdl.bas V l) = 0 := by
      rcases lt_abs.1 h with h1 | h1
      · have hL : g.L < p.1 := (le_max_left _ _).trans_lt h1
        have e : g.F =ᶠ[𝓝 p] fun q => U q.2 := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hL] with q hq using hU q hq
        have hdU : DifferentiableAt ℝ U p.2 := by
          have : U = fun t => g.F (p.1, t) := funext fun t => (hU (p.1, t) hL).symm
          rw [this]; exact (hdF (p.1, p.2)).comp p.2 ((differentiableAt_const _).prodMk differentiableAt_id)
        have e1 : fderiv ℝ g.F p = (fderiv ℝ U p.2) ∘L ContinuousLinearMap.snd ℝ ℝ ℝ := by
          rw [e.fderiv_eq]; exact (hdU.hasFDerivAt.comp p hasFDerivAt_snd).fderiv
        have e2 : stdCutoff (0 - p.1) = 1 := isCutoff_stdCutoff.one_of_le _ (by linarith [le_max_right g.L 1])
        have e3 : fderiv ℝ U p.2 1 = deriv U p.2 := rfl
        simp only [N, e1, e2, one_smul, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_zero, e3, hU p hL]
        have := hU' p.2 (Mdl.bas V l)
        rw [_root_.zero_apply, zero_add, ← add_sub_assoc, this, sub_self]
      · have h2 : p.1 < -g.L := by linarith [le_max_left g.L 1]
        have e : g.F =ᶠ[𝓝 p] fun _ => g.A := by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h2] with q hq using g.left q hq
        have e1 : stdCutoff (0 - p.1) = 0 := isCutoff_stdCutoff.zero_of_ge (by linarith [le_max_right g.L 1])
        simp only [N, e.fderiv_eq, e1]; simp
    rw [matG, this, inner_zero_right]
  have key := isCompactOperator_mulMat_lowH hd hZ (k := k) h0
  refine cast (congrArg (fun T : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V k hd => IsCompactOperator T) (ContinuousLinearMap.ext fun u => Mdl.val_injective hk fun p => ?_)) key
  have hv : DifferentiableAt ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p := (Mdl.contDiff_val (by omega) u).differentiable one_ne_zero p
  have e1 : ∀ w, fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) (g.equiv (k + 1) (by omega) hd u)) p w = g.F p (fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p w) + fderiv ℝ g.F p w (Mdl.val (show 2 ≤ k + 1 by omega) u p) := fun w => by
    rw [show Mdl.val (show 2 ≤ k + 1 by omega) (g.equiv (k + 1) (by omega) hd u) = fun q => g.F q (Mdl.val (show 2 ≤ k + 1 by omega) u q) from funext (g.val_equiv _ u)]
    rw [((hdF p).hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv]; rfl
  have e2 : Mdl.val hk ((Mdl.capOp J₀ S' k hd ∘L (g.equiv (k + 1) (by omega) hd : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V (k + 1) hd) - (g.equiv k hk hd : Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd) ∘L Mdl.capOp J₀ S k hd) u) p = Mdl.val hk (Mdl.capOp J₀ S' k hd (g.equiv (k + 1) (by omega) hd u)) p - Mdl.val hk (g.equiv k hk hd (Mdl.capOp J₀ S k hd u)) p :=
    map_sub (Mdl.valL hk p) _ _
  rw [e2, g.val_equiv hk, Mdl.val_capOp, Mdl.val_capOp, Mdl.capFn, Mdl.capFn, e1, e1, g.val_equiv]
  refine (val_mulG hk hZ (lowN _ k hd u) p).trans ?_
  have e4 : Mdl.val hk (lowN _ k hd u) p = Mdl.val (show 2 ≤ k + 1 by omega) u p := Mdl.ext_inner fun i => by
    rw [Mdl.inner_val, Mdl.inner_val]; exact Mdl.evC_lowH hk (u i) p
  rw [e4]
  simp only [N, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, g.comm]
  module

variable {S S' : SmLoop V}

theorem near (hk : 2 ≤ k) (h : g.Ends S S') (a : CapGap J₀ S d) (b : CapGap J₀ S' d) : Near (g.equiv (k + 1) (by omega) a.pos.le) (g.equiv k hk a.pos.le) (capF a k) (capF b k) := near_of_isCompact (isCompact_comm hk h)

end Gauge

/-- **The orientations in another frame.** -/
def frameOr (g : Gauge J₀) {S S' : SmLoop V} (hk : 2 ≤ k) (h : g.Ends S S') (a : CapGap J₀ S d) (b : CapGap J₀ S' d) (r : Or (capF a k)) : Or (capF b k) := glue (g.near hk h a b) r

/-! ## 3. Families which do not change at the ends -/

/-- **Continuity in the norm** of the multiplications, for a smooth family which is locally constant in the parameter for large `|s|`. -/
theorem continuous_mulG {F : ℝ → ℝ × ℝ → V →L[ℝ] V} (hs : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => F x.1 x.2) (hc : ∀ q, IsCoefMat (matG (F q)))
    (he : ∀ q₀, ∃ L : ℝ, ∀ᶠ q in 𝓝 q₀, ∀ x : ℝ × ℝ, L < |x.1| → F q x = F q₀ x) : Continuous fun q => mulG k hd (F q) (hc q) := continuous_iff_continuousAt.2 fun q₀ => by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_mulMat hc (fun i l => ?_) k)
  have h1 : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => matG (F x.1) i l x.2 := contDiff_const.inner ℝ (hs.clm_apply contDiff_const)
  refine coefTendsto_of_contDiff h1 (fun q s t => (hc q i l).smPer.2 s t) fun a b ε hε => ?_
  obtain ⟨L, hL⟩ := he q₀
  refine ⟨L + 1, hL.mono fun q hq x hx => ?_⟩
  have e := congrFun (GWMemoir.SobAlg.pD_sub (hc q i l).smPer.1 (hc q₀ i l).smPer.1 a b) x
  beta_reduce at e
  rw [← e, pD_eq_zero_of_isOpen (U := {y : ℝ × ℝ | L < |y.1|}) (isOpen_lt continuous_const continuous_fst.abs) (fun y hy => by rw [matG, matG, hq y hy, sub_self]) a b (show L < |x.1| by linarith), abs_zero]
  exact hε.le

namespace Gauge

variable (g : Gauge J₀)

/-- The shifted function `Ψ(s + R, t)`. -/
def shift (R : ℝ) : Gauge J₀ where
  F p := g.F (p.1 + R, p.2)
  G p := g.G (p.1 + R, p.2)
  FG p := g.FG _
  GF p := g.GF _
  smooth := g.smooth.comp (by fun_prop)
  smooth' := g.smooth'.comp (by fun_prop)
  coef i l := cast (congrArg IsCoef (funext fun x => by rw [matG, matG, sub_neg_eq_add])) (isCoef_shift (-R) (g.coef i l))
  coef' i l := cast (congrArg IsCoef (funext fun x => by rw [matG, matG, sub_neg_eq_add])) (isCoef_shift (-R) (g.coef' i l))
  comm p := g.comm _
  L := g.L + |R|
  A := g.A
  left p hp := g.left _ (by change p.1 + R < -g.L; linarith [le_abs_self R])

/-- The left end of the inverse. -/
theorem left' {p q : ℝ × ℝ} (hp : p.1 < -g.L) (hq : q.1 < -g.L) : g.G p = g.G q := ContinuousLinearMap.ext fun v => by
  have h : g.F p = g.F q := (g.left p hp).trans (g.left q hq).symm
  rw [← g.GF p (g.G q v), h, g.FG]

/-- The condition at the end for `S' = S`, if `Ψ = 1` for large `s`. -/
theorem ends_one (h1 : ∀ p : ℝ × ℝ, g.L < p.1 → g.F p = ContinuousLinearMap.id ℝ V) (S : SmLoop V) : g.Ends S S :=
  ⟨fun _ => ContinuousLinearMap.id ℝ V, h1, fun t v => by rw [deriv_const]; simp⟩

theorem shift_one (h1 : ∀ p : ℝ × ℝ, g.L < p.1 → g.F p = ContinuousLinearMap.id ℝ V) (R : ℝ) (p : ℝ × ℝ) (hp : (g.shift R).L < p.1) : (g.shift R).F p = ContinuousLinearMap.id ℝ V :=
  h1 _ (by change g.L < p.1 + R; have : g.L + |R| < p.1 := hp; linarith [neg_abs_le R])

theorem inv_one {p : ℝ × ℝ} (h : g.F p = ContinuousLinearMap.id ℝ V) : g.G p = ContinuousLinearMap.id ℝ V := ContinuousLinearMap.ext fun v => by
  have := g.GF p v; rwa [h] at this

variable {g}

/-- The multiplications by the shifted functions are continuous in the shift, for the norm. -/
theorem continuous_shift (h1 : ∀ p : ℝ × ℝ, g.L < p.1 → g.F p = ContinuousLinearMap.id ℝ V) (k : ℕ) :
    (Continuous fun R => mulG k hd (g.shift R).F (g.shift R).coef) ∧ Continuous fun R => mulG k hd (g.shift R).G (g.shift R).coef' := by
  have key : ∀ q₀ : ℝ, ∀ᶠ q in 𝓝 q₀, |q| < |q₀| + 1 := fun q₀ => continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨continuous_mulG (g.smooth.comp (show ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => (x.2.1 + x.1, x.2.2) by fun_prop)) _ fun q₀ => ⟨g.L + |q₀| + 1, (key q₀).mono fun q hq x hx => ?_⟩,
    continuous_mulG (g.smooth'.comp (show ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => (x.2.1 + x.1, x.2.2) by fun_prop)) _ fun q₀ => ⟨g.L + |q₀| + 1, (key q₀).mono fun q hq x hx => ?_⟩⟩
  · have a1 := neg_abs_le q; have a2 := le_abs_self q; have a3 := neg_abs_le q₀; have a4 := le_abs_self q₀
    rcases lt_abs.1 hx with h | h
    · exact (h1 _ (show g.L < x.1 + q by linarith)).trans (h1 _ (show g.L < x.1 + q₀ by linarith)).symm
    · exact (g.left _ (show x.1 + q < -g.L by linarith)).trans (g.left _ (show x.1 + q₀ < -g.L by linarith)).symm
  · have a1 := neg_abs_le q; have a2 := le_abs_self q; have a3 := neg_abs_le q₀; have a4 := le_abs_self q₀
    rcases lt_abs.1 hx with h | h
    · exact (g.inv_one (h1 _ (show g.L < x.1 + q by linarith))).trans (g.inv_one (h1 _ (show g.L < x.1 + q₀ by linarith))).symm
    · exact g.left' (show x.1 + q < -g.L by linarith) (show x.1 + q₀ < -g.L by linarith)

end Gauge

/-- **The support can be moved to the left.** -/
theorem frameOr_shift (g : Gauge J₀) (h1 : ∀ p : ℝ × ℝ, g.L < p.1 → g.F p = ContinuousLinearMap.id ℝ V) {S : SmLoop V} (hk : 2 ≤ k) (a : CapGap J₀ S d) (R : ℝ) (r : Or (capF a k)) :
    frameOr g hk (g.ends_one h1 S) a a r = frameOr (g.shift R) hk ((g.shift R).ends_one (g.shift_one h1 R) S) a a r := by
  have hc : Continuous fun t : I => (t : ℝ) * R := by fun_prop
  have key := glue_eq_of_path (T := capF a k) (S := capF a k) (fun t : I => (g.shift (t * R)).equiv (k + 1) (by omega) a.pos.le) (fun t => (g.shift (t * R)).equiv k hk a.pos.le)
    ((Gauge.continuous_shift h1 (k + 1)).1.comp hc) ((Gauge.continuous_shift h1 k).1.comp hc) ((Gauge.continuous_shift h1 (k + 1)).2.comp hc)
    (fun t => (g.shift (t * R)).near hk ((g.shift _).ends_one (g.shift_one h1 _) S) a a) r
  refine (glue_congr _ _ (fun v => Mdl.val_injective (by omega) fun p => ?_) (fun v => Mdl.val_injective hk fun p => ?_) r).trans (key.trans (glue_congr _ _ (fun v => Mdl.val_injective (by omega) fun p => ?_) (fun v => Mdl.val_injective hk fun p => ?_) r))
  all_goals rw [Gauge.val_equiv, Gauge.val_equiv]
  · change _ = g.F (p.1 + (0 : ℝ) * R, p.2) _; rw [zero_mul, add_zero]
  · change _ = g.F (p.1 + (0 : ℝ) * R, p.2) _; rw [zero_mul, add_zero]
  · change g.F (p.1 + (1 : ℝ) * R, p.2) _ = g.F (p.1 + R, p.2) _; rw [one_mul]
  · change g.F (p.1 + (1 : ℝ) * R, p.2) _ = g.F (p.1 + R, p.2) _; rw [one_mul]

/-! ## 4. The exchange with a complex linear operator -/

/-- The gap for the loop `0`. -/
theorem capGap_zero (h0 : 0 < d) (h1 : d < 2 * Real.pi) : CapGap J₀ (Mdl.zeroLoop V) d :=
  ⟨h0, 2 * Real.pi, h1, le_rfl, fun μ hμ hm => hm.2.ne (SFT.Node.eq_zero_of_mem_specSet hμ (by rw [abs_of_neg hm.2]; linarith [hm.1]))⟩

theorem CapGap.lt {S : SmLoop V} (h : CapGap J₀ S d) : d < 2 * Real.pi := by
  obtain ⟨Δ, h1, h2, -⟩ := h.gap; exact h1.trans_le h2

/-- The operator `C_0` with the loop `0`. -/
theorem capOp_zero (k : ℕ) (hd : 0 ≤ d) (u : Mdl.Sp V (k + 1) hd) : Mdl.capOp J₀ (Mdl.zeroLoop V) k hd u = dOp k hd (matJ (Mdl.bas V) J₀) (fun _ _ _ => 0) (fun _ _ => IsCoef.const 0) u := by
  have e : (SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) (Mdl.zeroLoop V) 0) = fun _ _ _ => 0 := funext fun i => funext fun l => funext fun x => by
    rw [SmLoop.canZ, matS]
    change _ * ⟪_, (0 : V)⟫ + _ * ⟪_, (0 : V)⟫ = 0
    rw [inner_zero_right, mul_zero, mul_zero, add_zero]
  rw [Mdl.capOp]; congr 1; simp only [e]

/-- The multiplication by `J₀`. -/
def jN (J₀ : ComplexStr V) (k : ℕ) (hd : 0 ≤ d) : Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd := mulG k hd (fun _ => J₀.J) fun _ _ => IsCoef.const _

theorem val_jN (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (jN J₀ k hd u) p = J₀.J (Mdl.val hk u p) := val_mulG hk _ u p

theorem jN_sq (hk : 2 ≤ k) (u : Mdl.Sp V k hd) : jN J₀ k hd (jN J₀ k hd u) = -u := Mdl.val_injective hk fun p => by
  rw [val_jN, val_jN, J₀.sq]; exact (map_neg (Mdl.valL hk p) u).symm

/-- `C_0` is complex linear. -/
theorem capOp_zero_jN (hk : 2 ≤ k) (u : Mdl.Sp V (k + 1) hd) : Mdl.capOp J₀ (Mdl.zeroLoop V) k hd (jN J₀ (k + 1) hd u) = jN J₀ k hd (Mdl.capOp J₀ (Mdl.zeroLoop V) k hd u) := Mdl.val_injective hk fun p => by
  have hv : DifferentiableAt ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p := (Mdl.contDiff_val (by omega) u).differentiable one_ne_zero p
  have e1 : ∀ w, fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) (jN J₀ (k + 1) hd u)) p w = J₀.J (fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p w) := fun w => by
    rw [show Mdl.val (show 2 ≤ k + 1 by omega) (jN J₀ (k + 1) hd u) = fun q => J₀.J (Mdl.val (show 2 ≤ k + 1 by omega) u q) from funext (val_jN _ u)]
    have h1 : HasFDerivAt (fun q => J₀.J (Mdl.val (show 2 ≤ k + 1 by omega) u q)) (J₀.J ∘L fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p) p := J₀.J.hasFDerivAt.comp p hv.hasFDerivAt
    rw [h1.fderiv]; rfl
  have e2 : ∀ (t : S¹) (v : V), (Mdl.zeroLoop V).1 t v = 0 := fun _ _ => rfl
  rw [val_jN hk, Mdl.val_capOp, Mdl.val_capOp, Mdl.capFn, Mdl.capFn, e1, e1, e2, e2]
  simp only [map_add, smul_zero, add_zero]

theorem evC_shH (hk : 2 ≤ k) (a : ℝ) (u : H k hd) (p : ℝ × ℝ) : evC hk (shH a 0 u) p = evC hk u (p.1 - a, p.2) := by
  rw [evC, SFT.repC_shH', evC]; simp

theorem val_shN (hk : 2 ≤ k) (a : ℝ) (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (shN _ k hd a u) p = Mdl.val hk u (p.1 - a, p.2) := Mdl.ext_inner fun i => by
  rw [Mdl.inner_val, Mdl.inner_val, shN_apply]; exact evC_shH hk a (u i) p

theorem val_cutN (hk : 2 ≤ k) {χ : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (cutN _ k hd χ hχ u) p = χ p.1 • Mdl.val hk u p := Mdl.ext_inner fun i => by
  rw [Mdl.inner_val, inner_smul_right, Mdl.inner_val, cutN_apply]; exact Mdl.evC_mulF hk _ (u i) p

variable (V k hd) in
/-- The shift of pairs. -/
def shP : (Mdl.Sp V k hd × Mdl.Sp V k hd) ≃L[ℝ] (Mdl.Sp V k hd × Mdl.Sp V k hd) := (shN _ k hd 2).prodCongr (shN _ k hd 2)

variable (V k hd) in
/-- **The exchange in the neck `-3 ≤ s ≤ -1`.** -/
def rotC : (Mdl.Sp V k hd × Mdl.Sp V k hd) ≃L[ℝ] (Mdl.Sp V k hd × Mdl.Sp V k hd) := ((shP V k hd).trans (neckS (finrank ℝ V) k hd 1 0).hat.symm).trans (shP V k hd).symm

theorem hat_zero (w : Mdl.Sp V k hd × Mdl.Sp V k hd) : (neckS (finrank ℝ V) k hd 1 0).hat.symm w = rotT _ k hd 1 w := by
  rw [neckS_hat_symm, B_symm_apply, neg_zero, shN_zero, shN_zero]

theorem val_rotC (hk : 2 ≤ k) (w : Mdl.Sp V k hd × Mdl.Sp V k hd) (p : ℝ × ℝ) :
    Mdl.val hk (rotC V k hd w).1 p = csA 1 (p.1 + 2) • Mdl.val hk w.1 p - snA 1 (p.1 + 2) • Mdl.val hk w.2 p ∧ Mdl.val hk (rotC V k hd w).2 p = snA 1 (p.1 + 2) • Mdl.val hk w.1 p + csA 1 (p.1 + 2) • Mdl.val hk w.2 p := by
  have e : rotC V k hd w = (shN _ k hd (-2) (rotT _ k hd 1 (shP V k hd w)).1, shN _ k hd (-2) (rotT _ k hd 1 (shP V k hd w)).2) := by
    rw [← hat_zero]; rfl
  have e1 : ∀ v : Mdl.Sp V k hd, Mdl.val hk (shN _ k hd 2 v) (p.1 - -2, p.2) = Mdl.val hk v p := fun v => by
    rw [val_shN]; congr 1; exact Prod.ext (by change p.1 - -2 - 2 = p.1; ring) rfl
  rw [e]
  constructor
  · change Mdl.val hk (shN _ k hd (-2) (cutN _ k hd _ (mult_csA 1) (shN _ k hd 2 w.1) - cutN _ k hd _ (mult_snA 1) (shN _ k hd 2 w.2))) p = _
    rw [val_shN]
    refine (map_sub (Mdl.valL hk _) _ _).trans ?_
    refine (congrArg₂ (· - ·) (val_cutN hk (mult_csA 1) _ _) (val_cutN hk (mult_snA 1) _ _)).trans ?_
    rw [e1, e1, sub_neg_eq_add]
  · change Mdl.val hk (shN _ k hd (-2) (cutN _ k hd _ (mult_snA 1) (shN _ k hd 2 w.1) + cutN _ k hd _ (mult_csA 1) (shN _ k hd 2 w.2))) p = _
    rw [val_shN]
    refine (map_add (Mdl.valL hk _) _ _).trans ?_
    refine (congrArg₂ (· + ·) (val_cutN hk (mult_snA 1) _ _) (val_cutN hk (mult_csA 1) _ _)).trans ?_
    rw [e1, e1, sub_neg_eq_add]

/-- The shifted coefficients of `C_S`. -/
abbrev zS (S : SmLoop V) : Fin (finrank ℝ V) → Fin (finrank ℝ V) → ℝ × ℝ → ℝ := shZ 2 (SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0)

theorem isCoef_zS (S : SmLoop V) : IsCoefMat (zS S) := isCoef_shZ 2 (SmLoop.isCoef_canZ (b := Mdl.bas V) (Mdl.zeroLoop V) S 0)

theorem match_zS (S : SmLoop V) : Match 1 (zS S) (zS (Mdl.zeroLoop V)) (zS (Mdl.zeroLoop V)) (zS S) := by
  have hz : ∀ i l (x : ℝ × ℝ), x.1 < 1 → zS S i l x = 0 := fun i l x hx => by
    rw [zS, shZ, SmLoop.canZ, matS, matS, isCutoff_stdCutoff.zero_of_ge (show 1 ≤ 0 - (x.1 - 2) by linarith), zero_mul]
    change _ * ⟪_, (0 : V)⟫ + 0 = 0
    rw [inner_zero_right, mul_zero, add_zero]
  have hz0 : ∀ i l (x : ℝ × ℝ), zS (Mdl.zeroLoop V) i l x = 0 := fun i l x => by
    rw [zS, shZ, SmLoop.canZ, matS]
    change _ * ⟪_, (0 : V)⟫ + _ * ⟪_, (0 : V)⟫ = 0
    rw [inner_zero_right, mul_zero, mul_zero, add_zero]
  have c : ∀ i l (x : ℝ × ℝ), csA 1 x.1 * zS S i l x = 0 := fun i l x => by
    rcases lt_or_ge x.1 1 with h | h
    · rw [hz i l x h, mul_zero]
    · rw [csA_one_right h, zero_mul]
  exact ⟨fun i l x => by rw [hz0, sub_zero, c], fun i l x => by rw [sub_self, mul_zero], fun i l x => by rw [sub_self, mul_zero], fun i l x => by rw [hz0, zero_sub, mul_neg, c, neg_zero]⟩

theorem sh_capOp (T : SmLoop V) (u : Mdl.Sp V (k + 1) hd) : shN _ k hd 2 (Mdl.capOp J₀ T k hd u) = dOp k hd (matJ (Mdl.bas V) J₀) (zS T) (isCoef_zS T) (shN _ (k + 1) hd 2 u) := shN_dOp 2 _ u

theorem shP_rotC (m : ℕ) (x : Mdl.Sp V m hd × Mdl.Sp V m hd) : shP V m hd (rotC V m hd x) = rotT _ m hd 1 (shP V m hd x) := by
  rw [← hat_zero]; exact (shP V m hd).apply_symm_apply _

/-- `C_S ⊕ C_T` on pairs. -/
def capP (J₀ : ComplexStr V) (S T : SmLoop V) (k : ℕ) (hd : 0 ≤ d) : (Mdl.Sp V (k + 1) hd × Mdl.Sp V (k + 1) hd) →L[ℝ] (Mdl.Sp V k hd × Mdl.Sp V k hd) := (Mdl.capOp J₀ S k hd).prodMap (Mdl.capOp J₀ T k hd)

theorem shP_capP (S T : SmLoop V) (w : Mdl.Sp V (k + 1) hd × Mdl.Sp V (k + 1) hd) : shP V k hd (capP J₀ S T k hd w) =
    (dOp k hd (matJ (Mdl.bas V) J₀) (zS S) (isCoef_zS S) (shP V (k + 1) hd w).1, dOp k hd (matJ (Mdl.bas V) J₀) (zS T) (isCoef_zS T) (shP V (k + 1) hd w).2) := Prod.ext (sh_capOp S w.1) (sh_capOp T w.2)

theorem rotC_capP (S : SmLoop V) (w : Mdl.Sp V (k + 1) hd × Mdl.Sp V (k + 1) hd) :
    capP J₀ S (Mdl.zeroLoop V) k hd (rotC V (k + 1) hd w) - rotC V k hd (capP J₀ (Mdl.zeroLoop V) S k hd w) = -(shP V k hd).symm (kap₀ _ k hd ((neckS (finrank ℝ V) (k + 1) hd 1 0).hat.symm (shP V (k + 1) hd w))) := by
  refine (shP V k hd).injective ?_
  have h1 := rotT_intertwines (k := k) (hδ := hd) 1 (J' := matJ (Mdl.bas V) J₀) (isCoef_zS S) (isCoef_zS (Mdl.zeroLoop V)) (isCoef_zS (Mdl.zeroLoop V)) (isCoef_zS S) (match_zS S) (shP V (k + 1) hd w)
  rw [map_neg, (shP V k hd).apply_symm_apply, map_sub, shP_rotC, hat_zero, shP_capP, shP_capP, ← h1, one_smul, shP_rotC, sub_add_cancel_left]

/-- **The exchange takes `C_0 ⊕ C_S` to `C_S ⊕ C_0`** up to a compact operator. -/
theorem near_rotC {S : SmLoop V} (z : CapGap J₀ (Mdl.zeroLoop V) d) (a : CapGap J₀ S d) (k : ℕ) : Near (rotC V (k + 1) a.pos.le) (rotC V k a.pos.le) (prodOp (capF z k) (capF a k)) (prodOp (capF a k) (capF z k)) := by
  refine near_of_isCompact ?_
  have h2 := ((isCompact_kap₀ (n := finrank ℝ V) (k := k) (hδ := a.pos.le)).comp_clm ((shP V (k + 1) a.pos.le).trans (neckS (finrank ℝ V) (k + 1) a.pos.le 1 0).hat.symm : (Mdl.Sp V (k + 1) a.pos.le × Mdl.Sp V (k + 1) a.pos.le) →L[ℝ] (Mdl.Sp V (k + 1) a.pos.le × Mdl.Sp V (k + 1) a.pos.le))).clm_comp
    (-((shP V k a.pos.le).symm : (Mdl.Sp V k a.pos.le × Mdl.Sp V k a.pos.le) →L[ℝ] (Mdl.Sp V k a.pos.le × Mdl.Sp V k a.pos.le)))
  refine cast (congrArg IsCompactOperator (funext fun w => ?_)) h2
  exact (rotC_capP (J₀ := J₀) S w).symm

/-- **A function with support in `s ≤ -3` acts trivially on the orientations of `C_S`.** -/
theorem frameOr_left (g : Gauge J₀) (h1 : ∀ p : ℝ × ℝ, g.L < p.1 → g.F p = ContinuousLinearMap.id ℝ V) (h3 : ∀ p : ℝ × ℝ, -3 < p.1 → g.F p = ContinuousLinearMap.id ℝ V) {S : SmLoop V} (hk : 2 ≤ k) (a : CapGap J₀ S d) (r : Or (capF a k)) :
    frameOr g hk (g.ends_one h1 S) a a r = r := by
  have z : CapGap J₀ (Mdl.zeroLoop V) d := capGap_zero a.pos a.lt
  have hk1 : 2 ≤ k + 1 := by omega
  let c : Or (capF z k) := cxOr (jN_sq hk1) (jN_sq hk) (capOp_zero_jN hk)
  have n0 : Near (g.equiv (k + 1) hk1 a.pos.le) (g.equiv k hk a.pos.le) (capF z k) (capF z k) := g.near hk (g.ends_one h1 _) z z
  have nS : Near (g.equiv (k + 1) hk1 a.pos.le) (g.equiv k hk a.pos.le) (capF a k) (capF a k) := g.near hk (g.ends_one h1 _) a a
  have i1 : Near (ContinuousLinearEquiv.refl ℝ (Mdl.Sp V (k + 1) a.pos.le)) (ContinuousLinearEquiv.refl ℝ (Mdl.Sp V k a.pos.le)) (capF z k) (capF z k) := near_of_eq fun _ => rfl
  have i2 : Near (ContinuousLinearEquiv.refl ℝ (Mdl.Sp V (k + 1) a.pos.le)) (ContinuousLinearEquiv.refl ℝ (Mdl.Sp V k a.pos.le)) (capF a k) (capF a k) := near_of_eq fun _ => rfl
  have comm : ∀ m (hm : 2 ≤ m) (w : Mdl.Sp V m a.pos.le × Mdl.Sp V m a.pos.le), rotC V m a.pos.le (w.1, g.equiv m hm a.pos.le w.2) = ((rotC V m a.pos.le w).1, g.equiv m hm a.pos.le (rotC V m a.pos.le w).2) := fun m hm w => by
    refine Prod.ext (Mdl.val_injective hm fun p => ?_) (Mdl.val_injective hm fun p => ?_)
    · change Mdl.val hm (rotC V m a.pos.le (w.1, g.equiv m hm a.pos.le w.2)).1 p = Mdl.val hm (rotC V m a.pos.le w).1 p
      rw [(val_rotC hm _ p).1, (val_rotC hm _ p).1]
      change _ - _ • Mdl.val hm (g.equiv m hm a.pos.le w.2) p = _
      rw [g.val_equiv]
      rcases lt_or_ge (-3) p.1 with h | h
      · rw [h3 p h]; rfl
      · rw [snA_one_left 1 (by linarith), zero_smul, zero_smul]
    · change Mdl.val hm (rotC V m a.pos.le (w.1, g.equiv m hm a.pos.le w.2)).2 p = Mdl.val hm (g.equiv m hm a.pos.le (rotC V m a.pos.le w).2) p
      rw [g.val_equiv, (val_rotC hm _ p).2, (val_rotC hm _ p).2]
      change _ + _ • Mdl.val hm (g.equiv m hm a.pos.le w.2) p = _
      rw [g.val_equiv]
      rcases lt_or_ge (-3) p.1 with h | h
      · rw [h3 p h]; rfl
      · rw [snA_one_left 1 (by linarith), zero_smul, zero_add, zero_add, map_smul]
  have R := near_rotC z a k
  refine sumRay_right_cancel (r := c) (glue_injective R ?_)
  have e1 : sumRay c (glue nS r) = glue (i1.sum nS) (sumRay c r) := by rw [glue_sum i1 nS, glue_refl]
  obtain ⟨x, y, hxy⟩ := exists_sumRay (glue R (sumRay c r))
  have e2 : glue (i2.sum n0) (sumRay x y) = sumRay x y := by
    rw [glue_sum i2 n0, glue_refl]
    rw [glue_complex_self n0 (jN_sq hk1) (jN_sq hk) (capOp_zero_jN hk) (fun v => Mdl.val_injective hk1 fun p => ?_) (fun v => Mdl.val_injective hk fun p => ?_)]
    · rw [g.val_equiv, val_jN, val_jN, g.val_equiv, g.comm]
    · rw [g.val_equiv, val_jN, val_jN, g.val_equiv, g.comm]
  change glue R (sumRay c (glue nS r)) = _
  rw [e1, glue_glue (i1.sum nS) R ((i1.sum nS).trans R)]
  refine (glue_congr _ (R.trans (i2.sum n0)) (fun v => comm (k + 1) hk1 v) (fun v => comm k hk v) _).trans ?_
  rw [← glue_glue R (i2.sum n0), ← hxy, e2]

/-- **A change of the frame which is `1` for large `s` acts trivially on the orientations of `C_S`.** -/
theorem frameOr_self (g : Gauge J₀) (h1 : ∀ p : ℝ × ℝ, g.L < p.1 → g.F p = ContinuousLinearMap.id ℝ V) {S : SmLoop V} (hk : 2 ≤ k) (a : CapGap J₀ S d) (r : Or (capF a k)) :
    frameOr g hk (g.ends_one h1 S) a a r = r := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, g.L + 3 < R := exists_gt _
  have h3 : ∀ p : ℝ × ℝ, -3 < p.1 → (g.shift R).F p = ContinuousLinearMap.id ℝ V := fun p hp => h1 (p.1 + R, p.2) (by change g.L < p.1 + R; linarith)
  exact (frameOr_shift g h1 hk a R r).trans (frameOr_left (g.shift R) (g.shift_one h1 R) h3 hk a r)

/-! ## 5. Independence of the extension -/

theorem isCoef_matG_comp {F G : ℝ × ℝ → V →L[ℝ] V} (hF : IsCoefMat (matG F)) (hG : IsCoefMat (matG G)) : IsCoefMat (matG fun p => F p ∘L G p) := fun i l =>
  cast (congrArg IsCoef (funext fun p => (Mdl.inner_clm (F p) (G p (Mdl.bas V l)) i).symm)) (isCoef_sum _ fun m => (hF i m).mul (hG m l))

namespace Gauge

/-- The product of two functions. -/
def mul (g₁ g₂ : Gauge J₀) : Gauge J₀ where
  F p := g₁.F p ∘L g₂.F p
  G p := g₂.G p ∘L g₁.G p
  FG p v := by change g₁.F p (g₂.F p (g₂.G p (g₁.G p v))) = v; rw [g₂.FG, g₁.FG]
  GF p v := by change g₂.G p (g₁.G p (g₁.F p (g₂.F p v))) = v; rw [g₁.GF, g₂.GF]
  smooth := g₁.smooth.clm_comp g₂.smooth
  smooth' := g₂.smooth'.clm_comp g₁.smooth'
  coef := isCoef_matG_comp g₁.coef g₂.coef
  coef' := isCoef_matG_comp g₂.coef' g₁.coef'
  comm p v := by change g₁.F p (g₂.F p (J₀.J v)) = J₀.J (g₁.F p (g₂.F p v)); rw [g₂.comm, g₁.comm]
  L := max g₁.L g₂.L
  A := g₁.A ∘L g₂.A
  left p hp := by rw [g₁.left p (hp.trans_le (neg_le_neg (le_max_left _ _))), g₂.left p (hp.trans_le (neg_le_neg (le_max_right _ _)))]

/-- The inverse function. -/
def inv (g : Gauge J₀) : Gauge J₀ where
  F := g.G
  G := g.F
  FG := g.GF
  GF := g.FG
  smooth := g.smooth'
  smooth' := g.smooth
  coef := g.coef'
  coef' := g.coef
  comm := g.comm'
  L := g.L
  A := g.G (-g.L - 1, 0)
  left p hp := g.left' hp (by change -g.L - 1 < -g.L; linarith)

variable {g g₁ g₂ : Gauge J₀} {S S' S'' : SmLoop V}

theorem hasDerivAt_right {U : ℝ → V →L[ℝ] V} (hU : ∀ p : ℝ × ℝ, g.L < p.1 → g.F p = U p.2) (t : ℝ) : HasDerivAt U (deriv U t) t := by
  have e : U = fun t => g.F (g.L + 1, t) := funext fun t => (hU (g.L + 1, t) (by change g.L < g.L + 1; linarith)).symm
  rw [e]
  exact ((g.smooth.differentiable (by simp) _).comp t ((differentiableAt_const _).prodMk differentiableAt_id)).hasDerivAt

theorem Ends.mul (h₁ : g₁.Ends S' S'') (h₂ : g₂.Ends S S') : (g₁.mul g₂).Ends S S'' := by
  obtain ⟨U₁, a₁, b₁⟩ := h₁
  obtain ⟨U₂, a₂, b₂⟩ := h₂
  refine ⟨fun t => U₁ t ∘L U₂ t, fun p hp => ?_, fun t v => ?_⟩
  · change g₁.F p ∘L g₂.F p = _
    rw [a₁ p ((le_max_left _ _).trans_lt hp), a₂ p ((le_max_right _ _).trans_lt hp)]
  · have e := ((hasDerivAt_right a₁ t).clm_comp (hasDerivAt_right a₂ t)).deriv
    have hJ : ∀ w, U₁ t (J₀.J w) = J₀.J (U₁ t w) := fun w => by rw [← a₁ (g₁.L + 1, t) (by change g₁.L < g₁.L + 1; linarith), g₁.comm]
    have e1 : J₀.J (deriv (fun t => U₁ t ∘L U₂ t) t v) = J₀.J (deriv U₁ t (U₂ t v)) + U₁ t (J₀.J (deriv U₂ t v)) := by
      rw [e, hJ, ← map_add]; rfl
    change _ + S''.1 (t : S¹) (U₁ t (U₂ t v)) = U₁ t (U₂ t (S.1 (t : S¹) v))
    rw [e1, add_right_comm, b₁, ← b₂, map_add, add_comm]

theorem Ends.inv (h : g.Ends S S') : g.inv.Ends S' S := by
  obtain ⟨U, a, b⟩ := h
  have hL : g.L < g.L + 1 := by linarith
  have eU : ∀ t, U t = g.F (g.L + 1, t) := fun t => (a (g.L + 1, t) hL).symm
  refine ⟨fun t => g.G (g.L + 1, t), fun p hp => ContinuousLinearMap.ext fun v => ?_, fun t v => ?_⟩
  · have h1 := a p hp
    change g.G p v = g.G (g.L + 1, p.2) v
    conv_lhs => rw [← g.FG (g.L + 1, p.2) v, ← eU, ← h1, g.GF]
  · have hd : HasDerivAt (fun t => g.G (g.L + 1, t)) (deriv (fun t => g.G (g.L + 1, t)) t) t := ((g.smooth'.differentiable (by simp) _).comp t ((differentiableAt_const _).prodMk differentiableAt_id)).hasDerivAt
    have h1 : HasDerivAt (fun _ : ℝ => ContinuousLinearMap.id ℝ V) (deriv U t ∘L g.G (g.L + 1, t) + U t ∘L deriv (fun t => g.G (g.L + 1, t)) t) t := by
      refine ((hasDerivAt_right a t).clm_comp hd).congr_of_eventuallyEq (Eventually.of_forall fun t => ContinuousLinearMap.ext fun w => ?_)
      change w = U t (g.G (g.L + 1, t) w); rw [eU, g.FG]
    have h2 := DFunLike.congr_fun (h1.unique (hasDerivAt_const t _)) v
    change deriv U t (g.G (g.L + 1, t) v) + U t (deriv (fun t => g.G (g.L + 1, t)) t v) = 0 at h2
    have inj : Injective (U t) := fun x y hxy => by
      have := congrArg (g.G (g.L + 1, t)) hxy; rwa [eU, g.GF, g.GF] at this
    refine inj ?_
    have hJ : ∀ w, U t (J₀.J w) = J₀.J (U t w) := fun w => by rw [eU, g.comm]
    have h3 := b t (g.G (g.L + 1, t) v)
    have h4 : U t (g.G (g.L + 1, t) v) = v := by rw [eU, g.FG]
    rw [h4] at h3
    change U t (_ + _) = U t (g.G (g.L + 1, t) (S'.1 (t : S¹) v))
    rw [map_add, hJ, ← h3, show U t (g.G (g.L + 1, t) (S'.1 (t : S¹) v)) = S'.1 (t : S¹) v by rw [eU, g.FG], ← add_assoc, ← map_add, add_comm (U t _), h2, map_zero, zero_add]

end Gauge

/-- **Two changes of the frame one after the other.** -/
theorem frameOr_mul {g₁ g₂ : Gauge J₀} {S S' S'' : SmLoop V} (hk : 2 ≤ k) (h₁ : g₁.Ends S' S'') (h₂ : g₂.Ends S S') (a : CapGap J₀ S d) (b : CapGap J₀ S' d) (c : CapGap J₀ S'' d) (r : Or (capF a k)) :
    frameOr g₁ hk h₁ b c (frameOr g₂ hk h₂ a b r) = frameOr (g₁.mul g₂) hk (h₁.mul h₂) a c r := by
  rw [frameOr, frameOr, glue_glue _ _ ((g₂.near hk h₂ a b).trans (g₁.near hk h₁ b c))]
  refine glue_congr _ _ (fun v => Mdl.val_injective (by omega) fun p => ?_) (fun v => Mdl.val_injective hk fun p => ?_) r
  · change Mdl.val (show 2 ≤ k + 1 by omega) (g₁.equiv (k + 1) (by omega) a.pos.le (g₂.equiv (k + 1) (by omega) a.pos.le v)) p = _
    rw [Gauge.val_equiv, Gauge.val_equiv, Gauge.val_equiv]; rfl
  · change Mdl.val hk (g₁.equiv k hk a.pos.le (g₂.equiv k hk a.pos.le v)) p = _
    rw [Gauge.val_equiv, Gauge.val_equiv, Gauge.val_equiv]; rfl

/-- **The change of the frame depends only on `U`**: two functions which agree for large `s` give the same map of orientations. -/
theorem frameOr_indep {g₁ g₂ : Gauge J₀} {S S' : SmLoop V} (hk : 2 ≤ k) (h₁ : g₁.Ends S S') (h₂ : g₂.Ends S S') (a : CapGap J₀ S d) (b : CapGap J₀ S' d) (e : ∀ p : ℝ × ℝ, max g₁.L g₂.L < p.1 → g₁.F p = g₂.F p) (r : Or (capF a k)) :
    frameOr g₁ hk h₁ a b r = frameOr g₂ hk h₂ a b r := by
  have h1 : ∀ p : ℝ × ℝ, (g₁.inv.mul g₂).L < p.1 → (g₁.inv.mul g₂).F p = ContinuousLinearMap.id ℝ V := fun p hp => ContinuousLinearMap.ext fun v => by
    change g₁.G p (g₂.F p v) = v
    rw [← e p hp, g₁.GF]
  have h2 := frameOr_self (g₁.inv.mul g₂) h1 hk a r
  conv_lhs => rw [← h2]
  rw [frameOr_mul hk h₁ ((g₁.inv.mul g₂).ends_one h1 S) a a b]
  refine glue_congr _ _ (fun v => Mdl.val_injective (by omega) fun p => ?_) (fun v => Mdl.val_injective hk fun p => ?_) r
  · rw [Gauge.val_equiv, Gauge.val_equiv]; exact g₁.FG p _
  · rw [Gauge.val_equiv, Gauge.val_equiv]; exact g₁.FG p _

/-- The change back. -/
theorem frameOr_inv {g : Gauge J₀} {S S' : SmLoop V} (hk : 2 ≤ k) (h : g.Ends S S') (a : CapGap J₀ S d) (b : CapGap J₀ S' d) (r : Or (capF a k)) : frameOr g.inv hk h.inv b a (frameOr g hk h a b r) = r := by
  rw [frameOr_mul hk h.inv h a b a]
  have h1 : ∀ p : ℝ × ℝ, (g.inv.mul g).L < p.1 → (g.inv.mul g).F p = ContinuousLinearMap.id ℝ V := fun p _ => ContinuousLinearMap.ext fun v => g.GF p v
  exact frameOr_self _ h1 hk a r

end SFT.Orientation
