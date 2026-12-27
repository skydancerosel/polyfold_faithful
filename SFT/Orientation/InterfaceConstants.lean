import SFT.Orientation.CylinderConstraint
import SFT.Orientation.FloorSurfForm
import SFT.Orientation.FloorCoord
import SFT.Orientation.FloorCarry
import SFT.Orientation.NeckLocal
import SFT.Orientation.NeckLawSurf
import SFT.Orientation.NeckCstValues

/-!
# The constants at an interface: coordinates of the punctures and constant loops

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

At a puncture `x` of a floor the constants are pairs `(b, λ) ∈ ℝ × ℝ`: the change `b` of `a`, and the shift by `λ` along the orbit (`floorExt`, `floorSurfOr_split`). At a neck the constants are the solutions `k` of the asymptotic equation, loops in `ℂ ⊕ ξ` (`Csts`, `NeckSurf.glue_stack`); for a nondegenerate orbit they are the constant loops
`(ζ, 0)`. In the frame along the orbit `ζ` is `Re ζ ∂_a + Im ζ R`, so `(b, λ) = (Re ζ, Im ζ / A)`, `A` the slope at the puncture. This isomorphism is complex linear; so it gives no sign.

* `Orientation.piK_vcx`: the complex orientation of a product.
* `Orientation.glue_extOr_tri`: `extOr` for an isomorphism of the constants and a change of the sections which depends on them. `Orientation.levelOr_sections`: a floor in other coordinates of the sections.
* `cstRead`, `cstRead_rot`, **`conjOr_cstRead`**: the isomorphism, and the orientations of the constants.
* `IsCstValues`, `exists_isCstValues`: the sections with the values `Λ(y) k_i(± t)` near the punctures at the interface; **`hasLimits_csts`**: they have the limits `cstRead k`.
* **`exists_floorExt_csts`**: the operator `floorExt` of a floor in the constants `Csts`, on the sections `w + ξ k`, and its orientation.
* **`floorSurfOr_csts`**: the orientation `floorSurfOr` of a floor with the constants of the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

namespace Orientation

/-! ## 1. Orientations of constants -/

/-- **The complex orientation of a product** is the sum of the complex orientations. -/
theorem piK_vcx {m : ℕ} {K : Fin m → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℝ (K i)] [∀ i, FiniteDimensional ℝ (K i)] [∀ i, CompleteSpace (K i)] {J : ∀ i, K i →L[ℝ] K i} (h : ∀ i v, J i (J i v) = -v) :
    piK (fun i => vcx (h i)) = vcx (piJ_sq h) := by
  let J' : ∀ _ : Fin m, PUnit.{1} →L[ℝ] PUnit.{1} := fun _ => 0
  have h' : ∀ i v, J' i (J' i v) = -v := fun _ _ => rfl
  have hT : ∀ i v, (zK (K i)).1 (J i v) = J' i ((zK (K i)).1 v) := fun _ _ => rfl
  have hc : ∀ i, IsCompactOperator ((zK (K i)).1 ∘L J i - J' i ∘L (zK (K i)).1) := fun i => by
    rw [show (zK (K i)).1 ∘L J i - J' i ∘L (zK (K i)).1 = 0 from ContinuousLinearMap.ext fun _ => rfl]; exact isCompactOperator_zero
  obtain ⟨k, e⟩ := piOr_cplxOr h h' hc
  have e1 : (fun i => vcx (h i)) = fun i => cplxOr (h i) (h' i) (hc i) := funext fun i => (cplxOr_of_complex (h i) (h' i) (hc i) (hT i)).symm
  rw [piK, e1, e, cplxOr_of_complex _ _ k fun _ => rfl]
  exact glue_complex _ _ _ (piJ_sq h) (fun _ => rfl) _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl

section Ext

variable {X Y K K' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K'] [CompleteSpace K']
  {A : FredholmOp X Y} {T : FredholmOp (X × K) Y} {T' : FredholmOp (X × K') Y}

theorem near_ext_cols (i : IsExt A T) : SFT.Orientation.Near (ContinuousLinearEquiv.prodComm ℝ X K) (ContinuousLinearEquiv.refl ℝ Y) T (colsOp 0 A) := by
  have h1 : SFT.Orientation.Near (ContinuousLinearEquiv.prodComm ℝ X K) (ContinuousLinearEquiv.prodComm ℝ Y PUnit.{1}) (prodOp A (zK K)) (prodOp (zK K) A) := near_of_eq fun _ => rfl
  exact near_congr₂ (((near_ext i).symm.trans h1).trans (near_cols 0 A)) (fun _ => rfl) fun _ => rfl

/-- `extOr` with the constants as columns. -/
theorem glue_ext_cols (i : IsExt A T) (r : Or A) (κ : Or (zK K)) : glue (near_ext_cols i) (extOr i r κ) = sgn (par A * finrank ℝ K) (colsOr 0 κ r) := by
  have h0 : ∀ v, (prodOp (zK K) A).1 (ContinuousLinearEquiv.prodComm ℝ X K v) = ContinuousLinearEquiv.prodComm ℝ Y PUnit.{1} ((prodOp A (zK K)).1 v) := fun _ => rfl
  have h1 := sumRay_swap h0 r κ
  rw [par_zK] at h1
  rw [extOr, colsOr, ← glue_sgn, ← h1, ← glue_eq_conjOr (near_of_eq h0) h0, glue_glue _ _ ((near_ext i).trans (near_ext_cols i)), glue_glue _ _ ((near_of_eq h0).trans (near_cols 0 A))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-- **Another description of the constants**: `(x, k) ↦ (x + L k, γ k)`. -/
theorem glue_extOr_tri (i : IsExt A T) (i' : IsExt A T') (γ : K ≃L[ℝ] K') (L : K →L[ℝ] X) {e : (X × K) ≃L[ℝ] (X × K')} (he : ∀ v, e v = (v.1 + L v.2, γ v.2)) (n : SFT.Orientation.Near e (ContinuousLinearEquiv.refl ℝ Y) T T') (r : Or A) (κ : Or (zK K)) :
    glue n (extOr i r κ) = extOr i' r (conjOr γ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv γ) κ) := by
  refine glue_injective (near_ext_cols i') ?_
  have n0 : SFT.Orientation.Near (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ Y) A A := near_of_eq fun _ => rfl
  have h1 := glue_cols_tri γ n0 L (0 : K →L[ℝ] Y) (0 : K' →L[ℝ] Y) κ r
  rw [glue_refl] at h1
  rw [glue_ext_cols, ← h1, ← glue_sgn, ← γ.toLinearEquiv.finrank_eq, ← glue_ext_cols i, glue_glue n _ (n.trans (near_ext_cols i')), glue_glue (near_ext_cols i) _ ((near_ext_cols i).trans (near_cols_tri γ n0 L 0 0))]
  exact glue_congr _ _ (fun v => Prod.ext (congrArg Prod.snd (he v)) (congrArg Prod.fst (he v))) (fun _ => rfl) _

end Ext

section Columns

variable {E E' F V N X W L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **A floor in other coordinates of the sections**: the space `{e = 0, ℓ = 0}` is the same. -/
theorem levelOr_sections {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) (B : V →L[ℝ] F) {D : FredholmOp E F} {D' : FredholmOp E' F} (d : ShiftSplit (c.op B D) W L) (T : E ≃L[ℝ] E') (hT : ∀ v, D'.1 (T v) = ContinuousLinearEquiv.refl ℝ F (D.1 v))
    {e' : (V × E') →L[ℝ] N} (he : ∀ w, e' ((ContinuousLinearEquiv.refl ℝ V).prodCongr T w) = e w) (τ : Or (zK W)) (κ : Or (zK V)) (ν : Or (zK N)) (o : Or D) :
    ∃ (d' : ShiftSplit ((c.regroup ((ContinuousLinearEquiv.refl ℝ V).prodCongr T) he).op B D') W L) (k : ∀ y, d'.op.1 (ContinuousLinearEquiv.refl ℝ L y) = ContinuousLinearEquiv.refl ℝ F (d.op.1 y)), (∀ x, d'.toE x = d.toE x) ∧
      conjOr (ContinuousLinearEquiv.refl ℝ L) (ContinuousLinearEquiv.refl ℝ F) k (levelOr d τ (constrOr c B κ ν o)) = levelOr d' τ (constrOr (c.regroup ((ContinuousLinearEquiv.refl ℝ V).prodCongr T) he) B κ ν (conjOr T (ContinuousLinearEquiv.refl ℝ F) hT o)) := by
  have hb : ∀ w, plusOp B D' ((ContinuousLinearEquiv.refl ℝ V).prodCongr T w) = plusOp B D w := fun w => congrArg (B w.1 + ·) (hT w.2)
  have n0 : SFT.Orientation.Near (ContinuousLinearEquiv.refl ℝ V) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK V) (zK V) := near_of_eq fun _ => rfl
  have n1 := near_of_eq hT
  have ho : glue (near_regroup hb) (sumRay κ o) = sumRay κ (conjOr T (ContinuousLinearEquiv.refl ℝ F) hT o) := by
    have h1 := glue_sum n0 n1 (n0.sum n1) κ o
    rw [glue_refl, glue_eq_conjOr n1 hT] at h1
    rw [← h1]
    exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  have hr := c.regroup_op ((ContinuousLinearEquiv.refl ℝ V).prodCongr T) he hb
  exact ⟨d.same hr, d.same_op hr, fun _ => rfl, by rw [levelOr_same d hr, constrOr_regroup c _ he hb ν ho]⟩

end Columns

end Orientation

open EndSystem EndSystem.EndBundle Orientation Orientation.NeckSurf SFT.Glue

/-! ## 2. The isomorphism of the constants -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  {a : X.S → ℝ} {u : X.S → Q}

section Read

variable [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {N : ℕ} {x : Fin N → W.Γ} {p : W.Γ → Prop} (hx : Injective x) (hp : ∀ y, p y ↔ ∃ i, x i = y)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : Fin N → ComplexStr V} {S : Fin N → SmLoop V}
  [∀ i, FiniteDimensional ℝ (kerLoops (sumCS (J₀ i)) (sumSmLoop (S i)).1)] [∀ i, CompleteSpace (kerLoops (sumCS (J₀ i)) (sumSmLoop (S i)).1)]
  (h0 : ∀ i, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (J₀ i) (S i).1))

/-- `(ζ, 0) ↦ (i ζ, 0)` on the constants of all necks. -/
def cstsJ : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i)) →L[ℝ] Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i)) := Orientation.piJ (P := fun i => kerLoops (sumCS (J₀ i)) (sumSmLoop (S i)).1) fun i => cstJ (h0 i)

theorem cstsJ_sq (k : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i))) : cstsJ h0 (cstsJ h0 k) = -k := funext fun i => cstJ_sq (h0 i) (k i)

include ho hx h0 in
/-- **The constants at the punctures `x_i` are the constant loops `(ζ_i, 0)`**, `ζ = b + i A λ`; this is complex linear. -/
theorem exists_cstRead : ∃ γ : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i)) ≃L[ℝ] ({y // p y} → ℝ × ℝ),
    (∀ k i t, (k i).1 t = (SFT.Fredholm.sumE V).symm (⟨(γ k ⟨x i, (hp _).2 ⟨i, rfl⟩⟩).1, (γ k ⟨x i, (hp _).2 ⟨i, rfl⟩⟩).2 * (D₀ (x i)).A⟩, 0)) ∧
      ∀ k, γ (cstsJ h0 k) = partRot D₀ p (γ k) := by
  choose e e1 e2 using fun i => OrbitData.IsCylinder.exists_kerC (h0 i)
  have hA := slope_ne_zero_of_orbit ho D₀
  let j : Fin N ≃ {y // p y} := Equiv.ofBijective (fun i => ⟨x i, (hp _).2 ⟨i, rfl⟩⟩) ⟨fun i i' h => hx (congrArg Subtype.val h), fun y => by
    obtain ⟨i, hi⟩ := (hp y).1 y.2
    exact ⟨i, Subtype.ext hi⟩⟩
  have j1 : ∀ i, j.symm (j i) = i := j.symm_apply_apply
  let z : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i)) → Fin N → ℂ := fun k i => e i (k i)
  let γ₀ : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i)) ≃ₗ[ℝ] ({y // p y} → ℝ × ℝ) :=
    { toFun := fun k y => ((z k (j.symm y)).re, (z k (j.symm y)).im * (D₀ y.1).A⁻¹)
      map_add' := fun k k' => funext fun y => by
        have h : z (k + k') (j.symm y) = z k (j.symm y) + z k' (j.symm y) := map_add _ _ _
        rw [h, Complex.add_re, Complex.add_im, add_mul]; rfl
      map_smul' := fun r k => funext fun y => by
        have h : z (r • k) (j.symm y) = r • z k (j.symm y) := (e (j.symm y)).map_smul r (k (j.symm y))
        rw [h, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, mul_assoc]; rfl
      invFun := fun c i => (e i).symm ⟨(c (j i)).1, (c (j i)).2 * (D₀ (x i)).A⟩
      left_inv := fun k => funext fun i => by
        refine (ContinuousLinearEquiv.symm_apply_eq _).2 ?_
        change (⟨(z k (j.symm (j i))).re, (z k (j.symm (j i))).im * (D₀ (x i)).A⁻¹ * (D₀ (x i)).A⟩ : ℂ) = z k i
        rw [j1, inv_mul_cancel_right₀ (hA _)]
      right_inv := fun c => funext fun y => by
        obtain ⟨i, rfl⟩ := j.surjective y
        have h : ∀ i', z (fun i => (e i).symm ⟨(c (j i)).1, (c (j i)).2 * (D₀ (x i)).A⟩) i' = ⟨(c (j i')).1, (c (j i')).2 * (D₀ (x i')).A⟩ := fun i' => (e i').apply_symm_apply _
        change ((z (fun i => (e i).symm ⟨(c (j i)).1, (c (j i)).2 * (D₀ (x i)).A⟩) (j.symm (j i))).re, (z (fun i => (e i).symm ⟨(c (j i)).1, (c (j i)).2 * (D₀ (x i)).A⟩) (j.symm (j i))).im * (D₀ (x i)).A⁻¹) = _
        rw [j1, h]
        exact Prod.ext rfl (mul_inv_cancel_right₀ (hA _) _) }
  have g1 : ∀ k i, γ₀ k (j i) = ((z k i).re, (z k i).im * (D₀ (x i)).A⁻¹) := fun k i => by
    change ((z k (j.symm (j i))).re, (z k (j.symm (j i))).im * (D₀ (x i)).A⁻¹) = _
    rw [j1]
  refine ⟨γ₀.toContinuousLinearEquiv, fun k i t => ?_, fun k => funext fun y => ?_⟩
  · rw [e1 i (k i) t]
    refine congrArg (fun ζ : ℂ => (SFT.Fredholm.sumE V).symm (ζ, 0)) ?_
    change z k i = ⟨(γ₀ k (j i)).1, (γ₀ k (j i)).2 * (D₀ (x i)).A⟩
    rw [g1, inv_mul_cancel_right₀ (hA _)]
  · obtain ⟨i, rfl⟩ := j.surjective y
    have h : z (cstsJ h0 k) i = Complex.I * z k i := e2 i (k i)
    have hA' : (D₀ (j i).1).A ≠ 0 := hA _
    change γ₀ (cstsJ h0 k) (j i) = partRot D₀ p (γ₀ k) (j i)
    rw [partRot_apply, g1, g1, h]
    refine Prod.ext ?_ ?_
    · change (Complex.I * z k i).re = -(D₀ (x i)).A * ((z k i).im * (D₀ (x i)).A⁻¹)
      have := hA (x i)
      simp; field_simp
    · change (Complex.I * z k i).im * (D₀ (x i)).A⁻¹ = (D₀ (x i)).A⁻¹ * (z k i).re
      simp [mul_comm]

/-- **The isomorphism**: the constants of the necks in the coordinates `(b, λ)` of the punctures. -/
def cstRead : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i)) ≃L[ℝ] ({y // p y} → ℝ × ℝ) := (exists_cstRead ho D₀ hx hp h0).choose

theorem cstRead_spec (k : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i))) (i : Fin N) (t : S¹) :
    (k i).1 t = (SFT.Fredholm.sumE V).symm (⟨(cstRead (J₀ := J₀) (S := S) ho D₀ hx hp h0 k ⟨x i, (hp _).2 ⟨i, rfl⟩⟩).1, (cstRead (J₀ := J₀) (S := S) ho D₀ hx hp h0 k ⟨x i, (hp _).2 ⟨i, rfl⟩⟩).2 * (D₀ (x i)).A⟩, 0) := (exists_cstRead ho D₀ hx hp h0).choose_spec.1 k i t

theorem cstRead_rot (k : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i))) : cstRead (J₀ := J₀) (S := S) ho D₀ hx hp h0 (cstsJ h0 k) = partRot D₀ p (cstRead (J₀ := J₀) (S := S) ho D₀ hx hp h0 k) := (exists_cstRead ho D₀ hx hp h0).choose_spec.2 k

variable [DecidablePred p]

/-- **The orientations of the constants agree.** -/
theorem conjOr_cstRead : conjOr (cstRead (J₀ := J₀) (S := S) ho D₀ hx hp h0) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (cstRead (J₀ := J₀) (S := S) ho D₀ hx hp h0)) (piK (K := fun i => kerLoops (sumCS (J₀ i)) (sumSmLoop (S i)).1) fun i => cstOr (h0 i)) = vcx (J := partRot D₀ p) (partRot_sq ho D₀ p) := by
  have h1 : (piK (K := fun i => kerLoops (sumCS (J₀ i)) (sumSmLoop (S i)).1) fun i => cstOr (J₀ := J₀ i) (S := S i) (h0 i)) = vcx (J := cstsJ (J₀ := J₀) (S := S) h0) (cstsJ_sq (J₀ := J₀) (S := S) h0) := piK_vcx (K := fun i => kerLoops (sumCS (J₀ i)) (sumSmLoop (S i)).1) (J := fun i => cstJ (h0 i)) fun i => cstJ_sq (h0 i)
  rw [h1]
  exact conjOr_vcx _ _ _ (cstRead_rot ho D₀ hx hp h0) _

end Read

/-! ## 3. The sections of the constants -/

variable (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u)

section Change

variable [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ D₁ : PunctChoice W J a u)

include h ho in
/-- **The limits of a section in other coordinates.** -/
theorem HasLimits.coord {c : W.Γ → ℝ × ℝ} {ξ : X.S → ℝ × (ι → ℝ)} (hξ : HasLimits 𝒜 D₀ c ξ) : HasLimits 𝒜 D₁ (coordC D₀ D₁ c) ξ where
  smooth := hξ.smooth
  proj := hξ.proj
  punct x k m := by
    have h1 : P1WiEnd k (W.w m x) fun p => ξ (X.polar (D₁ x).φ p) - (D₀ x).field 𝒜 (c x) (X.polar (D₁ x).φ p) := by
      have e1 : EndClass k (W.w m x) (fun p => (fun y => ξ y - (D₀ x).field 𝒜 (c x) y) (X.polar (D₀ x).φ p)) 0 := by
        rw [EndClass]
        refine ((hξ.punct x k m).add ((((D₀ x).asy_field 𝒜 h (c x)).cls k m).clm (-ContinuousLinearMap.id ℝ (ℝ × (ι → ℝ))))).congr (s₁ := 0) fun p _ => ?_
        simp only [_root_.neg_apply, ContinuousLinearMap.id_apply]
        abel
      have e2 := NodedSurface.endClass_change (f := fun y => ξ y - (D₀ x).field 𝒜 (c x) y) (D₀ x).end_.hol (D₁ x).end_.hol e1
      rw [EndClass] at e2
      simpa only [sub_zero] using e2
    obtain ⟨s, hs⟩ := (D₁ x).end_.hol.exists_polar_mem (nhdsWithin_le_nhds (D₀.fields_near 𝒜 h c x))
    refine (h1.add ((hasLimits_fields 𝒜 h ho D₀ D₁ c).punct x k m)).congr (s₁ := s) fun p hp => ?_
    rw [show (D₀.fields 𝒜 h).X c (X.polar (D₁ x).φ p) = (D₀ x).field 𝒜 (c x) (X.polar (D₁ x).φ p) from (hs p hp).2]
    abel
  node := hξ.node
  pair := hξ.pair

end Change

variable {𝒪 : OrbitData W J a u}

/-- **The frame along the orbit on the first summand** is `(∂_a, R)`. -/
theorem OrbitData.oG_cstLoop (y : W.Γ) (ζ : ℂ) (t : ℝ) : oG 𝒜 (𝒪.P y) (𝒪.ψ y) (𝒪.sk y * t) ((SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).symm (ζ, 0)) =
    (ζ.re, ζ.im • SFT.Fredholm.tanMap E Φ ((𝒪.γ y).1 ((𝒪.ε y * (𝒪.P y).k * t : ℝ) : S¹)) (H.reeb ((𝒪.γ y).1 ((𝒪.ε y * (𝒪.P y).k * t : ℝ) : S¹)))) := by
  have e1 : ((𝒪.P y).k * 0 + 𝒪.sk y * t : ℝ) = 𝒪.ε y * (𝒪.P y).k * t := by rw [OrbitData.sk]; ring
  rw [oG, SFT.Fredholm.orbG_apply 𝒜 (𝒪.end_ y).reeb (𝒪.isFor y), e1, 𝒪.hψ, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext rfl ?_
  change SFT.Fredholm.tanMap E Φ _ (ζ.im • _ + (𝒪.ψ y).D _ (0, 0)) = ζ.im • SFT.Fredholm.tanMap E Φ _ _
  rw [show ((0 : ℝ), (0 : GWMemoir.StdE (n - 1))) = 0 from rfl, map_zero, add_zero, map_smul]

variable (𝒪) in
/-- Coordinates of the punctures with the charts of `𝒪`. -/
theorem OrbitData.exists_punctChoice : ∃ D : PunctChoice W J a u, ∀ y, (D y).φ = 𝒪.φ y ∧ (D y).q = fun t => (𝒪.γ y).1 ((𝒪.ε y * (𝒪.P y).k * t : ℝ) : S¹) := by
  choose D hD using fun y : W.Γ => exists_punctData (Or.inl y.2) (𝒪.end_ y).end_
  exact ⟨D, fun y => ⟨(hD y).1, (hD y).2.2.2⟩⟩

section Values

variable {𝒜 h} (L : LimFrames 𝒜 h 𝒪) {N : ℕ} (x : Fin N → W.Γ) (b : Bool) {S : Fin N → SmLoop (GWMemoir.StdE (n - 1))}

/-- **The sections of the constants on a floor**: `ξ k` is `Λ(y) k_i(± t)` near the puncture `x_i`, the sign is that of the side `b` of the necks, and zero near the other points with weights. -/
structure IsCstValues (ξ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i)) →ₗ[ℝ] X.S → ℝ × (ι → ℝ)) : Prop where
  smooth : ∀ k, ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (ξ k) y
  proj : ∀ k, ∀ y ∉ W.pts, 𝒜.aP (Φ (u y)) (ξ k y) = ξ k y
  near : ∃ r : ℝ, ∀ k i, ∀ p : ℝ × ℝ, r < p.1 → expPolar p ∈ (L.Θ (x i)).φ.target → ξ k (X.polar (L.Θ (x i)).φ p) = (L.Θ (x i)).Λ (X.polar (L.Θ (x i)).φ p) ((k i).1 (tt b p.2 : S¹))
  off : ∀ y ∈ W.pts, (∀ i, y ≠ (x i).1) → ∀ᶠ z in 𝓝 y, ∀ k, ξ k z = 0

variable {L x b} [Fintype W.Γ] (D₀ : PunctChoice W J a u) {p : W.Γ → Prop} [DecidablePred p] (hx : Injective x) (hp : ∀ y, p y ↔ ∃ i, x i = y)
  [∀ i, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S i)).1)] [∀ i, CompleteSpace (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S i)).1)]
  (h0 : ∀ i, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (S i).1))
  {ξ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i)) →ₗ[ℝ] X.S → ℝ × (ι → ℝ)} (hξ : IsCstValues L x b ξ)

include hξ in
/-- **These sections have the limits `cstRead k`** at the punctures `x_i`, and `0` at the others. -/
theorem hasLimits_csts (k : Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i))) :
    HasLimits 𝒜 D₀ ((endSplit p).symm (0, cstRead (J₀ := fun _ => stdCS (n - 1)) (S := S) 𝒪.hasOrbitEnds D₀ hx hp h0 k)) (ξ k) := by
  have ho := 𝒪.hasOrbitEnds
  obtain ⟨D₁, hD⟩ := 𝒪.exists_punctChoice
  set g := cstRead (J₀ := fun _ => stdCS (n - 1)) (S := S) ho D₀ hx hp h0 k with hg
  set c : W.Γ → ℝ × ℝ := (endSplit p).symm (0, g) with hc
  have c1 : ∀ i, c (x i) = g ⟨x i, (hp _).2 ⟨i, rfl⟩⟩ := fun i => dif_pos ((hp _).2 ⟨i, rfl⟩)
  have c0 : ∀ y, ¬p y → c y = 0 := fun y hy => dif_neg hy
  suffices h1 : HasLimits 𝒜 D₁ (coordC D₀ D₁ c) (ξ k) by
    have h2 := h1.coord 𝒜 h ho D₁ D₀
    rwa [coordC_coordC ho] at h2
  have hoff : ∀ y ∈ W.pts, (∀ i, y ≠ (x i).1) → ∀ᶠ z in 𝓝 y, ξ k z = 0 := fun y hy hne => (hξ.off y hy hne).mono fun z hz => hz k
  refine ⟨hξ.smooth k, hξ.proj k, fun y l m => ?_, fun y hy hΓ => ?_, fun y z hyz => ?_⟩
  · by_cases hy : ∃ i, x i = y
    · obtain ⟨i, rfl⟩ := hy
      obtain ⟨r, hr⟩ := hξ.near
      set ζ : ℂ := ⟨(c (x i)).1, (c (x i)).2 * (D₀ (x i)).A⟩ with hζ
      have k1 : ∀ t, (k i).1 t = (SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).symm (ζ, 0) := fun t => by
        rw [hζ, c1]; exact cstRead_spec (J₀ := fun _ => stdCS (n - 1)) (S := S) ho D₀ hx hp h0 k i t
      have h1 := (L.limG (x i) l m).clm (ContinuousLinearMap.apply ℝ (ℝ × (ι → ℝ)) ((SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).symm (ζ, 0)))
      rw [L.at_x] at h1
      have hφ : (D₁ (x i)).φ = (L.Θ (x i)).φ := (hD _).1.trans (L.chart _).symm
      obtain ⟨s, hs⟩ := (D₁ (x i)).end_.hol.exists_polar_mem Filter.univ_mem
      have hA := slope_ne_zero_of_orbit ho D₁ (x i)
      rw [hφ] at hs ⊢
      refine h1.congr (s₁ := max s (r + 1)) fun q hq => ?_
      have q1 : expPolar q ∈ (L.Θ (x i)).φ.target := (hs q ((le_max_left _ _).trans hq)).1
      rw [hr k i q (by linarith [(le_max_right s (r + 1)).trans hq]) q1, k1, ContinuousLinearMap.apply_apply, _root_.sub_apply, 𝒪.oG_cstLoop 𝒜, (D₁ (x i)).end_.deriv_eq 𝒜, coordC_apply, (hD _).2, smul_smul]
      congr 2
      change ((c (x i)).2 * (D₀ (x i)).A) • _ = ((D₀ (x i)).A * (D₁ (x i)).A⁻¹ * (c (x i)).2 * (D₁ (x i)).A) • _
      congr 1
      field_simp
    · have hne : ∀ i, y.1 ≠ (x i).1 := fun i e => hy ⟨i, Subtype.ext e.symm⟩
      obtain ⟨s, hs⟩ := (D₁ y).end_.hol.exists_polar_mem (nhdsWithin_le_nhds (hoff y (Or.inl y.2) hne))
      refine (end_zero (W.w_nonneg m y)).congr (s₁ := s) fun q hq => ?_
      rw [show ξ k (X.polar (D₁ y).φ q) = 0 from (hs q hq).2, coordC_apply, c0 y fun h' => hy ((hp y).1 h')]
      change (0 : ℝ × (ι → ℝ)) = 0 - ((0 : ℝ), ((D₀ y).A * (D₁ y).A⁻¹ * 0) • _)
      rw [mul_zero, zero_smul]
      exact (sub_zero _).symm
  · have h1 := hoff y hy fun i e => hΓ (e ▸ (x i).2)
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds h1)
    refine ⟨φ, hφ, fun l m => (end_zero (W.w_nonneg m y)).congr (s₁ := s) fun q hq => ?_⟩
    rw [show ξ k (X.polar φ q) = 0 from (hs q hq).2, h1.self_of_nhds, sub_zero]
  · rw [(hoff y (mem_pts_left W hyz) fun i e => W.disj _ hyz y (Sym2.mem_mk_left _ _) (e ▸ (x i).2)).self_of_nhds, (hoff z (mem_pts_right W hyz) fun i e => W.disj _ hyz z (Sym2.mem_mk_right _ _) (e ▸ (x i).2)).self_of_nhds]

/-! ## 4. The operator and its orientation -/

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {c₀ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i)) →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m}

include hξ in
set_option maxHeartbeats 1000000 in
/-- **The operator with the constants of the necks.** `(w, k)` stands for the section `w + ξ k`, `c₀ k` is the form of `ξ k`. There is an isomorphism `e (w, k) = (w + σ k, cstRead k)` to the sections with the constants of the punctures at the interface, which does not change the values;
it takes the operator to `floorExt` and the orientations with the constants `cstOr` of the necks to those with the complex orientation of the constants of the punctures, for every orientation of the sections. -/
theorem exists_floorExt_csts (hc : ∀ k y, (mapBundle 𝒜 h).ev hℓ m y (c₀ k) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (ξ k) y) :
    ∃ (i : IsExt (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m) (rowOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m))) (σ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i)) →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)
      (e : (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i))) ≃L[ℝ] (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({y // p y} → ℝ × ℝ)))
      (k : ∀ v, (floorExt 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p).1 (e v) = ContinuousLinearEquiv.refl ℝ _ ((rowOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)).1 v)),
      (∀ v, e v = (v.1 + σ v.2, cstRead (J₀ := fun _ => stdCS (n - 1)) (S := S) 𝒪.hasOrbitEnds D₀ hx hp h0 v.2)) ∧
      (∀ v, Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ((endSplit p).symm (0, (e v).2), (e v).1) fun y => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v.1 + ξ v.2 y) ∧
      ∀ r : Or (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m), conjOr e (ContinuousLinearEquiv.refl ℝ _) k (extOr i r (piK (K := fun i => kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S i)).1) fun i => cstOr (J₀ := stdCS (n - 1)) (S := S i) (h0 i))) =
        extOr (isExt_floorExt 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p) r (vcx (J := partRot D₀ p) (partRot_sq 𝒪.hasOrbitEnds D₀ p)) := by
  have ho := 𝒪.hasOrbitEnds
  let γ := cstRead (p := p) (J₀ := fun _ => stdCS (n - 1)) (S := S) ho D₀ hx hp h0
  let κ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i)) →ₗ[ℝ] (W.Γ → ℝ × ℝ) :=
    { toFun := fun k => (endSplit p).symm (0, γ k)
      map_add' := fun k k' => (congrArg (endSplit p).symm (Prod.ext (add_zero (0 : {y // ¬p y} → ℝ × ℝ)).symm (map_add γ k k'))).trans (map_add (endSplit p).symm (0, γ k) (0, γ k'))
      map_smul' := fun r k => (congrArg (endSplit p).symm (Prod.ext (smul_zero (A := {y // ¬p y} → ℝ × ℝ) r).symm (map_smul γ r k))).trans (map_smul (endSplit p).symm r (0, γ k)) }
  obtain ⟨s, s1, s2⟩ := exists_lift_map 𝒜 h D₀ hℓ m ξ κ (hasLimits_csts D₀ hx hp h0 hξ)
  let σ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i)) →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m := .snd ℝ _ _ ∘L s
  let e : (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i))) ≃L[ℝ] (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({y // p y} → ℝ × ℝ)) :=
    (ContinuousLinearEquiv.prodComm ℝ _ _).trans ((triE γ (ContinuousLinearEquiv.refl ℝ _) σ).trans (ContinuousLinearEquiv.prodComm ℝ _ _))
  have he : ∀ v, e v = (v.1 + σ v.2, γ v.2) := fun _ => rfl
  have hs : ∀ k, s k = ((endSplit p).symm (0, γ k), σ k) := fun k => Prod.ext (s1 k) rfl
  have i : IsExt (floorSec 𝒜 h ho hℓ m) (rowOp c₀ (floorSec 𝒜 h ho hℓ m)) := fun y => by rw [rowOp_apply, map_zero, add_zero]
  have hσ : ∀ k, (floorExt 𝒜 h ho D₀ hℓ m p).1 (σ k, γ k) = c₀ k := fun k => EndSystem.EndBundle.ev_inj (B := mapBundle 𝒜 h) fun y => by
    have h1 : (floorExt 𝒜 h ho D₀ hℓ m p).1 (σ k, γ k) = (floorMapOp 𝒜 h ho D₀ hℓ m).1 (s k) := by
      have h2 := floorMapOp_eq 𝒜 h ho D₀ hℓ m (s k)
      rw [floorExt_apply]
      refine Eq.trans ?_ h2.symm
      change _ = constCol 𝒜 h ho D₀ hℓ m (s k).1 + (floorSec 𝒜 h ho hℓ m).1 (s k).2
      rw [add_comm, hs]; rfl
    rw [h1, hc]
    exact (s2 k).crFull (isZeroOrder_mapTerm 𝒜 h) y
  have k : ∀ v, (floorExt 𝒜 h ho D₀ hℓ m p).1 (e v) = ContinuousLinearEquiv.refl ℝ _ ((rowOp c₀ (floorSec 𝒜 h ho hℓ m)).1 v) := fun v => by
    have h1 : e v = (v.1, 0) + (σ v.2, γ v.2) := (he v).trans (Prod.ext rfl (zero_add _).symm)
    rw [h1, map_add, hσ, isExt_floorExt 𝒜 h ho D₀ hℓ m p v.1]
    exact (rowOp_apply c₀ (floorSec 𝒜 h ho hℓ m) v.1 v.2).symm
  refine ⟨i, σ, e, k, he, fun v y hy => ?_, fun r => ?_⟩
  · have h1 : (((endSplit p).symm (0, (e v).2), (e v).1) : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) = (0, v.1) + s v.2 := by
      rw [hs, he]; exact Prod.ext (zero_add _).symm rfl
    rw [h1, map_add, s2 v.2 y hy, fullEv_apply, map_zero, Pi.zero_apply, add_zero]
  · have n1 := near_of_eq k
    rw [← glue_eq_conjOr n1 k, glue_extOr_tri i (isExt_floorExt 𝒜 h ho D₀ hℓ m p) γ σ he n1 r]
    exact congrArg _ (conjOr_cstRead (J₀ := fun _ => stdCS (n - 1)) (S := S) ho D₀ hx hp h0)

variable {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {I : Type} [Fintype I] [DecidableEq I] [Unique I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {M : P → Type} [∀ p, NormedAddCommGroup (M p)] [∀ p, NormedSpace ℝ (M p)] [∀ p, FiniteDimensional ℝ (M p)] [∀ p, CompleteSpace (M p)] (𝒦 : PointCon 𝓁 ι P M) (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (τ : Or (Orientation.zK (I → ℝ)))
  [DecidableEq W.Γ] {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ y, y ∈ l)

include hξ in
set_option maxHeartbeats 2000000 in
/-- **`floorSurfOr` with the constants of the necks**, for a floor with one common shift: the operator is `(w, k) ↦ ∂̄ w + c₀ k`, with `mapOr` on the sections and the orientations `cstOr` of the constants. The space `{e = 0, ℓ = 0}` is the same. This is the form in which the necks are glued: the second summand of the domain is the same space `Csts`, with the same orientation, for the floors on both sides. -/
theorem floorSurfOr_csts (hc : ∀ k y, (mapBundle 𝒜 h).ev hℓ m y (c₀ k) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (ξ k) y) :
    ∃ (i : IsExt (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m) (rowOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m))) (σ : Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i)) →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)
      (T : (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({y // p y} → ℝ × ℝ)) ≃L[ℝ] (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i))))
      (s : ShiftSplit (((c.regroup (endSort 𝒜 h hℓ m p V) (endCon_sort 𝒜 h D₀ hℓ m p 𝒦)).regroup ((ContinuousLinearEquiv.refl ℝ _).prodCongr T) (fun w => comp_symm_apply_self (endCon 𝒜 h D₀ hℓ m p 𝒦) ((ContinuousLinearEquiv.refl ℝ _).prodCongr T) w)).op (endVar 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p 𝒱 hW)
        (rowOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m))) ℝ (LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ)))
      (k : ∀ y, s.op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).op.1 y)),
      (∀ v, T.symm v = (v.1 + σ v.2, cstRead (J₀ := fun _ => stdCS (n - 1)) (S := S) 𝒪.hasOrbitEnds D₀ hx hp h0 v.2)) ∧
      (∀ v, Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ((endSplit p).symm (0, (T.symm v).2), (T.symm v).1) fun y => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v.1 + ξ v.2 y) ∧
      (∀ x, s.toE x = (((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).toE x).1 default, ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).toE x).2)) ∧
      conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ hU hl hl') = levelOr s (conjOr (ContinuousLinearEquiv.funUnique I ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ)
        (constrOr _ (endVar 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p 𝒱 hW) (sumK (vcx 𝒱.rot_rot) (vcx (partRot_sq 𝒪.hasOrbitEnds D₀ fun x => ¬p x))) (𝒦.conOr ht)
          (extOr i (mapOr 𝒜 h hℓ hU hl hl') (piK (K := fun i => kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S i)).1) fun i => cstOr (J₀ := stdCS (n - 1)) (S := S i) (h0 i)))) := by
  obtain ⟨i, σ, e, k, e1, e2, e3⟩ := exists_floorExt_csts D₀ hx hp h0 hξ hℓ m hc
  obtain ⟨s, k', s1, s2⟩ := floorSurfOr_split 𝒜 h D₀ hℓ m p 𝒱 𝒦 hW ht c τ hU hl hl'
  have hT : ∀ v, (rowOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)).1 (e.symm v) = ContinuousLinearEquiv.refl ℝ _ ((floorExt 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p).1 v) := fun v => by
    have h1 := k (e.symm v)
    rw [e.apply_symm_apply] at h1
    exact h1.symm
  obtain ⟨s', k'', t1, t2⟩ := levelOr_sections (c.regroup (endSort 𝒜 h hℓ m p V) (endCon_sort 𝒜 h D₀ hℓ m p 𝒦)) (endVar 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p 𝒱 hW) s e.symm hT (fun w => comp_symm_apply_self (endCon 𝒜 h D₀ hℓ m p 𝒦) ((ContinuousLinearEquiv.refl ℝ _).prodCongr e.symm) w)
    (conjOr (ContinuousLinearEquiv.funUnique I ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ) (sumK (vcx 𝒱.rot_rot) (vcx (partRot_sq 𝒪.hasOrbitEnds D₀ fun x => ¬p x))) (𝒦.conOr ht) (extOr (isExt_floorExt 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p) (mapOr 𝒜 h hℓ hU hl hl') (vcx (J := partRot D₀ p) (partRot_sq 𝒪.hasOrbitEnds D₀ p)))
  have h2 : conjOr e.symm (ContinuousLinearEquiv.refl ℝ _) hT (extOr (isExt_floorExt 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m p) (mapOr 𝒜 h hℓ hU hl hl') (vcx (J := partRot D₀ p) (partRot_sq 𝒪.hasOrbitEnds D₀ p))) =
      extOr i (mapOr 𝒜 h hℓ hU hl hl') (piK (K := fun i => kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S i)).1) fun i => cstOr (J₀ := stdCS (n - 1)) (S := S i) (h0 i)) := by
    have h3 : ∀ v, (rowOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)).1 (ContinuousLinearEquiv.refl ℝ _ v) = ContinuousLinearEquiv.refl ℝ _ ((rowOp c₀ (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)).1 v) := fun _ => rfl
    rw [← e3, conjOr_conjOr_congr k hT h3 (fun v => e.symm_apply_apply v) (fun _ => rfl)]
    exact conjOr_refl h3 _
  have k3 : ∀ y, s'.op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).op.1 y) := fun y => (k'' y).trans (k' y)
  refine ⟨i, σ, e.symm, s', k3, e1, e2, fun y => (t1 y).trans (s1 y), ?_⟩
  rw [h2] at t2
  rw [← t2, ← s2]
  exact (conjOr_conjOr_congr k' k'' k3 (fun _ => rfl) (fun _ => rfl) _).symm

end Values

section Exists

variable {𝒜 h} (L : LimFrames 𝒜 h 𝒪) {N : ℕ} {x : Fin N → W.Γ} (hx : Injective x) (b : Bool) {S : Fin N → SmLoop (GWMemoir.StdE (n - 1))} [∀ i, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S i)).1)]

include hx in
/-- **Such sections exist**, as fields which the operator takes to forms of every class. -/
theorem exists_isCstValues (hS : ∀ i, (L.Θ (x i)).loop = NeckSurf.lp (fun i => sumSmLoop (S i)) b i) :
    ∃ Y : (mapBundle 𝒜 h).EndFields (mapTerm 𝒜 a u) (Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i))), IsCstValues L x b Y.X := by
  classical
  have hA := isZeroOrder_mapTerm 𝒜 h
  have hU : ∀ i, (L.Θ (x i)).x ∈ (L.Θ (x i)).U := fun i => L.mem (x i)
  have hΓ : ∀ i, (L.Θ (x i)).x ∈ W.pts := fun i => by rw [L.at_x]; exact Or.inl (x i).2
  have hinj : ∀ i i', (L.Θ (x i)).x = (L.Θ (x i')).x → i = i' := fun i i' e => hx (Subtype.ext (by rwa [L.at_x, L.at_x] at e))
  choose χ hχ using fun i => W.exists_cut (C := {(L.Θ (x i)).x}) isClosed_singleton (L.Θ (x i)).isOpen (singleton_subset_iff.2 (hU i))
  have hR : ∀ i (k : kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S i)).1), (pairLoop b ∘ₗ (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (S i)).1).subtype) k ∈ kerLoops (L.Θ (x i)).J₀ (L.Θ (x i)).S := fun i k => by
    have h1 : (L.Θ (x i)).S = (NeckSurf.lp (fun i => sumSmLoop (S i)) b i).1 := congrArg Subtype.val (hS i)
    rw [L.cx, h1]
    cases b
    · exact pairLoop_false_mem k.2
    · exact k.2
  let Z₀ : Fin N → (mapBundle 𝒜 h).EndFields (mapTerm 𝒜 a u) (Csts (fun _ => sumCS (stdCS (n - 1))) (fun i => sumSmLoop (S i))) := fun i => (punctLoopFields (χ i) hA (hΓ i) (hU i) _ (hR i)).compLin (LinearMap.proj i)
  let Y := (EndFields.pi Z₀).compLin (LinearMap.pi fun _ => LinearMap.id)
  have hY : ∀ k y, Y.X k y = ∑ i, SFT.Orientation.punctLoop (L.Θ (x i)) (χ i) (pairLoop b (k i).1) y := fun k y => by
    change (∑ i, (Z₀ i).X ∘ₗ LinearMap.proj i) (fun _ => k) y = _
    rw [LinearMap.sum_apply, Finset.sum_apply]; rfl
  have hoff : ∀ y ∈ W.pts, ∀ i, y ≠ (L.Θ (x i)).x → y ∉ tsupport (χ i).χ := fun y hy i hne h' => hne ((L.Θ (x i)).pt y ((χ i).supp h') hy)
  refine ⟨Y, Y.smooth, Y.proj, ?_, fun y hy hne => ?_⟩
  · have h1 : ∀ i, ∃ r : ℝ, ∀ r', r ≤ r' → cap (L.Θ (x i)) r' ⊆ {y | (χ i).χ y = 1 ∧ ∀ i', i' ≠ i → y ∉ tsupport (χ i').χ} := fun i => by
      refine (L.Θ (x i)).exists_cap_subset ?_
      filter_upwards [(χ i).near _ (hΓ i), eventually_all.2 fun i' : {i' // i' ≠ i} => (isClosed_tsupport (χ i'.1).χ).isOpen_compl.mem_nhds (hoff _ (hΓ i) i'.1 fun e => i'.2 (hinj _ _ e).symm)] with y a1 a2
      exact ⟨a1.trans (hχ _ _ rfl), fun i' hi' => a2 ⟨i', hi'⟩⟩
    choose r hr using h1
    refine ⟨∑ i, |r i|, fun k i q hq hqt => ?_⟩
    have h2 : r i ≤ ∑ i, |r i| := (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |r i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    obtain ⟨a1, a2⟩ := hr i _ h2 ((polar_mem_cap hqt).2 hq)
    rw [hY, Finset.sum_eq_single i (fun i' _ hi' => SFT.Orientation.punctLoop_off _ _ (a2 i' hi')) fun h' => absurd (Finset.mem_univ _) h', SFT.Orientation.punctLoop_polar _ _ hqt, a1, one_smul, pairLoop_apply]
  · filter_upwards [eventually_all.2 fun i => (isClosed_tsupport (χ i).χ).isOpen_compl.mem_nhds (hoff y hy i (by rw [L.at_x]; exact hne i))] with z hz k
    rw [hY]; exact Finset.sum_eq_zero fun i _ => SFT.Orientation.punctLoop_off _ _ (hz i)

end Exists

end SFT
