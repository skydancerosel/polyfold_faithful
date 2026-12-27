import SFT.Orientation.SurfaceGlue

/-!
# Floors with cylindrical ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definition 3.1 and §11; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

The hypotheses of `SurfaceNeck` and `SurfaceGlue` are verified for floors which consist of cylinders.

* `neckEnds_plus`, `neckEnds_minus`: an operator which is `∂_s + J ∂_t + Z_n` on the `n`-th cylinder, `Z_n = S_n(t)` for `s ≥ 1` or for `s ≤ -1`, has the ends which are asked for in `NeckEnds`.
* **`neckEnds_floors`**: two floors with any finite number of cylinders, all constants in the last variable, further variables `U₁`, `U₂`; `exists_floors`: such operators exist.
* **`stack_floors_transport`**: the transport of orientations for these floors: there is no sign when all necks become long.
* **`stack_one_neck`**: one neck, with the total gluing map `totE`: all hypotheses of `stack_surf_transport` are satisfied; `exists_stack_one_neck`: operators of this form exist.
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
variable {d : ℕ} {b : OrthonormalBasis (Fin d) ℝ V} {J : ComplexStr V} {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-! ## 1. The two halves of the model -/

variable (b J k hδ) in
/-- `D_S` on one end, without constants. -/
def halfD {S : C(S¹, V →L[ℝ] V)} (hs : IsLoopSmooth S) : ((Fin d → H (k + 1) hδ) × PUnit.{1}) →L[ℝ] (Fin d → H k hδ) := dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) ∘L ContinuousLinearMap.fst ℝ (Fin d → H (k + 1) hδ) PUnit.{1}

variable (d k hδ) in
/-- The first component of the cut-off for the neck. -/
def psiP (R : ℝ) : (Fin d → H k hδ) →L[ℝ] (Fin d → H k hδ) := ContinuousLinearMap.fst ℝ (Fin d → H k hδ) (Fin d → H k hδ) ∘L psiR d k hδ R ∘L ContinuousLinearMap.inl ℝ (Fin d → H k hδ) (Fin d → H k hδ)

variable (d k hδ) in
/-- The second component of the cut-off for the neck. -/
def psiM (R : ℝ) : (Fin d → H k hδ) →L[ℝ] (Fin d → H k hδ) := ContinuousLinearMap.snd ℝ (Fin d → H k hδ) (Fin d → H k hδ) ∘L psiR d k hδ R ∘L ContinuousLinearMap.inr ℝ (Fin d → H k hδ) (Fin d → H k hδ)

theorem psiR_eq (R : ℝ) (x : P d k hδ) : psiR d k hδ R x = (psiP d k hδ R x.1, psiM d k hδ R x.2) := rfl

variable (d k hδ) in
/-- The cut-off for the part of a positive end before the neck. -/
def etaP : (Fin d → H k hδ) →L[ℝ] (Fin d → H k hδ) := cutN d k hδ _ (mult_cutM isCutoff_stdCutoff (-2))

variable (d k hδ) in
/-- The cut-off for the part of a negative end before the neck. -/
def etaM : (Fin d → H k hδ) →L[ℝ] (Fin d → H k hδ) := cutN d k hδ _ (mult_cutP isCutoff_stdCutoff (-2))

theorem eta₂_eq (x : P d k hδ) : eta₂ d k hδ x = (etaP d k hδ x.1, etaM d k hδ x.2) := rfl

theorem modL_zero {S : C(S¹, V →L[ℝ] V)} [FiniteDimensional ℝ (kerLoops J S)] (hs : IsLoopSmooth S) (hS : IsSymm S) (x : P d (k + 1) hδ) : modL (J := J) b k hδ hS hs (x, 0) = (halfD b J k hδ hs (x.1, 0), halfD b J k hδ hs (x.2, 0)) := by
  rw [modL_apply]
  have e : ∀ u : Fin d → H (k + 1) hδ, dOpC b J k hδ hS hs isCutoff_stdCutoff (u, 0) = halfD b J k hδ hs (u, 0) := fun u => by
    change dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) u + cutL b J k hδ hs (isTest1_deriv_cut isCutoff_stdCutoff) 0 = _
    rw [map_zero, add_zero]; rfl
  exact Prod.ext (e x.1) (e x.2)

/-! ## 2. The ends of one floor -/

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {S : 𝒩 → C(S¹, V →L[ℝ] V)} (hs : ∀ n, IsLoopSmooth (S n)) {Z₁ Z₂ : 𝒩 → Fin d → Fin d → ℝ × ℝ → ℝ} (c : ∀ n, NeckCoef (Z₁ n) (Z₂ n) (matS b (S n)))

variable [∀ n, FiniteDimensional ℝ (kerLoops J (S n))]

section Ends

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} {e : 𝒩 → (Fin d → H (k + 1) hδ) →L[ℝ] E} {e' : 𝒩 → (Fin d → H k hδ) →L[ℝ] F} {r : 𝒩 → E →L[ℝ] (Fin d → H (k + 1) hδ)}

/-- **Positive ends.** -/
theorem neckEnds_plus (hT : ∀ n ξ, T (e n ξ) = e' n (dOp k hδ (matJ b J) (Z₁ n) (c n).h₁ ξ)) (h1 : ∀ n ξ, r n (e n ξ) = ξ) (h2 : ∀ n m, n ≠ m → ∀ ξ, r n (e m ξ) = 0) :
    NeckEnds T (W := fun _ => PUnit.{1}) (fun n => halfD b J k hδ (hs n)) (fun _ => psiP d (k + 1) hδ) (fun _ => etaP d (k + 1) hδ) e e' r where
  ext := fun n => ⟨e' n ∘L (dOp k hδ (matJ b J) (Z₁ n) (c n).h₁ - dOp k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n))), fun ξ => by
    have key : dOp k hδ (matJ b J) (Z₁ n) (c n).h₁ (etaP d (k + 1) hδ ξ) - dOp k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n)) (etaP d (k + 1) hδ ξ) = dOp k hδ (matJ b J) (Z₁ n) (c n).h₁ ξ - dOp k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n)) ξ := (Prod.ext_iff.1 (difP_eta (J := J) (hs n) (c n) (ξ, 0))).1
    change T (e n ξ) = e' n (dOp k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n)) ξ) + e' n (dOp k hδ (matJ b J) (Z₁ n) (c n).h₁ (etaP d (k + 1) hδ ξ) - dOp k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n)) (etaP d (k + 1) hδ ξ))
    rw [hT, key, ← map_add, add_sub_cancel]⟩
  res_self := fun n R _ ξ => by rw [h1]
  res_ne := fun n m hnm R _ ξ => by rw [h2 n m hnm, map_zero]

/-- **Negative ends.** -/
theorem neckEnds_minus (hT : ∀ n ξ, T (e n ξ) = e' n (dOp k hδ (matJ b J) (Z₂ n) (c n).h₂ ξ)) (h1 : ∀ n ξ, r n (e n ξ) = ξ) (h2 : ∀ n m, n ≠ m → ∀ ξ, r n (e m ξ) = 0) :
    NeckEnds T (W := fun _ => PUnit.{1}) (fun n => halfD b J k hδ (hs n)) (fun _ => psiM d (k + 1) hδ) (fun _ => etaM d (k + 1) hδ) e e' r where
  ext := fun n => ⟨e' n ∘L (dOp k hδ (matJ b J) (Z₂ n) (c n).h₂ - dOp k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n))), fun ξ => by
    have key : dOp k hδ (matJ b J) (Z₂ n) (c n).h₂ (etaM d (k + 1) hδ ξ) - dOp k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n)) (etaM d (k + 1) hδ ξ) = dOp k hδ (matJ b J) (Z₂ n) (c n).h₂ ξ - dOp k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n)) ξ := (Prod.ext_iff.1 (difP_eta (J := J) (hs n) (c n) (0, ξ))).2
    change T (e n ξ) = e' n (dOp k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n)) ξ) + e' n (dOp k hδ (matJ b J) (Z₂ n) (c n).h₂ (etaM d (k + 1) hδ ξ) - dOp k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n)) (etaM d (k + 1) hδ ξ))
    rw [hT, key, ← map_add, add_sub_cancel]⟩
  res_self := fun n R _ ξ => by rw [h1]
  res_ne := fun n m hnm R _ ξ => by rw [h2 n m hnm, map_zero]

/-- **The ends of two matched floors**, for the model `T₀` on `(ξ, a, b)`. -/
theorem neckEnds_match_cyl {E₁ E₂ F₁ F₂ K : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (hS : ∀ n, IsSymm (S n)) {T₁ : (E₁ × K) →L[ℝ] F₁} {T₂ : (E₂ × K) →L[ℝ] F₂}
    {e₁ : 𝒩 → (Fin d → H (k + 1) hδ) →L[ℝ] (E₁ × K)} {e₂ : 𝒩 → (Fin d → H (k + 1) hδ) →L[ℝ] (E₂ × K)} {e₁' : 𝒩 → (Fin d → H k hδ) →L[ℝ] F₁} {e₂' : 𝒩 → (Fin d → H k hδ) →L[ℝ] F₂} {r₁ : 𝒩 → (E₁ × K) →L[ℝ] (Fin d → H (k + 1) hδ)} {r₂ : 𝒩 → (E₂ × K) →L[ℝ] (Fin d → H (k + 1) hδ)}
    (h₁ : NeckEnds T₁ (W := fun _ => PUnit.{1}) (fun n => halfD b J k hδ (hs n)) (fun _ => psiP d (k + 1) hδ) (fun _ => etaP d (k + 1) hδ) e₁ e₁' r₁) (h₂ : NeckEnds T₂ (W := fun _ => PUnit.{1}) (fun n => halfD b J k hδ (hs n)) (fun _ => psiM d (k + 1) hδ) (fun _ => etaM d (k + 1) hδ) e₂ e₂' r₂)
    (z₁ : ∀ n x, (e₁ n x).2 = 0) (z₂ : ∀ n x, (e₂ n x).2 = 0) :
    NeckEnds (matchL T₁ T₂) (X := fun _ => P d (k + 1) hδ) (Y := fun _ => P d k hδ) (W := fun n => kerLoops J (S n) × kerLoops J (S n)) (fun n => modL (J := J) b k hδ (hS n) (hs n)) (fun _ => psiR d (k + 1) hδ) (fun _ => eta₂ d (k + 1) hδ) (matchExt e₁ e₂) (fun n => (e₁' n).prodMap (e₂' n)) (matchRes r₁ r₂) :=
  h₁.match h₂ z₁ z₂ (fun n x => modL_zero (hs n) (hS n) x) (fun _ R x => psiR_eq R x) fun _ x => eta₂_eq x

end Ends

/-- A finite product of Fredholm operators is a Fredholm operator. -/
theorem isFredholm_piL {X' Y' : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)] [∀ n, CompleteSpace (X' n)] [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)] [∀ n, CompleteSpace (Y' n)] {A : ∀ n, X' n →L[ℝ] Y' n} (h : ∀ n, (A n).IsFredholm) :
    (piL A).IsFredholm := by
  have i1 := fun n => (h n).finite_ker
  have i2 : ∀ n, FiniteDimensional ℝ (Y' n ⧸ LinearMap.range (A n : X' n →ₗ[ℝ] Y' n)) := fun n => (h n).finite_coker
  have hr : LinearMap.range (piL A : (∀ n, X' n) →ₗ[ℝ] ∀ n, Y' n) = Submodule.pi univ fun n => LinearMap.range (A n : X' n →ₗ[ℝ] Y' n) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_pi, mem_univ, true_imp_iff]
    exact ⟨fun ⟨x, hx⟩ n => ⟨x n, congrFun hx n⟩, fun hy => by choose x hx using hy; exact ⟨x, funext hx⟩⟩
  let κ : LinearMap.ker (piL A : (∀ n, X' n) →ₗ[ℝ] ∀ n, Y' n) →ₗ[ℝ] ∀ n, LinearMap.ker (A n : X' n →ₗ[ℝ] Y' n) :=
    { toFun := fun x n => ⟨x.1 n, congrFun x.2 n⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hκ : Function.Injective κ := fun x y hxy => Subtype.ext (funext fun n => congrArg Subtype.val (congrFun hxy n))
  refine isFredholm_of_banach _ (Module.Finite.of_injective κ hκ) ?_ ((Submodule.quotEquivOfEq _ _ hr).trans (Submodule.quotientPi _)).symm.finiteDimensional
  have e : ((piL A).range : Set (∀ n, Y' n)) = Set.pi univ fun n => ((A n).range : Set (Y' n)) := (congrArg (fun S : Submodule ℝ (∀ n, Y' n) => (S : Set (∀ n, Y' n))) hr).trans (by ext y; simp)
  rw [e]
  exact isClosed_set_pi fun n _ => (h n).isClosed_range

/-! ## 3. Floors with finitely many cylinders -/

section Floors

variable {U₁ U₂ K : Type*} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The operator `((ξ_n)_n, u, b) ↦ (D_{Z_n} ξ_n)_n + C (u, b)` on a floor which consists of cylinders; `u` are further variables, for example the constants at the other ends, `b` the constants at the interface. -/
def floorL {Z : 𝒩 → Fin d → Fin d → ℝ × ℝ → ℝ} (hZ : ∀ n, IsCoefMat (Z n)) (J : ComplexStr V) (b : OrthonormalBasis (Fin d) ℝ V) {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (C : (U × K) →L[ℝ] (𝒩 → Fin d → H k hδ)) :
    (((𝒩 → Fin d → H (k + 1) hδ) × U) × K) →L[ℝ] (𝒩 → Fin d → H k hδ) :=
  ((piL fun n => dOp k hδ (matJ b J) (Z n) (hZ n)).coprod C) ∘L (ContinuousLinearEquiv.prodAssoc ℝ (𝒩 → Fin d → H (k + 1) hδ) U K : _ →L[ℝ] _)

theorem floorL_apply {Z : 𝒩 → Fin d → Fin d → ℝ × ℝ → ℝ} (hZ : ∀ n, IsCoefMat (Z n)) {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (C : (U × K) →L[ℝ] (𝒩 → Fin d → H k hδ)) (v : ((𝒩 → Fin d → H (k + 1) hδ) × U) × K) :
    floorL hZ J b C v = (fun n => dOp k hδ (matJ b J) (Z n) (hZ n) (v.1.1 n)) + C (v.1.2, v.2) := rfl

variable (d k hδ 𝒩) in
/-- `ξ ↦ ((ξ on the n-th cylinder, 0), 0)`. -/
def floorE (U K : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup K] [NormedSpace ℝ K] (n : 𝒩) : (Fin d → H (k + 1) hδ) →L[ℝ] (((𝒩 → Fin d → H (k + 1) hδ) × U) × K) :=
  ContinuousLinearMap.inl ℝ ((𝒩 → Fin d → H (k + 1) hδ) × U) K ∘L ContinuousLinearMap.inl ℝ (𝒩 → Fin d → H (k + 1) hδ) U ∘L ContinuousLinearMap.single ℝ (fun _ : 𝒩 => Fin d → H (k + 1) hδ) n

variable (d k hδ 𝒩) in
/-- `((ξ, u), b) ↦ ξ_n`. -/
def floorR (U K : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup K] [NormedSpace ℝ K] (n : 𝒩) : (((𝒩 → Fin d → H (k + 1) hδ) × U) × K) →L[ℝ] (Fin d → H (k + 1) hδ) :=
  ContinuousLinearMap.proj n ∘L ContinuousLinearMap.fst ℝ (𝒩 → Fin d → H (k + 1) hδ) U ∘L ContinuousLinearMap.fst ℝ ((𝒩 → Fin d → H (k + 1) hδ) × U) K

theorem floorL_floorE {Z : 𝒩 → Fin d → Fin d → ℝ × ℝ → ℝ} (hZ : ∀ n, IsCoefMat (Z n)) {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (C : (U × K) →L[ℝ] (𝒩 → Fin d → H k hδ)) (n : 𝒩) (ξ : Fin d → H (k + 1) hδ) :
    floorL hZ J b C (floorE d k hδ 𝒩 U K n ξ) = ContinuousLinearMap.single ℝ (fun _ : 𝒩 => Fin d → H k hδ) n (dOp k hδ (matJ b J) (Z n) (hZ n) ξ) := by
  rw [floorL_apply]
  have e : C ((floorE d k hδ 𝒩 U K n ξ).1.2, (floorE d k hδ 𝒩 U K n ξ).2) = 0 := map_zero C
  rw [e, add_zero]
  funext m
  change dOp k hδ (matJ b J) (Z m) (hZ m) ((Pi.single n ξ : 𝒩 → Fin d → H (k + 1) hδ) m) = (Pi.single n (dOp k hδ (matJ b J) (Z n) (hZ n) ξ) : 𝒩 → Fin d → H k hδ) m
  rcases eq_or_ne m n with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

theorem floorR_self (U K : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup K] [NormedSpace ℝ K] (n : 𝒩) (ξ : Fin d → H (k + 1) hδ) : floorR d k hδ 𝒩 U K n (floorE d k hδ 𝒩 U K n ξ) = ξ := Pi.single_eq_same (M := fun _ : 𝒩 => Fin d → H (k + 1) hδ) n ξ

theorem floorR_ne (U K : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup K] [NormedSpace ℝ K] (n m : 𝒩) (h : n ≠ m) (ξ : Fin d → H (k + 1) hδ) : floorR d k hδ 𝒩 U K n (floorE d k hδ 𝒩 U K m ξ) = 0 := Pi.single_eq_of_ne (M := fun _ : 𝒩 => Fin d → H (k + 1) hδ) h ξ

variable [CompleteSpace U₁] [CompleteSpace U₂] [FiniteDimensional ℝ K]

variable (d k hδ 𝒩 U₁ U₂ K) in
/-- The extension of pairs to the two floors. -/
def floorsE (n : 𝒩) : P d (k + 1) hδ →L[ℝ] ((((𝒩 → Fin d → H (k + 1) hδ) × U₁) × ((𝒩 → Fin d → H (k + 1) hδ) × U₂)) × K) := matchExt (X₁ := fun _ : 𝒩 => Fin d → H (k + 1) hδ) (X₂ := fun _ : 𝒩 => Fin d → H (k + 1) hδ) (floorE d k hδ 𝒩 U₁ K) (floorE d k hδ 𝒩 U₂ K) n

variable (d k hδ 𝒩) in
/-- The extension of pairs of values. -/
def floorsV (n : 𝒩) : P d k hδ →L[ℝ] ((𝒩 → Fin d → H k hδ) × (𝒩 → Fin d → H k hδ)) := (ContinuousLinearMap.single ℝ (fun _ : 𝒩 => Fin d → H k hδ) n).prodMap (ContinuousLinearMap.single ℝ (fun _ : 𝒩 => Fin d → H k hδ) n)

variable (d k hδ 𝒩 U₁ U₂ K) in
/-- The restriction to the pairs at the `n`-th neck. -/
def floorsR (n : 𝒩) : ((((𝒩 → Fin d → H (k + 1) hδ) × U₁) × ((𝒩 → Fin d → H (k + 1) hδ) × U₂)) × K) →L[ℝ] P d (k + 1) hδ := matchRes (X₁ := fun _ : 𝒩 => Fin d → H (k + 1) hδ) (X₂ := fun _ : 𝒩 => Fin d → H (k + 1) hδ) (floorR d k hδ 𝒩 U₁ K) (floorR d k hδ 𝒩 U₂ K) n

/-- **Two floors with finitely many cylinders** satisfy the conditions on the ends. -/
theorem neckEnds_floors (hS : ∀ n, IsSymm (S n)) (C₁ : (U₁ × K) →L[ℝ] (𝒩 → Fin d → H k hδ)) (C₂ : (U₂ × K) →L[ℝ] (𝒩 → Fin d → H k hδ)) :
    NeckEnds (matchL (X₁ := (𝒩 → Fin d → H (k + 1) hδ) × U₁) (X₂ := (𝒩 → Fin d → H (k + 1) hδ) × U₂) (K := K) (floorL (k := k) (hδ := hδ) (K := K) (Z := Z₁) (fun n => (c n).h₁) J b C₁) (floorL (k := k) (hδ := hδ) (K := K) (Z := Z₂) (fun n => (c n).h₂) J b C₂)) (X := fun _ => P d (k + 1) hδ) (Y := fun _ => P d k hδ) (W := fun n => kerLoops J (S n) × kerLoops J (S n)) (fun n => modL (J := J) b k hδ (hS n) (hs n)) (fun _ => psiR d (k + 1) hδ) (fun _ => eta₂ d (k + 1) hδ)
      (floorsE d k hδ 𝒩 U₁ U₂ K) (floorsV d k hδ 𝒩) (floorsR d k hδ 𝒩 U₁ U₂ K) := by
  have h₁ := neckEnds_plus (T := floorL (k := k) (hδ := hδ) (K := K) (Z := Z₁) (fun n => (c n).h₁) J b C₁) (e := floorE d k hδ 𝒩 U₁ K) (e' := fun n => ContinuousLinearMap.single ℝ (fun _ : 𝒩 => Fin d → H k hδ) n) (r := floorR d k hδ 𝒩 U₁ K) hs c (floorL_floorE (k := k) (hδ := hδ) (K := K) (Z := Z₁) (fun n => (c n).h₁) C₁) (floorR_self U₁ K) (floorR_ne U₁ K)
  have h₂ := neckEnds_minus (T := floorL (k := k) (hδ := hδ) (K := K) (Z := Z₂) (fun n => (c n).h₂) J b C₂) (e := floorE d k hδ 𝒩 U₂ K) (e' := fun n => ContinuousLinearMap.single ℝ (fun _ : 𝒩 => Fin d → H k hδ) n) (r := floorR d k hδ 𝒩 U₂ K) hs c (floorL_floorE (k := k) (hδ := hδ) (K := K) (Z := Z₂) (fun n => (c n).h₂) C₂) (floorR_self U₂ K) (floorR_ne U₂ K)
  exact neckEnds_match_cyl hs hS h₁ h₂ (fun _ _ => rfl) fun _ _ => rfl

variable {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) {μ : (ℝ → ℝ) → ℝ} (hδ0 : 0 < δ) (h0 : ∀ n, ∀ ν ∈ specSet (asymOp J (S n)), |ν| ≤ δ → ν = 0) (hS : ∀ n, IsSymm (S n))

/-- The operator of the two floors with necks of half lengths `R n`, and the mean values `λ_n` in the middle of the necks. -/
def floorsOp (lam : ∀ n, (Fin d → H (k + 1) hδ) →L[ℝ] kerLoops J (S n)) (T : FredholmOp ((((𝒩 → Fin d → H (k + 1) hδ) × U₁) × ((𝒩 → Fin d → H (k + 1) hδ) × U₂)) × K) ((𝒩 → Fin d → H k hδ) × (𝒩 → Fin d → H k hδ))) (R : 𝒩 → ℝ) :
    FredholmOp ((((𝒩 → Fin d → H (k + 1) hδ) × U₁) × ((𝒩 → Fin d → H (k + 1) hδ) × U₂)) × K) ((𝒩 → Fin d → H k hδ) × (𝒩 → Fin d → H k hδ)) :=
  surfOp (X := fun _ : 𝒩 => P d (k + 1) hδ) (Y := fun _ : 𝒩 => P d k hδ) (N := fun n R => loc R (nN h b (hs n) (lam n))) T (fun n => isCompact_locN (hs n) h (lam n)) (floorsV d k hδ 𝒩) (floorsR d k hδ 𝒩 U₁ U₂ K) R

include hδ0 h0 hS in
/-- **The transport of orientations for two floors with finitely many cylinders**, when all necks become long: through any stabilization it is the transport along the segment of compact perturbations. -/
theorem stack_floors_transport {lam : ∀ n, (Fin d → H (k + 1) hδ) →L[ℝ] kerLoops J (S n)} (hl : ∀ n, IsAverage (b := b) (hs n) (lam n) μ) {C₁ : (U₁ × K) →L[ℝ] (𝒩 → Fin d → H k hδ)} {C₂ : (U₂ × K) →L[ℝ] (𝒩 → Fin d → H k hδ)}
    {T₁ : FredholmOp (((𝒩 → Fin d → H (k + 1) hδ) × U₁) × K) (𝒩 → Fin d → H k hδ)} {T₂ : FredholmOp (((𝒩 → Fin d → H (k + 1) hδ) × U₂) × K) (𝒩 → Fin d → H k hδ)} (hT₁ : T₁.1 = floorL (k := k) (hδ := hδ) (K := K) (Z := Z₁) (fun n => (c n).h₁) J b C₁) (hT₂ : T₂.1 = floorL (k := k) (hδ := hδ) (K := K) (Z := Z₂) (fun n => (c n).h₂) J b C₂)
    {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] (𝒮 : Stab ((((𝒩 → Fin d → H (k + 1) hδ) × U₁) × ((𝒩 → Fin d → H (k + 1) hδ) × U₂)) × K) ((𝒩 → Fin d → H k hδ) × (𝒩 → Fin d → H k hδ)) A B) (h𝒮 : 𝒮.Good (matchOp T₁ T₂)) :
    ∀ᶠ i in l, ∃ (h' : 𝒮.Good (floorsOp (b := b) hs h lam (matchOp T₁ T₂) (R i))) (κ : Cpt (matchOp T₁ T₂) (floorsOp (b := b) hs h lam (matchOp T₁ T₂) (R i))), ∀ o, Stab.move h𝒮 h' o = tr κ o := by
  have hE := neckEnds_floors (J := J) (b := b) (k := k) (hδ := hδ) (U₁ := U₁) (U₂ := U₂) (K := K) hs c hS C₁ C₂
  rw [← hT₁, ← hT₂] at hE
  exact surf_transport (fun n => isNeckModel_const (b := b) (k := k) (hδ := hδ) (hs n) h hδ0 (h0 n) (hS n) (hl n)) (matchOp T₁ T₂) hE hR 𝒮 h𝒮

omit [CompleteSpace U₁] [CompleteSpace U₂] [FiniteDimensional ℝ K] in
include hδ0 h0 hS in
/-- **Such floors exist**: for the coefficients `Z_n = S_n(t)`, finite-dimensional spaces of further variables, and any columns. -/
theorem exists_floors [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ K] (C₁ : (U₁ × K) →L[ℝ] (𝒩 → Fin d → H k hδ)) :
    ∃ T₁ : FredholmOp (((𝒩 → Fin d → H (k + 1) hδ) × U₁) × K) (𝒩 → Fin d → H k hδ), T₁.1 = floorL (k := k) (hδ := hδ) (K := K) (Z := fun n => matS b (S n)) (fun n => isCoef_matS (b := b) (hs n)) J b C₁ := by
  have G : ∀ n, (dOp (n := d) k hδ (matJ b J) (matS b (S n)) (isCoef_matS (hs n))).IsFredholm := fun n => isFredholm_matS (b := b) (k := k) (hδ := hδ) (hs n) hδ0 (h0 n) (hS n)
  have F := isFredholm_piL G
  have F₁ := isFredholm_coprod F C₁
  have F₂ := (conjOp (ContinuousLinearEquiv.prodAssoc ℝ (𝒩 → Fin d → H (k + 1) hδ) U₁ K).symm (ContinuousLinearEquiv.refl ℝ (𝒩 → Fin d → H k hδ)) ⟨_, F₁⟩).2
  exact ⟨⟨floorL (k := k) (hδ := hδ) (K := K) (Z := fun n => matS b (S n)) (fun n => isCoef_matS (b := b) (hs n)) J b C₁, F₂⟩, rfl⟩

end Floors

/-! ## 4. One neck, with the total gluing map -/

section One

variable {S : C(S¹, V →L[ℝ] V)} (hs : IsLoopSmooth S) [FiniteDimensional ℝ (kerLoops J S)] {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) {μ : (ℝ → ℝ) → ℝ} {Z₁ Z₂ : Fin d → Fin d → ℝ × ℝ → ℝ} (c : NeckCoef Z₁ Z₂ (matS b S))
variable {U₁ U₂ : Type*} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [CompleteSpace U₂]
variable {T₁ : FredholmOp (((Fin d → H (k + 1) hδ) × U₁) × kerLoops J S) (Fin d → H k hδ)} {T₂ : FredholmOp (((Fin d → H (k + 1) hδ) × U₂) × kerLoops J S) (Fin d → H k hδ)} {C₁ : U₁ →L[ℝ] (Fin d → H k hδ)} {C₂ : U₂ →L[ℝ] (Fin d → H k hδ)}
variable (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S)

variable (d k hδ) in
/-- `ξ ↦ ((ξ, 0), 0)`. -/
def oneE (U K : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup K] [NormedSpace ℝ K] : (Fin d → H (k + 1) hδ) →L[ℝ] (((Fin d → H (k + 1) hδ) × U) × K) := ContinuousLinearMap.inl ℝ ((Fin d → H (k + 1) hδ) × U) K ∘L ContinuousLinearMap.inl ℝ (Fin d → H (k + 1) hδ) U

variable (d k hδ) in
/-- `((ξ, u), b) ↦ ξ`. -/
def oneR (U K : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup K] [NormedSpace ℝ K] : (((Fin d → H (k + 1) hδ) × U) × K) →L[ℝ] (Fin d → H (k + 1) hδ) := ContinuousLinearMap.fst ℝ (Fin d → H (k + 1) hδ) U ∘L ContinuousLinearMap.fst ℝ ((Fin d → H (k + 1) hδ) × U) K

variable (d k hδ U₁ U₂) (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] in
/-- The restriction to the pair of cylinders. -/
def onesR (_ : Unit) : ((((Fin d → H (k + 1) hδ) × U₁) × ((Fin d → H (k + 1) hδ) × U₂)) × K) →L[ℝ] P d (k + 1) hδ := matchRes (X₁ := fun _ : Unit => Fin d → H (k + 1) hδ) (X₂ := fun _ : Unit => Fin d → H (k + 1) hδ) (fun _ => oneR d k hδ U₁ K) (fun _ => oneR d k hδ U₂ K) ()

variable (d k hδ U₁ U₂) (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] in
/-- The extension of a pair. -/
def onesE (_ : Unit) : P d (k + 1) hδ →L[ℝ] ((((Fin d → H (k + 1) hδ) × U₁) × ((Fin d → H (k + 1) hδ) × U₂)) × K) := matchExt (X₁ := fun _ : Unit => Fin d → H (k + 1) hδ) (X₂ := fun _ : Unit => Fin d → H (k + 1) hδ) (fun _ => oneE d k hδ U₁ K) (fun _ => oneE d k hδ U₂ K) ()

variable (d k hδ) in
/-- The extension of a pair of values. -/
def onesV (_ : Unit) : P d k hδ →L[ℝ] ((Fin d → H k hδ) × (Fin d → H k hδ)) := (ContinuousLinearMap.id ℝ (Fin d → H k hδ)).prodMap (ContinuousLinearMap.id ℝ (Fin d → H k hδ))

/-- Two cylinders with one neck. -/
theorem neckEnds_one (h₁ : IsEndOp₁ hs c C₁ T₁) (h₂ : IsEndOp₂ hs c C₂ T₂) : NeckEnds (matchL T₁.1 T₂.1) (𝒩 := Unit) (X := fun _ => P d (k + 1) hδ) (Y := fun _ => P d k hδ) (W := fun _ => kerLoops J S × kerLoops J S) (fun _ => modL (J := J) b k hδ hS hs) (fun _ => psiR d (k + 1) hδ) (fun _ => eta₂ d (k + 1) hδ)
    (onesE d k hδ U₁ U₂ (kerLoops J S)) (onesV d k hδ) (onesR d k hδ U₁ U₂ (kerLoops J S)) := by
  have t₁ : ∀ ξ, T₁.1 (oneE d k hδ U₁ (kerLoops J S) ξ) = dOp k hδ (matJ b J) Z₁ c.h₁ ξ := fun ξ => by
    refine (h₁ _).trans ?_
    change dOp k hδ (matJ b J) Z₁ c.h₁ ξ + (colN J k hδ hs c 0).1 + C₁ 0 = dOp k hδ (matJ b J) Z₁ c.h₁ ξ
    rw [map_zero, map_zero]; exact (add_zero _).trans (add_zero _)
  have t₂ : ∀ ξ, T₂.1 (oneE d k hδ U₂ (kerLoops J S) ξ) = dOp k hδ (matJ b J) Z₂ c.h₂ ξ := fun ξ => by
    refine (h₂ _).trans ?_
    change dOp k hδ (matJ b J) Z₂ c.h₂ ξ + (colN J k hδ hs c 0).2 + C₂ 0 = dOp k hδ (matJ b J) Z₂ c.h₂ ξ
    rw [map_zero, map_zero]; exact (add_zero _).trans (add_zero _)
  have e₁ := neckEnds_plus (𝒩 := Unit) (S := fun _ => S) (T := T₁.1) (e := fun _ => oneE d k hδ U₁ (kerLoops J S)) (e' := fun _ => ContinuousLinearMap.id ℝ (Fin d → H k hδ)) (r := fun _ => oneR d k hδ U₁ (kerLoops J S)) (fun _ => hs) (fun _ => c) (fun _ ξ => t₁ ξ) (fun _ _ => rfl) fun n m hnm => absurd (Subsingleton.elim n m) hnm
  have e₂ := neckEnds_minus (𝒩 := Unit) (S := fun _ => S) (T := T₂.1) (e := fun _ => oneE d k hδ U₂ (kerLoops J S)) (e' := fun _ => ContinuousLinearMap.id ℝ (Fin d → H k hδ)) (r := fun _ => oneR d k hδ U₂ (kerLoops J S)) (fun _ => hs) (fun _ => c) (fun _ ξ => t₂ ξ) (fun _ _ => rfl) fun n m hnm => absurd (Subsingleton.elim n m) hnm
  exact neckEnds_match_cyl (𝒩 := Unit) (S := fun _ => S) (fun _ => hs) (fun _ => hS) e₁ e₂ (fun _ _ => rfl) fun _ _ => rfl

/-- The operator of two cylinders with one neck of half length `R`. -/
def oneNeckOp (lam : (Fin d → H (k + 1) hδ) →L[ℝ] kerLoops J S) (T : FredholmOp ((((Fin d → H (k + 1) hδ) × U₁) × ((Fin d → H (k + 1) hδ) × U₂)) × kerLoops J S) ((Fin d → H k hδ) × (Fin d → H k hδ))) (R : ℝ) :
    FredholmOp ((((Fin d → H (k + 1) hδ) × U₁) × ((Fin d → H (k + 1) hδ) × U₂)) × kerLoops J S) ((Fin d → H k hδ) × (Fin d → H k hδ)) :=
  surfOp (𝒩 := Unit) (X := fun _ => P d (k + 1) hδ) (Y := fun _ => P d k hδ) (N := fun _ R => loc R (nN h b hs lam)) T (fun _ => isCompact_locN hs h lam) (onesV d k hδ) (onesR d k hδ U₁ U₂ (kerLoops J S)) fun _ => R

theorem cpt_oneNeckOp (lam : (Fin d → H (k + 1) hδ) →L[ℝ] kerLoops J S) (T : FredholmOp ((((Fin d → H (k + 1) hδ) × U₁) × ((Fin d → H (k + 1) hδ) × U₂)) × kerLoops J S) ((Fin d → H k hδ) × (Fin d → H k hδ))) (R : ℝ) : Cpt T (oneNeckOp (b := b) hs h lam T R) :=
  cpt_surfOp (𝒩 := Unit) (X := fun _ => P d (k + 1) hδ) (Y := fun _ => P d k hδ) (N := fun _ R => loc R (nN h b hs lam)) T (fun _ => isCompact_locN hs h lam) (onesV d k hδ) (onesR d k hδ U₁ U₂ (kerLoops J S)) fun _ => R

theorem oneNeckOp_apply (lam : (Fin d → H (k + 1) hδ) →L[ℝ] kerLoops J S) (T : FredholmOp ((((Fin d → H (k + 1) hδ) × U₁) × ((Fin d → H (k + 1) hδ) × U₂)) × kerLoops J S) ((Fin d → H k hδ) × (Fin d → H k hδ))) (R : ℝ) (v : (((Fin d → H (k + 1) hδ) × U₁) × ((Fin d → H (k + 1) hδ) × U₂)) × kerLoops J S) :
    (oneNeckOp (b := b) hs h lam T R).1 v = T.1 v + loc R (nN h b hs lam) (v.1.1.1, v.1.2.1) :=
  congrArg (T.1 v + ·) ((surfK_apply (𝒩 := Unit) (X := fun _ => P d (k + 1) hδ) (Y := fun _ => P d k hδ) (onesV d k hδ) (fun _ R => loc R (nN h b hs lam)) (onesR d k hδ U₁ U₂ (kerLoops J S)) (fun _ => R) v).trans (Fintype.sum_unique _))

/-- The total gluing map takes the operator with the neck to `D_{glZ} ⊕ D_{anti}`. -/
theorem one_intertwines {lam : (Fin d → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (h₁ : IsEndOp₁ hs c C₁ T₁) (h₂ : IsEndOp₂ hs c C₂ T₂) (hC : ∀ u, eta₂ d k hδ (C₁.prodMap C₂ u) = C₁.prodMap C₂ u) {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R)
    (F₃ : (gluedL J c (C₁.prodMap C₂) h R).IsFredholm) (v : (((Fin d → H (k + 1) hδ) × U₁) × ((Fin d → H (k + 1) hδ) × U₂)) × kerLoops J S) :
    (prodOp ⟨_, F₃⟩ (antiOp b k hδ hs hδ0 h0 hS)).1 (((sortE (Fin d → H (k + 1) hδ) U₁ (Fin d → H (k + 1) hδ) U₂ (kerLoops J S)).trans (totE hs h hl (U₁ × U₂) hR4)) v) = ((B d k hδ R).trans (mulM d k hδ h)) ((oneNeckOp (b := b) hs h lam (matchOp T₁ T₂) R).1 v) := by
  refine (tot_intertwines hs h c hS (isNeckOp_match hs c h₁ h₂) hC lam hR (sortE (Fin d → H (k + 1) hδ) U₁ (Fin d → H (k + 1) hδ) U₂ (kerLoops J S) v)).trans (congrArg ((B d k hδ R).trans (mulM d k hδ h)) ?_)
  rw [oneNeckOp_apply]
  exact congrArg (· + loc R (nN h b hs lam) (v.1.1.1, v.1.2.1)) (conjOp_spec (sortE (Fin d → H (k + 1) hδ) U₁ (Fin d → H (k + 1) hδ) U₂ (kerLoops J S)) (ContinuousLinearEquiv.refl ℝ (P d k hδ)) (matchOp T₁ T₂) v)

include hδ0 h0 hS in
/-- **One neck between two floors, with the total gluing**: the hypotheses of `stack_surf_transport` are satisfied for the cylinders of `stack_neck_transport`. The glued operator is `D_{glZ}` with the constants of the other ends as columns. -/
theorem stack_one_neck {lam : (Fin d → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (h₁ : IsEndOp₁ hs c C₁ T₁) (h₂ : IsEndOp₂ hs c C₂ T₂) (hC : ∀ u, eta₂ d k hδ (C₁.prodMap C₂ u) = C₁.prodMap C₂ u) {ι : Type*} {l : Filter ι} {R : ι → ℝ} (hR4 : ∀ i, 4 ≤ R i) (hR6 : ∀ i, 6 ≤ R i) (hR : Tendsto R l atTop)
    {A B' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B'] [NormedSpace ℝ B'] [FiniteDimensional ℝ B'] (𝒮 : Stab ((((Fin d → H (k + 1) hδ) × U₁) × ((Fin d → H (k + 1) hδ) × U₂)) × kerLoops J S) ((Fin d → H k hδ) × (Fin d → H k hδ)) A B') (h𝒮 : 𝒮.Good (matchOp T₁ T₂))
    (F₃ : ∀ i, (gluedL J c (C₁.prodMap C₂) h (R i)).IsFredholm) :
    ∀ᶠ i in l, ∃ h' : 𝒮.Good (oneNeckOp (b := b) hs h lam (matchOp T₁ T₂) (R i)),
      ∀ (κ : Or (zK (kerLoops J S))) (o_u : Or T₂) (o_v : Or T₁), conjOr _ _ (one_intertwines hs h c hδ0 h0 hS hl h₁ h₂ hC (hR4 i) (hR6 i) (F₃ i)) (Stab.move h𝒮 h' (stackMatchOr κ o_u o_v)) =
        sumRay (stackSurfOr (near_of_cpt (cpt_oneNeckOp (b := b) hs h lam (matchOp T₁ T₂) (R i)) (one_intertwines hs h c hδ0 h0 hS hl h₁ h₂ hC (hR4 i) (hR6 i) (F₃ i))) (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) κ o_u o_v) (unitOr (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) :=
  stack_surf_transport (𝒩 := Unit) (fun _ => isNeckModel_const (b := b) (k := k) (hδ := hδ) hs h hδ0 h0 hS hl) T₁ T₂ (neckEnds_one hs c hS h₁ h₂) (R := fun i _ => R i) (fun _ => hR) 𝒮 h𝒮 (fun _ => isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)
    fun i => one_intertwines hs h c hδ0 h0 hS hl h₁ h₂ hC (hR4 i) (hR6 i) (F₃ i)

include hδ0 h0 hS in
/-- **The hypotheses of `stack_one_neck` can be met** for every smooth symmetric loop, any finite-dimensional spaces of further variables, and columns `C₁`, `C₂` which vanish on the neck: two operators with separate constants, a stabilization, and the Fredholm property of the glued operators. -/
theorem exists_stack_one_neck [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂] (C₁ : U₁ →L[ℝ] (Fin d → H k hδ)) (C₂ : U₂ →L[ℝ] (Fin d → H k hδ)) (hC : ∀ u, eta₂ d k hδ (C₁.prodMap C₂ u) = C₁.prodMap C₂ u) {lam : (Fin d → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) :
    ∃ (T₁ : FredholmOp (((Fin d → H (k + 1) hδ) × U₁) × kerLoops J S) (Fin d → H k hδ)) (T₂ : FredholmOp (((Fin d → H (k + 1) hδ) × U₂) × kerLoops J S) (Fin d → H k hδ)), IsEndOp₁ (b := b) hs (neckCoef_triv (b := b) hs) C₁ T₁ ∧ IsEndOp₂ (b := b) hs (neckCoef_triv (b := b) hs) C₂ T₂ ∧
      (∃ (N : ℕ) (𝒮 : Stab ((((Fin d → H (k + 1) hδ) × U₁) × ((Fin d → H (k + 1) hδ) × U₂)) × kerLoops J S) ((Fin d → H k hδ) × (Fin d → H k hδ)) (Fin N → ℝ) (Ker (matchOp T₁ T₂))), 𝒮.Good (matchOp T₁ T₂)) ∧
      ∀ R : ℝ, 6 ≤ R → (gluedL J (neckCoef_triv (b := b) hs) (C₁.prodMap C₂) h R).IsFredholm := by
  obtain ⟨⟨T₁, h₁⟩, T₂, h₂⟩ := exists_endOps (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS C₁ C₂
  exact ⟨T₁, T₂, h₁, h₂, Stab.exists_good _, fun R hR => isFredholm_gluedL (k := k) (hδ := hδ) hs h (neckCoef_triv (b := b) hs) hS hl (isNeckOp_match hs (neckCoef_triv (b := b) hs) h₁ h₂) hC (by linarith) hR⟩

end One

end SFT.Orientation
