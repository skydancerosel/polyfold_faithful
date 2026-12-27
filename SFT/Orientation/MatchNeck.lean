import SFT.Orientation.MatchConst

/-!
# Two operators with separate constants at a neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

Each of the two cylinders has its own constant `b_i ∈ ker A` at the neck, and constants `u_i ∈ U_i` at the other ends: `T₁ ((ξ₁, u₁), b₁) = D_{Z₁} (ξ₁ + (1 - β) b₁) + C₁ u₁`, `T₂ ((ξ₂, u₂), b₂) = D_{Z₂} (ξ₂ + β b₂) + C₂ u₂`.

* `IsEndOp₁`, `IsEndOp₂`: these operators; `neckMatchOp`: the operator with `b₁ = b₂`; `isNeckOp_match`: it has the form which is used in `const_neck_transport`.
* `sepGlueOr κ o₁ o₂`: the orientation of the operator on the glued cylinder: first the matching with `b₁ - b₂` as the first variable, then the gluing with a common constant.
* **`sep_neck_transport`**: for `R → ∞` the orientation of the matched operator, transported through a stabilization, is `sepGlueOr κ o₁ o₂`, together with `1 ⊗ 1*` for the isomorphism `D_{anti}`.
* `sepGlueOr_sgn_left`, `sepGlueOr_sgn_right`, `sepGlueOr_sgn_const`: the dependence on the three orientations.
* `exists_endOps`: such operators exist for every smooth symmetric loop.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

universe v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}
variable {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hs : IsLoopSmooth S) [FiniteDimensional ℝ (kerLoops J S)]
variable {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) {μ : (ℝ → ℝ) → ℝ} {Z₁ Z₂ : Fin n → Fin n → ℝ × ℝ → ℝ} (c : NeckCoef Z₁ Z₂ (matS b S))
variable {U₁ U₂ : Type*} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [CompleteSpace U₂]

/-! ## 1. The operators -/

/-- `T₁ ((ξ₁, u₁), b₁) = D_{Z₁} (ξ₁ + (1 - β) b₁) + C₁ u₁`. -/
def IsEndOp₁ (C₁ : U₁ →L[ℝ] (Fin n → H k hδ)) (T₁ : FredholmOp (((Fin n → H (k + 1) hδ) × U₁) × kerLoops J S) (Fin n → H k hδ)) : Prop :=
  ∀ v, T₁.1 v = dOp k hδ (matJ b J) Z₁ c.h₁ v.1.1 + (colN J k hδ hs c v.2).1 + C₁ v.1.2

/-- `T₂ ((ξ₂, u₂), b₂) = D_{Z₂} (ξ₂ + β b₂) + C₂ u₂`. -/
def IsEndOp₂ (C₂ : U₂ →L[ℝ] (Fin n → H k hδ)) (T₂ : FredholmOp (((Fin n → H (k + 1) hδ) × U₂) × kerLoops J S) (Fin n → H k hδ)) : Prop :=
  ∀ v, T₂.1 v = dOp k hδ (matJ b J) Z₂ c.h₂ v.1.1 + (colN J k hδ hs c v.2).2 + C₂ v.1.2

/-- `(((x₁, u₁), (x₂, u₂)), b) ↦ ((x₁, x₂), (b, (u₁, u₂)))`. -/
def sortE (X₁ U₁ X₂ U₂ K : Type*) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [NormedAddCommGroup K] [NormedSpace ℝ K] :
    (((X₁ × U₁) × (X₂ × U₂)) × K) ≃L[ℝ] ((X₁ × X₂) × (K × (U₁ × U₂))) :=
  ((ContinuousLinearEquiv.prodProdProdComm ℝ X₁ U₁ X₂ U₂).prodCongr (ContinuousLinearEquiv.refl ℝ K)).trans ((ContinuousLinearEquiv.prodAssoc ℝ (X₁ × X₂) (U₁ × U₂) K).trans ((ContinuousLinearEquiv.refl ℝ (X₁ × X₂)).prodCongr (ContinuousLinearEquiv.prodComm ℝ (U₁ × U₂) K)))

theorem sortE_apply (X₁ U₁ X₂ U₂ K : Type*) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (v : ((X₁ × U₁) × (X₂ × U₂)) × K) : sortE X₁ U₁ X₂ U₂ K v = ((v.1.1.1, v.1.2.1), (v.2, (v.1.1.2, v.1.2.2))) := rfl

variable (T₁ : FredholmOp (((Fin n → H (k + 1) hδ) × U₁) × kerLoops J S) (Fin n → H k hδ)) (T₂ : FredholmOp (((Fin n → H (k + 1) hδ) × U₂) × kerLoops J S) (Fin n → H k hδ))

/-- **The operator with a common constant at the neck**, on `(ξ₁, ξ₂) × (b × (u₁, u₂))`. -/
def neckMatchOp : FredholmOp (P n (k + 1) hδ × (kerLoops J S × (U₁ × U₂))) (P n k hδ) := conjOp (sortE _ U₁ _ U₂ (kerLoops J S)) (ContinuousLinearEquiv.refl ℝ (P n k hδ)) (matchOp T₁ T₂)

variable {T₁ T₂} {C₁ : U₁ →L[ℝ] (Fin n → H k hδ)} {C₂ : U₂ →L[ℝ] (Fin n → H k hδ)}

theorem isNeckOp_match (h₁ : IsEndOp₁ hs c C₁ T₁) (h₂ : IsEndOp₂ hs c C₂ T₂) : IsNeckOp J c (colC hs c (C₁.prodMap C₂)) (neckMatchOp T₁ T₂) := fun w => by
  obtain ⟨v, rfl⟩ := (sortE _ U₁ _ U₂ (kerLoops J S)).surjective w
  refine (conjOp_spec _ _ _ v).trans ?_
  refine Prod.ext ((h₁ (v.1.1, v.2)).trans (add_assoc _ _ _)) ((h₂ (v.1.2, v.2)).trans (add_assoc _ _ _))

/-- **The orientation of the operator with a common constant**, from orientations of the two operators and of `ker A`. -/
def neckMatchOr (κ : Or (zK (kerLoops J S))) (o₁ : Or T₁) (o₂ : Or T₂) : Or (neckMatchOp T₁ T₂) := conjOr _ _ (conjOp_spec _ _ _) (matchOr κ o₁ o₂)

theorem neckMatchOr_sgn_left (κ : Or (zK (kerLoops J S))) (o₁ : Or T₁) (o₂ : Or T₂) (m : ℕ) : neckMatchOr κ (sgn m o₁) o₂ = sgn m (neckMatchOr κ o₁ o₂) := (congrArg (conjOr _ _ _) (matchOr_sgn_left κ o₁ o₂ m)).trans (conjOr_sgn _ _ _ m _)
theorem neckMatchOr_sgn_right (κ : Or (zK (kerLoops J S))) (o₁ : Or T₁) (o₂ : Or T₂) (m : ℕ) : neckMatchOr κ o₁ (sgn m o₂) = sgn m (neckMatchOr κ o₁ o₂) := (congrArg (conjOr _ _ _) (matchOr_sgn_right κ o₁ o₂ m)).trans (conjOr_sgn _ _ _ m _)
theorem neckMatchOr_sgn_const (κ : Or (zK (kerLoops J S))) (o₁ : Or T₁) (o₂ : Or T₂) (m : ℕ) : neckMatchOr (sgn m κ) o₁ o₂ = sgn m (neckMatchOr κ o₁ o₂) := (congrArg (conjOr _ _ _) (matchOr_sgn_const κ o₁ o₂ m)).trans (conjOr_sgn _ _ _ m _)

/-! ## 2. The gluing -/

variable (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S)

/-- **The glued orientation for separate constants.** -/
def sepGlueOr {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (h₁ : IsEndOp₁ hs c C₁ T₁) (h₂ : IsEndOp₂ hs c C₂ T₂) (hC : ∀ u, eta₂ n k hδ (C₁.prodMap C₂ u) = C₁.prodMap C₂ u) {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R)
    (F₃ : (gluedL J c (C₁.prodMap C₂) h R).IsFredholm) (κ : Or (zK (kerLoops J S))) (o₁ : Or T₁) (o₂ : Or T₂) : Or (⟨_, F₃⟩ : FredholmOp _ _) :=
  constGlueOr hs h c hδ0 h0 hS hl (isNeckOp_match hs c h₁ h₂) hC hR4 hR F₃ (neckMatchOr κ o₁ o₂)

/-- **The transport of orientations through a long neck, for separate constants.** -/
theorem sep_neck_transport {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (h₁ : IsEndOp₁ hs c C₁ T₁) (h₂ : IsEndOp₂ hs c C₂ T₂) (hC : ∀ u, eta₂ n k hδ (C₁.prodMap C₂ u) = C₁.prodMap C₂ u)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (𝒮 : Stab (P n (k + 1) hδ × (kerLoops J S × (U₁ × U₂))) (P n k hδ) X Y) (h𝒮 : 𝒮.Good (neckMatchOp T₁ T₂)) :
    ∀ᶠ R in atTop, ∃ (hR4 : 4 ≤ R) (hR : 6 ≤ R) (h' : 𝒮.Good (neckOp (b := b) (neckMatchOp T₁ T₂) hs h lam R)) (F₃ : (gluedL J c (C₁.prodMap C₂) h R).IsFredholm), ∀ (κ : Or (zK (kerLoops J S))) (o₁ : Or T₁) (o₂ : Or T₂),
      conjOr (T' := prodOp ⟨_, F₃⟩ (antiOp b k hδ hs hδ0 h0 hS)) (totE hs h hl (U₁ × U₂) hR4) ((B n k hδ R).trans (mulM n k hδ h)) (tot_intertwines hs h c hS (isNeckOp_match hs c h₁ h₂) hC lam hR) (Stab.move h𝒮 h' (neckMatchOr κ o₁ o₂)) =
        sumRay (sepGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o₁ o₂) (unitOr (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) := by
  filter_upwards [const_neck_transport hs h c hδ0 h0 hS hl (isNeckOp_match hs c h₁ h₂) hC 𝒮 h𝒮] with R ⟨hR4, hR, h', e⟩
  have F₃ := isFredholm_gluedL (k := k) (hδ := hδ) hs h c hS hl (isNeckOp_match hs c h₁ h₂) hC hR4 hR
  exact ⟨hR4, hR, h', F₃, fun κ o₁ o₂ => e F₃ _⟩

theorem constGlueOr_sgn {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] {T : FredholmOp (P n (k + 1) hδ × (kerLoops J S × U)) (P n k hδ)} {C' : U →L[ℝ] P n k hδ} {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ)
    (hT : IsNeckOp J c (colC hs c C') T) (hC' : ∀ u, eta₂ n k hδ (C' u) = C' u) {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R) (F₃ : (gluedL J c C' h R).IsFredholm) (r : Or T) (m : ℕ) :
    constGlueOr hs h c hδ0 h0 hS hl hT hC' hR4 hR F₃ (sgn m r) = sgn m (constGlueOr hs h c hδ0 h0 hS hl hT hC' hR4 hR F₃ r) :=
  ((exists_unique_sumRay (unitOr (isIso_antiOp (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) (glue (near_tot hs h c hδ0 h0 hS hl hT hC' hR4 hR F₃) (sgn m r))).choose_spec.2 _ (by
    beta_reduce
    rw [sumRay_sgn_left, sumRay_constGlueOr, glue_sgn])).symm

section Sgn

variable {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (h₁ : IsEndOp₁ hs c C₁ T₁) (h₂ : IsEndOp₂ hs c C₂ T₂) (hC : ∀ u, eta₂ n k hδ (C₁.prodMap C₂ u) = C₁.prodMap C₂ u) {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R)
  (F₃ : (gluedL J c (C₁.prodMap C₂) h R).IsFredholm) (κ : Or (zK (kerLoops J S))) (o₁ : Or T₁) (o₂ : Or T₂) (m : ℕ)

theorem sepGlueOr_sgn_left : sepGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ (sgn m o₁) o₂ = sgn m (sepGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o₁ o₂) := by
  rw [sepGlueOr, neckMatchOr_sgn_left, constGlueOr_sgn]; rfl
theorem sepGlueOr_sgn_right : sepGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o₁ (sgn m o₂) = sgn m (sepGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o₁ o₂) := by
  rw [sepGlueOr, neckMatchOr_sgn_right, constGlueOr_sgn]; rfl
theorem sepGlueOr_sgn_const : sepGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ (sgn m κ) o₁ o₂ = sgn m (sepGlueOr hs h c hδ0 h0 hS hl h₁ h₂ hC hR4 hR F₃ κ o₁ o₂) := by
  rw [sepGlueOr, neckMatchOr_sgn_const, constGlueOr_sgn]; rfl

end Sgn

/-! ## 3. An example -/

include hδ0 h0 hS in
/-- **Two trivial cylinders with separate constants**, for every smooth symmetric loop; `U₁`, `U₂` may be any finite-dimensional spaces and `C₁`, `C₂` any maps. -/
theorem exists_endOps [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂] (C₁ : U₁ →L[ℝ] (Fin n → H k hδ)) (C₂ : U₂ →L[ℝ] (Fin n → H k hδ)) :
    (∃ T₁, IsEndOp₁ (b := b) (J := J) hs (neckCoef_triv (b := b) hs) C₁ T₁) ∧ ∃ T₂, IsEndOp₂ (b := b) (J := J) hs (neckCoef_triv (b := b) hs) C₂ T₂ := by
  have F := isFredholm_matS (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS
  refine ⟨⟨⟨_, isFredholm_coprod (isFredholm_coprod F C₁) (ContinuousLinearMap.fst ℝ _ _ ∘L colN J k hδ hs (neckCoef_triv (b := b) hs))⟩, fun v => ?_⟩, ⟨⟨_, isFredholm_coprod (isFredholm_coprod F C₂) (ContinuousLinearMap.snd ℝ _ _ ∘L colN J k hδ hs (neckCoef_triv (b := b) hs))⟩, fun v => ?_⟩⟩
  · exact add_right_comm _ _ _
  · exact add_right_comm _ _ _

end SFT.Orientation
