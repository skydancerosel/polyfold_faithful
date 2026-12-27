import SFT.Orientation.MatchCloseNear
import SFT.Orientation.StabVary

/-!
# The value of the gluing map of two floors, with conditions which vary

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6.

The conditions of the stabilization of the two floors are values at points, levels and constraints. The levels and constraints of a glued section are those of the section over the building; its values at points are read in a chart, and there they differ from the values over the building by a small term `ϖ`.

* `IsCommon.eq_y`: the common elements of the slices are the elements `𝔰.y x`.
* **`IsGluing.map_stack_near_addK`**: `IsGluing.map_stack_near`, if the conditions at points of the glued section differ by `ϖ` from those of the building. The reading of the orientation is the one by the stabilization `𝒮` of the building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm Function

noncomputable section

namespace SFT.Orientation

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}

variable {E F G H G₀ H₀ V' N' X' X L R R' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
variable {T : FredholmOp E F} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {D : FredholmOp X H} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v : X × G₀}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L} {M : PathNear A Γ T (prodOp Df Φ)} {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)}
variable {𝒢 N₀ C W : Type*} [NormedAddCommGroup 𝒢] [NormedSpace ℝ 𝒢] [CompleteSpace 𝒢] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  [CompleteSpace N₂] [CompleteSpace N₁]
  {G₁ H₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]

/-- **The common elements of the slices** are the elements `𝔰.y x`, with `x` the first component of the section. -/
theorem IsCommon.eq_y (𝔰 : SliceSplit s₂ s₁ s 𝒢 N₀) {y : L₂ × L₁} (hy : IsCommon s₂ s₁ 0 0 y) : 𝔰.y (𝔰.e' (twoSec s₂ s₁ 0 0 y)).1 = y := by
  have h1 : 𝔰.e' (twoSec s₂ s₁ 0 0 y) = ((𝔰.e' (twoSec s₂ s₁ 0 0 y)).1, 0) :=
    Prod.ext rfl (Prod.ext ((𝔰.lev _ hy.con).trans hy.toE.1) ((𝔰.con _).trans hy.con))
  have h2 : twoSec s₂ s₁ 0 0 y = twoSec s₂ s₁ 0 0 (𝔰.y (𝔰.e' (twoSec s₂ s₁ 0 0 y)).1) := by
    rw [← 𝔰.e'_eq, ← h1, 𝔰.e'.symm_apply_apply]
  have h3 := congrArg (sliceE s₂ s₁) h2
  rw [hy.toE.2, (𝔰.common _).toE.2] at h3
  exact h3.symm

set_option maxHeartbeats 1600000 in
/-- **The value of `Q` on orientations, if the conditions at points change by `ϖ`.** The hypotheses are those of `IsGluing.map_stack_near`, with two changes. The conditions at points of the glued section of `𝔰.y x` are those of the section over the building plus `ϖ x`; and the transport along the path `P` is the one through the stabilization `𝒮.addK 𝔰.e' ϖ`, whose
readings at the building are those of `𝒮`. For small `ϖ` the last two properties are given by `BuildingNecks.eventually_goodAlong_addK`. The levels and constraints and the reading of the orientation concern `𝒮`. -/
theorem IsGluing.map_stack_near_addK (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) (h₀ : IsIso Φ) (𝔰 : SliceSplit s₂ s₁ s 𝒢 N₀)
    {T' : FredholmOp E F} (hT : ∀ y, IsCommon s₂ s₁ 0 0 y → (matchOp T₁ T₂).1 (twoSec s₂ s₁ 0 0 y) = valE sF (T'.1 (s.symm (0, y))))
    {P : C(unitInterval, FredholmOp E F)} (hM : ∀ t, IsCompactOperator fun x : E => (P t).1 x - (M.path t).1 x)
    {𝒮 : Stab ((E₁ × E₂) × K) (F₁ × F₂) C (W × ((ℝ × ℝ) × (N₂ × N₁)))} (h𝒮 : 𝒮.Good (matchOp T₁ T₂)) (hB : ∀ m, (𝒮.π m).2 = (𝔰.e' m).2)
    -- the change of the conditions at points
    {ϖ : 𝒢 →L[ℝ] W} (h₁ : (𝒮.addK 𝔰.e' ϖ).Good (matchOp T₁ T₂)) (hϖ : ∀ o, Stab.read h₁ o = Stab.read h𝒮 o) {k : (((𝒮.addK 𝔰.e' ϖ).cutK 𝔰.e' (valE sF)).extK 𝔰.e).Good T'} (hP : GoodAlong T' P (((𝒮.addK 𝔰.e' ϖ).cutK 𝔰.e' (valE sF)).extK 𝔰.e) k)
    {S₀ : FredholmOp G₁ H₁} {𝔞 : G₁ ≃L[ℝ] G} {𝔤 : H₁ ≃L[ℝ] H} (hN : Near 𝔞 𝔤 S₀ S)
    (hs : ∀ y, IsCommon s₂ s₁ 0 0 y → ∀ z, 𝔞 z = gluedSec d s c' A Θ a y → 𝔤 (S₀.1 z) = g (Γ ((P 1).1 (s.symm (0, y)))).1 ∧ Φ.1 (A (s.symm (0, y))).2 = (Γ ((P 1).1 (s.symm (0, y)))).2)
    {𝒮₀ : Stab G₁ H₁ C (W × ((ℝ × ℝ) × (N₂ × N₁)))} (hc : ∀ x, g (Γ ((valE sF).symm (𝒮.c x))).1 = 𝔤 (𝒮₀.c x) ∧ (Γ ((valE sF).symm (𝒮.c x))).2 = 0)
    (hπK : ∀ x z, 𝔞 z = gluedSec d s c' A Θ a (𝔰.y x) → (𝒮₀.π z).1 = (𝒮.π (twoSec s₂ s₁ 0 0 (𝔰.y x))).1 + ϖ x)
    (hπL : ∀ x : X, (c'.incl (Θ.symm x)).1 = 0 → ∀ z, 𝔞 z = (c'.incl (Θ.symm x)).2 → (𝒮₀.π z).2.1 = ((d.toE x).1 + lev x, (d.toE x).1)) (hπN : ∀ z, δN (𝒮₀.π z).2.2 = e' (0, 𝔞 z))
    {κK : Or (zK K)} {q₂ : Or T₂} {q₁ : Or T₁} {r₀ : Or S₀} {m : ℕ} (hr : ∀ h' : 𝒮₀.Good S₀, Stab.read h' (sgn m r₀) = Stab.read h𝒮 (stackMatchOr κK q₂ q₁)) :
    Q.map (stackMatchOr κK q₂ q₁) = sgn m (sumRay (glue hN r₀) (unitOr h₀)) :=
  h.map_stack_near h₀ 𝔰 hT hM h₁ (fun w => (congrArg Prod.snd (𝒮.addK_π 𝔰.e' ϖ w)).trans (hB w)) (fun _ => hP) hN hs hc
    (fun y hy z hz => by
      have e := hy.eq_y 𝔰
      rw [𝒮.addK_π]
      have h2 := hπK (𝔰.e' (twoSec s₂ s₁ 0 0 y)).1 z (by rw [e]; exact hz)
      rwa [e] at h2)
    hπL hπN fun h' => (hr h').trans (hϖ _).symm

end SFT.Orientation
