import SFT.Orientation.TwoFloors
import SFT.Orientation.PathConstraints

/-!
# The orientation at a building with two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

The orientation `w` of the linearization `T` at a building with two floors is the limit of the orientations at the glued surfaces. It is compared with `h ∧ o(L₂) ⊕ o(L₁)`, `h` the outward gluing parameter, `L₂`, `L₁` the operators of the upper and of the lower floor on the slices of the shifts.

* **`PathNear.map_eq_of_family`**: if a gluing map takes `m` to `(-1)^n o(S₀) ⊕ 1` at the beginning of a path of glued operators, and `o(S_t)` is continuous, then it takes `m` to `(-1)^n o(S₁) ⊕ 1` along the path.
* `glue_sum_op`: the orientations with constraints on two floors, the spaces of variations and constraints of the lower floor being of even dimension.
* **`orient_joined`**: `w = (-1)^{ind L₂ + 1 + m} h ∧ o(L₂) ⊕ o(L₁)`, if the gluing of the Cauchy–Riemann operators gives the sign `(-1)^m`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## 1. A family of glued operators -/

section Family

variable {E F G H G₀ H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] {A : E ≃L[ℝ] (G × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {M : FredholmOp E F}

/-- **The gluing along a path of glued operators.** `S_t ⊕ Φ_t` is the operator at `t` in the coordinates of the gluing map, `Φ_t` an isomorphism, `ω_t` an orientation of `S_t`, continuous in `t`. If `m` is glued to `(-1)^n ω_0` at the beginning, then the map along the path takes `m` to `(-1)^n ω_1 ⊕ (1 ⊗ 1*)`. -/
theorem PathNear.map_eq_of_family (S : C(I, FredholmOp G H)) (Φ : C(I, FredholmOp G₀ H₀)) (h₀ : ∀ t, IsIso (Φ t)) (Q : PathNear A Γ M (prodOp (S 1) (Φ 1))) (k : ∀ t, Near A Γ (Q.path t) (prodOp (S t) (Φ t))) (k₀ : Near A Γ M (prodOp (S 0) (Φ 0)))
    {ω : ∀ t, Or (S t)} (hω : IsOrn S ω) {m : Or M} {n : ℕ} (hm : totGlueOr k₀ (h₀ 0) m = sgn n (ω 0)) : Q.map m = sgn n (sumRay (ω 1) (unitOr (h₀ 1))) := by
  obtain ⟨o, ho, h0⟩ := Q.exists_isOrn m
  obtain ⟨u, hu, u0⟩ := Orientation.exists_isOrn Φ 0 (unitOr (h₀ 0))
  have u1 : u 1 = unitOr (h₀ 1) := IsOrn.unit_path Φ Φ.continuous h₀ hu u0
  have cS : Continuous fun t => prodOp (S t) (Φ t) := continuous_prodOp.comp (S.continuous.prodMk Φ.continuous)
  have h1 : IsOrn (fun t => prodOp (S t) (Φ t)) fun t => glue (k t) (o t) := IsOrn.glue Q.path.continuous cS continuous_const continuous_const k ho
  have h2 : IsOrn (fun t => prodOp (S t) (Φ t)) fun t => sumRay (ω t) (u t) := IsOrn.sum S.continuous Φ.continuous hω hu
  have e0 : glue (k 0) (o 0) = sgn n (sumRay (ω 0) (u 0)) := by
    rw [h0, u0, ← sumRay_sgn_left, ← hm, sumRay_totGlueOr, ← glue_refl_eq_tr, glue_glue _ _ ((near_refl Q.start).trans (k 0))]
    exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  let P : C(I, FredholmOp (G × G₀) (H × H₀)) := ⟨fun t => prodOp (S t) (Φ t), cS⟩
  have e1 : glue (k 1) (o 1) = alongOr P (glue (k 0) (o 0)) := (alongOr_eq P h1).symm
  have e2 : sumRay (ω 1) (u 1) = alongOr P (sumRay (ω 0) (u 0)) := (alongOr_eq P h2).symm
  rw [Q.map_eq ho h0, ← u1, e2, ← Orientation.map_sgn (alongOr_injective P), ← e0]
  exact e1

end Family

/-! ## 2. The two floors -/

section Floors

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} (c₂ : ConstraintCut e₂ X₂) (c₁ : ConstraintCut e₁ X₁) (B₂ : V₂ →L[ℝ] F₂) (B₁ : V₁ →L[ℝ] F₁)

/-- The two floors with their constraints as one operator. -/
theorem near_sum_op : Near (ContinuousLinearEquiv.refl ℝ (X₂ × X₁)) (ContinuousLinearEquiv.refl ℝ (F₂ × F₁)) (prodOp (c₂.op B₂ T₂) (c₁.op B₁ T₁)) ((c₂.sum c₁).op (B₂.prodMap B₁) (prodOp T₂ T₁)) := near_of_eq fun _ => rfl

/-- **The orientations of the two floors with their constraints**: there is no sign, if the spaces of the variations and of the constraints of the lower floor have even dimension. -/
theorem glue_sum_op (hV : Even (finrank ℝ V₁)) (hN : Even (finrank ℝ N₁)) (κ₂ : Or (zK V₂)) (κ₁ : Or (zK V₁)) (ν₂ : Or (zK N₂)) (ν₁ : Or (zK N₁)) (q₂ : Or T₂) (q₁ : Or T₁) :
    glue (near_sum_op c₂ c₁ B₂ B₁) (sumRay (constrOr c₂ B₂ κ₂ ν₂ q₂) (constrOr c₁ B₁ κ₁ ν₁ q₁)) = constrOr (c₂.sum c₁) (B₂.prodMap B₁) (sumK κ₂ κ₁) (sumK ν₂ ν₁) (sumRay q₂ q₁) := by
  rw [constrOr_sum, sgn_of_even ((hN.mul_right _).add (hV.mul_right _))]
  exact glue_eq_conjOr _ _ _

/-! ## 3. The orientation at the building -/

variable {E F G H G₀ H₀ V' N' X' X L R R' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']

variable {T : FredholmOp E F} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {B' : V' →L[ℝ] H} {D : FredholmOp X H} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A' : (X₂ × X₁) ≃L[ℝ] (X' × G₀)} {Γ' : (F₂ × F₁) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H}
  {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {β : ((V₂ × V₁) × K) →L[ℝ] (G × G₀)} {lev : X →L[ℝ] ℝ} {c₂ c₁ B₂ B₁}

/-- **The orientation at a building with two floors.** The data are:
* the operators `T₂`, `T₁` of the upper and of the lower floor with the constants at the interface and the orientations `q₂`, `q₁`; the operators with variations and constraints, and their splittings `s₂`, `s₁` by the shifts;
* `Q`: the gluing of the operators without variations and constraints; it takes `q₂`, `q₁` and the orientation `κ` of the constants to `(-1)^n r`, `r` the orientation of the glued operator `S`;
* `P`: the gluing of the operators with variations and constraints (`IsConstrained`); `Θ`: the isomorphism which removes constraints at the glued surface, `o` the orientation of the operator `D` which remains;
* `M`: the gluing of the linearization `T` at the building, which takes `w` to the orientation `o_p` of the linearization `Df` at the glued surface; `(a, g)`: the derivative of the transition to a chart at the glued surface; `IsColumn`: the relation of `M` and `P`.

Then `w = (-1)^{ind L₂ + 1 + n} h ∧ o(L₂) ⊕ o(L₁)`, `h` the outward parameter. -/
theorem orient_joined (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁) (d : ShiftSplit D ℝ L) (n : Near s sF T (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) (ε : Or (zK ℝ)) (h₀ : IsIso Φ) (hV : Even (finrank ℝ V₁)) (hN : Even (finrank ℝ N₁))
    -- the orientations at the floors
    {κK : Or (zK K)} {κ₂ : Or (zK V₂)} {κ₁ : Or (zK V₁)} {ν₂ : Or (zK N₂)} {ν₁ : Or (zK N₁)} {q₂ : Or T₂} {q₁ : Or T₁}
    -- the gluing of the operators without variations and constraints
    {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)} {r : Or S} {m : ℕ} (hQ : Q.map (stackMatchOr κK q₂ q₁) = sgn m (sumRay r (unitOr h₀)))
    -- variations and constraints
    {P : PathNear A' Γ' ((c₂.sum c₁).op (B₂.prodMap B₁) (prodOp T₂ T₁)) (prodOp (c'.op B' S) Φ)} (hP : IsConstrained (c₂.sum c₁) c' (B₂.prodMap B₁) B' (stackDiffE E₁ E₂ K 0) (stackValE F₁ F₂) Q P δ δN β)
    -- fewer constraints
    (hΘ : Near Θ (ContinuousLinearEquiv.refl ℝ H) (c'.op B' S) D) {o : Or D} (ho : glue hΘ (constrOr c' B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK (sumK κ₂ κ₁) κK)) (conjOr δN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δN) (sumK ν₂ ν₁)) r) = o)
    -- the linearization at the building and at the glued surface
    {M : PathNear A Γ T (prodOp Df Φ)} {w : Or T} {op : Or Df} (hw : M.map w = sumRay op (unitOr h₀)) (ha : Near a g Df d.op) (hop : glue ha op = levelOr d ε o)
    -- the columns
    (hc : IsColumn s₂ s₁ d s sF (M.after (ha.sum (near_id Φ))) ((P.before (near_sum_op c₂ c₁ B₂ B₁)).after (hΘ.sum (near_id Φ))) lev) :
    glue n w = sgn (par s₂.op + 1 + m) (sumRay ε (sumRay (levelOr s₂ ε (constrOr c₂ B₂ κ₂ ν₂ q₂)) (levelOr s₁ ε (constrOr c₁ B₁ κ₁ ν₁ q₁)))) := by
  refine hc.orient_two_floors n ε (o := o) (p := unitOr h₀) ?_ ?_
  · rw [PathNear.map_after, PathNear.map_before, glue_sum_op c₂ c₁ B₂ B₁ hV hN, hP.map_constrOr (near_stackDiff T₁ T₂ 0) _ _ (stackMatchOr_spec κK q₂ q₁ 0).symm hQ, glue_sgn, glue_sum hΘ (near_id Φ), glue_refl, ho]
  · rw [PathNear.map_after, hw, glue_sum ha (near_id Φ), glue_refl, hop]

end Floors

end SFT.Orientation
