import SFT.Orientation.PathCompare
import SFT.Orientation.FloorTransit

/-!
# Two floors which are near to each other: the gluing condition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`FloorsNear E₁ E₂ Λ D` compares the isomorphisms `V ⊕ (K ⊕ A) ≃ X ⊕ (L ⊕ G)` and `V ⊕ (K ⊕ A') ≃ X ⊕ (L ⊕ G')` of two floors.

* `near_of_compact_sub`: the condition `Near` depends on the isomorphism of the domains only up to a compact operator.
* **`near_of_floors`**: if the operators on `A`, `A'` and the operators on `G`, `G'` are equal up to compact operators, and this holds for the second floor, then it holds for the first floor. The two isomorphisms differ by an operator of finite rank, because they are equal on the elements without variations,
constants, values of the constraints and levels.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module Polyfold SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-- The isomorphism of the domains may be changed by a compact operator. -/
theorem near_of_compact_sub {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {A A' : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {T : FredholmOp E F} {S : FredholmOp G H} (h : Near A Γ T S) (hc : IsCompactOperator ((A' : E →L[ℝ] G) - (A : E →L[ℝ] G))) : Near A' Γ T S := by
  refine near_of_isCompact ?_
  have h1 : IsCompactOperator (S.1 - (conjOp A Γ T).1) := h
  have e : S.1 ∘L (A' : E →L[ℝ] G) - (Γ : F →L[ℝ] H) ∘L T.1 = (S.1 - (conjOp A Γ T).1) ∘L (A : E →L[ℝ] G) + S.1 ∘L ((A' : E →L[ℝ] G) - (A : E →L[ℝ] G)) := ContinuousLinearMap.ext fun v => by
    have e1 : (conjOp A Γ T).1 (A v) = Γ (T.1 v) := conjOp_spec A Γ T v
    change S.1 (A' v) - Γ (T.1 v) = S.1 (A v) - (conjOp A Γ T).1 (A v) + S.1 (A' v - A v)
    rw [e1, map_sub]; abel
  rw [e]
  exact (h1.comp_clm _).add (hc.clm_comp _)

variable {V K A₀ A A' X L G G' F F' F'' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [CompleteSpace A₀] [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup A'] [NormedSpace ℝ A'] [CompleteSpace A']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [CompleteSpace L] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup F''] [NormedSpace ℝ F''] [CompleteSpace F'']
  {E₁ : (V × (K × A)) ≃L[ℝ] (X × (L × G))} {E₂ : (V × (K × A')) ≃L[ℝ] (X × (L × G'))} {Λ : G ≃L[ℝ] G'} {D : A ≃L[ℝ] A'}

/-- The isomorphisms of two floors which are near to each other differ by an operator of finite rank. -/
theorem FloorsNear.isCompactOperator_sub (n : FloorsNear E₁ E₂ Λ D) (R : (V × (K × A₀)) ≃L[ℝ] (V × (K × A))) :
    IsCompactOperator (((R.trans E₁ : (V × (K × A₀)) ≃L[ℝ] (X × (L × G))) : V × (K × A₀) →L[ℝ] X × (L × G)) - ((R.trans ((tailE V K D).trans (E₂.trans (tailE X L Λ).symm)) : (V × (K × A₀)) ≃L[ℝ] (X × (L × G))) : V × (K × A₀) →L[ℝ] X × (L × G))) := by
  let ρ : V × (K × A₀) →ₗ[ℝ] X × (L × (V × K)) := ((LinearMap.fst ℝ X (L × G) ∘ₗ (E₁ : _ →ₗ[ℝ] _)).prod ((LinearMap.fst ℝ L G ∘ₗ LinearMap.snd ℝ X (L × G) ∘ₗ (E₁ : _ →ₗ[ℝ] _)).prod ((finPart : V × (K × A) →L[ℝ] V × K) : V × (K × A) →ₗ[ℝ] V × K))) ∘ₗ (R : _ →ₗ[ℝ] _)
  refine isCompactOperator_of_ker _ ρ fun w hw => ?_
  have h1 : (E₁ (R w)).1 = 0 := congrArg (fun z => z.1) hw
  have h2 : (E₁ (R w)).2.1 = 0 := congrArg (fun z => z.2.1) hw
  have h3 : finPart (R w) = 0 := congrArg (fun z => z.2.2) hw
  have h4 : E₁ (R w) = (0, (0, (E₁ (R w)).2.2)) := Prod.ext h1 (Prod.ext h2 rfl)
  have h5 : E₁.symm (0, (0, (E₁ (R w)).2.2)) = R w := by rw [← h4, E₁.symm_apply_apply]
  have h6 := n.ker (E₁ (R w)).2.2 (by rw [h5]; exact h3)
  rw [h5] at h6
  change E₁ (R w) - (tailE X L Λ).symm (E₂ (tailE V K D (R w))) = 0
  rw [← h6, E₂.apply_symm_apply, sub_eq_zero]
  refine ((tailE X L Λ).symm_apply_eq.2 ?_).symm
  exact (congrArg (tailE X L Λ) h4).symm

/-- **The gluing condition for the first floor.** -/
theorem near_of_floors (n : FloorsNear E₁ E₂ Λ D) {R : A₀ ≃L[ℝ] A} {Γ₁ : F ≃L[ℝ] F'} {Γ : F' ≃L[ℝ] F''} {T : FredholmOp A₀ F} {T₂ : FredholmOp A' F''} {S₁ : FredholmOp G F'} {S₂ : FredholmOp G' F''}
    (hm : Near (R.trans D) (Γ₁.trans Γ) T T₂) (h₂ : Near E₂ (ContinuousLinearEquiv.refl ℝ _) (prodOp (zK V) (prodOp (zK K) T₂)) (prodOp (zK X) (prodOp (zK L) S₂))) (hn : Near Λ Γ S₁ S₂) :
    Near ((tailE V K R).trans E₁) (tailE PUnit.{1} PUnit.{1} Γ₁) (prodOp (zK V) (prodOp (zK K) T)) (prodOp (zK X) (prodOp (zK L) S₁)) := by
  have k := ((near_tail V K hm).trans h₂).trans (near_tail X L hn).symm
  have k' := near_values k (A' := (tailE V K R).trans ((tailE V K D).trans (E₂.trans (tailE X L Λ).symm))) (C' := tailE PUnit.{1} PUnit.{1} Γ₁) (fun _ => rfl) fun w =>
    Prod.ext rfl (Prod.ext rfl (Γ.symm_apply_apply (Γ₁ w.2.2)))
  exact near_of_compact_sub k' (n.isCompactOperator_sub (tailE V K R))

end SFT.Orientation
