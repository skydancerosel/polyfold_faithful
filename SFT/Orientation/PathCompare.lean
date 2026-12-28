import SFT.Orientation.FiniteChange
import SFT.Orientation.PathDomain

/-!
# Comparison of two floors with constraints and levels

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4.

The variables of a floor are `(v, (k, r))`: variations, constants, sections. The isomorphism `E₁` takes them to `(x, (l, q))`: the values of the constraints, the levels, and the element `q` of the kernel. For a second floor there is `E₂`, with the same spaces of variations, constants, constraints and levels.
An isomorphism `D` of the sections and an isomorphism `Λ` of the kernels are given, which agree on the kernels: `E₂⁻¹ (0, 0, Λ q) = (1 ⊕ 1 ⊕ D) E₁⁻¹ (0, 0, q)`. If the constraints and levels of the two floors are near to each other, then `(1 ⊕ 1 ⊕ Λ) E₁` and `E₂ (1 ⊕ 1 ⊕ D)` define the same gluing map of orientations.

The levels in the second component of `E₁` depend on the choice of a complement of the kernel of the constraints; they differ from the levels `lev` of the floor by a function `lam` of the constraints.

* **`glue_eq_of_floors`**: the statement on the gluing maps.
* **`glue_floor_eq`**: the orientation of the operator on the kernel, given by the orientation on the sections of the first floor, goes to the one given by the orientation on the sections of the second floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {V K X L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [CompleteSpace L]
  {A A' G G' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup A'] [NormedSpace ℝ A'] [CompleteSpace A'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']

/-- `(v, (k, r)) ↦ (v, k)`. -/
def finPart : V × (K × A) →L[ℝ] V × K := (ContinuousLinearMap.fst ℝ V (K × A)).prod (ContinuousLinearMap.fst ℝ K A ∘L ContinuousLinearMap.snd ℝ V (K × A))

@[simp] lemma finPart_apply (w : V × (K × A)) : finPart w = (w.1, w.2.1) := rfl

/-- **Two floors which are near to each other.** `E₁`, `E₂` are the isomorphisms of the two floors, `lev₁`, `lev₂` the levels, `Λ` the isomorphism of the kernels, `D` the isomorphism of the sections. -/
structure FloorsNear (E₁ : (V × (K × A)) ≃L[ℝ] (X × (L × G))) (E₂ : (V × (K × A')) ≃L[ℝ] (X × (L × G'))) (Λ : G ≃L[ℝ] G') (D : A ≃L[ℝ] A') where
  lev₁ : V × (K × A) →L[ℝ] L
  lev₂ : V × (K × A') →L[ℝ] L
  lam₁ : X →L[ℝ] L
  lam₂ : X →L[ℝ] L
  eq₁ : ∀ w, (E₁ w).2.1 = lev₁ w + lam₁ (E₁ w).1
  eq₂ : ∀ w, (E₂ w).2.1 = lev₂ w + lam₂ (E₂ w).1
  /-- the variations and the constants are free on the kernel -/
  surj : ∀ c : V × K, ∃ q : G, finPart (E₁.symm (0, (0, q))) = c
  /-- `Λ` keeps the variations and the constants -/
  keep : ∀ q : G, finPart (E₂.symm (0, (0, Λ q))) = finPart (E₁.symm (0, (0, q)))
  /-- on the elements without variations and constants `Λ` is the restriction of `1 ⊕ 1 ⊕ D` -/
  ker : ∀ q : G, finPart (E₁.symm (0, (0, q))) = 0 → E₂.symm (0, (0, Λ q)) = tailE V K D (E₁.symm (0, (0, q)))
  g : X × L →L[ℝ] X × L
  B : V × K →L[ℝ] X × L
  small : ‖g - ContinuousLinearMap.id ℝ (X × L)‖ < 1
  near : ∀ w, ((E₂ (tailE V K D w)).1, lev₂ (tailE V K D w)) = g ((E₁ w).1, lev₁ w) + B (finPart w)

variable {E₁ : (V × (K × A)) ≃L[ℝ] (X × (L × G))} {E₂ : (V × (K × A')) ≃L[ℝ] (X × (L × G'))} {Λ : G ≃L[ℝ] G'} {D : A ≃L[ℝ] A'}
  {W P P' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P']

/-- **The two isomorphisms define the same gluing map.** -/
theorem glue_eq_of_floors (n : FloorsNear E₁ E₂ Λ D) {Γ : P ≃L[ℝ] P'} {T : FredholmOp W P} {S : FredholmOp (X × (L × G')) P'} (R : W ≃L[ℝ] V × (K × A))
    (h : Near (R.trans (E₁.trans (tailE X L Λ))) Γ T S) (h' : Near (R.trans ((tailE V K D).trans E₂)) Γ T S) (r : Or T) : Orientation.glue h r = Orientation.glue h' r := by
  -- the values of the constraints, the levels, the variations and the constants
  let p₁ : V × (K × A) →L[ℝ] (X × L) × (V × K) := ((ContinuousLinearMap.fst ℝ X (L × G) ∘L (E₁ : V × (K × A) →L[ℝ] X × (L × G))).prod n.lev₁).prod finPart
  let p₂ : X × (L × G') →L[ℝ] (X × L) × (V × K) := ((ContinuousLinearMap.fst ℝ X (L × G')).prod (n.lev₂ ∘L (E₂.symm : X × (L × G') →L[ℝ] V × (K × A')))).prod (finPart ∘L (E₂.symm : X × (L × G') →L[ℝ] V × (K × A')))
  let lift : X × L →L[ℝ] X × L := (ContinuousLinearMap.fst ℝ X L).prod (ContinuousLinearMap.snd ℝ X L + n.lam₁ ∘L ContinuousLinearMap.fst ℝ X L)
  let i₁ : X × L →L[ℝ] X × (L × G) := (ContinuousLinearMap.fst ℝ X L).prod ((ContinuousLinearMap.snd ℝ X L).prod 0) ∘L lift
  let i₂ : X × L →L[ℝ] X × (L × G') := (ContinuousLinearMap.fst ℝ X L).prod ((ContinuousLinearMap.snd ℝ X L).prod 0) ∘L lift
  let C : X × L →L[ℝ] V × K := finPart ∘L (E₂.symm : X × (L × G') →L[ℝ] V × (K × A')) ∘L i₂ - finPart ∘L (E₁.symm : X × (L × G) →L[ℝ] V × (K × A)) ∘L i₁
  let M : X × L →L[ℝ] X × L := (ContinuousLinearMap.inr ℝ X L) ∘L (n.lam₁ - n.lam₂) ∘L ContinuousLinearMap.fst ℝ X L
  have hM : ∀ x, M x = (0, n.lam₁ x.1 - n.lam₂ x.1) := fun x => rfl
  have hp₁ : ∀ w, p₁ w = (((E₁ w).1, n.lev₁ w), finPart w) := fun w => rfl
  have hp₂ : ∀ z, p₂ z = ((z.1, n.lev₂ (E₂.symm z)), finPart (E₂.symm z)) := fun z => rfl
  have hC : ∀ x, C x = finPart (E₂.symm (x.1, (x.2 + n.lam₁ x.1, 0))) - finPart (E₁.symm (x.1, (x.2 + n.lam₁ x.1, 0))) := fun x => rfl
  refine glue_eq_of_blocks (π := p₁ ∘L (R : W →L[ℝ] V × (K × A))) (π' := p₂) (g := n.g) (M := M) (A := C) (B := n.B) h h' ?_ ?_ n.small (fun x => ?_) (fun w => ?_) (fun w => ?_) r
  · -- surjectivity
    rintro ⟨⟨x, l⟩, c⟩
    obtain ⟨q, hq⟩ := n.surj (c - finPart (E₁.symm (x, (l + n.lam₁ x, 0))))
    refine ⟨R.symm (E₁.symm (x, (l + n.lam₁ x, q))), ?_⟩
    have e : ((x, (l + n.lam₁ x, q)) : X × (L × G)) = (x, (l + n.lam₁ x, 0)) + (0, (0, q)) := by simp
    change p₁ (R (R.symm _)) = _
    rw [R.apply_symm_apply, hp₁]
    have e1 := n.eq₁ (E₁.symm (x, (l + n.lam₁ x, q)))
    rw [E₁.apply_symm_apply] at e1 ⊢
    refine Prod.ext (Prod.ext rfl (add_right_cancel e1).symm) ?_
    change finPart (E₁.symm (x, (l + n.lam₁ x, q))) = c
    rw [e, map_add, map_add, hq, add_sub_cancel]
  · -- the kernel
    intro w hw
    change p₁ (R w) = 0 at hw
    rw [hp₁] at hw
    have e1 : (E₁ (R w)).1 = 0 := congrArg (fun z => z.1.1) hw
    have e2 : n.lev₁ (R w) = 0 := congrArg (fun z => z.1.2) hw
    have e3 : (E₁ (R w)).2.1 = 0 := by rw [n.eq₁, e1, e2, map_zero, add_zero]
    have e4 : E₁ (R w) = (0, (0, (E₁ (R w)).2.2)) := Prod.ext e1 (Prod.ext e3 rfl)
    have e6 : finPart (R w) = 0 := congrArg (fun z => z.2) hw
    have e5 := n.ker (E₁ (R w)).2.2 (by rw [← e4, E₁.symm_apply_apply]; exact e6)
    rw [← e4, E₁.symm_apply_apply] at e5
    change tailE X L Λ (E₁ (R w)) = E₂ (tailE V K D (R w))
    rw [← e5, E₂.apply_symm_apply, tailE_apply, e1, e3]
  · rw [hM, hM]
    simp
  · -- the first isomorphism
    change p₂ (tailE X L Λ (E₁ (R w))) = ((p₁ (R w)).1 + M (p₁ (R w)).1, (p₁ (R w)).2 + C (p₁ (R w)).1)
    rw [hp₁, hp₂]
    set u := R w
    set z : X × (L × G') := tailE X L Λ (E₁ u) with hz
    have z1 : z.1 = (E₁ u).1 := rfl
    have z2 : z.2.1 = n.lev₁ u + n.lam₁ (E₁ u).1 := n.eq₁ u
    have e1 := n.eq₂ (E₂.symm z)
    rw [E₂.apply_symm_apply, z1, z2] at e1
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change (E₁ u).1 = (E₁ u).1 + 0
      rw [add_zero]
    · change n.lev₂ (E₂.symm z) = n.lev₁ u + (n.lam₁ (E₁ u).1 - n.lam₂ (E₁ u).1)
      rw [← add_sub_assoc, e1, add_sub_cancel_right]
    · change finPart (E₂.symm z) = finPart u + C ((E₁ u).1, n.lev₁ u)
      have e2 : z = ((E₁ u).1, (n.lev₁ u + n.lam₁ (E₁ u).1, 0)) + (0, (0, Λ (E₁ u).2.2)) := by
        refine Prod.ext (add_zero _).symm (Prod.ext (z2.trans (add_zero _).symm) (zero_add _).symm)
      have e3 : u = E₁.symm ((E₁ u).1, (n.lev₁ u + n.lam₁ (E₁ u).1, 0)) + E₁.symm (0, (0, (E₁ u).2.2)) := by
        rw [← map_add, ← n.eq₁]
        refine (E₁.symm_apply_apply u).symm.trans (congrArg E₁.symm ?_)
        exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (zero_add _).symm)
      have e4 : finPart u = finPart (E₁.symm ((E₁ u).1, (n.lev₁ u + n.lam₁ (E₁ u).1, 0))) + finPart (E₁.symm (0, (0, (E₁ u).2.2))) := by rw [← map_add]; exact congrArg finPart e3
      rw [e2, map_add, map_add, n.keep, hC, e4]
      abel
  · -- the second isomorphism
    change p₂ (E₂ (tailE V K D (R w))) = (n.g (p₁ (R w)).1 + n.B (p₁ (R w)).2, (p₁ (R w)).2)
    rw [hp₁, hp₂, E₂.symm_apply_apply]
    exact Prod.ext (n.near (R w)) rfl

variable {F F' F'' A₀ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup F''] [NormedSpace ℝ F''] [CompleteSpace F'']
  [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [CompleteSpace A₀]

/-- `Near` depends only on the values of the isomorphisms. -/
theorem near_values {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {A A' : E ≃L[ℝ] G} {C C' : F ≃L[ℝ] H} {T : FredholmOp E F} {S : FredholmOp G H} (h : Near A C T S) (hA : ∀ w, A w = A' w) (hC : ∀ w, C w = C' w) : Near A' C' T S := by
  obtain rfl : A = A' := ContinuousLinearEquiv.ext (funext hA)
  obtain rfl : C = C' := ContinuousLinearEquiv.ext (funext hC)
  exact h

section Tail

variable {V' K' G₁ G₂ F₁ F₂ : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K'] [CompleteSpace K'] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [CompleteSpace G₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] {A : G₁ ≃L[ℝ] G₂} {C : F₁ ≃L[ℝ] F₂} {T : FredholmOp G₁ F₁} {S : FredholmOp G₂ F₂}

variable (V' K') in
theorem near_tail (h : Near A C T S) : Near (tailE V' K' A) (tailE PUnit.{1} PUnit.{1} C) (prodOp (zK V') (prodOp (zK K') T)) (prodOp (zK V') (prodOp (zK K') S)) := (near_id (zK V')).sum ((near_id (zK K')).sum h)

theorem sumRay_tail (h : Near A C T S) (ν : Or (zK V')) (τ : Or (zK K')) (θ : Or T) : sumRay ν (sumRay τ (Orientation.glue h θ)) = Orientation.glue (near_tail V' K' h) (sumRay ν (sumRay τ θ)) := by
  rw [sumRay_glue h, sumRay_glue]
  rfl

theorem sumRay_tail_inj {ν : Or (zK V')} {τ : Or (zK K')} {θ θ' : Or T} (h : sumRay ν (sumRay τ θ) = sumRay ν (sumRay τ θ')) : θ = θ' :=
  (exists_unique_sumRay_right τ (sumRay τ θ')).unique ((exists_unique_sumRay_right ν (sumRay ν (sumRay τ θ'))).unique h rfl) rfl

end Tail

/-- The two gluing maps of two floors which are near to each other. -/
theorem glue_glue_of_floors (n : FloorsNear E₁ E₂ Λ D) {R : A₀ ≃L[ℝ] A} {Γ₁ : F ≃L[ℝ] F'} {Γ : F' ≃L[ℝ] F''} {T : FredholmOp A₀ F} {T₂ : FredholmOp A' F''} {S₁ : FredholmOp G F'} {S₂ : FredholmOp G' F''}
    (h₁ : Near ((tailE V K R).trans E₁) (tailE PUnit.{1} PUnit.{1} Γ₁) (prodOp (zK V) (prodOp (zK K) T)) (prodOp (zK X) (prodOp (zK L) S₁)))
    (k₂ : Near (tailE V K (R.trans D)) (tailE PUnit.{1} PUnit.{1} (Γ₁.trans Γ)) (prodOp (zK V) (prodOp (zK K) T)) (prodOp (zK V) (prodOp (zK K) T₂)))
    (h₂ : Near E₂ (ContinuousLinearEquiv.refl ℝ _) (prodOp (zK V) (prodOp (zK K) T₂)) (prodOp (zK X) (prodOp (zK L) S₂)))
    (k₁ : Near (tailE X L Λ) (tailE PUnit.{1} PUnit.{1} Γ) (prodOp (zK X) (prodOp (zK L) S₁)) (prodOp (zK X) (prodOp (zK L) S₂))) (r : Or (prodOp (zK V) (prodOp (zK K) T))) :
    Orientation.glue k₁ (Orientation.glue h₁ r) = Orientation.glue h₂ (Orientation.glue k₂ r) := by
  have a₁ := h₁.trans k₁
  have a₂ := k₂.trans h₂
  have j₁ := near_values a₁ (A' := (tailE V K R).trans (E₁.trans (tailE X L Λ))) (C' := tailE PUnit.{1} PUnit.{1} (Γ₁.trans Γ)) (fun _ => rfl) fun _ => rfl
  have j₂ := near_values a₂ (A' := (tailE V K R).trans ((tailE V K D).trans E₂)) (C' := tailE PUnit.{1} PUnit.{1} (Γ₁.trans Γ)) (fun _ => rfl) fun _ => rfl
  rw [glue_glue h₁ k₁ a₁, glue_glue k₂ h₂ a₂, glue_congr a₁ j₁ (fun _ => rfl) (fun _ => rfl) r, glue_congr a₂ j₂ (fun _ => rfl) (fun _ => rfl) r]
  exact glue_eq_of_floors n (tailE V K R) j₁ j₂ r

/-- **The orientations on the kernels of the constraints and levels.** `T` is the model on the sections with the orientation `o`, `S₁` and `S₂` are the operators on the kernels of the two floors. If `ν ⊕ (τ ⊕ θ)` is the orientation given by `κ ⊕ (κ' ⊕ o)` and the first floor, and
`ν ⊕ (τ ⊕ θ')` the one given by `κ ⊕ (κ' ⊕ o₂)` and the second floor, `o₂` the image of `o`, then `θ` goes to `θ'`. -/
theorem glue_floor_eq (n : FloorsNear E₁ E₂ Λ D) (κ : Or (zK V)) (κ' : Or (zK K)) (ν : Or (zK X)) (τ : Or (zK L)) {R : A₀ ≃L[ℝ] A} {Γ₁ : F ≃L[ℝ] F'} {Γ : F' ≃L[ℝ] F''} {T : FredholmOp A₀ F} {T₂ : FredholmOp A' F''} {S₁ : FredholmOp G F'} {S₂ : FredholmOp G' F''}
    (h₁ : Near ((tailE V K R).trans E₁) (tailE PUnit.{1} PUnit.{1} Γ₁) (prodOp (zK V) (prodOp (zK K) T)) (prodOp (zK X) (prodOp (zK L) S₁)))
    (hm : Near (R.trans D) (Γ₁.trans Γ) T T₂)
    (h₂ : Near E₂ (ContinuousLinearEquiv.refl ℝ _) (prodOp (zK V) (prodOp (zK K) T₂)) (prodOp (zK X) (prodOp (zK L) S₂)))
    (hn : Near Λ Γ S₁ S₂) {o : Or T} {θ : Or S₁} {θ' : Or S₂} (e₁ : sumRay ν (sumRay τ θ) = Orientation.glue h₁ (sumRay κ (sumRay κ' o)))
    (e₂ : Orientation.glue h₂ (sumRay κ (sumRay κ' (Orientation.glue hm o))) = sumRay ν (sumRay τ θ')) : Orientation.glue hn θ = θ' := by
  refine sumRay_tail_inj (ν := ν) (τ := τ) ?_
  rw [sumRay_tail hn ν τ θ, e₁, glue_glue_of_floors n h₁ (near_tail V K hm) h₂ (near_tail X L hn), ← sumRay_tail hm κ κ' o]
  exact e₂

/-- **Division by the finite-dimensional parts**: a continuous orientation of `0 ⊕ (0 ⊕ S_p)` is `ν ⊕ (τ ⊕ θ_p)` with a continuous orientation `θ` of `S`. -/
theorem exists_isOrn_tail {B : Type*} [TopologicalSpace B] {S : B → FredholmOp G F} (hS : Continuous S) (ν : Or (zK X)) (τ : Or (zK L)) {o : ∀ p, Or (prodOp (zK X) (prodOp (zK L) (S p)))} (ho : IsOrn (fun p => prodOp (zK X) (prodOp (zK L) (S p))) o) :
    ∃ θ : ∀ p, Or (S p), IsOrn S θ ∧ ∀ p, sumRay ν (sumRay τ (θ p)) = o p := by
  choose θ₁ h₁ _ using fun p => exists_unique_sumRay_right ν (o p)
  choose θ h₂ _ using fun p => exists_unique_sumRay_right τ (θ₁ p)
  have e : ∀ p, sumRay ν (sumRay τ (θ p)) = o p := fun p => by rw [h₂, h₁]
  have cS : Continuous fun p => prodOp (zK L) (S p) := continuous_prodOp.comp (continuous_const.prodMk hS)
  refine ⟨θ, IsOrn.of_sum_left hS τ (IsOrn.of_sum_left cS ν ?_), e⟩
  rwa [show (fun p => sumRay ν (sumRay τ (θ p))) = o from funext e]

/-! ## 2. An example -/

/-- **A floor is near to itself**, if the variations and the constants are free on the kernel. -/
def FloorsNear.refl (E₁ : (V × (K × A)) ≃L[ℝ] (X × (L × G))) (lev : V × (K × A) →L[ℝ] L) (lam : X →L[ℝ] L) (h : ∀ w, (E₁ w).2.1 = lev w + lam (E₁ w).1) (hs : ∀ c : V × K, ∃ q : G, finPart (E₁.symm (0, (0, q))) = c) :
    FloorsNear E₁ E₁ (ContinuousLinearEquiv.refl ℝ G) (ContinuousLinearEquiv.refl ℝ A) where
  lev₁ := lev
  lev₂ := lev
  lam₁ := lam
  lam₂ := lam
  eq₁ := h
  eq₂ := h
  surj := hs
  keep _ := rfl
  ker _ _ := rfl
  g := ContinuousLinearMap.id ℝ _
  B := 0
  small := by rw [sub_self, norm_zero]; exact one_pos
  near _ := (add_zero _).symm

/-- One variation, one constant, sections `(x, l) ∈ ℝ × ℝ`; the constraint is `x`, the level `l`, and the second component is `l + x`. -/
def exFloor : (ℝ × (ℝ × (ℝ × ℝ))) ≃L[ℝ] (ℝ × (ℝ × (ℝ × ℝ))) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ))).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ))).prod finPart))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ))).prod
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × (ℝ × ℝ))).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ)) - ContinuousLinearMap.fst ℝ ℝ (ℝ × (ℝ × ℝ))))))
    (fun w => by simp) (fun w => by simp)

/-- The hypotheses of `FloorsNear` hold in an example with `V`, `K`, `X`, `L` of dimension `1` and `lam ≠ 0`. -/
def exFloorsNear : FloorsNear exFloor exFloor (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) :=
  FloorsNear.refl exFloor (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ))) (ContinuousLinearMap.id ℝ ℝ) (fun _ => rfl) fun c => ⟨c, rfl⟩

end SFT.Orientation
