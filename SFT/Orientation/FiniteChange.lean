import SFT.Orientation.GlueRotation

/-!
# Gluing maps which agree on a subspace of finite codimension

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4 (orientations of linear Fredholm operators and compact perturbations); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* **`glue_eq_of_quotient`**: two isomorphisms `α`, `β` of the domains agree on the kernel of a surjection `π : E → Z` onto a space of finite dimension, and `α⁻¹ β` acts on `Z` by an isomorphism which is joined to the identity. Then they define the same gluing map of orientations.
* **`glue_eq_of_blocks`**: the same if `α`, `β` have the block forms `(x + M x, y + A x)`, `M² = 0`, and `(g x + B y, y)` on the quotients, `‖g - 1‖ < 1`. This is the situation for two descriptions of the kernel of constraints: `x` are the values of the constraints and the levels, `y` the variations and the constants.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F G H Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The map `1 + ς (u - 1) π + r C π`, for `π ς = 1` and `π C = 0`. -/
def quotMap (π : E →L[ℝ] Z) (ς C : Z →L[ℝ] E) (u : Z →L[ℝ] Z) (r : ℝ) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + (ς ∘L (u - ContinuousLinearMap.id ℝ Z) + r • C) ∘L π

lemma quotMap_apply (π : E →L[ℝ] Z) (ς C : Z →L[ℝ] E) (u : Z →L[ℝ] Z) (r : ℝ) (w : E) : quotMap π ς C u r w = w + (ς (u (π w) - π w) + r • C (π w)) := rfl

lemma π_quotMap {π : E →L[ℝ] Z} {ς C : Z →L[ℝ] E} (hς : ∀ z, π (ς z) = z) (hC : ∀ z, π (C z) = 0) (u : Z →L[ℝ] Z) (r : ℝ) (w : E) : π (quotMap π ς C u r w) = u (π w) := by
  rw [quotMap_apply, map_add, map_add, hς, map_smul, hC, smul_zero, add_zero, add_sub_cancel]

/-- It is an isomorphism if `u` is one. -/
def quotEquiv {π : E →L[ℝ] Z} {ς C : Z →L[ℝ] E} (hς : ∀ z, π (ς z) = z) (hC : ∀ z, π (C z) = 0) (u : Z ≃L[ℝ] Z) (r : ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (quotMap π ς C u r) (quotMap π ς (C ∘L (u.symm : Z →L[ℝ] Z)) u.symm (-r))
    (fun w => by
      rw [quotMap_apply π ς (C ∘L (u.symm : Z →L[ℝ] Z)), π_quotMap hς hC, quotMap_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, map_sub, neg_smul]
      abel)
    (fun w => by
      rw [quotMap_apply π ς C, π_quotMap (C := C ∘L (u.symm : Z →L[ℝ] Z)) hς (fun z => hC _), quotMap_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, map_sub, neg_smul]
      abel)

variable {T : FredholmOp E F} {S : FredholmOp G H} {α β : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H}

/-- **Two gluing maps which agree on a subspace of finite codimension.** `α = β` on `ker π`, so `α⁻¹ β` induces a map `U₁` of the quotient `Z = E / ker π`.

The hypothesis is a path `U : [0, 1] → GL(Z)` from the identity to `U₁`, with `U` and `U⁻¹` continuous in the norm. This is where the orientation of the quotient enters: `Z` has finite dimension, and such a path exists if and only if `det U₁ > 0`, that is, if `α⁻¹ β` preserves the orientation of `Z`. If it reverses the
orientation of `Z`, the statement does not hold: the two gluing maps differ by the sign. No orientation of `Z` has to be chosen, and the orientation of `ker π` does not enter, since `α⁻¹ β` is the identity there. -/
theorem glue_eq_of_quotient (hα : Near α Γ T S) (hβ : Near β Γ T S) (π : E →L[ℝ] Z) {ς : Z →L[ℝ] E} (hς : ∀ z, π (ς z) = z) (h0 : ∀ w, π w = 0 → α w = β w) (U : I → Z ≃L[ℝ] Z) (hU : Continuous fun t => (U t : Z →L[ℝ] Z))
    (hU' : Continuous fun t => ((U t).symm : Z →L[ℝ] Z)) (h1 : ∀ z, U 0 z = z) (h2 : ∀ w, π (α.symm (β w)) = U 1 (π w)) (r : Or T) : glue hα r = glue hβ r := by
  have : ProperSpace Z := FiniteDimensional.proper_real Z
  have : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let C : Z →L[ℝ] E := (α.symm : G →L[ℝ] E) ∘L (β : E →L[ℝ] G) ∘L ς - ς ∘L (U 1 : Z →L[ℝ] Z)
  have hC : ∀ z, π (C z) = 0 := fun z => by
    change π (α.symm (β (ς z)) - ς (U 1 z)) = 0
    rw [map_sub, h2, hς, hς, sub_self]
  let Ω : I → E ≃L[ℝ] E := fun t => quotEquiv hς hC (U t) t
  have cΩ : Continuous fun t => (Ω t : E →L[ℝ] E) :=
    continuous_const.add (((continuous_const.clm_comp (hU.sub continuous_const)).add (continuous_subtype_val.smul continuous_const)).clm_comp continuous_const)
  have cΩ' : Continuous fun t => ((Ω t).symm : E →L[ℝ] E) :=
    continuous_const.add (((continuous_const.clm_comp (hU'.sub continuous_const)).add (continuous_subtype_val.neg.smul (continuous_const.clm_comp hU'))).clm_comp continuous_const)
  have n1 : ∀ t, Near (Ω t) (ContinuousLinearEquiv.refl ℝ F) T T := fun t => near_of_isCompact (by
    have e : T.1 ∘L (Ω t : E →L[ℝ] E) - (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) ∘L T.1 = (T.1 ∘L (ς ∘L ((U t : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z) + (t : ℝ) • C)) ∘L π := ContinuousLinearMap.ext fun w => by
      change T.1 (w + (ς (U t (π w) - π w) + (t : ℝ) • C (π w))) - T.1 w = T.1 (ς (U t (π w) - π w) + (t : ℝ) • C (π w))
      rw [map_add, add_sub_cancel_left]
    have k : ∀ M : Z →L[ℝ] F, IsCompactOperator M := fun M => (isCompactOperator_id_iff_locallyCompactSpace.2 inferInstance).clm_comp M
    rw [e]
    exact (k (T.1 ∘L (ς ∘L ((U t : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z) + (t : ℝ) • C))).comp_clm π)
  have n2 : ∀ t, Near ((Ω t).trans α) ((ContinuousLinearEquiv.refl ℝ F).trans Γ) T S := fun t => (n1 t).trans hα
  have k := glue_eq_of_path (fun t => (Ω t).trans α) (fun _ => (ContinuousLinearEquiv.refl ℝ F).trans Γ) ((continuous_const (y := (α : E →L[ℝ] G))).clm_comp cΩ) continuous_const (cΩ'.clm_comp (continuous_const (y := (α.symm : G →L[ℝ] E)))) n2 r
  refine (glue_congr hα (n2 0) (fun w => ?_) (fun _ => rfl) r).trans (k.trans (glue_congr (n2 1) hβ (fun w => ?_) (fun _ => rfl) r))
  · change α w = α (w + (ς (U 0 (π w) - π w) + ((0 : I) : ℝ) • C (π w)))
    rw [h1, sub_self, map_zero, Set.Icc.coe_zero, zero_smul, add_zero, add_zero]
  · change α (w + (ς (U 1 (π w) - π w) + ((1 : I) : ℝ) • C (π w))) = β w
    have e1 : β (w - ς (π w)) = α (w - ς (π w)) := (h0 _ (by rw [map_sub, hς, sub_self])).symm
    have e2 : β w = α (w - ς (π w)) + β (ς (π w)) := by rw [← e1, ← map_add, sub_add_cancel]
    have e3 : C (π w) = α.symm (β (ς (π w))) - ς (U 1 (π w)) := rfl
    rw [e2, Set.Icc.coe_one, one_smul, e3, ← α.apply_symm_apply (β (ς (π w))), ← map_add, α.symm_apply_apply, map_sub]
    exact congrArg α (by abel)

/-! ## Block forms on the quotient -/

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- `(x, y) ↦ x + s ((g - 1) x + B y)`. -/
def blockVal (g : X →L[ℝ] X) (B : Y →L[ℝ] X) (s : ℝ) : X × Y →L[ℝ] X := .fst ℝ X Y + s • ((g - .id ℝ X) ∘L .fst ℝ X Y + B ∘L .snd ℝ X Y)

lemma blockVal_apply (g : X →L[ℝ] X) (B : Y →L[ℝ] X) (s : ℝ) (z : X × Y) : blockVal g B s z = z.1 + s • (g z.1 - z.1 + B z.2) := rfl

/-- `(x, y) ↦ (a, y - s A a)`, `a = c - s M c`, `c = x + s ((g - 1) x + B y)`. For `M² = 0` it is the solution of `(a + s M a, b + s A a) = (c, y)`. -/
def blockMap (g M : X →L[ℝ] X) (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) (s : ℝ) : X × Y →L[ℝ] X × Y :=
  (blockVal g B s - s • (M ∘L blockVal g B s)).prod (.snd ℝ X Y - s • (A ∘L (blockVal g B s - s • (M ∘L blockVal g B s))))

lemma blockMap_apply (g M : X →L[ℝ] X) (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) (s : ℝ) (z : X × Y) :
    blockMap g M A B s z = (blockVal g B s z - s • M (blockVal g B s z), z.2 - s • A (blockVal g B s z - s • M (blockVal g B s z))) := rfl

lemma blockMap_injective {g : X →L[ℝ] X} (hg : ‖g - ContinuousLinearMap.id ℝ X‖ < 1) {M : X →L[ℝ] X} (hM : ∀ x, M (M x) = 0) (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) {s : ℝ} (hs : s ∈ I) : Function.Injective (blockMap g M A B s) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  rw [blockMap_apply] at hz
  have h1 : blockVal g B s z - s • M (blockVal g B s z) = 0 := congrArg Prod.fst hz
  have h2 : z.2 = 0 := by
    have := congrArg Prod.snd hz
    rwa [h1, map_zero, smul_zero, sub_zero] at this
  have h5 : M (blockVal g B s z) = 0 := by
    have := congrArg M h1
    rwa [map_sub, map_smul, hM, smul_zero, sub_zero, map_zero] at this
  rw [h5, smul_zero, sub_zero, blockVal_apply, h2, map_zero, add_zero] at h1
  have h3 : ‖z.1‖ ≤ ‖g - ContinuousLinearMap.id ℝ X‖ * ‖z.1‖ := by
    have e : z.1 = -(s • (g z.1 - z.1)) := eq_neg_of_add_eq_zero_left h1
    calc ‖z.1‖ = ‖s • (g z.1 - z.1)‖ := by rw [← norm_neg (s • (g z.1 - z.1)), ← e]
      _ ≤ 1 * ‖g z.1 - z.1‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact (g - ContinuousLinearMap.id ℝ X).le_opNorm z.1
  have h4 : z.1 = 0 := by
    by_contra h
    have := norm_pos_iff.2 h
    nlinarith
  exact Prod.ext h4 h2

lemma continuous_blockMap (g M : X →L[ℝ] X) (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) : Continuous (blockMap g M A B) := by
  have c₀ : Continuous fun s : ℝ => blockVal g B s := continuous_const.add (continuous_id.smul continuous_const)
  have c₁ : Continuous fun s : ℝ => blockVal g B s - s • (M ∘L blockVal g B s) := c₀.sub (continuous_id.smul (continuous_const.clm_comp c₀))
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (c₁.prodMk (continuous_const.sub (continuous_id.smul (continuous_const.clm_comp c₁))))

/-- **Two gluing maps with block forms on the quotient.** `α` and `β` agree on `ker π`; with the projections `π`, `π'` onto `X × Y` the map `α` is `(x, y) ↦ (x + M x, y + A x)`, `M² = 0`, and `β` is `(x, y) ↦ (g x + B y, y)`, where `g` is near the identity. -/
theorem glue_eq_of_blocks (hα : Near α Γ T S) (hβ : Near β Γ T S) (π : E →L[ℝ] X × Y) (hπ : Function.Surjective π) (π' : G →L[ℝ] X × Y) (h0 : ∀ w, π w = 0 → α w = β w)
    {g M : X →L[ℝ] X} (hg : ‖g - ContinuousLinearMap.id ℝ X‖ < 1) (hM : ∀ x, M (M x) = 0) (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) (h1 : ∀ w, π' (α w) = ((π w).1 + M (π w).1, (π w).2 + A (π w).1)) (h2 : ∀ w, π' (β w) = (g (π w).1 + B (π w).2, (π w).2))
    (r : Or T) : glue hα r = glue hβ r := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  obtain ⟨ς, hς⟩ := (π : E →ₗ[ℝ] X × Y).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  let U : I → (X × Y) ≃L[ℝ] (X × Y) := fun s => (LinearEquiv.ofInjectiveEndo (blockMap g M A B s : X × Y →ₗ[ℝ] X × Y) (blockMap_injective hg hM A B s.2)).toContinuousLinearEquiv
  have hU : ∀ s z, U s z = blockMap g M A B s z := fun s z => rfl
  have cU : Continuous fun s => (U s : X × Y →L[ℝ] X × Y) := by
    have e : (fun s => (U s : X × Y →L[ℝ] X × Y)) = fun s : I => blockMap g M A B s := funext fun s => ContinuousLinearMap.ext fun z => hU s z
    rw [e]
    exact (continuous_blockMap g M A B).comp continuous_subtype_val
  refine glue_eq_of_quotient hα hβ π (ς := LinearMap.toContinuousLinearMap ς) (fun z => LinearMap.congr_fun hς z) h0 U cU (continuous_symm_norm cU) (fun z => ?_) (fun w => ?_) r
  · rw [hU, blockMap_apply, blockVal_apply]
    simp
  · have e1 := h1 (α.symm (β w))
    rw [α.apply_symm_apply, h2] at e1
    set z := π (α.symm (β w))
    have e2 : z.1 + M z.1 = g (π w).1 + B (π w).2 := (congrArg Prod.fst e1).symm
    have e3 : z.2 + A z.1 = (π w).2 := (congrArg Prod.snd e1).symm
    have e4 : blockVal g B ((1 : I) : ℝ) (π w) = z.1 + M z.1 := by rw [e2, blockVal_apply, Set.Icc.coe_one, one_smul]; abel
    have e5 : M (z.1 + M z.1) = M z.1 := by rw [map_add, hM, add_zero]
    rw [hU, blockMap_apply, e4, e5, Set.Icc.coe_one, one_smul, one_smul, add_sub_cancel_right, ← e3, add_sub_cancel_right]

end SFT.Orientation
