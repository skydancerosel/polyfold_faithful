import SFT.Orientation.GlueLaws
import GWMemoir.General.OrientationContinuity

/-!
# The gluing of orientations along paths of isomorphisms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1: the glued orientation does not depend on the cut-off functions.

* **`tr_conj_path`**: if `A_t`, `Γ_t` is a path of isomorphisms starting at the identity and all `Γ_t T A_t⁻¹ - T` are compact, then the transport along compact perturbations to `Γ₁ T A₁⁻¹` is the conjugation by `A₁`, `Γ₁`.
* **`tr_unitOr`**: along a path of isomorphisms `S_t` with `S_t - S_0` compact the orientation `1 ⊗ 1*` is transported to `1 ⊗ 1*`.
* **`glue_eq_of_path`**: the gluing map of orientations is the same for the ends of a path `(A_t, Γ_t)`.
* **`glueOr_eq_of_path`**: the glued orientation is the same for two rotations of cut-off maps which are joined by a path of rotations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]

theorem conj_path_aux {T : FredholmOp E F} (o : LineOrientation (DetOn _ (cl_fredholm T))) (A : I → E ≃L[ℝ] E) (Γ : I → F ≃L[ℝ] F) (hA : Continuous fun t => (A t : E →L[ℝ] E)) (hΓ : Continuous fun t => (Γ t : F →L[ℝ] F))
    (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t v, (S t).1 (A t v) = Γ t (T.1 v)) (hc : ∀ t, Cpt T (S t)) (hA0 : ∀ v, A 0 v = v) (hΓ0 : ∀ v, Γ 0 v = v) :
    o.1 ⟨(S 1).1, hc 1⟩ = conjOr (A 1) (Γ 1) (h 1) (o.1 (Cl.base T)) :=
  GWMemoir.General.orientation_conj_path o (T := T.1) (fun t => (S t).1) (continuous_subtype_val.comp hS) hc A Γ hA hΓ h (Cpt.refl T) hA0 hΓ0

theorem tr_of_isOrn {T S : FredholmOp E F} {o : ∀ b : Cl T, Or (clIncl T b)} (ho : IsOrn (clIncl T) o) (h : Cpt T S) {r : Or T} (hr : o (Cl.base T) = r) : tr h r = o ⟨S.1, h⟩ := by
  subst hr
  exact tr_eq_ext (Cpt.refl T) h h ho

/-- **Conjugation along a path of isomorphisms** starting at the identity is the transport along compact perturbations. -/
theorem tr_conj_path {T : FredholmOp E F} (A : I → E ≃L[ℝ] E) (Γ : I → F ≃L[ℝ] F) (hA : Continuous fun t => (A t : E →L[ℝ] E)) (hΓ : Continuous fun t => (Γ t : F →L[ℝ] F))
    (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t v, (S t).1 (A t v) = Γ t (T.1 v)) (hc : ∀ t, Cpt T (S t)) (hA0 : ∀ v, A 0 v = v) (hΓ0 : ∀ v, Γ 0 v = v) (r : Or T) :
    tr (hc 1) r = conjOr (A 1) (Γ 1) (h 1) r := by
  refine (exists_lineOrientation_apply_eq (L := DetOn _ (cl_fredholm T)) (Cl.base T) r).elim fun o ho => ?_
  have h3 : o.1 (Cl.base T) = r := ho
  have h1 : IsOrn (clIncl T) o.1 := (isOrn_iff (clIncl T) o.1).1 o.2
  have h2 := conj_path_aux o A Γ hA hΓ S hS h hc hA0 hΓ0
  rw [h3] at h2
  exact (tr_of_isOrn h1 (hc 1) h3).trans h2

/-- **The orientation `1 ⊗ 1*` along a path of isomorphisms** which differ by compact operators. -/
theorem tr_unitOr (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t, IsIso (S t)) (hc : ∀ t, Cpt (S 0) (S t)) : tr (hc 1) (unitOr (h 0)) = unitOr (h 1) := by
  let e : ∀ t, E ≃L[ℝ] F := fun t => ContinuousLinearEquiv.ofBijective (S t).1 (LinearMap.ker_eq_bot.2 (h t).1) (LinearMap.range_eq_top.2 (h t).2)
  have he : ∀ t v, e t v = (S t).1 v := fun _ _ => rfl
  let Γ : I → F ≃L[ℝ] F := fun t => (e 0).symm.trans (e t)
  have hΓ : Continuous fun t => (Γ t : F →L[ℝ] F) := by
    have : (fun t => (Γ t : F →L[ℝ] F)) = fun t => (S t).1.comp ((e 0).symm : F →L[ℝ] E) := rfl
    rw [this]; exact (continuous_subtype_val.comp hS).clm_comp continuous_const
  have hs : ∀ t v, (S t).1 (ContinuousLinearEquiv.refl ℝ E v) = Γ t ((S 0).1 v) := fun t v => by
    change (S t).1 v = e t ((e 0).symm ((S 0).1 v)); rw [← he 0, (e 0).symm_apply_apply]; rfl
  rw [tr_conj_path (T := S 0) (fun _ => ContinuousLinearEquiv.refl ℝ E) Γ continuous_const hΓ S hS hs hc (fun _ => rfl) (fun v => (e 0).apply_symm_apply v)]
  exact conjOr_unitOr (h 0) (h 1) (hs 1)

variable {T : FredholmOp E F} {S : FredholmOp G H}

theorem near_refl {T S : FredholmOp E F} (h : Cpt T S) : Near (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) T S := h

theorem glue_refl_eq_tr {T S : FredholmOp E F} (h : Cpt T S) (r : Or T) : glue (near_refl h) r = tr h r := by
  have e : ∀ v, T.1 (ContinuousLinearEquiv.refl ℝ E v) = ContinuousLinearEquiv.refl ℝ F (T.1 v) := fun _ => rfl
  rw [glue_eq (near_refl h) e h, conjOr_refl]

theorem cpt_of_near {A₀ A₁ : E ≃L[ℝ] G} {Γ₀ Γ₁ : F ≃L[ℝ] H} {A' : E ≃L[ℝ] E} {Γ' : F ≃L[ℝ] F} (hA : ∀ v, A₁ v = A₀ (A' v)) (hΓ : ∀ v, Γ₁ v = Γ₀ (Γ' v)) (h0 : Near A₀ Γ₀ T S) (h1 : Near A₁ Γ₁ T S) {S' : FredholmOp E F}
    (hs : ∀ v, S'.1 (A' v) = Γ' (T.1 v)) : Cpt T S' := by
  have k : ∀ v, (conjOp A₁ Γ₁ T).1 (A₀ v) = Γ₀ (S'.1 v) := fun v => by
    have e := conjOp_spec A₁ Γ₁ T (A'.symm v)
    have e1 := hs (A'.symm v)
    rw [hA, hΓ, A'.apply_symm_apply] at e
    rw [A'.apply_symm_apply] at e1
    rw [e, e1]
  have inv : ∀ (R : FredholmOp E F) (R' : FredholmOp G H), (∀ v, R'.1 (A₀ v) = Γ₀ (R.1 v)) → ∀ v, R.1 (A₀.symm v) = Γ₀.symm (R'.1 v) := fun R R' e v => by
    have := e (A₀.symm v)
    rw [A₀.apply_symm_apply] at this
    rw [this, Γ₀.symm_apply_apply]
  exact Cpt.conj A₀.symm Γ₀.symm (inv _ _ (conjOp_spec A₀ Γ₀ T)) (inv _ _ k) (Cpt.trans h0 (Cpt.symm h1))

theorem glue_eq_of_tr {A₀ A₁ : E ≃L[ℝ] G} {Γ₀ Γ₁ : F ≃L[ℝ] H} {A' : E ≃L[ℝ] E} {Γ' : F ≃L[ℝ] F} (hA : ∀ v, A₁ v = A₀ (A' v)) (hΓ : ∀ v, Γ₁ v = Γ₀ (Γ' v)) (h0 : Near A₀ Γ₀ T S) (h1 : Near A₁ Γ₁ T S) {S' : FredholmOp E F}
    (hs : ∀ v, S'.1 (A' v) = Γ' (T.1 v)) (hc : Cpt T S') (r : Or T) (e : tr hc r = conjOr A' Γ' hs r) : glue h0 r = glue h1 r := by
  have n1 : Near A₀ Γ₀ S' S := (near_refl hc.symm).trans h0
  have n2 : Near (A'.trans A₀) (Γ'.trans Γ₀) T S := (near_of_eq hs).trans n1
  have n3 : Near ((ContinuousLinearEquiv.refl ℝ E).trans A₀) ((ContinuousLinearEquiv.refl ℝ F).trans Γ₀) T S := (near_refl hc).trans n1
  have e1 := glue_glue (near_of_eq hs) n1 n2 r
  have e2 := glue_glue (near_refl hc) n1 n3 r
  rw [glue_refl_eq_tr hc, e, ← glue_eq_conjOr (near_of_eq hs) hs r, e1] at e2
  exact (glue_congr h0 n3 (fun _ => rfl) (fun _ => rfl) r).trans (e2.symm.trans (glue_congr n2 h1 (fun v => (hA v).symm) (fun v => (hΓ v).symm) r))

/-- **The gluing map of orientations is the same for the two ends of a path of isomorphisms.** -/
theorem glue_eq_of_path (A : I → E ≃L[ℝ] G) (Γ : I → F ≃L[ℝ] H) (hA : Continuous fun t => (A t : E →L[ℝ] G)) (hΓ : Continuous fun t => (Γ t : F →L[ℝ] H)) (hA' : Continuous fun t => ((A t).symm : G →L[ℝ] E))
    (h : ∀ t, Near (A t) (Γ t) T S) (r : Or T) : glue (h 0) r = glue (h 1) r := by
  have cA : Continuous fun t => ((A t).trans (A 0).symm : E →L[ℝ] E) := (continuous_const (y := ((A 0).symm : G →L[ℝ] E))).clm_comp hA
  have cA' : Continuous fun t => (((A t).trans (A 0).symm).symm : E →L[ℝ] E) := hA'.clm_comp (continuous_const (y := (A 0 : E →L[ℝ] G)))
  have cΓ : Continuous fun t => ((Γ t).trans (Γ 0).symm : F →L[ℝ] F) := (continuous_const (y := ((Γ 0).symm : H →L[ℝ] F))).clm_comp hΓ
  have cS : Continuous fun t => conjOp ((A t).trans (A 0).symm) ((Γ t).trans (Γ 0).symm) T := (cΓ.clm_comp (continuous_const.clm_comp cA')).subtype_mk _
  have a : ∀ t v, A t v = A 0 ((A t).trans (A 0).symm v) := fun t v => ((A 0).apply_symm_apply _).symm
  have g : ∀ t v, Γ t v = Γ 0 ((Γ t).trans (Γ 0).symm v) := fun t v => ((Γ 0).apply_symm_apply _).symm
  have hs := fun t => conjOp_spec ((A t).trans (A 0).symm) ((Γ t).trans (Γ 0).symm) T
  have hc := fun t => cpt_of_near (a t) (g t) (h 0) (h t) (hs t)
  exact glue_eq_of_tr (a 1) (g 1) (h 0) (h 1) (hs 1) (hc 1) r
    (tr_conj_path _ _ cA cΓ _ cS hs hc (fun v => (A 0).symm_apply_apply v) (fun v => (Γ 0).symm_apply_apply v) r)

variable {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]

/-- **A path of rotations of cut-off maps**: the eight maps are continuous in the norm. -/
structure SplicePath (R : I → Splice X₁ X₂ X₃ X₀) : Prop where
  c₁₃ : Continuous fun t => (R t).c₁₃
  s₂₃ : Continuous fun t => (R t).s₂₃
  s₁₀ : Continuous fun t => (R t).s₁₀
  c₂₀ : Continuous fun t => (R t).c₂₀
  c₃₁ : Continuous fun t => (R t).c₃₁
  s₀₁ : Continuous fun t => (R t).s₀₁
  s₃₂ : Continuous fun t => (R t).s₃₂
  c₀₂ : Continuous fun t => (R t).c₀₂

theorem SplicePath.equiv {R : I → Splice X₁ X₂ X₃ X₀} (h : SplicePath R) : Continuous fun t => ((R t).equiv : X₁ × X₂ →L[ℝ] X₃ × X₀) := by
  have : (fun t => ((R t).equiv : X₁ × X₂ →L[ℝ] X₃ × X₀)) = fun t => (ContinuousLinearMap.inl ℝ X₃ X₀).comp ((R t).c₁₃.comp (.fst ℝ X₁ X₂) - (R t).s₂₃.comp (.snd ℝ X₁ X₂)) +
      (ContinuousLinearMap.inr ℝ X₃ X₀).comp ((R t).s₁₀.comp (.fst ℝ X₁ X₂) + (R t).c₂₀.comp (.snd ℝ X₁ X₂)) := funext fun t => ContinuousLinearMap.ext fun v => Prod.ext (add_zero _).symm (zero_add _).symm
  rw [this]
  exact (continuous_const.clm_comp ((h.c₁₃.clm_comp continuous_const).sub (h.s₂₃.clm_comp continuous_const))).add
    (continuous_const.clm_comp ((h.s₁₀.clm_comp continuous_const).add (h.c₂₀.clm_comp continuous_const)))

theorem SplicePath.equiv_symm {R : I → Splice X₁ X₂ X₃ X₀} (h : SplicePath R) : Continuous fun t => ((R t).equiv.symm : X₃ × X₀ →L[ℝ] X₁ × X₂) := by
  have : (fun t => ((R t).equiv.symm : X₃ × X₀ →L[ℝ] X₁ × X₂)) = fun t => (ContinuousLinearMap.inl ℝ X₁ X₂).comp ((R t).c₃₁.comp (.fst ℝ X₃ X₀) + (R t).s₀₁.comp (.snd ℝ X₃ X₀)) +
      (ContinuousLinearMap.inr ℝ X₁ X₂).comp ((R t).c₀₂.comp (.snd ℝ X₃ X₀) - (R t).s₃₂.comp (.fst ℝ X₃ X₀)) := funext fun t => ContinuousLinearMap.ext fun v => by
    refine (R t).equiv.injective (((R t).equiv.apply_symm_apply v).trans ?_)
    have e1 := (R t).one₃ v.1
    have e2 := (R t).one₀ v.2
    have e3 := (R t).comm₀₃ v.2
    have e4 := (R t).comm₃₀ v.1
    refine Prod.ext ?_ ?_
    · change v.1 = (R t).c₁₃ ((R t).c₃₁ v.1 + (R t).s₀₁ v.2 + 0) - (R t).s₂₃ (0 + ((R t).c₀₂ v.2 - (R t).s₃₂ v.1))
      rw [add_zero, zero_add, map_add, map_sub, e3]; nth_rewrite 1 [← e1]; abel
    · change v.2 = (R t).s₁₀ ((R t).c₃₁ v.1 + (R t).s₀₁ v.2 + 0) + (R t).c₂₀ (0 + ((R t).c₀₂ v.2 - (R t).s₃₂ v.1))
      rw [add_zero, zero_add, map_add, map_sub, e4]; nth_rewrite 1 [← e2]; abel
  rw [this]
  exact (continuous_const.clm_comp ((h.c₃₁.clm_comp continuous_const).add (h.s₀₁.clm_comp continuous_const))).add
    (continuous_const.clm_comp ((h.c₀₂.clm_comp continuous_const).sub (h.s₃₂.clm_comp continuous_const)))

/-- **The glued orientation does not depend on the cut-off maps**, along a path of rotations. -/
theorem glueOr_eq_of_path {R : I → Splice X₁ X₂ X₃ X₀} {R' : I → Splice Y₁ Y₂ Y₃ Y₀} (hR : SplicePath R) (hR' : SplicePath R') {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀}
    (h : ∀ t, SpliceCpt (R t) (R' t) T₁ T₂ T₃ T₀) (h₀ : IsIso T₀) (r : Or T₁) (r' : Or T₂) : glueOr (h 0) h₀ r r' = glueOr (h 1) h₀ r r' := by
  refine glueOr_eq_of (h 0) h₀ ((sumRay_glueOr (h 1) h₀ r r').trans ?_)
  exact congrArg (sgn (par T₂)) (glue_eq_of_path (fun t => (R t).equiv) (fun t => (R' t).equiv) hR.equiv hR'.equiv hR.equiv_symm (fun t => (h t).near) (sumRay r r')).symm

end SFT.Orientation
