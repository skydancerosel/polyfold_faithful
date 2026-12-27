import SFT.Orientation.MatchRead
import SFT.Orientation.StrongConj
import SFT.Orientation.DisjointExample

/-!
# The levels of two floors as conditions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The levels `t₂`, `t₁` of the two floors and the constraints are conditions on the sections without variations. On the glued surface there are the level `ℓ₁` of the lower floor and the level `ℓ₂ = ℓ₁ + lev` of the upper floor. A section with the levels `(t₂, t₁)` is glued to a section with the levels `levB (t₂, t₁)`, and `det levB = lev v > 0`, `v` the glued shift of the upper floor.

* **`levB`**, `det_levB`; **`IsGluing.levels`**: the levels of the glued sections.
* **`exists_levelU`**: the conditions `(π, (levels, constraints))` on the glued surface, up to a map with positive determinant.
* **`PathNear.exists_read_of_restrict'`**: `PathNear.exists_read_of_restrict` when the values of the two operators are identified by an isomorphism `θ`.
* `Disjoint.exists_read`: the example of two floors without a common puncture, with the two levels as conditions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## 1. The levels -/

/-- **The levels of the glued section**: `(t₂, t₁) ↦ (ℓ₁ + (t₂ - t₁) l, ℓ₁)`, `ℓ₁ = t₁ + (t₂ - t₁) x`, where `l > 0` is the difference of the levels and `x` the lower level of the glued shift of the upper floor. -/
def levB (l x : ℝ) (hl : 0 < l) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun t => (t.2 + (t.1 - t.2) * x + (t.1 - t.2) * l, t.2 + (t.1 - t.2) * x)
    invFun := fun s => (s.2 - (s.1 - s.2) / l * x + (s.1 - s.2) / l, s.2 - (s.1 - s.2) / l * x)
    map_add' := fun _ _ => Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp only [Prod.fst_add, Prod.snd_add]; ring)
    map_smul' := fun _ _ => Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
    left_inv := fun t => Prod.ext (by simp only [add_sub_cancel_left]; rw [mul_div_cancel_right₀ _ hl.ne']; ring) (by simp only [add_sub_cancel_left]; rw [mul_div_cancel_right₀ _ hl.ne']; ring)
    right_inv := fun s => Prod.ext (by simp only [add_sub_cancel_left]; rw [div_mul_cancel₀ _ hl.ne']; ring) (by simp only [add_sub_cancel_left]; ring) }

theorem levB_apply (l x : ℝ) (hl : 0 < l) (t : ℝ × ℝ) : levB l x hl t = (t.2 + (t.1 - t.2) * x + (t.1 - t.2) * l, t.2 + (t.1 - t.2) * x) := rfl

/-- **`det levB = l`.** -/
theorem det_levB (l x : ℝ) (hl : 0 < l) : LinearMap.det (levB l x hl : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = l := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Basis.finTwoProd_zero, Basis.finTwoProd_one, Basis.coe_finTwoProd_repr]
  change ((0 : ℝ) + (1 - 0) * x + (1 - 0) * l) * (1 + (0 - 1) * x) - (1 + (0 - 1) * x + (0 - 1) * l) * (0 + (1 - 0) * x) = l
  ring

section Levels

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {E F G H G₀ H₀ V' N' X' X L R R' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {T : FredholmOp E F} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {B' : V' →L[ℝ] H} {D : FredholmOp X H} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v : X × G₀}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L} {M : PathNear A Γ T (prodOp Df Φ)} {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)}

/-- **The levels of the glued elements**: for `z = t₁ · (common shift) + (t₂ - t₁) · v + glue (y₂, y₁)` the levels `(ℓ₁ + lev, ℓ₁)` are `levB (t₂, t₁)`, with the determinant `lev v > 0`. -/
theorem IsGluing.levels (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) (t₂ t₁ : ℝ) (y : L₂ × L₁) :
    ((d.toE ((d.shift t₁, 0) + (t₂ - t₁) • v + sliceGlue d s A a y).1).1 + lev ((d.shift t₁, 0) + (t₂ - t₁) • v + sliceGlue d s A a y).1, (d.toE ((d.shift t₁, 0) + (t₂ - t₁) • v + sliceGlue d s A a y).1).1) = levB (lev v.1) (d.toE v.1).1 h.lev_upper (t₂, t₁) := by
  have h1 : ((d.shift t₁, 0) + (t₂ - t₁) • v + sliceGlue d s A a y).1 = d.shift t₁ + (t₂ - t₁) • v.1 + (sliceGlue d s A a y).1 := rfl
  have h2 : (d.toE (sliceGlue d s A a y).1).1 = 0 := congrArg Prod.fst (d.toE_incl _)
  have h3 : lev (d.shift t₁) = 0 := by
    have : d.shift t₁ = t₁ • d.shift 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, h.lev_shift, smul_zero]
  have h4 : (d.toE (d.shift t₁ + (t₂ - t₁) • v.1 + (sliceGlue d s A a y).1)).1 = t₁ + (t₂ - t₁) * (d.toE v.1).1 := by
    rw [map_add, map_add, map_smul, d.toE_shift, Prod.fst_add, Prod.fst_add, h2, add_zero]; rfl
  have h5 : lev (d.shift t₁ + (t₂ - t₁) • v.1 + (sliceGlue d s A a y).1) = (t₂ - t₁) * lev v.1 := by
    rw [map_add, map_add, map_smul, h3, h.lev_slice, zero_add, add_zero, smul_eq_mul]
  rw [h1, h4, h5]; rfl

end Levels

/-! ## 2. The conditions on the glued surface -/

section Conditions

variable {E' G K W M H H₀ : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W] [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] [CompleteSpace M] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]

/-- **The conditions on the glued surface.** `W` are the levels, `M` the constraints. The conditions `π'` correspond to `π` on `G`, to `B` on the levels of the sections which satisfy the constraints, and the constraints correspond exactly. Then `π'` is `(π, (levels, constraints))` up to a map with positive determinant, if `det B > 0`. -/
theorem exists_levelU {e' : E' ≃L[ℝ] (G × (W × M))} {A : E' ≃L[ℝ] (H × H₀)} (π : G →L[ℝ] K) (π' : H →L[ℝ] (K × (W × M))) {B : W ≃L[ℝ] W} (hB : 0 < LinearMap.det (B : W →ₗ[ℝ] W)) (h₁ : ∀ x, (π' (A (e'.symm (x, 0))).1).1 = π x)
    (h₂ : ∀ v, (e' v).2.2 = 0 → (π' (A v).1).2.1 = B (e' v).2.1) (h₃ : ∀ v, (π' (A v).1).2.2 = (e' v).2.2) :
    ∃ U : (K × (W × M)) ≃L[ℝ] (K × (W × M)), 0 < LinearMap.det (U : (K × (W × M)) →ₗ[ℝ] (K × (W × M))) ∧ ∀ v, π' (A v).1 = U (π (e' v).1, (e' v).2) := by
  -- the levels
  let j : E' →L[ℝ] W := ContinuousLinearMap.fst ℝ W M ∘L ContinuousLinearMap.snd ℝ K (W × M) ∘L π' ∘L ContinuousLinearMap.fst ℝ H H₀ ∘L (A : E' →L[ℝ] (H × H₀))
  have hj : ∀ v, j v = (π' (A v).1).2.1 := fun _ => rfl
  let b : M →L[ℝ] W := (B.symm : W →L[ℝ] W) ∘L j ∘L (e'.symm : (G × (W × M)) →L[ℝ] E') ∘L ContinuousLinearMap.inr ℝ G (W × M) ∘L ContinuousLinearMap.inr ℝ W M
  let B' : (W × M) ≃L[ℝ] (W × M) := (triK (ContinuousLinearEquiv.refl ℝ M) b).trans (B.prodCongr (ContinuousLinearEquiv.refl ℝ M))
  have hB' : 0 < LinearMap.det (B' : (W × M) →ₗ[ℝ] (W × M)) := by
    have e1 : (B' : (W × M) →ₗ[ℝ] (W × M)) = (LinearMap.prodMap (B : W →ₗ[ℝ] W) LinearMap.id) ∘ₗ (triK (ContinuousLinearEquiv.refl ℝ M) b : (W × M) →ₗ[ℝ] (W × M)) := LinearMap.ext fun _ => rfl
    rw [e1, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    exact mul_pos hB (det_shear_pos b)
  have h4 : ∀ v, (π' (A v).1).2 = B' (e' v).2 := fun v => Prod.ext (by
    have hv : v = e'.symm ((e' v).1, ((e' v).2.1, 0)) + e'.symm (0, (0, (e' v).2.2)) := by
      rw [← map_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, zero_add]; exact (e'.symm_apply_apply v).symm
    have h5 := h₂ (e'.symm ((e' v).1, ((e' v).2.1, 0))) (by rw [e'.apply_symm_apply])
    rw [← hj, e'.apply_symm_apply] at h5
    have h6 : j v = j (e'.symm ((e' v).1, ((e' v).2.1, 0))) + j (e'.symm (0, (0, (e' v).2.2))) := (congrArg j hv).trans (map_add j _ _)
    change j v = B ((e' v).2.1 + B.symm (j (e'.symm (0, (0, (e' v).2.2)))))
    rw [map_add, B.apply_symm_apply, h6, h5]) (h₃ v)
  obtain ⟨b₁, hb⟩ := exists_triK π π' B' h₁ h4
  exact ⟨triK B' b₁, det_triK_pos hB' b₁, hb⟩

end Conditions

/-! ## 3. Values which are identified by an isomorphism -/

section Main

variable {E E' F F' G C K N N' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [CompleteSpace N']
  {H H₀ L L₀ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [CompleteSpace L₀]
  {e : E ≃L[ℝ] (G × N)} {e' : E' ≃L[ℝ] (G × N')} {T : FredholmOp E F} {T' : FredholmOp E' F'} (θ : F ≃L[ℝ] F')

/-- The columns `θ c`. -/
def Stab.mapF (𝒮 : Stab G F C K) : Stab G F' C K := ⟨(θ : F →L[ℝ] F') ∘L 𝒮.c, 𝒮.π⟩

set_option maxHeartbeats 1600000 in
/-- **`PathNear.exists_read_of_restrict` with an identification `θ` of the values.** `T'` is `θ T` on `G`; `o` is read by `(θ c, (π, pr_{N'}))`. -/
theorem PathNear.exists_read_of_restrict' (hT : ∀ x, T'.1 (e'.symm (x, 0)) = θ (T.1 (e.symm (x, 0)))) (P : C(I, FredholmOp E F)) (k : Cpt T (P 0)) {𝒮 : Stab G F C K} (h : (𝒮.extK e).Good T) (h₁ : (𝒮.extK e).Good (P 1)) (hP : ∀ o, alongOr P (tr k o) = Stab.move h h₁ o)
    {A : E' ≃L[ℝ] (H × H₀)} {Γ : F' ≃L[ℝ] (L × L₀)} {S : FredholmOp H L} {Φ : FredholmOp H₀ L₀} (Q : PathNear A Γ T' (prodOp S Φ)) (hΦ : IsIso Φ) (hQ : ∀ t, IsCompactOperator fun x : G => θ ((P t).1 (e.symm (x, 0))) - (Q.path t).1 (e'.symm (x, 0)))
    (hs : ∀ x, (prodOp S Φ).1 (A (e'.symm (x, 0))) = Γ (θ ((P 1).1 (e.symm (x, 0))))) {𝒮' : Stab H L C (K × N')} (U : (K × N') ≃L[ℝ] (K × N')) (hU : 0 < LinearMap.det (U : (K × N') →ₗ[ℝ] (K × N'))) (hc : ∀ x, Γ (θ (𝒮.c x)) = (𝒮'.c x, 0))
    (hπ : ∀ v, 𝒮'.π (A v).1 = U (𝒮.π (e' v).1, (e' v).2)) :
    ∃ (h₂ : ((𝒮.mapF θ).extK e').Good T') (h' : 𝒮'.Good S), ∀ o, ∃ r, Q.map o = sumRay r (unitOr hΦ) ∧ Stab.read h' r = Stab.read h₂ o := by
  let T'' : FredholmOp E' F := conjOp (ContinuousLinearEquiv.refl ℝ E') θ.symm T'
  have e0 : ∀ v, T'.1 (ContinuousLinearEquiv.refl ℝ E' v) = θ (T''.1 v) := fun v => (θ.apply_symm_apply _).symm
  let Q'' := Q.before (near_of_eq e0)
  have q1 : ∀ t v, (Q''.path t).1 v = θ.symm ((Q.path t).1 v) := fun _ _ => rfl
  obtain ⟨h₂, h', H⟩ := PathNear.exists_read_of_restrict (e := e) (e' := e') (T₀ := resK e T) (T' := T'') (fun _ => rfl) (fun x => by
    change θ.symm (T'.1 (e'.symm (x, 0))) = _
    rw [hT, θ.symm_apply_apply]; rfl) P k h h₁ hP Q'' hΦ (fun t => by
      refine (congrArg IsCompactOperator (funext fun x => ?_)).mp ((hQ t).clm_comp (θ.symm : F' →L[ℝ] F))
      change θ.symm (θ _ - _) = _ - θ.symm _
      rw [map_sub, θ.symm_apply_apply]; rfl) hs U hU hc hπ
  have hp : ((𝒮.mapF θ).extK e').pull (ContinuousLinearEquiv.refl ℝ E') θ = 𝒮.extK e' := by
    have c1 : (((𝒮.mapF θ).extK e').pull (ContinuousLinearEquiv.refl ℝ E') θ).c = (𝒮.extK e').c := ContinuousLinearMap.ext fun x => θ.symm_apply_apply _
    exact congrArg (fun c => (⟨c, (𝒮.extK e').π⟩ : Stab E' F C (K × N'))) c1
  have h₂' : (((𝒮.mapF θ).extK e').pull (ContinuousLinearEquiv.refl ℝ E') θ).Good T'' := hp ▸ h₂
  have h₃ : ((𝒮.mapF θ).extK e').Good T' := (Stab.pull_good_iff e0).1 h₂'
  refine ⟨h₃, h', fun o => ?_⟩
  have b1 : ∀ v, T''.1 ((ContinuousLinearEquiv.refl ℝ E').symm v) = θ.symm (T'.1 v) := fun _ => rfl
  let o'' : Or T'' := conjOr (ContinuousLinearEquiv.refl ℝ E').symm θ.symm b1 o
  have b2 : conjOr (ContinuousLinearEquiv.refl ℝ E') θ e0 o'' = o := (conjOr_conjOr _ _ b1 _ _ e0 (fun _ => (θ.apply_symm_apply _).symm) o).trans ((conjOr_congr (fun _ => rfl) (fun v => θ.apply_symm_apply v) _ (fun _ => rfl) o).trans (conjOr_refl _ o))
  obtain ⟨r, r1, r2⟩ := H o''
  refine ⟨r, ?_, ?_⟩
  · rw [← r1, PathNear.map_before, glue_eq_conjOr _ e0, b2]
  · have b3 := Stab.read_pull e0 h₂' h₃ o''
    rw [b2] at b3
    rw [r2, b3]
    have b4 : ∀ (𝒮₁ : Stab E' F C (K × N')) (_ : 𝒮₁ = 𝒮.extK e') (g : 𝒮₁.Good T''), Stab.read h₂ o'' = Stab.read g o'' := fun 𝒮₁ e1 g => by subst e1; rfl
    exact b4 _ hp h₂'

end Main

/-! ## 4. An example -/

namespace Disjoint

open Chain

/-- The sections without the variations `h`, `c₂`, `c₁`: the variables `(η₂, η₁)`. -/
def eM : (ℝ × (Slice × Slice)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × (ℂ × ℂ))) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun v => ((v.2.1.2, v.2.2.2), (v.1, (v.2.1.1, v.2.2.1)))
    invFun := fun y => (y.2.1, ((y.2.2.1, y.1.1), (y.2.2.2, y.1.2)))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The sections without variations: the variables `(η₂, η₁) = (Im x₂, Im x₁)` and the two levels `(Re x₂, Re x₁)`. -/
def eQ : ((ℂ × ℂ) × O) ≃L[ℝ] ((ℝ × ℝ) × ((ℝ × ℝ) × O)) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun v => ((v.1.2.im, v.1.1.im), ((v.1.2.re, v.1.1.re), PUnit.unit))
    invFun := fun y => ((⟨y.2.1.2, y.1.2⟩, ⟨y.2.1.1, y.1.1⟩), PUnit.unit)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => by simp
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The values: `(0, (f₂, f₁)) ↦ (f₁, f₂)`. -/
def sg : (O × (ℂ × ℂ)) ≃L[ℝ] (ℂ × ℂ) := (punitE (ℂ × ℂ)).symm.trans (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ)

/-- The real values `(a₂, a₁)`. -/
def cR : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) := Complex.ofRealCLM.prodMap Complex.ofRealCLM

/-- The real values as columns, no conditions. -/
def st : Stab (ℝ × ℝ) (O × (ℂ × ℂ)) (ℝ × ℝ) O := ⟨ContinuousLinearMap.inr ℝ O (ℂ × ℂ) ∘L cR, 0⟩

/-- On the glued surface: the same columns, and the two levels as conditions. -/
def st' : Stab (ℂ × ℂ) (ℂ × ℂ) (ℝ × ℝ) (O × ((ℝ × ℝ) × O)) := ⟨cR, (0 : (ℂ × ℂ) →L[ℝ] O).prod ((Complex.reCLM.prodMap Complex.reCLM).prod 0)⟩

theorem T_eM (x : ℝ × ℝ) : T.1 (eM.symm (x, 0)) = (0, ((⟨0, -x.1⟩ : ℂ), (⟨0, -x.2⟩ : ℂ))) := by
  change ((0 : O), (((0 : ℂ) + ((0 : ℝ) : ℂ)) + -(⟨0, x.1⟩ : ℂ), ((0 : ℂ) + ((0 : ℝ) : ℂ)) + -(⟨0, x.2⟩ : ℂ))) = _
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> refine Complex.ext ?_ ?_ <;> simp

theorem st_good : st.Good (resK eM T) := by
  have h : ∀ v, (st.op (resK eM T)).1 v = ((0, ((⟨v.2.1, -v.1.1⟩ : ℂ), (⟨v.2.2, -v.1.2⟩ : ℂ))), 0) := fun v => by
    refine Prod.ext ?_ rfl
    change T.1 (eM.symm (v.1, 0)) + (0, ((v.2.1 : ℂ), (v.2.2 : ℂ))) = _
    rw [T_eM]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> refine Complex.ext ?_ ?_ <;> simp
  refine ⟨fun a b hab => ?_, fun y => ⟨((-y.1.2.1.im, -y.1.2.2.im), (y.1.2.1.re, y.1.2.2.re)), ?_⟩⟩
  · rw [h, h] at hab
    have h1 := congrArg (fun w : (O × (ℂ × ℂ)) × O => (w.1.2.1.re, w.1.2.1.im, w.1.2.2.re, w.1.2.2.im)) hab
    simp only [Prod.mk.injEq, neg_inj] at h1
    exact Prod.ext (Prod.ext h1.2.1 h1.2.2.2) (Prod.ext h1.1 h1.2.2.1)
  · rw [h]
    simp only [neg_neg]

set_option maxHeartbeats 1600000 in
/-- **The example.** For the gluing map `Q` of two floors without a common puncture all hypotheses hold, with the levels as conditions: `Q` takes `o` to `r ⊕ (1 ⊗ 1*)`, and `r` is read on the glued surface by the levels `(Re x₂, Re x₁)` as `o` is by the levels of the two floors. -/
theorem exists_read : ∃ (h₂ : ((st.mapF sg).extK eQ).Good (matchOp T₀ T₀)) (h' : st'.Good S), ∀ o, ∃ r, (PathNear.ofNear near_Q).map o = sumRay r (unitOr isIso_Φ) ∧ Stab.read h' r = Stab.read h₂ o := by
  have hT : ∀ x, (matchOp T₀ T₀).1 (eQ.symm (x, 0)) = sg (T.1 (eM.symm (x, 0))) := fun x => by
    rw [T_eM]
    change (-(⟨0, x.2⟩ : ℂ), -(⟨0, x.1⟩ : ℂ)) = ((⟨0, -x.2⟩ : ℂ), (⟨0, -x.1⟩ : ℂ))
    refine Prod.ext ?_ ?_ <;> refine Complex.ext ?_ ?_ <;> simp
  have hg : (st.extK eM).Good T := (Stab.good_extK (T₀ := resK eM T) fun _ => rfl).2 st_good
  have hl : (0 : ℝ) < 1 := one_pos
  obtain ⟨U, hU, hπ⟩ := exists_levelU (e' := eQ) (A := A₀) st.π st'.π (B := levB 1 0 hl) (by rw [det_levB]; exact hl) (fun _ => rfl) (fun v _ => by
    change (v.1.2.re, v.1.1.re) = (v.1.1.re + (v.1.2.re - v.1.1.re) * 0 + (v.1.2.re - v.1.1.re) * 1, v.1.1.re + (v.1.2.re - v.1.1.re) * 0)
    refine Prod.ext ?_ ?_
    · change v.1.2.re = _; ring
    · change v.1.1.re = _; ring) (fun _ => rfl)
  refine PathNear.exists_read_of_restrict' sg hT (.const I T) (Cpt.refl T) hg hg (fun o => ?_) (.ofNear near_Q) isIso_Φ (fun t => ?_) (fun x => ?_) U hU (fun _ => rfl) hπ
  · exact ((congrArg (alongOr (.const I T)) (tr_self (Cpt.refl T) o)).trans (alongOr_eq (.const I T) (isOrn_const o))).trans (Stab.move_self hg o).symm
  · refine (congrArg IsCompactOperator (funext fun x => ?_)).mp (isCompactOperator_zero (M₁ := ℝ × ℝ) (M₂ := ℂ × ℂ))
    exact (sub_eq_zero.2 (hT x).symm).symm
  · change _ = Γ₀ (sg (T.1 (eM.symm (x, 0))))
    rw [← hT]; rfl

/-- The levels of the glued elements in this example: `lev v = 1`, and the lower level of `v` is `0`. -/
theorem levels_disjoint : lev up.1 = 1 ∧ (d.toE up.1).1 = 0 := ⟨by
  change (1 : ℂ).re - (0 : ℂ).re = 1
  simp, rfl⟩

end Disjoint

end SFT.Orientation
