import SFT.Orientation.CentreFamily
import SFT.Orientation.FloorMove
import SFT.Orientation.NeckConstants

/-!
# The sum of the complex orientations of the variations and of the constants

Sources: J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Section 18.4; Y. Eliashberg, A. Givental, H. Hofer, *Introduction to Symplectic Field Theory*, Section 1.8.

* **`rot_sigma`**: on the variations of a disjoint union the complex structure is the one of the pieces.
* `rotK`: rotation by `i` on each `ℝ × ℝ`; `vcx_slope`: the complex structure `∂_s ↦ A⁻¹ ∂_t` of the constants with `A > 0` gives the same orientation.
* `conjOr_scaled`: the differences `(c_z, θ_z)` of the constants at the interface go to the parameters `(c_z / T_z, θ_z / k_z)` of the necks, without a sign.
* **`conjOr_floors`**: for two floors with variations `V₁`, `V₂` and constants `C₁`, `C₂` of the free ends, the map `((V₁ × C₁) × (V₂ × C₂)) × K ≃ V' × C'` to the variations and constants of the glued surface takes the sum of the complex orientations to the complex orientation. The interface may be empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology Filter Set GWMemoir GWMemoir.General
open scoped Manifold ContDiff

namespace SFT.Orientation

section SigmaRot

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {Z : ∀ c, Set (Y c).S} {V : I → Type} [∀ c, NormedAddCommGroup (V c)] [∀ c, NormedSpace ℝ (V c)] [∀ c, FiniteDimensional ℝ (V c)]

/-- **Several pieces**: the complex structure of the variations of a disjoint union is the one of the pieces, component by component. -/
theorem rot_sigma (𝒱 : ∀ c, DomainVar (Y c).j (Z c) (V c)) (v : ∀ c, V c) (c : I) : (DomainVar.sigma 𝒱).rot v c = (𝒱 c).rot (v c) := by
  have hne : Nonempty (NodedSurface.sigma Y).S := ⟨⟨c, (Y c).nonempty.some⟩⟩
  let π : General.H1 (NodedSurface.sigma Y).j {x : (NodedSurface.sigma Y).S | x.2 ∈ Z x.1} →ₗ[ℂ] General.H1 (Y c).j (Z c) :=
    HolEmb.pullH (X := (NodedSurface.sigma Y).conn) (HolEmb.mkSigma Y c) (Z := {x : (NodedSurface.sigma Y).S | x.2 ∈ Z x.1}) (Z' := Z c) fun _ hx => hx
  have h1 : ∀ w : ∀ c, V c, π ((DomainVar.sigma 𝒱).cls w) = (𝒱 c).cls (w c) := fun w => congrArg (General.H1.mk (Y c).j (Z c)) (DomainVar.pull_sumΩ (fun c => (𝒱 c).A (w c)) c)
  refine (𝒱 c).cls.injective ?_
  rw [← h1, DomainVar.cls_rot, DomainVar.cls_rot, ← h1]
  exact map_smul π Complex.I _

end SigmaRot

section Linear

/-- Rotation by `i` on each `ℝ × ℝ`. -/
def rotK (ι : Type) [Fintype ι] : (ι → ℝ × ℝ) →L[ℝ] (ι → ℝ × ℝ) := ContinuousLinearMap.pi fun z => (-(ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.proj z)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.proj z)

theorem rotK_apply (ι : Type) [Fintype ι] (x : ι → ℝ × ℝ) (z : ι) : rotK ι x z = (-(x z).2, (x z).1) := rfl

theorem rotK_sq (ι : Type) [Fintype ι] (x : ι → ℝ × ℝ) : rotK ι (rotK ι x) = -x := rfl

variable {U V V₁ V₂ V' C₁ C₂ C' : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [CompleteSpace U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [FiniteDimensional ℝ C₁] [CompleteSpace C₁]
  [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [FiniteDimensional ℝ C₂] [CompleteSpace C₂] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] [CompleteSpace C']
  {JU : U →L[ℝ] U} {JV : V →L[ℝ] V} {J₁ : V₁ →L[ℝ] V₁} {J₂ : V₂ →L[ℝ] V₂} {J' : V' →L[ℝ] V'} {I₁ : C₁ →L[ℝ] C₁} {I₂ : C₂ →L[ℝ] C₂} {I' : C' →L[ℝ] C'} {ι : Type} [Fintype ι]
  {T k : ι → ℝ} (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z)

/-- The complex structure `∂_s ↦ A⁻¹ ∂_t` of the constants, `A_z > 0`, gives the same orientation as the rotation by `i`. -/
theorem vcx_slope {A : ι → ℝ} (hA : ∀ z, 0 < A z) {JK : (ι → ℝ × ℝ) →L[ℝ] (ι → ℝ × ℝ)} (hJ : ∀ x z, JK x z = (-A z * (x z).2, (A z)⁻¹ * (x z).1)) (hJK : ∀ x, JK (JK x) = -x) : vcx hJK = vcx (rotK_sq ι) := by
  have h1 := conjOr_vcx hJK (rotK_sq ι) (neckScale A (fun _ => 1) hA fun _ => one_pos) (fun x => funext fun z => by
    have h0 := (hA z).ne'
    rw [neckScale_apply, rotK_apply, neckScale_apply, hJ]
    refine Prod.ext ?_ ?_
    · change (A z)⁻¹ * (-A z * (x z).2) = -((1 : ℝ)⁻¹ * (x z).2); field_simp
    · change (1 : ℝ)⁻¹ * ((A z)⁻¹ * (x z).1) = (A z)⁻¹ * (x z).1; simp) (zK_equiv _)
  rwa [conjOr_neckScale] at h1

/-- **The differences of the constants as parameters of the necks.** An isomorphism which is complex linear in `(u, (R, ϑ))`, `R_z = c_z / T_z`, `ϑ_z = θ_z / k_z`, takes the sum of the complex orientations to the complex orientation. The index set `ι` may be empty. -/
theorem conjOr_scaled (hU : ∀ v, JU (JU v) = -v) (hV : ∀ v, JV (JV v) = -v) (δ a : (U × (ι → ℝ × ℝ)) ≃L[ℝ] V) (ha : ∀ u x, a (JU u, rotK ι x) = JV (a (u, x))) (hδ : ∀ u x, δ (u, x) = a (u, neckScale T k hT hk x)) :
    conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK (vcx hU) (vcx (rotK_sq ι))) = vcx hV := by
  let s := (ContinuousLinearEquiv.refl ℝ U).prodCongr (neckScale T k hT hk)
  have h1 : conjOr s (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv s) (sumK (vcx hU) (vcx (rotK_sq ι))) = sumK (vcx hU) (vcx (rotK_sq ι)) := by
    rw [conjOr_sumK, conjOr_neckScale]
    exact congrArg (fun r => sumK r _) (conjOr_refl _ _)
  have h2 : conjOr a (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv a) (sumK (vcx hU) (vcx (rotK_sq ι))) = vcx hV := by
    rw [sumK_vcx]; exact conjOr_vcx _ _ a (fun v => ha v.1 v.2) _
  have h3 := (conjOr_conjOr s (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv s) a (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv a) (fun _ => rfl) (sumK (vcx hU) (vcx (rotK_sq ι))))
  rw [h1, h2] at h3
  rw [h3]
  exact conjOr_congr (fun v => hδ v.1 v.2) (fun _ => rfl) _ _ _

/-- **The variations and the constants of two floors and of the glued surface.** `V₁`, `V₂` are the variations of the two floors, `C₁`, `C₂` the constants of their free ends, `K = ι → ℝ × ℝ` the differences of the constants at the interface, `V'`, `C'` the variations and the constants of the glued surface.
If `δ` is `(v₁, v₂, (R, ϑ)) ↦ c(v₁, v₂, (R, ϑ))` and `σ : C₁ × C₂ ≃ C'` with complex linear `c`, `σ`, then `δ` takes the sum of the complex orientations to the complex orientation. -/
theorem conjOr_floors (h₁ : ∀ v, J₁ (J₁ v) = -v) (h₂ : ∀ v, J₂ (J₂ v) = -v) (h' : ∀ v, J' (J' v) = -v) (i₁ : ∀ v, I₁ (I₁ v) = -v) (i₂ : ∀ v, I₂ (I₂ v) = -v) (i' : ∀ v, I' (I' v) = -v)
    (c : ((V₁ × V₂) × (ι → ℝ × ℝ)) ≃L[ℝ] V') (hc : ∀ v w x, c ((J₁ v, J₂ w), rotK ι x) = J' (c ((v, w), x))) (σ : (C₁ × C₂) ≃L[ℝ] C') (hσ : ∀ v w, σ (I₁ v, I₂ w) = I' (σ (v, w)))
    (δ : (((V₁ × C₁) × (V₂ × C₂)) × (ι → ℝ × ℝ)) ≃L[ℝ] (V' × C')) (hδ : ∀ v e w f x, δ (((v, e), (w, f)), x) = (c ((v, w), neckScale T k hT hk x), σ (e, f))) :
    conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK (sumK (sumK (vcx h₁) (vcx i₁)) (sumK (vcx h₂) (vcx i₂))) (vcx (rotK_sq ι))) = sumK (vcx h') (vcx i') := by
  let s := (ContinuousLinearEquiv.refl ℝ ((V₁ × C₁) × (V₂ × C₂))).prodCongr (neckScale T k hT hk)
  have e1 := sumK_vcx (prodJ_sq' h₁ i₁) (prodJ_sq' h₂ i₂)
  rw [sumK_vcx h₁ i₁, sumK_vcx h₂ i₂, sumK_vcx h' i', e1]
  refine conjOr_scaled (JU := (J₁.prodMap I₁).prodMap (J₂.prodMap I₂)) (JV := J'.prodMap I') hT hk (prodJ_sq' (prodJ_sq' h₁ i₁) (prodJ_sq' h₂ i₂)) (prodJ_sq' h' i') δ (s.symm.trans δ) (fun u x => ?_) fun u x => ?_
  · have h3 : ∀ u x, (s.symm.trans δ) (u, x) = (c ((u.1.1, u.2.1), x), σ (u.1.2, u.2.2)) := fun u x => by
      change δ (u, (neckScale T k hT hk).symm x) = _
      rw [show u = ((u.1.1, u.1.2), (u.2.1, u.2.2)) from rfl, hδ, ContinuousLinearEquiv.apply_symm_apply]
    rw [h3, h3]
    exact Prod.ext (hc _ _ _) (hσ _ _)
  · change δ (u, x) = δ (s.symm (s (u, x)))
    rw [s.symm_apply_apply]

end Linear

end SFT.Orientation
