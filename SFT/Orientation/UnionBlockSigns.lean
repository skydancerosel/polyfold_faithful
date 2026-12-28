import SFT.Orientation.FourOperators
import SFT.Invariance.UnionMark
import SFT.Invariance.UnionAt
import SFT.Invariance.FrameSign
import SFT.Invariance.FrameDegPath
import SFT.Invariance.BlockSignLaws

/-!
# The signs at `b₁ ⊔ c ⊔ b₂` from the block forms of the operators

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (arXiv 1707.08941), §6.4.

Let `x` lie over `b₁ ⊔ c ⊔ b₂`, with the marked sphere `c`, and `x₀`, `x₁`, `x₂` over `b₁ ⊔ c`, `b₂ ⊔ c` and `c`. The operators at `x` and `x₁` are block triangular over those at `x₀` and `x₂`, and the second parts, the operators of `b₂`, are the same.

* `kernel_of_parts`, `kernel_of_partsL`: the operator at `x` is onto, and the values of the marked sphere map its kernel isomorphically onto `ℝᵐ`, since this holds at `x₀`, `x₁`, `x₂`. So the operator of `b₂` is an isomorphism.
* `VarGerm.value_dg`, `VarGerm.Related.ker_part`, `Reads.ker_values`: the values and the kernels in the charts of a germ.
* **`frameDeg_four`**: the product rule for the four signs, for a germ with three parts.
* **`blockSignOf_four`**: the product rule for the signs `blockSignOf` at the blocks.
* `variation_eq_zero_of_snd`: a variation whose vectors at `x₀` and `x₁` are `0` has the vector `0` at `x`, if the coordinates of the second part agree. This is the hypothesis `hinj` of the two theorems.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

/-! ## 1. The kernels of the four operators -/

section Linear

variable {V E K E₁ K₁ E₂ K₂ E₀ K₀ Z₁ G₁ Y₁ H₁ Z₀ G₀ Y₂ H₂ W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E] [AddCommGroup K] [Module ℝ K] [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup K₁] [Module ℝ K₁]
  [AddCommGroup E₂] [Module ℝ E₂] [AddCommGroup K₂] [Module ℝ K₂] [AddCommGroup E₀] [Module ℝ E₀] [AddCommGroup K₀] [Module ℝ K₀] [AddCommGroup Z₁] [Module ℝ Z₁] [AddCommGroup G₁] [Module ℝ G₁] [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup H₁] [Module ℝ H₁]
  [AddCommGroup Z₀] [Module ℝ Z₀] [AddCommGroup G₀] [Module ℝ G₀] [AddCommGroup Y₂] [Module ℝ Y₂] [AddCommGroup H₂] [Module ℝ H₂] [AddCommGroup W] [Module ℝ W]
  {S : E →ₗ[ℝ] K} {S₁ : E₁ →ₗ[ℝ] K₁} {S₂ : E₂ →ₗ[ℝ] K₂} {S₀ : E₀ →ₗ[ℝ] K₀} {d : V →ₗ[ℝ] E} {d₁ : V →ₗ[ℝ] E₁} {d₂ : V →ₗ[ℝ] E₂}
  {A : E ≃ₗ[ℝ] Z₁ × Y₁} {Γ : K ≃ₗ[ℝ] G₁ × H₁} {a₁ : E₁ ≃ₗ[ℝ] Z₁} {g₁ : K₁ ≃ₗ[ℝ] G₁} {A₂ : E₂ ≃ₗ[ℝ] Z₀ × Y₂} {Γ₂ : K₂ ≃ₗ[ℝ] G₀ × H₂} {a₀ : E₀ ≃ₗ[ℝ] Z₀} {g₀ : K₀ ≃ₗ[ℝ] G₀} {Θ : Y₁ ≃ₗ[ℝ] Y₂} {Λ : H₁ ≃ₗ[ℝ] H₂}
  {l : E →ₗ[ℝ] W} {l₁ : E₁ →ₗ[ℝ] W} {l₂ : E₂ →ₗ[ℝ] W}

/-- **The kernel of the operator at `b₁ ⊔ c ⊔ b₂`.** The operators `S`, `S₂` are block triangular over `S₁`, `S₀` with the same second part, the vectors `d w` of the variations `w` restrict to `d_i w`, and `l`, `l_i` are values which are the same at the curve and at the parts. If `S₁`, `S₂` are onto, `l₁`, `l₂` are
injective on their kernels, `l₁` maps `ker S₁` onto `W`, and the kernels of `S₂`, `S₀` have the same dimension, then `S` is onto, and `l` maps `ker S` isomorphically onto `W`. -/
theorem kernel_of_parts (hd : Surjective d) (hinj : ∀ w, d₁ w = 0 → d₂ w = 0 → d w = 0) (r₁ : ∀ w, S (d w) = 0 → S₁ (d₁ w) = 0) (r₂ : ∀ w, S (d w) = 0 → S₂ (d₂ w) = 0)
    (hl₁ : ∀ w, l (d w) = l₁ (d₁ w)) (hl₂ : ∀ w, l (d w) = l₂ (d₂ w)) (hA : ∀ w, a₁ (d₁ w) = (A (d w)).1) (hf : ∀ t t₁, a₁ t₁ = (A t).1 → g₁ (S₁ t₁) = (Γ (S t)).1) (hf₂ : ∀ t t₁, a₀ t₁ = (A₂ t).1 → g₀ (S₀ t₁) = (Γ₂ (S₂ t)).1)
    (hc : ∀ t t', (A t).1 = 0 → (A₂ t').1 = 0 → (A₂ t').2 = Θ (A t).2 → (Γ₂ (S₂ t')).2 = Λ (Γ (S t)).2) (hs₁ : Surjective S₁) (hs₂ : Surjective S₂)
    (n₂ : Module.finrank ℝ (LinearMap.ker S₂) = Module.finrank ℝ (LinearMap.ker S₀)) [FiniteDimensional ℝ (LinearMap.ker S₂)] [FiniteDimensional ℝ (LinearMap.ker S₀)]
    (i₁ : ∀ v, S₁ v = 0 → l₁ v = 0 → v = 0) (i₂ : ∀ v, S₂ v = 0 → l₂ v = 0 → v = 0) (o₁ : ∀ u, ∃ v, S₁ v = 0 ∧ l₁ v = u) :
    Surjective S ∧ (∀ t, S t = 0 → l t = 0 → t = 0) ∧ ∀ u, ∃ t, S t = 0 ∧ l t = u := by
  -- the kernel of `S`
  have h1 : ∀ t, S t = 0 → l t = 0 → t = 0 := fun t ht hl => by
    obtain ⟨w, rfl⟩ := hd t
    exact hinj w (i₁ _ (r₁ w ht) ((hl₁ w).symm.trans hl)) (i₂ _ (r₂ w ht) ((hl₂ w).symm.trans hl))
  have h2 : ∀ t, S t = 0 → (A t).1 = 0 → t = 0 := fun t ht hz => by
    obtain ⟨w, rfl⟩ := hd t
    have h3 : d₁ w = 0 := a₁.injective ((hA w).trans (hz.trans (map_zero a₁).symm))
    exact h1 _ ht (by rw [hl₁, h3, map_zero])
  -- the operator of the second part is injective
  have h3 : ∀ t, S₂ t = 0 → (A₂ t).1 = 0 → t = 0 := fun t ht hz => by
    let t' : E := A.symm (0, Θ.symm (A₂ t).2)
    have e : A t' = (0, Θ.symm (A₂ t).2) := A.apply_symm_apply _
    have e1 : (Γ (S t')).2 = 0 := Λ.injective ((hc t' t (by rw [e]) hz (by rw [e]; exact (Θ.apply_symm_apply _).symm)).symm.trans (by rw [ht, map_zero, map_zero]; rfl))
    have e2 : (Γ (S t')).1 = 0 := (hf t' 0 (by rw [e, map_zero])).symm.trans (by rw [map_zero, map_zero])
    have e3 : t' = 0 := h2 t' (Γ.injective (by rw [map_zero]; exact Prod.ext e2 e1)) (by rw [e])
    have e4 : Θ.symm (A₂ t).2 = 0 := by
      have := e.symm.trans ((congrArg A e3).trans (map_zero A))
      exact congrArg Prod.snd this
    exact A₂.injective (by rw [map_zero]; exact Prod.ext hz (Θ.symm.injective (e4.trans (map_zero _).symm)))
  -- the kernels of `S₂` and `S₀`
  let φ : LinearMap.ker S₂ →ₗ[ℝ] LinearMap.ker S₀ := ((a₀.symm : Z₀ →ₗ[ℝ] E₀) ∘ₗ LinearMap.fst ℝ Z₀ Y₂ ∘ₗ (A₂ : E₂ →ₗ[ℝ] Z₀ × Y₂) ∘ₗ (LinearMap.ker S₂).subtype).codRestrict _ fun v => by
    refine g₀.injective ((hf₂ v.1 _ (a₀.apply_symm_apply _)).trans ?_)
    rw [show S₂ v.1 = 0 from v.2, map_zero, map_zero]; rfl
  have hφ : Surjective φ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank n₂).1 ((injective_iff_map_eq_zero φ).2 fun v hv => Subtype.ext (h3 v.1 v.2 ?_))
    exact a₀.symm.injective ((congrArg Subtype.val hv).trans (map_zero _).symm)
  -- the operator of the second part is onto
  have h4 : ∀ η : H₁, ∃ t, (A t).1 = 0 ∧ (Γ (S t)).2 = η := fun η => by
    obtain ⟨t₂, ht₂⟩ := hs₂ (Γ₂.symm (0, Λ η))
    have e0 : Γ₂ (S₂ t₂) = (0, Λ η) := by rw [ht₂, Γ₂.apply_symm_apply]
    have e1 : S₀ (a₀.symm (A₂ t₂).1) = 0 := g₀.injective ((hf₂ t₂ _ (a₀.apply_symm_apply _)).trans (by rw [e0, map_zero]))
    obtain ⟨v, hv⟩ := hφ ⟨_, e1⟩
    have e2 : (A₂ v.1).1 = (A₂ t₂).1 := a₀.symm.injective (congrArg Subtype.val hv)
    have e3 : S₂ (t₂ - v.1) = S₂ t₂ := by rw [map_sub, show S₂ v.1 = 0 from v.2, sub_zero]
    have e : A (A.symm (0, Θ.symm (A₂ (t₂ - v.1)).2)) = (0, Θ.symm (A₂ (t₂ - v.1)).2) := A.apply_symm_apply _
    refine ⟨A.symm (0, Θ.symm (A₂ (t₂ - v.1)).2), by rw [e], Λ.injective ((hc _ (t₂ - v.1) (by rw [e]) ?_ (by rw [e]; exact (Θ.apply_symm_apply _).symm)).symm.trans (by rw [e3, e0]))⟩
    rw [map_sub, Prod.fst_sub, e2, sub_self]
  -- lifts of the vectors over the first part
  have h5 : ∀ (k : K) t₁, S₁ t₁ = g₁.symm (Γ k).1 → ∃ t, S t = k ∧ (A t).1 = a₁ t₁ := fun k t₁ ht₁ => by
    have e : A (A.symm (a₁ t₁, 0)) = (a₁ t₁, 0) := A.apply_symm_apply _
    obtain ⟨t', e1, e2⟩ := h4 ((Γ k).2 - (Γ (S (A.symm (a₁ t₁, 0)))).2)
    refine ⟨A.symm (a₁ t₁, 0) + t', Γ.injective ?_, by rw [map_add, Prod.fst_add, e, e1, add_zero]⟩
    have e3 := hf (A.symm (a₁ t₁, 0)) t₁ (by rw [e])
    have e4 : (Γ (S t')).1 = 0 := (hf t' 0 (by rw [e1, map_zero])).symm.trans (by rw [map_zero, map_zero])
    rw [ht₁, g₁.apply_symm_apply] at e3
    rw [map_add, map_add]
    exact Prod.ext (by rw [Prod.fst_add, e4, add_zero, e3]) (by rw [Prod.snd_add, e2, add_sub_cancel])
  refine ⟨fun k => ?_, h1, fun u => ?_⟩
  · obtain ⟨t₁, ht₁⟩ := hs₁ (g₁.symm (Γ k).1)
    exact (h5 k t₁ ht₁).imp fun _ h => h.1
  · obtain ⟨v, hv, hu⟩ := o₁ u
    obtain ⟨t, ht, e⟩ := h5 0 v (by rw [hv, map_zero]; exact (map_zero g₁.symm).symm)
    refine ⟨t, ht, ?_⟩
    obtain ⟨w, rfl⟩ := hd t
    rw [hl₁, a₁.injective ((hA w).trans e), hu]

/-- **A variation which is `0` on both parts is `0`**, if the coordinates of the second part agree for the vectors which are `0` on the first parts. -/
theorem variation_eq_zero_of_snd {V E E₁ E₂ Z₁ Y₁ Z₀ Y₂ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E] [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] [AddCommGroup Z₁] [Module ℝ Z₁] [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Z₀] [Module ℝ Z₀] [AddCommGroup Y₂] [Module ℝ Y₂]
    {d : V → E} {d₁ : V → E₁} {d₂ : V → E₂} {A : E ≃ₗ[ℝ] Z₁ × Y₁} {a₁ : E₁ ≃ₗ[ℝ] Z₁} {A₂ : E₂ ≃ₗ[ℝ] Z₀ × Y₂} {Θ : Y₁ ≃ₗ[ℝ] Y₂} (hA : ∀ w, a₁ (d₁ w) = (A (d w)).1) (h : ∀ w, (A (d w)).1 = 0 → (A₂ (d₂ w)).1 = 0 → (A₂ (d₂ w)).2 = Θ (A (d w)).2) (w : V) (h₁ : d₁ w = 0) (h₂ : d₂ w = 0) : d w = 0 := by
  have e₁ : (A (d w)).1 = 0 := by rw [← hA, h₁, map_zero]
  have e₂ : A₂ (d₂ w) = 0 := by rw [h₂, map_zero]
  have e₃ := h w e₁ (congrArg Prod.fst e₂)
  rw [e₂] at e₃
  exact A.injective ((Prod.ext e₁ (Θ.injective (e₃.symm.trans (map_zero Θ).symm))).trans (map_zero A).symm)

end Linear

section Continuous

variable {V E K E₁ K₁ E₂ K₂ E₀ K₀ Z₁ G₁ Y₁ H₁ Z₀ G₀ Y₂ H₂ W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `kernel_of_parts` for continuous operators. -/
theorem kernel_of_partsL {S : E →L[ℝ] K} {S₁ : E₁ →L[ℝ] K₁} {S₂ : E₂ →L[ℝ] K₂} {S₀ : E₀ →L[ℝ] K₀} {d : V →L[ℝ] E} {d₁ : V →L[ℝ] E₁} {d₂ : V →L[ℝ] E₂}
    {A : E ≃L[ℝ] Z₁ × Y₁} {Γ : K ≃L[ℝ] G₁ × H₁} {a₁ : E₁ ≃L[ℝ] Z₁} {g₁ : K₁ ≃L[ℝ] G₁} {A₂ : E₂ ≃L[ℝ] Z₀ × Y₂} {Γ₂ : K₂ ≃L[ℝ] G₀ × H₂} {a₀ : E₀ ≃L[ℝ] Z₀} {g₀ : K₀ ≃L[ℝ] G₀} {Θ : Y₁ ≃L[ℝ] Y₂} {Λ : H₁ ≃L[ℝ] H₂}
    (l : E →L[ℝ] W) (l₁ : E₁ →L[ℝ] W) (l₂ : E₂ →L[ℝ] W) (hd : Surjective d) (hinj : ∀ w, d₁ w = 0 → d₂ w = 0 → d w = 0) (r₁ : ∀ w, S (d w) = 0 → S₁ (d₁ w) = 0) (r₂ : ∀ w, S (d w) = 0 → S₂ (d₂ w) = 0)
    (hl₁ : ∀ w, l (d w) = l₁ (d₁ w)) (hl₂ : ∀ w, l (d w) = l₂ (d₂ w)) (hA : ∀ w, a₁ (d₁ w) = (A (d w)).1) (hf : ∀ t t₁, a₁ t₁ = (A t).1 → g₁ (S₁ t₁) = (Γ (S t)).1) (hf₂ : ∀ t t₁, a₀ t₁ = (A₂ t).1 → g₀ (S₀ t₁) = (Γ₂ (S₂ t)).1)
    (hc : ∀ t t', (A t).1 = 0 → (A₂ t').1 = 0 → (A₂ t').2 = Θ (A t).2 → (Γ₂ (S₂ t')).2 = Λ (Γ (S t)).2) (hs₁ : Surjective S₁) (hs₂ : Surjective S₂)
    (n₂ : Module.finrank ℝ (LinearMap.ker (S₂ : E₂ →ₗ[ℝ] K₂)) = Module.finrank ℝ (LinearMap.ker (S₀ : E₀ →ₗ[ℝ] K₀))) (fin₂ : FiniteDimensional ℝ (LinearMap.ker (S₂ : E₂ →ₗ[ℝ] K₂))) (fin₀ : FiniteDimensional ℝ (LinearMap.ker (S₀ : E₀ →ₗ[ℝ] K₀)))
    (i₁ : ∀ v, S₁ v = 0 → l₁ v = 0 → v = 0) (i₂ : ∀ v, S₂ v = 0 → l₂ v = 0 → v = 0) (o₁ : ∀ u, ∃ v, S₁ v = 0 ∧ l₁ v = u) :
    Surjective S ∧ (∀ t, S t = 0 → l t = 0 → t = 0) ∧ ∀ u, ∃ t, S t = 0 ∧ l t = u :=
  kernel_of_parts (S := (S : E →ₗ[ℝ] K)) (S₁ := (S₁ : E₁ →ₗ[ℝ] K₁)) (S₂ := (S₂ : E₂ →ₗ[ℝ] K₂)) (S₀ := (S₀ : E₀ →ₗ[ℝ] K₀)) (d := (d : V →ₗ[ℝ] E)) (d₁ := (d₁ : V →ₗ[ℝ] E₁)) (d₂ := (d₂ : V →ₗ[ℝ] E₂))
    (A := A.toLinearEquiv) (Γ := Γ.toLinearEquiv) (a₁ := a₁.toLinearEquiv) (g₁ := g₁.toLinearEquiv) (A₂ := A₂.toLinearEquiv) (Γ₂ := Γ₂.toLinearEquiv) (a₀ := a₀.toLinearEquiv) (g₀ := g₀.toLinearEquiv) (Θ := Θ.toLinearEquiv) (Λ := Λ.toLinearEquiv)
    (l := (l : E →ₗ[ℝ] W)) (l₁ := (l₁ : E₁ →ₗ[ℝ] W)) (l₂ := (l₂ : E₂ →ₗ[ℝ] W)) hd hinj r₁ r₂ hl₁ hl₂ hA hf hf₂ hc hs₁ hs₂ n₂ i₁ i₂ o₁

end Continuous

/-! ## 2. The values in the charts -/

section Value

open Polyfold.SBLocalization StrongBundle

universe u

variable {A : SEP.{u}} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm A x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)

/-- **The derivative of a map `F` with the same values along the germ and at a part**, read in the charts, is the same at `x` and at the part. -/
theorem _root_.Polyfold.SBLocalization.VarGerm.value_dg {m : ℕ} {F : A.Obj → ULift.{u} (EuclideanSpace ℝ (Fin m))} (hF : A.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) Homeomorph.ulift.{u}) F) {b : B} (hval : ∀ᶠ e in 𝓝 (0 : 𝔤.V 0), F (𝔤.pt e) = F (𝔤.ptb b e))
    {l : (𝔤.point hx).c.φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m)} (hl : ∀ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = A.X.PObj.levelVal 1 x → l (chartVec (𝔤.point hx).c.isChart α) = imageVec Homeomorph.ulift.{u} hF α)
    {lb : (𝔤.pointb hxb b).c.φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m)} (hlb : ∀ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = A.X.PObj.levelVal 1 (xb b) → lb (chartVec (𝔤.pointb hxb b).c.isChart α) = imageVec Homeomorph.ulift.{u} hF α) (w : 𝔤.V 0) :
    l (𝔤.dg hx w).1 = lb (𝔤.dgb hxb b w).1 := by
  obtain ⟨v, hv⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero w
  obtain ⟨v', hv'⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem (𝔤.memb b) (𝔤.smooth_gb b) (𝔤.maps_gb b) (𝔤.gb_zero b) w
  have e : A.X.PObj.levelVal 1 (A.X.PObj.tangentProj v.1) = A.X.PObj.levelVal 1 x := congrArg _ v.2
  have e' : A.X.PObj.levelVal 1 (A.X.PObj.tangentProj v'.1) = A.X.PObj.levelVal 1 (xb b) := congrArg _ v'.2
  exact (congrArg l hv).symm.trans ((hl _ e).trans ((imageVec_eq_of_eventually hF 𝔤.isOpen 𝔤.zero_mem 𝔤.c.isChart (𝔤.cb b).isChart 𝔤.smooth_g (𝔤.smooth_gb b) 𝔤.maps_g (𝔤.maps_gb b) 𝔤.mem (𝔤.memb b) 𝔤.g_zero (𝔤.gb_zero b) e e' hv hv' hval).trans ((hlb _ e').symm.trans (congrArg lb hv'))))

variable {𝔤} in
/-- **Related operators, read in the charts**: if `S(Dg w) = 0`, then `S_b(Dg_b w) = 0`. -/
theorem _root_.Polyfold.SBLocalization.VarGerm.Related.ker_part {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} (hrel : 𝔤.Related L Lb)
    {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : Reads (𝔤.point hx) L S) {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSb : ∀ b, Reads (𝔤.pointb hxb b) (Lb b) (Sb b)) (b : B) (w : 𝔤.V 0) (hw : S (𝔤.dg hx w) = 0) : Sb b (𝔤.dgb hxb b w) = 0 := by
  obtain ⟨v, hv⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero w
  obtain ⟨v', hv'⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem (𝔤.memb b) (𝔤.smooth_gb b) (𝔤.maps_gb b) (𝔤.gb_zero b) w
  have h1 : 𝔤.c.fiberLin 𝔤.mem (L v) = 0 := (hS v (𝔤.dg hx w) hv.symm).symm.trans (congrArg Subtype.val hw)
  refine Subtype.ext ((hSb b v' (𝔤.dgb hxb b w) hv'.symm).trans ((hrel w v hv b v' hv').symm.trans ?_))
  rw [h1, map_zero]; rfl

/-- **The values on the kernel of an operator**, read in a chart: `l` maps `ker S` isomorphically onto `ℝᵐ`. -/
theorem _root_.Polyfold.SBLocalization.Reads.ker_values {m : ℕ} {val : A.X.PObj.TangentSpace → EuclideanSpace ℝ (Fin m)} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (h : Reads p L S)
    (hfin : FiniteDimensional ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K))) {l : p.c.φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m)} (hl : ∀ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = A.X.PObj.levelVal 1 x → l (chartVec p.c.isChart α) = val α)
    (hdim : Module.finrank ℝ (LinearMap.ker L) = m) (hval : val '' kerCarrier L = univ) :
    m = Module.finrank ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) ∧ (∀ v, S v = 0 → l v.1 = 0 → v = 0) ∧ ∀ u, ∃ v, S v = 0 ∧ l v.1 = u := by
  obtain ⟨κ, hκ⟩ := h.exists_kerEquiv
  have h0 : m = Module.finrank ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) := hdim.symm.trans κ.finrank_eq
  have h1 : ∀ u, ∃ v, S v = 0 ∧ l v.1 = u := fun u => by
    obtain ⟨_, ⟨α, hα, rfl⟩, e⟩ := hval.superset (mem_univ u)
    exact ⟨(κ ⟨α, hα⟩).1, (κ ⟨α, hα⟩).2, (congrArg l (hκ _)).trans ((hl _ (congrArg _ α.2)).trans e)⟩
  refine ⟨h0, fun v hv hz => ?_, h1⟩
  let ψ : LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := ((l : p.c.φ.model.E 0 →ₗ[ℝ] _) ∘ₗ p.T.subtype) ∘ₗ Submodule.subtype _
  have h2 : Injective ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h0.symm.trans finrank_euclideanSpace_fin.symm)).2 fun u => (h1 u).elim fun v h => ⟨⟨v, h.1⟩, h.2⟩
  exact congrArg Subtype.val (@h2 ⟨v, hv⟩ 0 (hz.trans (map_zero ψ).symm))

end Value

/-! ## 3. The four signs for a germ -/

section Four

open Polyfold.SBLocalization StrongBundle SFT.Orientation

universe u

/-- **The product rule for the signs of the values on the four oriented kernels**, for a germ of variations with three parts `x₀`, `x₁`, `x₂`. The operators `S` at `x` and `S₁` at `x₁` are block triangular over `S₀` at `x₀` and `S₂` at `x₂`, with the same second part; the values of `F` are the same at `x` and at the parts; at the parts the
operators are onto and the derivative of `F` maps their kernels isomorphically onto `ℝᵐ`; and a variation whose vectors at `x₀` and `x₁` are `0` has the vector `0` at `x`. Then the same holds at `x`, and the four signs satisfy the product rule. -/
theorem frameDeg_four {A : SEP.{u}} {f : A.Obj → A.W} (hf : A.B.IsScFredholmSection f) (hsec : A.B.HasScPlusSectionsThrough) {x : A.X.PObj.Level 1} {xb : Fin 3 → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} {𝔤 : PartGerm A f x xb G}
    {m : ℕ} {F : A.Obj → ULift.{u} (EuclideanSpace ℝ (Fin m))} (hval : A.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) Homeomorph.ulift.{u}) F) (hev : ∀ b, ∀ᶠ e in 𝓝 (0 : 𝔤.V 0), F (𝔤.pt e) = F (𝔤.ptb b e))
    (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hyb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) (hdg : Surjective (𝔤.dg hys)) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys) (ob : ∀ b, Orx f hf (A.X.PObj.levelVal 1 (xb b)) (hyb b))
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} (hrel : 𝔤.toVarGerm.Related L Lb) {S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} (hS : S ∈ (𝔤.point hys).linSet f) (hL : Reads (𝔤.point hys) L S)
    {Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet f) (hLb : ∀ b, Reads (𝔤.pointb hyb b) (Lb b) (Sb b))
    (hsur : ∀ b, Surjective (Lb b)) (hdim : ∀ b, Module.finrank ℝ (LinearMap.ker (Lb b)) = m) (hvalb : ∀ b, imageVec Homeomorph.ulift.{u} hval '' kerCarrier (Lb b) = univ)
    -- the block form of the operator at `x` over the one at `x₀`, and of the one at `x₁` over the one at `x₂`
    {Z₁ G₁ Y₁ H₁ Z₀ G₀ Y₂ H₂ : Type} [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [CompleteSpace Z₀] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    {T₁ : FredholmOp Z₁ G₁} {T₀ : FredholmOp Z₀ G₀} {P₁ : FredholmOp Y₁ H₁} {q₁ : Or P₁} {P₂ : FredholmOp Y₂ H₂} {q₂ : Or P₂} {A : ↥(𝔤.point hys).T ≃L[ℝ] Z₁ × Y₁} {Γ : ↥(𝔤.point hys).K ≃L[ℝ] G₁ × H₁} {a₁ : ↥(𝔤.pointb hyb 0).T ≃L[ℝ] Z₁} {g₁ : ↥(𝔤.pointb hyb 0).K ≃L[ℝ] G₁} {s : ℕ}
    {A₂ : ↥(𝔤.pointb hyb 1).T ≃L[ℝ] Z₀ × Y₂} {Γ₂ : ↥(𝔤.pointb hyb 1).K ≃L[ℝ] G₀ × H₂} {a₀ : ↥(𝔤.pointb hyb 2).T ≃L[ℝ] Z₀} {g₀ : ↥(𝔤.pointb hyb 2).K ≃L[ℝ] G₀} {s' : ℕ}
    (h : Orientation.IsSplit (ptOpr hf _ hS) (readOr hf hys o hS) (ptOpr hf _ (hSb 0)) (readOr hf (hyb 0) (ob 0) (hSb 0)) T₁ P₁ q₁ A Γ a₁ g₁ s)
    (h' : Orientation.IsSplit (ptOpr hf _ (hSb 1)) (readOr hf (hyb 1) (ob 1) (hSb 1)) (ptOpr hf _ (hSb 2)) (readOr hf (hyb 2) (ob 2) (hSb 2)) T₀ P₂ q₂ A₂ Γ₂ a₀ g₀ s')
    (hA : ∀ w, a₁ (𝔤.dgb hyb 0 w) = (A (𝔤.dg hys w)).1) (hA₂ : ∀ w, a₀ (𝔤.dgb hyb 2 w) = (A₂ (𝔤.dgb hyb 1 w)).1)
    {Θ : Y₁ ≃L[ℝ] Y₂} {Λ : H₁ ≃L[ℝ] H₂} (k : Orientation.Near Θ Λ P₁ P₂) (hq : glue k q₁ = q₂) (hcom : ∀ t t', (A t).1 = 0 → (A₂ t').1 = 0 → (A₂ t').2 = Θ (A t).2 → (Γ₂ (Sb 1 t')).2 = Λ (Γ (S t)).2)
    (hinj : ∀ w, 𝔤.dgb hyb 0 w = 0 → 𝔤.dgb hyb 1 w = 0 → 𝔤.dg hys w = 0) :
    (linOr hf hys o L).dim = m ∧ (∀ b, (linOr hf (hyb b) (ob b) (Lb b)).dim = m) ∧ frameDeg (imageVec Homeomorph.ulift.{u} hval) (linOr hf hys o L) =
      (-1) ^ (s + s') * frameDeg (imageVec Homeomorph.ulift.{u} hval) (linOr hf (hyb 0) (ob 0) (Lb 0)) * frameDeg (imageVec Homeomorph.ulift.{u} hval) (linOr hf (hyb 1) (ob 1) (Lb 1)) * frameDeg (imageVec Homeomorph.ulift.{u} hval) (linOr hf (hyb 2) (ob 2) (Lb 2)) := by
  -- the values of the marked sphere in the charts
  obtain ⟨l, hl⟩ := exists_clm_imageVec_fiber (hval) (𝔤.point hys).c.isChart (𝔤.point hys).mem_source
  choose lb hlb using fun b => exists_clm_imageVec_fiber (hval) (𝔤.pointb hyb b).c.isChart (𝔤.pointb hyb b).mem_source
  have hval' : ∀ b w, l (𝔤.dg hys w).1 = lb b (𝔤.dgb hyb b w).1 := fun b w => 𝔤.toVarGerm.value_dg hys hyb (hval) (hev b) hl (hlb b) w
  -- the kernels at the parts
  have hs : ∀ b, Surjective (Sb b) := fun b => (hLb b).surjective (hsur b)
  have hfin : ∀ b, FiniteDimensional ℝ (Orientation.Ker (ptOpr hf _ (hSb b))) := fun b => (ptOpr hf _ (hSb b)).2.finite_ker
  have hk := fun b => (hLb b).ker_values (hfin b) (hlb b) (hdim b) (hvalb b)
  have hm' : ∀ b, m = Module.finrank ℝ (Orientation.Ker (ptOpr hf _ (hSb b))) := fun b => (hk b).1
  have hi := fun b => (hk b).2.1
  have ho := fun b => (hk b).2.2
  -- the operators are related
  have hr : ∀ b w, S (𝔤.dg hys w) = 0 → Sb b (𝔤.dgb hyb b w) = 0 := hrel.ker_part hys hyb hL hLb
  obtain ⟨hs', hi', ho'⟩ := kernel_of_partsL (l ∘L (𝔤.point hys).T.subtypeL) (lb 0 ∘L (𝔤.pointb hyb 0).T.subtypeL) (lb 1 ∘L (𝔤.pointb hyb 1).T.subtypeL)
    hdg hinj (hr 0) (hr 1) (hval' 0) (hval' 1) hA h.fst h'.fst hcom (hs 0) (hs 1) ((hm' 1).symm.trans (hm' 2)) (hfin 1) (hfin 2) (hi 0) (hi 1) (ho 0)
  -- the frames
  choose t ht0 ht1 using fun i => ho' (EuclideanSpace.basisFun (Fin m) ℝ i)
  choose w hw using fun i => hdg (t i)
  have hw0 : ∀ i, S (𝔤.dg hys (w i)) = 0 := fun i => by rw [hw]; exact ht0 i
  have hw1 : ∀ i, l (𝔤.dg hys (w i)).1 = EuclideanSpace.basisFun (Fin m) ℝ i := fun i => by rw [hw]; exact ht1 i
  let v : Fin m → Orientation.Ker (ptOpr hf _ hS) := fun i => ⟨𝔤.dg hys (w i), hw0 i⟩
  let vb : ∀ b, Fin m → Orientation.Ker (ptOpr hf _ (hSb b)) := fun b i => ⟨𝔤.dgb hyb b (w i), hr b _ (hw0 i)⟩
  have hbas : LinearIndependent ℝ fun i => EuclideanSpace.basisFun (Fin m) ℝ i := (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.linearIndependent
  have hv : LinearIndependent ℝ v := by
    refine LinearIndependent.of_comp (((l ∘L (𝔤.point hys).T.subtypeL : ↥(𝔤.point hys).T →L[ℝ] EuclideanSpace ℝ (Fin m)) : ↥(𝔤.point hys).T →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ∘ₗ Submodule.subtype _) ?_
    convert hbas using 1
    exact funext hw1
  have hvb : ∀ b, LinearIndependent ℝ (vb b) := fun b => by
    refine LinearIndependent.of_comp (((lb b ∘L (𝔤.pointb hyb b).T.subtypeL : ↥(𝔤.pointb hyb b).T →L[ℝ] EuclideanSpace ℝ (Fin m)) : ↥(𝔤.pointb hyb b).T →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ∘ₗ Submodule.subtype _) ?_
    convert hbas using 1
    exact funext fun i => (hval' b (w i)).symm.trans (hw1 i)
  have hn : m = Module.finrank ℝ (Orientation.Ker (ptOpr hf _ hS)) := by
    let ψ : Orientation.Ker (ptOpr hf _ hS) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := ((l ∘L (𝔤.point hys).T.subtypeL : ↥(𝔤.point hys).T →L[ℝ] EuclideanSpace ℝ (Fin m)) : ↥(𝔤.point hys).T →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ∘ₗ Submodule.subtype _
    have h1 : Bijective ψ := ⟨(injective_iff_map_eq_zero ψ).2 fun v hv => Subtype.ext (hi' v.1 v.2 hv), fun u => (ho' u).elim fun v h => ⟨⟨v, h.1⟩, h.2⟩⟩
    exact finrank_euclideanSpace_fin.symm.trans (LinearEquiv.ofBijective ψ h1).finrank_eq.symm
  -- the orientations and the signs
  have hex : ∀ {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {T : FredholmOp E' F'} (r r' : Or T), ∃ j, r = sgn j r' := fun r r' => by
    rcases eq_or_eq_sgn r' r with h | h
    exacts [⟨0, h.trans (sgn_of_even Even.zero _).symm⟩, ⟨1, h⟩]
  obtain ⟨j, hj⟩ := hex (readOr hf hys o hS) (kerOr (T := ptOpr hf _ hS) hs' hv hn)
  choose jb hjb using fun b => hex (readOr hf (hyb b) (ob b) (hSb b)) (kerOr (T := ptOpr hf _ (hSb b)) (hs b) (hvb b) (hm' b))
  have hpar := even_of_split h h' k hq hcom hs' (hs 0) (hs 1) (hs 2) hv hn (hvb 0) (hm' 0) (hvb 1) (hm' 1) (hvb 2) (hm' 2) (fun i => hA (w i)) (fun i => hA₂ (w i)) hj (hjb 0) (hjb 1) (hjb 2)
  obtain ⟨d1, d2⟩ := frameDeg_linOr hf hys o hS hL hs' hsec hl hv hn hw1 hj
  have db := fun b => frameDeg_linOr hf (hyb b) (ob b) (hSb b) (hLb b) (hs b) hsec (hlb b) (hvb b) (hm' b) (fun i => (hval' b (w i)).symm.trans (hw1 i)) (hjb b)
  refine ⟨d1, fun b => (db b).1, Rat.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [d2, (db 0).2, (db 1).2, (db 2).2, ← pow_add, ← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  clear * - hpar
  grind

end Four

/-! ## 4. The signs at the blocks -/

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {m : ℕ} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

/-- **The product rule for the signs at the blocks `b₁ ⊔ c ⊔ b₂`, `b₁ ⊔ c`, `b₂ ⊔ c`, `c`**: `ε(x) = (-1)^{s + s'} ε(x₀) ε(x₁) ε(x₂)`, if the orientations have the block forms `h`, `h'` with the signs `(-1)^s`, `(-1)^{s'}`, the second parts agree, the operators at the parts are onto and the values of the marked sphere
map their kernels isomorphically, and a variation which is `0` on both parts `b₁ ⊔ c`, `b₂ ⊔ c` is `0`. That the operator at `x` is onto, with a kernel of the dimension `m`, is a consequence. -/
theorem blockSignOf_four {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (_ : 0 < m) (hsec : R.S.A.B.HasScPlusSectionsThrough) (o : DecoOrientation hF bp)
    {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} {h₁ : α.data.IsPart W₁ 0 0} {h₂ : α.data.IsPart W₂ 0 0} {hc : α.data.IsPart (W₁ ∩ W₂) 0 0} (hmark : α.data.sphereMark ⊆ W₁ ∩ W₂)
    {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : Fin 3 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G} (hg : IsCommonGerm h₁ h₂ hc T Tb 𝔤.toVarGerm)
    (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (hdg : Surjective (𝔤.dg hys))
    (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (eb : ∀ b, Deco bp ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))))
    {L : Op R x} {Lb : ∀ b, Op R (xb b)} (hrel : 𝔤.toVarGerm.Related L Lb) {S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} (hS : S ∈ (𝔤.point hys).linSet R.F) (hL : Reads (𝔤.point hys) L S)
    {Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F) (hLb : ∀ b, Reads (𝔤.pointb hyb b) (Lb b) (Sb b))
    (hsur : ∀ b, Surjective (Lb b)) (hdim : ∀ b, Module.finrank ℝ (LinearMap.ker (Lb b)) = m) (hval : ∀ b, dMark R hΦ '' kerCarrier (Lb b) = univ)
    -- the block form of the operator at `x` over the one at `x₀`, and of the one at `x₁` over the one at `x₂`
    {Z₁ G₁ Y₁ H₁ Z₀ G₀ Y₂ H₂ : Type} [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [CompleteSpace Z₀] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    {T₁ : FredholmOp Z₁ G₁} {T₀ : FredholmOp Z₀ G₀} {P₁ : FredholmOp Y₁ H₁} {q₁ : Or P₁} {P₂ : FredholmOp Y₂ H₂} {q₂ : Or P₂} {A : ↥(𝔤.point hys).T ≃L[ℝ] Z₁ × Y₁} {Γ : ↥(𝔤.point hys).K ≃L[ℝ] G₁ × H₁} {a₁ : ↥(𝔤.pointb hyb 0).T ≃L[ℝ] Z₁} {g₁ : ↥(𝔤.pointb hyb 0).K ≃L[ℝ] G₁} {s : ℕ}
    {A₂ : ↥(𝔤.pointb hyb 1).T ≃L[ℝ] Z₀ × Y₂} {Γ₂ : ↥(𝔤.pointb hyb 1).K ≃L[ℝ] G₀ × H₂} {a₀ : ↥(𝔤.pointb hyb 2).T ≃L[ℝ] Z₀} {g₀ : ↥(𝔤.pointb hyb 2).K ≃L[ℝ] G₀} {s' : ℕ}
    (h : Orientation.IsSplit (ptOpr hF.2 _ hS) (readOr hF.2 hys (o x T e hys) hS) (ptOpr hF.2 _ (hSb 0)) (readOr hF.2 (hyb 0) (o (xb 0) (Tb 0) (eb 0) (hyb 0)) (hSb 0)) T₁ P₁ q₁ A Γ a₁ g₁ s)
    (h' : Orientation.IsSplit (ptOpr hF.2 _ (hSb 1)) (readOr hF.2 (hyb 1) (o (xb 1) (Tb 1) (eb 1) (hyb 1)) (hSb 1)) (ptOpr hF.2 _ (hSb 2)) (readOr hF.2 (hyb 2) (o (xb 2) (Tb 2) (eb 2) (hyb 2)) (hSb 2)) T₀ P₂ q₂ A₂ Γ₂ a₀ g₀ s')
    (hA : ∀ w, a₁ (𝔤.dgb hyb 0 w) = (A (𝔤.dg hys w)).1) (hA₂ : ∀ w, a₀ (𝔤.dgb hyb 2 w) = (A₂ (𝔤.dgb hyb 1 w)).1)
    {Θ : Y₁ ≃L[ℝ] Y₂} {Λ : H₁ ≃L[ℝ] H₂} (k : Orientation.Near Θ Λ P₁ P₂) (hq : glue k q₁ = q₂) (hcom : ∀ t t', (A t).1 = 0 → (A₂ t').1 = 0 → (A₂ t').2 = Θ (A t).2 → (Γ₂ (Sb 1 t')).2 = Λ (Γ (S t)).2)
    (hinj : ∀ w, 𝔤.dgb hyb 0 w = 0 → 𝔤.dgb hyb 1 w = 0 → 𝔤.dg hys w = 0) :
    blockSignOf hΦ o x T e L = (-1) ^ (s + s') * blockSignOf hΦ o (xb 0) (Tb 0) (eb 0) (Lb 0) * blockSignOf hΦ o (xb 1) (Tb 1) (eb 1) (Lb 1) * blockSignOf hΦ o (xb 2) (Tb 2) (eb 2) (Lb 2) := by
  obtain ⟨d, db, e₀⟩ := frameDeg_four hF.2 hsec (isScSmoothMap_markVal (R := R) hΦ) (hg.markVal_eq hmark Φ) hys hyb hdg (o x T e hys) (fun b => o (xb b) (Tb b) (eb b) (hyb b)) hrel hS hL hSb hLb hsur hdim hval h h' hA hA₂ k hq hcom hinj
  have h1 := (MarkedPerturbation.blockSignOf_eq (T := T) (d := e) hΦ o hys L).1 d
  have h2 := fun b => (MarkedPerturbation.blockSignOf_eq (T := Tb b) (d := eb b) hΦ o (hyb b) (Lb b)).1 (db b)
  exact h1.trans (e₀.trans (by rw [h2 0, h2 1, h2 2]; rfl))

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["kernel_of_parts", "kernel_of_partsL", "value_dg", "ker_part", "ker_values", "frameDeg_four", "blockSignOf_four"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
