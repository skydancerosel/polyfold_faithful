import SFT.Building.SplitDeformation
import SFT.Building.MultiSurface

/-!
# Forms, vector fields and `H¹` under holomorphic open embeddings

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1: the space `H¹(α) = Ω^{0,1}(S, j) / ∂̄ Γ₀(Z)` and the action of the isomorphisms.

* `HolEmb k' k`: a holomorphic open embedding `f : (M', k') → (M, k)` with a map `g` which inverts it.
* `HolEmb.pullΩ`: `(f^* A)(y) = (Tf)⁻¹ A(f(y)) Tf`; `HolEmb.pullH`: the induced map `H¹(M, Z) → H¹(M', Z')`, if `f(Z') ⊆ Z`; `pullΩ_comp`, `pullH_comp`, `pullΩ_congr`, `pullH_congr`: it is functorial and depends
  on `f` only.
* `HolEmb.extΩ`, `HolEmb.exists_extV`: extension by zero, if the image is closed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Complex
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {M M' M'' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M'] [TopologicalSpace M''] [ChartedSpace E2 M''] [IsManifold 𝓘(ℝ, E2) ∞ M'']

/-! ## 1. Smoothness at a point -/

/-- The derivative as a linear map of `E2`. -/
def tf (f : M' → M) (y : M') : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y

/-- Smoothness of a field of endomorphisms at a point. -/
def SmoothFieldAt (A : M → E2 →L[ℝ] E2) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id A x) x

/-- Smoothness of a vector field at a point. -/
def SmoothVFAt (ξ : M → E2) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => tangentCoordChange 𝓘(ℝ, E2) y x y (ξ y)) x

theorem SmoothFieldAt.congr {A B : M → E2 →L[ℝ] E2} {x : M} (hA : SmoothFieldAt A x) (h : B =ᶠ[𝓝 x] A) : SmoothFieldAt B x :=
  ContMDiffAt.congr_of_eventuallyEq hA (h.mono fun y hy => by simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, hy])

theorem SmoothVFAt.congr {ξ η : M → E2} {x : M} (h' : SmoothVFAt ξ x) (h : η =ᶠ[𝓝 x] ξ) : SmoothVFAt η x :=
  ContMDiffAt.congr_of_eventuallyEq h' (h.mono fun y hy => by simp only [hy])

/-- Reading an endomorphism in coordinates depends on the point of the target only. -/
theorem inCoordinates_congr (y₀ y : M') {a : M'} (h : a = y) (L : E2 →L[ℝ] E2) :
    ContinuousLinearMap.inCoordinates E2 (TangentSpace 𝓘(ℝ, E2)) E2 (TangentSpace 𝓘(ℝ, E2)) y₀ y y₀ y (L : TangentSpace 𝓘(ℝ, E2) y →L[ℝ] TangentSpace 𝓘(ℝ, E2) y) =
      ContinuousLinearMap.inCoordinates E2 (TangentSpace 𝓘(ℝ, E2)) E2 (TangentSpace 𝓘(ℝ, E2)) y₀ y y₀ a (L : TangentSpace 𝓘(ℝ, E2) y →L[ℝ] TangentSpace 𝓘(ℝ, E2) a) := by
  subst h; rfl

section Conj

variable {f : M' → M} {g : M → M'} {y₀ : M'} (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f y₀) (hg : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g (f y₀)) (hgf : ∀ᶠ y in 𝓝 y₀, g (f y) = y)
include hf hg hgf

theorem contMDiffAt_tf_inv : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (fun y => g (f y)) (fun y => tf g (f y)) y₀) y₀ := by
  refine ContMDiffAt.mfderiv (n := ∞) (fun _ => g) f ?_ hf (by simp)
  exact ContMDiffAt.comp (y₀, f y₀) hg contMDiffAt_snd

/-- **The field `Tg ∘ A ∘ Tf` is smooth**, for a local diffeomorphism `f` with the inverse `g`. -/
theorem smoothFieldAt_conj {A : M → E2 →L[ℝ] E2} (hA : SmoothFieldAt A (f y₀)) : SmoothFieldAt (fun y => (tf g (f y)).comp ((A (f y)).comp (tf f y))) y₀ := by
  have h1 := contMDiffAt_tf_inv hf hg hgf
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) f f (fun y => A (f y)) y₀) y₀ := ContMDiffAt.comp y₀ hA hf
  have h3 := hf.mfderiv_const (m := ∞) (by simp)
  refine ContMDiffAt.congr_of_eventuallyEq (h1.clm_comp (h2.clm_comp h3)) ?_
  have c2 : ContinuousAt (fun y => g (f y)) y₀ := continuousAt_id.congr (hgf.mono fun y hy => hy.symm)
  have e1 := inTC_clm_comp (f := (id : M' → M')) (g := f) (h := fun y => g (f y)) continuousAt_id hf.continuousAt c2 (fun y => tf g (f y)) (fun y => (A (f y)).comp (tf f y))
  have e2 := inTC_clm_comp (f := (id : M' → M')) (g := f) (h := f) continuousAt_id hf.continuousAt hf.continuousAt (fun y => A (f y)) (fun y => tf f y)
  filter_upwards [e1, e2, hgf] with y a1 a2 a3
  rw [a2] at a1
  refine Eq.trans ?_ a1
  simp only [inTangentCoordinates, hgf.self_of_nhds, id]
  exact inCoordinates_congr y₀ y a3 _

theorem smoothVFAt_conj {ξ : M → E2} (hξ : SmoothVFAt ξ (f y₀)) : SmoothVFAt (fun y => tf g (f y) (ξ (f y))) y₀ := by
  have h1 := contMDiffAt_tf_inv hf hg hgf
  have h2 := ContMDiffAt.comp y₀ hξ hf
  refine ContMDiffAt.congr_of_eventuallyEq (h1.clm_apply h2) ?_
  have c2 : ContinuousAt (fun y => g (f y)) y₀ := continuousAt_id.congr (hgf.mono fun y hy => hy.symm)
  filter_upwards [inTC_clm_apply (f := f) (g := fun y => g (f y)) hf.continuousAt c2 (fun y => tf g (f y)) (fun y => ξ (f y)), hgf] with y a1 a3
  refine Eq.trans ?_ a1
  simp only [a3, hgf.self_of_nhds]

theorem tf_inv_tf (v : E2) : tf g (f y₀) (tf f y₀ v) = v := by
  have h := mfderiv_comp y₀ (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have e : g ∘ f =ᶠ[𝓝 y₀] id := hgf
  rw [e.mfderiv_eq, mfderiv_id] at h
  exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h).symm

end Conj

/-! ## 2. Holomorphic open embeddings -/

/-- **A holomorphic open embedding** `f : (M', k') → (M, k)`, with a map `g : M → M'` such that `g ∘ f = id`. -/
structure HolEmb (k' : AlmostComplexStructure E2 M') (k : AlmostComplexStructure E2 M) where
  f : M' → M
  g : M → M'
  emb : IsOpenEmbedding f
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f
  smooth_g : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g (f y)
  left : ∀ y, g (f y) = y
  holo : ∀ y v, tf f y (k'.J y v) = k.J (f y) (tf f y v)

theorem tf_comp {f : M' → M} {h : M'' → M'} {y : M''} (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (h y)) (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y) (v : E2) :
    tf (fun z => f (h z)) y v = tf f (h y) (tf h y v) := congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_comp y hf hh)

namespace HolEmb

variable {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'} {k'' : AlmostComplexStructure E2 M''}

/-- A holomorphic diffeomorphism. -/
abbrev ofDiffeo {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M' M ∞} (h : IsHolDiffeo g k' k) : HolEmb k' k where
  f := g
  g := g.symm
  emb := g.toHomeomorph.isOpenEmbedding
  smooth := g.contMDiff
  smooth_g _ := g.symm.contMDiffAt
  left := g.symm_apply_apply
  holo := h.apply

/-- The composition. -/
abbrev comp (e : HolEmb k' k) (e' : HolEmb k'' k') : HolEmb k'' k where
  f y := e.f (e'.f y)
  g x := e'.g (e.g x)
  emb := e.emb.comp e'.emb
  smooth := e.smooth.comp e'.smooth
  smooth_g y := by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e'.g (e.g (e.f (e'.f y))) := by rw [e.left]; exact e'.smooth_g y
    exact h1.comp _ (e.smooth_g _)
  left y := by rw [e.left, e'.left]
  holo y v := by
    have h := fun v => tf_comp (y := y) ((e.smooth _).mdifferentiableAt (by simp)) ((e'.smooth y).mdifferentiableAt (by simp)) v
    rw [h, h, e'.holo, e.holo]

/-- The inclusion of an open set which is not empty. -/
def ofOpens [T2Space M] (k : AlmostComplexStructure E2 M) (U : Opens M) (p : U) : HolEmb (opensACS k U) k where
  f := Subtype.val
  g := fun x => open Classical in if h : x ∈ U then ⟨x, h⟩ else p
  emb := U.isOpen.isOpenEmbedding_subtypeVal
  smooth := contMDiff_subtype_val
  smooth_g y := by
    refine contMDiffAt_subtype_iff.1 ?_
    refine (contMDiffAt_id (M := U)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact dif_pos z.2
  left y := dif_pos y.2
  holo y v := by
    have h : tf (Subtype.val : U → M) y = ContinuousLinearMap.id ℝ E2 := mfderiv_opens_val y
    rw [h]; rfl

variable (e : HolEmb k' k)

theorem inj : Injective e.f := e.emb.injective

theorem tg_tf (y : M') (v : E2) : tf e.g (e.f y) (tf e.f y v) = v := tf_inv_tf (e.smooth y) (e.smooth_g y) (Eventually.of_forall e.left) v

theorem right (y : M') : ∀ᶠ x in 𝓝 (e.f y), e.f (e.g x) = x := by
  filter_upwards [e.emb.isOpen_range.mem_nhds ⟨y, rfl⟩] with x hx
  obtain ⟨z, rfl⟩ := hx
  rw [e.left]

theorem tf_tg (y : M') (v : E2) : tf e.f y (tf e.g (e.f y) v) = v := by
  have h := tf_inv_tf (f := e.g) (g := e.f) (y₀ := e.f y) (e.smooth_g y) (e.smooth _) (e.right y) v
  rwa [e.left] at h

theorem tf_inj (y : M') : Injective (tf e.f y) := LeftInverse.injective (e.tg_tf y)

theorem holo_g (y : M') (v : E2) : tf e.g (e.f y) (k.J (e.f y) v) = k'.J y (tf e.g (e.f y) v) := by
  refine e.tf_inj y ?_
  rw [e.tf_tg, e.holo, e.tf_tg]

/-! ## 3. Forms -/

/-- **The form `f^* A = (Tf)⁻¹ ∘ A ∘ Tf`.** -/
def pullΩ : Omega01 k →ₗ[ℂ] Omega01 k' where
  toFun A := Omega01.mk (fun y => (tf e.g (e.f y)).comp ((A.val (e.f y)).comp (tf e.f y)))
    (fun y => smoothFieldAt_conj (e.smooth y) (e.smooth_g y) (Eventually.of_forall e.left) (A.smooth (e.f y))) fun y v => by
      change tf e.g (e.f y) (A.val (e.f y) (tf e.f y (k'.J y v))) = -k'.J y (tf e.g (e.f y) (A.val (e.f y) (tf e.f y v)))
      rw [e.holo, A.anti, map_neg, e.holo_g]
  map_add' A B := Omega01.ext fun y v => map_add (tf e.g (e.f y)) _ _
  map_smul' z A := Omega01.ext fun y v => by
    change tf e.g (e.f y) (z.re • A.val (e.f y) (tf e.f y v) + z.im • k.J (e.f y) (A.val (e.f y) (tf e.f y v))) =
      z.re • tf e.g (e.f y) (A.val (e.f y) (tf e.f y v)) + z.im • k'.J y (tf e.g (e.f y) (A.val (e.f y) (tf e.f y v)))
    rw [map_add, map_smul, map_smul, e.holo_g]

theorem pullΩ_apply (A : Omega01 k) (y : M') (v : E2) : (e.pullΩ A).val y v = tf e.g (e.f y) (A.val (e.f y) (tf e.f y v)) := rfl

/-- The characterization of `f^* A`. -/
theorem tf_pullΩ (A : Omega01 k) (y : M') (v : E2) : tf e.f y ((e.pullΩ A).val y v) = A.val (e.f y) (tf e.f y v) := e.tf_tg _ _

theorem pullΩ_congr {e e' : HolEmb k' k} (h : ∀ y, e.f y = e'.f y) (A : Omega01 k) : e.pullΩ A = e'.pullΩ A := Omega01.ext fun y v => by
  have h1 : e.f = e'.f := funext h
  refine e'.tf_inj y ?_
  have h2 := e.tf_pullΩ A y v
  rw [h1] at h2
  exact h2.trans (e'.tf_pullΩ A y v).symm

theorem pullΩ_comp (e' : HolEmb k'' k') (A : Omega01 k) : (e.comp e').pullΩ A = e'.pullΩ (e.pullΩ A) := Omega01.ext fun y v => by
  have h := fun v => tf_comp (f := e.f) (h := e'.f) (y := y) ((e.smooth _).mdifferentiableAt (by simp)) ((e'.smooth y).mdifferentiableAt (by simp)) v
  refine (e.comp e').tf_inj y (((e.comp e').tf_pullΩ A y v).trans ?_)
  refine Eq.trans ?_ (h _).symm
  rw [e'.tf_pullΩ, e.tf_pullΩ]
  exact congrArg (A.val (e.f (e'.f y))) (h v)

theorem pullΩ_eq_zero {A : Omega01 k} {y : M'} (h : A.val (e.f y) = 0) : (e.pullΩ A).val y = 0 := by
  ext1 v
  rw [pullΩ_apply, h]; simp

theorem push_eq_pull {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M' M ∞} (h : IsHolDiffeo g k' k) (A : Omega01 k') : Omega01.push h A = (ofDiffeo h.symm).pullΩ A := rfl

/-! ## 4. Vector fields and `H¹` -/

/-- The vector field `f^* ξ`. -/
def pullV (ξ : M → E2) (y : M') : E2 := tf e.g (e.f y) (ξ (e.f y))

theorem pullV_mem {Z : Set M} {Z' : Set M'} (hZ : MapsTo e.f Z' Z) {ξ : M → E2} (hξ : ξ ∈ Gamma0 Z) : e.pullV ξ ∈ Gamma0 Z' :=
  ⟨fun y => smoothVFAt_conj (e.smooth y) (e.smooth_g y) (Eventually.of_forall e.left) (hξ.1 (e.f y)), fun y hy => by rw [pullV, hξ.2 _ (hZ hy), map_zero]⟩

/-- A holomorphic chart of `M` composed with the embedding. -/
theorem holChart_comp {ψ : OpenPartialHomeomorph M ℂ} (hψ : HolChart k ψ) {y : M'} (hy : e.f y ∈ ψ.source) :
    ∃ φ : OpenPartialHomeomorph M' ℂ, HolChart k' φ ∧ y ∈ φ.source ∧ (∀ z, φ z = ψ (e.f z)) ∧ ∀ z, z ∈ φ.source ↔ e.f z ∈ ψ.source := by
  have : Nonempty M' := ⟨y⟩
  set c := e.emb.toOpenPartialHomeomorph with hc
  have hc1 : ∀ z, c z = e.f z := fun _ => rfl
  have hsrc : ∀ z, z ∈ (c ≫ₕ ψ).source ↔ e.f z ∈ ψ.source := fun z => by
    rw [OpenPartialHomeomorph.trans_source, IsOpenEmbedding.toOpenPartialHomeomorph_source]; simp [hc1]
  have hsym : ∀ x ∈ c.target, c.symm x = e.g x := fun x hx => by
    refine e.inj ?_
    have h1 : e.f (c.symm x) = x := c.right_inv hx
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hx
    obtain ⟨z, rfl⟩ := hx
    rw [h1, e.left]
  refine ⟨c ≫ₕ ψ, ⟨fun z hz => ?_, fun w hw => ?_, fun z hz v => ?_⟩, (hsrc y).2 hy, fun _ => rfl, hsrc⟩
  · exact (hψ.smooth _ ((hsrc z).1 hz)).comp z (e.smooth z)
  · rw [OpenPartialHomeomorph.trans_target] at hw
    have h1 : ψ.symm w ∈ c.target := hw.2
    have h2 := h1
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at h2
    obtain ⟨z, hz⟩ := h2
    have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e.g (ψ.symm w) := by rw [← hz]; exact e.smooth_g z
    refine (h3.comp w (hψ.smooth_symm w hw.1)).congr_of_eventuallyEq ?_
    filter_upwards [(ψ.continuousAt_symm hw.1).preimage_mem_nhds (c.open_target.mem_nhds h1)] with w' hw'
    exact hsym _ hw'
  · have h1 : ∀ w, dC (c ≫ₕ ψ) z w = dC ψ (e.f z) (tf e.f z w) := fun w => congrArg (fun L : E2 →L[ℝ] ℂ => L w)
      (mfderiv_comp z ((hψ.smooth _ ((hsrc z).1 hz)).mdifferentiableAt (by simp)) ((e.smooth z).mdifferentiableAt (by simp)))
    rw [h1, h1, e.holo, hψ.holo _ ((hsrc z).1 hz)]

end HolEmb

/-! ## 5. The operator `∂̄` on closed surfaces -/

section Surface

variable {X X' X'' : NodalSurface 0} {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 X'.S} {k'' : AlmostComplexStructure E2 X''.S}

/-- The equation `A = ∂̄ ξ` at a point may be read in one chart. -/
theorem isDbar_of_charts {ξ : X.S → E2} (hξ : SmoothVectorField ξ) {A : X.S → E2 →L[ℝ] E2}
    (h : ∀ x, ∃ φ, HolChart k φ ∧ x ∈ φ.source ∧ ∀ v, 2 * dC φ x (A x v) = dC (readVF φ ξ) x v + I * dC (readVF φ ξ) x (k.J x v)) : IsDbar k ξ A := fun φ hφ x hx v => by
  obtain ⟨φ₀, h1, h2, h3⟩ := h x
  exact readVF_transition h1 hφ hξ h2 hx v _ (h3 v)

namespace HolEmb

variable (e : HolEmb k' k)

theorem dbar_read {ξ : X.S → E2} (hξ : SmoothVectorField ξ) {φ : OpenPartialHomeomorph X'.S ℂ} {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : HolChart k ψ) (h1 : ∀ z, φ z = ψ (e.f z))
    (h2 : ∀ z ∈ φ.source, e.f z ∈ ψ.source) {y : X'.S} (hy : y ∈ φ.source) :
    (∀ w, dC φ y w = dC ψ (e.f y) (tf e.f y w)) ∧ ∀ w, dC (readVF φ (e.pullV ξ)) y w = dC (readVF ψ ξ) (e.f y) (tf e.f y w) := by
  have a : ∀ z ∈ φ.source, ∀ w, dC φ z w = dC ψ (e.f z) (tf e.f z w) := fun z hz w => by
    have e1 : (φ : X'.S → ℂ) = ψ ∘ e.f := funext h1
    rw [e1]
    exact congrArg (fun L : E2 →L[ℝ] ℂ => L w) (mfderiv_comp z ((hψ.smooth _ (h2 z hz)).mdifferentiableAt (by simp)) ((e.smooth z).mdifferentiableAt (by simp)))
  refine ⟨a y hy, fun w => ?_⟩
  have b : readVF φ (e.pullV ξ) =ᶠ[𝓝 y] readVF ψ ξ ∘ e.f := by
    filter_upwards [φ.open_source.mem_nhds hy] with z hz
    change dC φ z (tf e.g (e.f z) (ξ (e.f z))) = dC ψ (e.f z) (ξ (e.f z))
    rw [a z hz, e.tf_tg]
  rw [dC_congr b]
  exact congrArg (fun L : E2 →L[ℝ] ℂ => L w) (mfderiv_comp y (mdiffAt_readVF hψ hξ (h2 y hy)) ((e.smooth y).mdifferentiableAt (by simp)))

/-- `∂̄` commutes with holomorphic embeddings. -/
theorem isDbar_pull {ξ : X.S → E2} (hξ : SmoothVectorField ξ) {A : Omega01 k} (h : IsDbar k ξ A.val) : IsDbar k' (e.pullV ξ) (e.pullΩ A).val := by
  refine isDbar_of_charts (e.pullV_mem (Z := ∅) (Z' := ∅) (mapsTo_empty _ _) ⟨hξ, fun _ h => h.elim⟩).1 fun y => ?_
  obtain ⟨ψ, h1, h2⟩ := exists_holChart X k (e.f y)
  obtain ⟨φ, a1, a2, a3, a4⟩ := e.holChart_comp h1 h2
  obtain ⟨b1, b2⟩ := e.dbar_read hξ h1 a3 (fun z hz => (a4 z).1 hz) a2
  refine ⟨φ, a1, a2, fun v => ?_⟩
  rw [b1, b2, b2, e.tf_pullΩ, e.holo]
  exact h ψ h1 _ h2 _

variable {Z : Set X.S} {Z' : Set X'.S} {Z'' : Set X''.S}

/-- **The map `f^* : H¹(S, Z) → H¹(S', Z')`**, for `f(Z') ⊆ Z`. -/
def pullH (hZ : MapsTo e.f Z' Z) : H1 k Z →ₗ[ℂ] H1 k' Z' :=
  (imDbar k Z).mapQ (imDbar k' Z') e.pullΩ (by
    rintro A ⟨ξ, hξ, h⟩
    exact ⟨e.pullV ξ, e.pullV_mem hZ hξ, e.isDbar_pull hξ.1 h⟩)

theorem pullH_mk (hZ : MapsTo e.f Z' Z) (A : Omega01 k) : e.pullH hZ (H1.mk k Z A) = H1.mk k' Z' (e.pullΩ A) := rfl

theorem pullH_congr {e e' : HolEmb k' k} (h : ∀ y, e.f y = e'.f y) (hZ : MapsTo e.f Z' Z) (hZ' : MapsTo e'.f Z' Z) (a : H1 k Z) : e.pullH hZ a = e'.pullH hZ' a := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
  exact congrArg (H1.mk k' Z') (pullΩ_congr h A)

theorem pullH_comp (e' : HolEmb k'' k') (hZ : MapsTo e.f Z' Z) (hZ' : MapsTo e'.f Z'' Z') (h : MapsTo (e.comp e').f Z'' Z) (a : H1 k Z) :
    (e.comp e').pullH h a = e'.pullH hZ' (e.pullH hZ a) := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
  exact congrArg (H1.mk k'' Z'') (e.pullΩ_comp e' A)

theorem map_eq_pull {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X'.S X.S ∞} (h : IsHolDiffeo g k' k) (hZ : MapsTo g.symm Z Z') (a : H1 k' Z') :
    H1.map h hZ a = (ofDiffeo h.symm).pullH hZ a := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
  rfl

end HolEmb

end Surface

/-! ## 6. Extension by zero -/

namespace HolEmb

variable {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'} (e : HolEmb k' k) (hc : IsClosed (range e.f))
include hc

open Classical in
/-- **Extension by zero** of a form on `M'`, if the image is closed. -/
def extΩ (A : Omega01 k') : Omega01 k :=
  Omega01.mk (fun x => if x ∈ range e.f then (tf e.f (e.g x)).comp ((A.val (e.g x)).comp (tf e.g x)) else 0)
    (fun x => by
      by_cases hx : x ∈ range e.f
      · obtain ⟨y, rfl⟩ := hx
        have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e.f (e.g (e.f y)) := e.smooth _
        refine SmoothFieldAt.congr (smoothFieldAt_conj (f := e.g) (g := e.f) (e.smooth_g y) h1 (e.right y) (A.smooth (e.g (e.f y)))) ?_
        filter_upwards [e.emb.isOpen_range.mem_nhds ⟨y, rfl⟩] with x hx
        exact if_pos hx
      · refine SmoothFieldAt.congr (smoothField_zero x) ?_
        filter_upwards [hc.isOpen_compl.mem_nhds hx] with x hx
        exact if_neg hx)
    fun x v => by
      by_cases hx : x ∈ range e.f
      · obtain ⟨y, rfl⟩ := hx
        rw [if_pos ⟨y, rfl⟩]
        change tf e.f (e.g (e.f y)) (A.val (e.g (e.f y)) (tf e.g (e.f y) (k.J (e.f y) v))) = -k.J (e.f y) (tf e.f (e.g (e.f y)) (A.val (e.g (e.f y)) (tf e.g (e.f y) v)))
        rw [e.holo_g, e.left, A.anti, map_neg, e.holo]
      · rw [if_neg hx]; simp

theorem extΩ_apply (A : Omega01 k') (y : M') (v : E2) : (e.extΩ hc A).val (e.f y) (tf e.f y v) = tf e.f y (A.val y v) := by
  classical
  change (if e.f y ∈ range e.f then (tf e.f (e.g (e.f y))).comp ((A.val (e.g (e.f y))).comp (tf e.g (e.f y))) else 0) _ = _
  rw [if_pos ⟨y, rfl⟩]
  change tf e.f (e.g (e.f y)) (A.val (e.g (e.f y)) (tf e.g (e.f y) (tf e.f y v))) = _
  rw [e.tg_tf, e.left]

theorem pull_extΩ (A : Omega01 k') : e.pullΩ (e.extΩ hc A) = A := Omega01.ext fun y v =>
  e.tf_inj y (((e.tf_pullΩ _ y v)).trans (e.extΩ_apply hc A y v))

theorem extΩ_off (A : Omega01 k') {x : M} (hx : x ∉ range e.f) : (e.extΩ hc A).val x = 0 := by
  classical exact if_neg hx

/-- Extension by zero of a vector field. -/
theorem exists_extV {Z : Set M} {ξ : M' → E2} (hξ : ξ ∈ Gamma0 (e.f ⁻¹' Z)) : ∃ η ∈ Gamma0 Z, (∀ y, η (e.f y) = tf e.f y (ξ y)) ∧ ∀ x ∉ range e.f, η x = 0 := by
  classical
  refine ⟨fun x => if x ∈ range e.f then tf e.f (e.g x) (ξ (e.g x)) else 0, ⟨fun x => ?_, fun x hx => ?_⟩, fun y => ?_, fun x hx => if_neg hx⟩
  · by_cases hx : x ∈ range e.f
    · obtain ⟨y, rfl⟩ := hx
      have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e.f (e.g (e.f y)) := e.smooth _
      refine SmoothVFAt.congr (smoothVFAt_conj (f := e.g) (g := e.f) (e.smooth_g y) h1 (e.right y) (hξ.1 (e.g (e.f y)))) ?_
      filter_upwards [e.emb.isOpen_range.mem_nhds ⟨y, rfl⟩] with x hx
      exact if_pos hx
    · refine SmoothVFAt.congr (smoothVectorField_zero x) ?_
      filter_upwards [hc.isOpen_compl.mem_nhds hx] with x hx
      exact if_neg hx
  · by_cases h : x ∈ range e.f
    · obtain ⟨y, rfl⟩ := h
      refine (if_pos ⟨y, rfl⟩).trans ?_
      rw [e.left, hξ.2 y hx, map_zero]
    · exact if_neg h
  · change (if e.f y ∈ range e.f then _ else _) = _
    rw [if_pos ⟨y, rfl⟩, e.left]

end HolEmb

end SFT
