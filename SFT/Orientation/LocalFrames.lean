import SFT.Orientation.CoordSwap
import SFT.Orientation.SurfaceIso

/-!
# Frames and cut-off functions under a local isomorphism of surfaces

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`X'` is a surface which agrees with `X` near some of the punctures, for example the surface which one obtains from `X` by gluing at other punctures. `τ` is the holomorphic map from the open subset of `X'` where they agree to `X`.

* `SurfLoc`: the map `τ`, where the points with weights, the bundles and the terms of order zero correspond to each other.
* `SurfLoc.shr`: the restriction to the points with `τ y ∈ N`.
* `SurfLoc.ds_eq`: `τ` takes the vector field `∂_s` to `∂_s`.
* **`SurfLoc.frame`**: a frame at a puncture of `X`, composed with `τ`; `SurfLoc.shift`: its coordinate and the one on `X`.
* `SurfLoc.cut`: a cut-off function composed with `τ`; `Shift.cut_image`: the support of `c ∘ τ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F}

/-! ## 1. The local isomorphism -/

variable (B B' A A') in
/-- **A holomorphic map `τ` from an open subset of `X'` to `X`**, under which the points with weights, the bundles and the terms of order zero correspond to each other. -/
structure SurfLoc where
  τ : OpenPartialHomeomorph X'.S X.S
  smooth : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ τ τ.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ τ.symm τ.target
  hol : ∀ y ∈ τ.source, ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) τ y (X'.j.J y v) : E2) = X.j.J (τ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) τ y v)
  pts : ∀ y ∈ τ.source, (y ∈ W'.pts ↔ τ y ∈ W.pts)
  w : ∀ m, ∀ y ∈ τ.source, y ∈ W'.pts → W'.w m y = W.w m (τ y)
  P : ∀ y ∈ τ.source, y ∉ W'.pts → B'.P y = B.P (τ y)
  K : ∀ y ∈ τ.source, y ∉ W'.pts → B'.K y = B.K (τ y)
  A : ∀ y ∈ τ.source, y ∉ W'.pts → ∀ (v : F) (w : E2), A' y v w = A (τ y) v (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) τ y w)

namespace SurfLoc

variable (a : SurfLoc B B' A A')

/-- The derivative of `τ`. -/
def D (y : X'.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ y

lemma hasD {y : X'.S} (hy : y ∈ a.τ.source) : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ y (a.D y) :=
  (((a.smooth y hy).contMDiffAt (a.τ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The derivative of `τ⁻¹` is the inverse of the one of `τ`. -/
lemma symm_D {y : X'.S} (hy : y ∈ a.τ.source) (w : E2) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm (a.τ y) (a.D y w) : E2) = w := by
  have hz := a.τ.map_source hy
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm (a.τ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm (a.τ y)) := (((a.smooth_symm _ hz).contMDiffAt (a.τ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := h1.comp y (a.hasD hy)
  have h4 : a.τ.symm ∘ a.τ =ᶠ[𝓝 y] id := by
    filter_upwards [a.τ.open_source.mem_nhds hy] with z hz using a.τ.left_inv hz
  have h5 := (h3.congr_of_eventuallyEq h4.symm).mfderiv
  rw [mfderiv_id] at h5
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T w) h5).symm

lemma notMem {y : X'.S} (hy : y ∈ a.τ.source) (hW : y ∉ W'.pts) : a.τ y ∉ W.pts := fun h => hW ((a.pts y hy).2 h)

/-- The identity is an example. -/
def refl (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) : SurfLoc B B A A where
  τ := OpenPartialHomeomorph.refl X.S
  smooth := contMDiffOn_id
  smooth_symm := contMDiffOn_id
  hol y _ v := by
    have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (OpenPartialHomeomorph.refl X.S) y = ContinuousLinearMap.id ℝ E2 := mfderiv_id
    rw [h]; rfl
  pts _ _ := Iff.rfl
  w _ _ _ _ := rfl
  P _ _ _ := rfl
  K _ _ _ := rfl
  A y _ _ v w := by
    have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (OpenPartialHomeomorph.refl X.S) y = ContinuousLinearMap.id ℝ E2 := mfderiv_id
    rw [h]; rfl

/-- **The restriction** to the points with `τ y ∈ N`. -/
def shr {N : Set X.S} (hN : IsOpen N) : SurfLoc B B' A A' where
  τ := a.τ.trans (OpenPartialHomeomorph.ofSet N hN)
  smooth := (a.smooth.mono fun _ h => h.1).congr fun _ _ => rfl
  smooth_symm := (a.smooth_symm.mono fun _ h => h.2).congr fun _ _ => rfl
  hol y hy v := a.hol y hy.1 v
  pts y hy := a.pts y hy.1
  w m y hy := a.w m y hy.1
  P y hy := a.P y hy.1
  K y hy := a.K y hy.1
  A y hy := a.A y hy.1

variable {N : Set X.S} (hN : IsOpen N)

lemma shr_source {y : X'.S} : y ∈ (a.shr hN).τ.source ↔ y ∈ a.τ.source ∧ a.τ y ∈ N := Iff.rfl

lemma shr_target {y : X.S} : y ∈ (a.shr hN).τ.target ↔ y ∈ N ∧ y ∈ a.τ.target := Iff.rfl

lemma shr_apply (y : X'.S) : (a.shr hN).τ y = a.τ y := rfl

lemma shr_symm (y : X.S) : (a.shr hN).τ.symm y = a.τ.symm y := rfl

/-! ## 2. The coordinate `φ ∘ τ` -/

section Chart

variable {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {x' : X'.S}

lemma hasD_chart (hφ : X.IsHolChart φ x) {y : X'.S} (hy : y ∈ a.τ.source) (hs : a.τ y ∈ φ.source) : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (a.τ.trans φ) y ((X.dφ φ (a.τ y)).comp (a.D y)) :=
  (hφ.hasMFDerivAt hs).comp y (a.hasD hy)

theorem isHolChart (hφ : X.IsHolChart φ x) (hx : x' ∈ a.τ.source) (hτ : a.τ x' = x) : X'.IsHolChart (a.τ.trans φ) x' := by
  refine ⟨⟨hx, show a.τ x' ∈ φ.source by rw [hτ]; exact hφ.1⟩, (congrArg φ hτ).trans hφ.2.1, fun y hy => ⟨(a.hasD_chart hφ hy.1 hy.2).mdifferentiableAt, fun v => ?_⟩⟩
  have h1 : ∀ v, X'.dφ (a.τ.trans φ) y v = X.dφ φ (a.τ y) (a.D y v) := fun v => congrArg (fun T : E2 →L[ℝ] ℂ => T v) (a.hasD_chart hφ hy.1 hy.2).mfderiv
  change X'.dφ (a.τ.trans φ) y (X'.j.J y v) = Complex.I * X'.dφ (a.τ.trans φ) y v
  rw [h1, h1, show a.D y (X'.j.J y v) = X.j.J (a.τ y) (a.D y v) from a.hol y hy.1 v]
  exact (hφ.2.2 _ hy.2).2 _

/-- **`τ` takes `∂_s` to `∂_s`.** -/
theorem ds_eq (hφ : X.IsHolChart φ x) (hx : x' ∈ a.τ.source) (hτ : a.τ x' = x) {y : X'.S} (hy : y ∈ a.τ.source) (hs : a.τ y ∈ φ.source) : a.D y (X'.ds (a.τ.trans φ) y) = X.ds φ (a.τ y) := by
  have b1 : X.dφ φ (a.τ y) (a.D y (X'.ds (a.τ.trans φ) y)) = -2 * Real.pi * φ (a.τ y) :=
    (congrArg (fun T : E2 →L[ℝ] ℂ => T _) (a.hasD_chart hφ hy hs).mfderiv).symm.trans ((a.isHolChart hφ hx hτ).dφ_vec ⟨hy, hs⟩ _)
  have b2 := hφ.vec_dφ hs (a.D y (X'.ds (a.τ.trans φ) y))
  rw [b1] at b2; exact b2.symm

/-- `τ ∘ σ_{φ ∘ τ} = σ_φ` where the left side is defined. -/
lemma polar_eq {p : ℝ × ℝ} (hp : X.polar φ p ∈ a.τ.target) : a.τ (X'.polar (a.τ.trans φ) p) = X.polar φ p := a.τ.right_inv hp

/-- The operator in the frame. -/
lemma zoOf_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hφ : X.IsHolChart φ x) (hx : x' ∈ a.τ.source) (hτ : a.τ x' = x) {Λ : X.S → V →L[ℝ] F} {Λ' : X.S → F →L[ℝ] V} {y : X'.S} (hy : y ∈ a.τ.source) (hW : y ∉ W'.pts) (hs : a.τ y ∈ φ.source)
    (hΛ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] F) Λ (a.τ y)) : zoOf B' A' (a.τ.trans φ) (fun y => Λ (a.τ y)) (fun y => Λ' (a.τ y)) y = zoOf B A φ Λ Λ' (a.τ y) := by
  have h1 : X'.d (fun y => Λ (a.τ y)) y = (X.d Λ (a.τ y)).comp (a.D y) := (hΛ.hasMFDerivAt.comp y (a.hasD hy)).mfderiv
  have h2 : ContinuousLinearMap.apply ℝ F (X'.ds (a.τ.trans φ) y) ∘L A' y = ContinuousLinearMap.apply ℝ F (X.ds φ (a.τ y)) ∘L A (a.τ y) := ContinuousLinearMap.ext fun v => by
    rw [← a.ds_eq hφ hx hτ hy hs]; exact a.A y hy hW v _
  rw [zoOf, zoOf, h1, h2, a.P y hy hW, a.K y hy hW, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, show a.D y (X'.j.J y _) = X.j.J (a.τ y) (a.D y _) from a.hol y hy _, a.ds_eq hφ hx hτ hy hs]

end Chart

/-! ## 3. The frame `Λ ∘ τ` -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) {x' : X'.S} (hx : x' ∈ a.τ.source) (hτ : a.τ x' = Φ.x) (hW : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U)

/-- **The frame composed with `τ`.** -/
def frame : B'.Frame V A' :=
  have hW' : x' ∈ W'.pts := (a.pts x' hx).2 (hτ ▸ hW)
  have h' : ∀ᶠ y in 𝓝 Φ.x, y ∈ Φ.U ∩ a.τ.target := (Φ.isOpen.inter a.τ.open_target).mem_nhds ⟨hU, hτ ▸ a.τ.map_source hx⟩
  { φ := a.τ.trans Φ.φ
    x := x'
    hφ := a.isHolChart Φ.hφ hx hτ
    U := a.τ.source ∩ a.τ ⁻¹' Φ.U
    isOpen := a.τ.isOpen_inter_preimage Φ.isOpen
    sub := fun y hy => ⟨hy.1, Φ.sub hy.2⟩
    pt := fun y hy h => a.τ.injOn hy.1 hx ((Φ.pt _ hy.2 ((a.pts y hy.1).1 h)).trans hτ.symm)
    off := Or.inl hW'
    J₀ := Φ.J₀
    S := Φ.S
    symm := Φ.symm
    smooth_S := Φ.smooth_S
    gap := fun k μ hμ => by rw [a.w k x' hx hW', hτ]; exact Φ.gap k μ hμ
    Λ := fun y => Φ.Λ (a.τ y)
    Λ' := fun y => Φ.Λ' (a.τ y)
    smooth := fun y hy h => (Φ.smooth _ hy.2 (a.notMem hy.1 h)).comp y ((a.smooth y hy.1).contMDiffAt (a.τ.open_source.mem_nhds hy.1))
    smooth' := fun y hy h => (Φ.smooth' _ hy.2 (a.notMem hy.1 h)).comp y ((a.smooth y hy.1).contMDiffAt (a.τ.open_source.mem_nhds hy.1))
    bdd := fun _ => by
      obtain ⟨s, hs⟩ := Φ.hφ.exists_polar_mem (nhdsWithin_le_nhds h')
      exact (Φ.bdd hW).congr (s₁ := s) fun p hp => (congrArg Φ.Λ (a.polar_eq (hs p hp).2.2)).symm
    bdd' := fun _ => by
      obtain ⟨s, hs⟩ := Φ.hφ.exists_polar_mem (nhdsWithin_le_nhds h')
      exact (Φ.bdd' hW).congr (s₁ := s) fun p hp => (congrArg Φ.Λ' (a.polar_eq (hs p hp).2.2)).symm
    inv := fun y hy h => Φ.inv _ hy.2 (a.notMem hy.1 h)
    proj := fun y hy h v => by rw [a.P y hy.1 h]; exact Φ.proj _ hy.2 (a.notMem hy.1 h) v
    cplx := fun y hy h v => by rw [a.K y hy.1 h]; exact Φ.cplx _ hy.2 (a.notMem hy.1 h) v
    rest := fun _ k m => by
      rw [a.w m x' hx hW', hτ]
      obtain ⟨s, hs⟩ := Φ.hφ.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) Φ.x).and (nhdsWithin_le_nhds h'))
      refine (Φ.rest hW k m).congr (s₁ := s) fun p hp => ?_
      obtain ⟨-, h1, h2, h3⟩ := hs p hp
      have h4 := a.polar_eq (φ := Φ.φ) h3
      have h5 : X'.polar (a.τ.trans Φ.φ) p ∈ a.τ.source := a.τ.map_target h3
      have h6 : X'.polar (a.τ.trans Φ.φ) p ∉ W'.pts := fun h => h1 (h4 ▸ (a.pts _ h5).1 h)
      rw [a.zoOf_eq Φ.hφ hx hτ h5 h6 (by rw [h4]; exact Φ.sub h2) (by rw [h4]; exact (Φ.smooth _ h2 h1).mdifferentiableAt (by simp)), h4] }

/-- The coordinates of the two frames differ by `τ`. -/
def shift : Shift Φ (a.frame Φ hx hτ hW hU) where
  τ := (a.shr Φ.isOpen).τ
  sub _ h := h.1
  sub' _ h := h
  φ_eq _ _ := rfl
  pts _ hy h := a.notMem hy.1 h
  smooth := (a.shr Φ.isOpen).smooth

lemma frame_mem : (a.frame Φ hx hτ hW hU).x ∈ (a.shift Φ hx hτ hW hU).τ.source := ⟨hx, show a.τ x' ∈ Φ.U by rw [hτ]; exact hU⟩

include hx hτ hW in
/-- The weights at the puncture. -/
lemma w_eq (m : ℕ) : W.w m Φ.x = W'.w m x' := by rw [a.w m x' hx ((a.pts x' hx).2 (hτ ▸ hW)), hτ]

/-! ## 4. Cut-off functions composed with `τ` -/

open Classical in
/-- **A cut-off function composed with `τ`**, if its support lies where `τ⁻¹` is defined. -/
def cut {U : Set X.S} (χ : W.Cut U) (hχ : tsupport χ.χ ⊆ a.τ.target) : W'.Cut (a.τ.source ∩ a.τ ⁻¹' U) :=
  have hK : IsClosed (a.τ.symm '' tsupport χ.χ) := ((isClosed_tsupport _).isCompact.image_of_continuousOn (a.τ.continuousOn_symm.mono hχ)).isClosed
  have hK' : a.τ.symm '' tsupport χ.χ ⊆ a.τ.source ∩ a.τ ⁻¹' U := image_subset_iff.2 fun y hy => ⟨a.τ.map_target (hχ hy), show a.τ (a.τ.symm y) ∈ U by rw [a.τ.right_inv (hχ hy)]; exact χ.supp hy⟩
  have a1 : ∀ y ∉ a.τ.symm '' tsupport χ.χ, (if y ∈ a.τ.source then χ.χ (a.τ y) else 0) = 0 := fun y hy => by
    split_ifs with hs
    · exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, a.τ.left_inv hs⟩
    · rfl
  { χ := fun y => if y ∈ a.τ.source then χ.χ (a.τ y) else 0
    smooth := fun y => by
      by_cases hy : y ∈ a.τ.source
      · refine ((χ.smooth _).comp y ((a.smooth y hy).contMDiffAt (a.τ.open_source.mem_nhds hy))).congr_of_eventuallyEq ?_
        filter_upwards [a.τ.open_source.mem_nhds hy] with z hz
        exact if_pos hz
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (hK' h).1] with z hz
        exact a1 z hz
    supp := (closure_minimal (fun y (hy : (if y ∈ a.τ.source then χ.χ (a.τ y) else 0) ≠ 0) => by_contra fun h => hy (a1 y h)) hK).trans hK'
    near := fun x hxW => by
      by_cases hy : x ∈ a.τ.source
      · have h1 : ∀ᶠ y in 𝓝 x, χ.χ (a.τ y) = χ.χ (a.τ x) := (a.τ.continuousAt hy).eventually (χ.near _ ((a.pts x hy).1 hxW))
        filter_upwards [a.τ.open_source.mem_nhds hy, h1] with z hz h2
        rw [if_pos hz, if_pos hy, h2]
      · have h3 : x ∉ a.τ.symm '' tsupport χ.χ := fun h => hy (hK' h).1
        filter_upwards [hK.isOpen_compl.mem_nhds h3] with z hz
        rw [a1 z hz, a1 x h3] }

theorem cut_eq {U : Set X.S} (χ : W.Cut U) (hχ : tsupport χ.χ ⊆ a.τ.target) {y : X'.S} (hy : y ∈ a.τ.source) : (a.cut χ hχ).χ y = χ.χ (a.τ y) := if_pos hy

theorem cut_off {U : Set X.S} (χ : W.Cut U) (hχ : tsupport χ.χ ⊆ a.τ.target) {y : X'.S} (hy : y ∉ a.τ.source) : (a.cut χ hχ).χ y = 0 := if_neg hy

end SurfLoc

/-- **The support of the cut-off functions `c ∘ τ`.** -/
theorem Shift.cut_image {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : B.Frame V A} {Φ' : B'.Frame V A'} (σ : Shift Φ Φ') (hx : Φ'.x ∈ σ.τ.source) (hτ : σ.τ Φ'.x = Φ.x) (C : Φ.EndCut) (hC : tsupport C.χ.χ ⊆ σ.τ.target) :
    tsupport (σ.cut hx hτ C hC).χ.χ ⊆ σ.τ.symm '' tsupport C.χ.χ := by
  classical
  have hK : IsClosed (σ.τ.symm '' tsupport C.χ.χ) := ((isClosed_tsupport _).isCompact.image_of_continuousOn (σ.τ.continuousOn_symm.mono hC)).isClosed
  refine closure_minimal (fun y (hy : (σ.cut hx hτ C hC).χ.χ y ≠ 0) => by_contra fun h => hy ?_) hK
  change (if y ∈ σ.τ.source then C.χ.χ (σ.τ y) else 0) = 0
  split_ifs with hs
  · exact C.chi_zero fun h' => h ⟨_, h', σ.τ.left_inv hs⟩
  · rfl

end SFT.Orientation
