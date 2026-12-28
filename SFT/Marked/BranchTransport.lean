import SFT.Marked.BranchProduct
import SFT.Hamiltonian.OrientationSigns

/-!
# Products of weighted oriented branches and morphisms

HWZ, *Polyfold and Fredholm Theory* (2021), Definition 12.5.4, Theorem 15.1.1.

A morphism `φ : y' → y` carries the linearized branches at `y'` to those at `y`, with their weights and the orientations of their kernels.

* `frameSign_push`: the sign of the image of a frame for the image of the orientation;
* **`IsBranchProduct.of_mor`**: let the branches at `x` be the products of those at `x₀'` and `x₁'` through `τ₀'`, `τ₁'`, and let `φ₀ : x₀' → x₀`, `φ₁ : x₁' → x₁` be morphisms with `τ_i = Tφ_i ∘ τ_i'` on `T^R_xX`. Then the branches at `x` are the products of those at `x₀` and `x₁` through `τ₀`, `τ₁`, for the orientations carried along by `φ₀`, `φ₁`, with the same sign.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology NNRat
open Set Function Filter Module Polyfold Polyfold.MPolyfold

noncomputable section

universe u

/-! ## 1. Frames -/

namespace Polyfold.MPolyfold

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

/-- **The image of a frame under an injective map has for the image of the orientation the same sign.** -/
theorem frameSign_push {τ : P.TangentSpace → P.TangentSpace} {g : P.OrTangent} {S : Set P.TangentSpace} (hS : InjOn τ S) (hg : ∀ v ∈ g.frames, ∀ i, v i ∈ S) {n : ℕ} {a : Fin n → P.TangentSpace} (ha : ∀ i, a i ∈ S) : frameSign (g.push τ) (τ ∘ a) = frameSign g a := by
  classical
  obtain ⟨m, C, O⟩ := g
  unfold frameSign
  refine if_congr ⟨fun ⟨h, v, hv, h1⟩ => ⟨h, ?_⟩, fun ⟨h, h1⟩ => ⟨h, _, h1, rfl⟩⟩ rfl rfl
  have h2 : v = a ∘ Fin.cast h := funext fun i => hS (hg v hv i) (ha _) (congrFun h1 i)
  exact h2 ▸ hv

end Polyfold.MPolyfold

namespace SFT

open SFT.Orientation Polyfold.SBLocalization Polyfold.Linearization15 Polyfold.StrongBundle Polyfold.EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-! ## 2. The operators along a morphism -/

section Conj

variable (φ : A.Mor) (hφ : φ ∈ A.X.PMor.levelSet 1) {y y' : A.X.PObj.Level 1} (hy' : A.X.PObj.levelVal 1 y' = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ)

theorem muLin_injective_mor {x x' : A.Obj} (hx : A.X.src φ = x) (hx' : A.X.tgt φ = x') : Injective (muLin φ hx hx') := fun v w h => by
  have h1 := congrArg Subtype.val h
  rw [muLin_apply, muLin_apply] at h1
  exact Subtype.ext (EpStrongBundle.μ_injective_snd A.E (v.2.trans hx.symm) (w.2.trans hx.symm) h1)

theorem mem_ker_conjOp {L : A.X.PObj.tangentFiber y' →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 y'}} {α : A.X.PObj.tangentFiber y'} : A.X.tangentMorCLE hφ hy' hy α ∈ LinearMap.ker (conjOp φ hφ hy' hy L) ↔ α ∈ LinearMap.ker L := by
  rw [LinearMap.mem_ker, conjOp_apply, ContinuousLinearEquiv.symm_apply_apply, LinearMap.mem_ker]
  exact ⟨fun h => muLin_injective_mor φ hy'.symm hy.symm (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

theorem ker_conjOp (L : A.X.PObj.tangentFiber y' →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 y'}) : LinearMap.ker (conjOp φ hφ hy' hy L) = (LinearMap.ker L).map (A.X.tangentMorCLE hφ hy' hy).toLinearEquiv.toLinearMap := by
  ext β
  obtain ⟨α, rfl⟩ := (A.X.tangentMorCLE hφ hy' hy).surjective β
  rw [mem_ker_conjOp]
  exact ⟨fun h => ⟨α, h, rfl⟩, fun ⟨α', h, h1⟩ => (A.X.tangentMorCLE hφ hy' hy).injective h1 ▸ h⟩

theorem conjOp_injective_mor : Injective (conjOp φ hφ hy' hy) := fun L K h => LinearMap.ext fun α => by
  have h1 := LinearMap.congr_fun h (A.X.tangentMorCLE hφ hy' hy α)
  rw [conjOp_apply, conjOp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
  exact muLin_injective_mor φ _ _ h1

include hφ hy' hy in
theorem injOn_tangentMor : InjOn (A.X.tangentMor φ) (Subtype.val '' (univ : Set (A.X.PObj.tangentFiber y'))) := by
  rintro _ ⟨α, -, rfl⟩ _ ⟨β, -, rfl⟩ h
  rw [← A.X.tangentMorCLE_apply hφ hy' hy, ← A.X.tangentMorCLE_apply hφ hy' hy] at h
  exact congrArg Subtype.val ((A.X.tangentMorCLE hφ hy' hy).injective (Subtype.ext h))

end Conj

/-- The frames of an oriented kernel consist of vectors over the point. -/
theorem mem_fiber_of_mem_frames (hf : A.B.IsScFredholmSection f) (hsec : A.B.HasScPlusSectionsThrough) {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hx) (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x})
    {C : Set A.X.PObj.TangentSpace} (hC : (linOr hf hx o L).carrier = C) : ∀ v ∈ (linOr hf hx o L).frames, ∀ i, v i ∈ C := by
  rcases isOrientedAt_linOr hf hx hsec o L with h | h
  · exact fun v hv i => hC ▸ h.mem_carrier hv i
  · rw [h]; exact fun v hv => absurd hv (notMem_empty v)

/-! ## 3. The products -/

variable (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {Λ : A.W → ℚ≥0} (hΛ : IsWFunctor A Λ) {x x₀ x₁ x₀' x₁' : A.X.PObj.Level 1}
  {φ₀ φ₁ : A.Mor} (hφ₀ : φ₀ ∈ A.X.PMor.levelSet 1) (hφ₁ : φ₁ ∈ A.X.PMor.levelSet 1) (h₀' : A.X.PObj.levelVal 1 x₀' = A.X.src φ₀) (h₀ : A.X.PObj.levelVal 1 x₀ = A.X.tgt φ₀) (h₁' : A.X.PObj.levelVal 1 x₁' = A.X.src φ₁) (h₁ : A.X.PObj.levelVal 1 x₁ = A.X.tgt φ₁)
  {τ₀ : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₀} {τ₁ : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₁} {τ₀' : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₀'} {τ₁' : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₁'}
  {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hx₀ : A.X.PObj.levelVal 1 x₀ ∈ A.X.PObj.smoothSet} {hx₁ : A.X.PObj.levelVal 1 x₁ ∈ A.X.PObj.smoothSet} {hx₀' : A.X.PObj.levelVal 1 x₀' ∈ A.X.PObj.smoothSet} {hx₁' : A.X.PObj.levelVal 1 x₁' ∈ A.X.PObj.smoothSet}

include hsec in
/-- **An oriented product, with the two factors carried along by morphisms.** -/
theorem isOrientedProduct_of_mor {N : Submodule ℝ (A.X.PObj.tangentFiber x)} (hτ₀ : ∀ α ∈ N, τ₀ α = A.X.tangentMorCLE hφ₀ h₀' h₀ (τ₀' α)) (hτ₁ : ∀ α ∈ N, τ₁ α = A.X.tangentMorCLE hφ₁ h₁' h₁ (τ₁' α)) {g : A.X.PObj.OrTangent}
    {o₀' : Orx f hF.2 (A.X.PObj.levelVal 1 x₀') hx₀'} {o₁' : Orx f hF.2 (A.X.PObj.levelVal 1 x₁') hx₁'} {K₀ : A.X.PObj.tangentFiber x₀' →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x₀'}} {K₁ : A.X.PObj.tangentFiber x₁' →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x₁'}} {s : ℚ}
    (h : IsOrientedProduct τ₀' τ₁' N (LinearMap.ker K₀) (LinearMap.ker K₁) g (linOr hF.2 hx₀' o₀' K₀) (linOr hF.2 hx₁' o₁' K₁) s) :
    IsOrientedProduct τ₀ τ₁ N (LinearMap.ker (conjOp φ₀ hφ₀ h₀' h₀ K₀)) (LinearMap.ker (conjOp φ₁ hφ₁ h₁' h₁ K₁)) g (linOr hF.2 hx₀ (A.E.orMor hF hsec φ₀ h₀'.symm h₀.symm hx₀' hx₀ o₀') (conjOp φ₀ hφ₀ h₀' h₀ K₀))
      (linOr hF.2 hx₁ (A.E.orMor hF hsec φ₁ h₁'.symm h₁.symm hx₁' hx₁ o₁') (conjOp φ₁ hφ₁ h₁' h₁ K₁)) s := by
  rw [linOr_conjOp hF hsec φ₀ hφ₀ h₀' h₀ hx₀' hx₀, linOr_conjOp hF hsec φ₁ hφ₁ h₁' h₁ hx₁' hx₁]
  have hcar : ∀ {y y' : A.X.PObj.Level 1} {φ : A.Mor} (hφ : φ ∈ A.X.PMor.levelSet 1) (hy' : A.X.PObj.levelVal 1 y' = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ) (K : A.X.PObj.tangentFiber y' →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 y'}),
      A.X.tangentMor φ '' (Subtype.val '' (LinearMap.ker K : Set (A.X.PObj.tangentFiber y'))) = Subtype.val '' (LinearMap.ker (conjOp φ hφ hy' hy K) : Set (A.X.PObj.tangentFiber y)) := fun hφ hy' hy K => by
    rw [ker_conjOp, Submodule.map_coe, image_image, image_image]
    exact image_congr fun α _ => (A.X.tangentMorCLE_apply hφ hy' hy α).symm
  have hdim : ∀ {y y' : A.X.PObj.Level 1} {φ : A.Mor} (hφ : φ ∈ A.X.PMor.levelSet 1) (hy' : A.X.PObj.levelVal 1 y' = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ) (K : A.X.PObj.tangentFiber y' →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 y'}),
      finrank ℝ (LinearMap.ker K) = finrank ℝ (LinearMap.ker (conjOp φ hφ hy' hy K)) := fun hφ hy' hy K => by
    rw [ker_conjOp]
    exact (LinearEquiv.finrank_map_eq _ _).symm
  -- the preimage of a frame
  have hpre : ∀ {y y' : A.X.PObj.Level 1} {φ : A.Mor} (hφ : φ ∈ A.X.PMor.levelSet 1) (hy' : A.X.PObj.levelVal 1 y' = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ) (K : A.X.PObj.tangentFiber y' →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 y'}) {m : ℕ}
      (a : Fin m → LinearMap.ker (conjOp φ hφ hy' hy K)), LinearIndependent ℝ a → ∃ a' : Fin m → LinearMap.ker K, LinearIndependent ℝ a' ∧ ∀ i, (a i).1 = A.X.tangentMorCLE hφ hy' hy (a' i).1 := fun hφ hy' hy K m a ha => by
    have h1 : ∀ i, (A.X.tangentMorCLE hφ hy' hy).symm (a i).1 ∈ LinearMap.ker K := fun i => (mem_ker_conjOp _ hφ hy' hy).1 (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact (a i).2)
    refine ⟨fun i => ⟨_, h1 i⟩, ?_, fun i => (ContinuousLinearEquiv.apply_symm_apply _ _).symm⟩
    refine LinearIndependent.of_comp (LinearMap.ker K).subtype ?_
    have h2 := (ha.map' _ (Submodule.ker_subtype _)).map' (A.X.tangentMorCLE hφ hy' hy).symm.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
    exact h2
  refine ⟨h.carrier, ?_, ?_, h.dim₀.trans (hdim hφ₀ h₀' h₀ K₀), h.dim₁.trans (hdim hφ₁ h₁' h₁ K₁), h.dim, fun {n₀ n₁} a₀ a₁ ha₀ ha₁ hn₀ hn₁ v w hv hw => ?_⟩
  · exact (congrArg (image _) h.carrier₀).trans (hcar hφ₀ h₀' h₀ K₀)
  · exact (congrArg (image _) h.carrier₁).trans (hcar hφ₁ h₁' h₁ K₁)
  · obtain ⟨a₀', ha₀', e₀⟩ := hpre hφ₀ h₀' h₀ K₀ a₀ ha₀
    obtain ⟨a₁', ha₁', e₁⟩ := hpre hφ₁ h₁' h₁ K₁ a₁ ha₁
    have h1 := h.sign a₀' a₁' ha₀' ha₁' hn₀ hn₁ v w (fun i => ⟨(A.X.tangentMorCLE hφ₀ h₀' h₀).injective ?_, (A.X.tangentMorCLE hφ₁ h₁' h₁).injective ?_⟩) fun i => ⟨(A.X.tangentMorCLE hφ₀ h₀' h₀).injective ?_, (A.X.tangentMorCLE hφ₁ h₁' h₁).injective ?_⟩
    · have s₀ : frameSign ((linOr hF.2 hx₀' o₀' K₀).push (A.X.tangentMor φ₀)) (fun i => (a₀ i).1.1) = frameSign (linOr hF.2 hx₀' o₀' K₀) fun i => (a₀' i).1.1 := by
        have h2 : (fun i => (a₀ i).1.1) = A.X.tangentMor φ₀ ∘ fun i => (a₀' i).1.1 := funext fun i => by rw [e₀ i, A.X.tangentMorCLE_apply]; rfl
        rw [h2]
        exact frameSign_push ((injOn_tangentMor φ₀ hφ₀ h₀' h₀).mono (image_mono (subset_univ _))) (mem_fiber_of_mem_frames hF.2 hsec hx₀' o₀' K₀ h.carrier₀) fun i => ⟨_, (a₀' i).2, rfl⟩
      have s₁ : frameSign ((linOr hF.2 hx₁' o₁' K₁).push (A.X.tangentMor φ₁)) (fun i => (a₁ i).1.1) = frameSign (linOr hF.2 hx₁' o₁' K₁) fun i => (a₁' i).1.1 := by
        have h2 : (fun i => (a₁ i).1.1) = A.X.tangentMor φ₁ ∘ fun i => (a₁' i).1.1 := funext fun i => by rw [e₁ i, A.X.tangentMorCLE_apply]; rfl
        rw [h2]
        exact frameSign_push ((injOn_tangentMor φ₁ hφ₁ h₁' h₁).mono (image_mono (subset_univ _))) (mem_fiber_of_mem_frames hF.2 hsec hx₁' o₁' K₁ h.carrier₁) fun i => ⟨_, (a₁' i).2, rfl⟩
      rw [s₀, s₁]
      exact h1
    · rw [← hτ₀ _ (v i).2, ← e₀ i]; exact (hv i).1
    · rw [← hτ₁ _ (v i).2, map_zero]; exact (hv i).2
    · rw [← hτ₀ _ (w i).2, map_zero]; exact (hw i).1
    · rw [← hτ₁ _ (w i).2, ← e₁ i]; exact (hw i).2

include hΛ in
/-- **The products of the weighted oriented branches, carried along by morphisms.** -/
theorem IsBranchProduct.of_mor (d₀ : Nonempty (LocalLinData A Λ x₀')) (d₁ : Nonempty (LocalLinData A Λ x₁')) (hτ₀ : ∀ α ∈ A.X.PObj.redFiber x, τ₀ α = A.X.tangentMorCLE hφ₀ h₀' h₀ (τ₀' α)) (hτ₁ : ∀ α ∈ A.X.PObj.redFiber x, τ₁ α = A.X.tangentMorCLE hφ₁ h₁' h₁ (τ₁' α))
    {o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hx} {o₀' : Orx f hF.2 (A.X.PObj.levelVal 1 x₀') hx₀'} {o₁' : Orx f hF.2 (A.X.PObj.levelVal 1 x₁') hx₁'} {s : ℚ} (h : IsBranchProduct hF.2 Λ τ₀' τ₁' o o₀' o₁' s) :
    IsBranchProduct hF.2 Λ τ₀ τ₁ o (A.E.orMor hF hsec φ₀ h₀'.symm h₀.symm hx₀' hx₀ o₀') (A.E.orMor hF hsec φ₁ h₁'.symm h₁.symm hx₁' hx₁ o₁') s := by
  classical
  obtain ⟨κ, h1, h2⟩ := h
  have l₀ : linearization f Λ x₀ = Finsupp.mapDomain (conjOp φ₀ hφ₀ h₀' h₀) (linearization f Λ x₀') := linearization_functor_of_rep hF hΛ φ₀ d₀ h₀' h₀
  have l₁ : linearization f Λ x₁ = Finsupp.mapDomain (conjOp φ₁ hφ₁ h₁' h₁) (linearization f Λ x₁') := linearization_functor_of_rep hF hΛ φ₁ d₁ h₁' h₁
  have i₀ := conjOp_injective_mor φ₀ hφ₀ h₀' h₀
  have i₁ := conjOp_injective_mor φ₁ hφ₁ h₁' h₁
  have m₀ : ∀ K, K ∈ (linearization f Λ x₀').support → conjOp φ₀ hφ₀ h₀' h₀ K ∈ (linearization f Λ x₀).support := fun K hK => by
    rw [Finsupp.mem_support_iff, l₀, Finsupp.mapDomain_apply i₀]; exact Finsupp.mem_support_iff.1 hK
  have m₁ : ∀ K, K ∈ (linearization f Λ x₁').support → conjOp φ₁ hφ₁ h₁' h₁ K ∈ (linearization f Λ x₁).support := fun K hK => by
    rw [Finsupp.mem_support_iff, l₁, Finsupp.mapDomain_apply i₁]; exact Finsupp.mem_support_iff.1 hK
  refine ⟨fun L => (conjOp φ₀ hφ₀ h₀' h₀ (κ L).1, conjOp φ₁ hφ₁ h₁' h₁ (κ L).2), fun L hL => ?_, fun K₀ hK₀ K₁ hK₁ => ?_⟩
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h1 L hL
    refine ⟨⟨m₀ _ a1, m₁ _ a2⟩, fun α hα => ?_, isOrientedProduct_of_mor hF hsec hφ₀ hφ₁ h₀' h₀ h₁' h₁ (N := LinearMap.ker L ⊓ A.X.PObj.redFiber x) (fun α hα => hτ₀ α hα.2) (fun α hα => hτ₁ α hα.2) a4⟩
    rw [hτ₀ α hα.2, hτ₁ α hα.2]
    exact ⟨(mem_ker_conjOp _ hφ₀ h₀' h₀).2 (a3 α hα).1, (mem_ker_conjOp _ hφ₁ h₁' h₁).2 (a3 α hα).2⟩
  · rw [l₀] at hK₀ ⊢
    rw [l₁] at hK₁ ⊢
    obtain ⟨K₀', e₀, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hK₀)
    obtain ⟨K₁', e₁, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hK₁)
    rw [Finsupp.mapDomain_apply i₀, Finsupp.mapDomain_apply i₁, ← h2 K₀' e₀ K₁' e₁]
    refine Finset.sum_congr rfl fun L _ => if_congr ?_ rfl rfl
    rw [Prod.ext_iff, Prod.ext_iff]
    exact and_congr i₀.eq_iff i₁.eq_iff

end SFT
