import SFT.Building.IndexGlueOrbitChart

/-!
# Regular points of a glued surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 9.2 and 10.1; preparation for the first Chern number of a glued building.

* **`exists_regular_points`**: finitely many points off the closed discs, one in every component.
* `ChartData.eventually_orientation`: near the centre the structure `j(v)` induces the orientation of `j` at a given point.
* **`exists_derivative`**: the projection in holomorphic coordinates of `(S, j)` and of the glued surface has a derivative which preserves the orientation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff ComplexConjugate
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Glue

/-! ## 1. Points off the discs -/

/-- In every component there is a point off finitely many disjoint closed discs. -/
theorem exists_off_discs {X : NodedSurface} {P : Set X.S} (hP : P.Finite) (φ : X.S → OpenPartialHomeomorph X.S ℂ) (hφ : ∀ x ∈ P, X.IsHolChart (φ x) x ∧ closedBall 0 1 ⊆ (φ x).target)
    (hd : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ((φ x).symm '' closedBall 0 1) ((φ y).symm '' closedBall 0 1)) (z : X.S) :
    ∃ w ∈ connectedComponent z, ∀ x ∈ P, w ∉ (φ x).symm '' closedBall 0 1 := by
  by_cases h : ∀ x ∈ P, z ∉ (φ x).symm '' closedBall 0 1
  · exact ⟨z, mem_connectedComponent, h⟩
  push Not at h
  obtain ⟨x, hx, hz⟩ := h
  have hc := (hφ x hx).2
  have hcomp : ∀ y ∈ P, IsClosed ((φ y).symm '' closedBall 0 1) := fun y hy => ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn ((φ y).continuousOn_symm.mono (hφ y hy).2)).isClosed
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hconn : (φ x).symm '' closedBall 0 1 ⊆ connectedComponent z :=
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((φ x).continuousOn_symm.mono hc)).subset_connectedComponent hz
  have c1 : ContinuousAt (φ x).symm 1 := (φ x).continuousAt_symm (hc h1)
  have e1 : ∀ᶠ w in 𝓝 (1 : ℂ), (φ x).symm w ∈ connectedComponent z := c1.eventually (isOpen_connectedComponent.mem_nhds (hconn ⟨1, h1, rfl⟩))
  have e2 : ∀ᶠ w in 𝓝 (1 : ℂ), ∀ y ∈ P, y ≠ x → (φ x).symm w ∉ (φ y).symm '' closedBall 0 1 := by
    refine (hP.eventually_all).2 fun y hy => ?_
    by_cases hne : y = x
    · exact Eventually.of_forall fun w h => absurd hne h
    · filter_upwards [c1.eventually ((hcomp y hy).isOpen_compl.mem_nhds fun h => Set.disjoint_left.1 (hd x hx y hy (Ne.symm hne)) ⟨1, h1, rfl⟩ h)] with w hw _ using hw
  have e3 : Tendsto (fun η : ℝ => ((1 + η : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun η : ℝ => ((1 + η : ℝ) : ℂ)) (𝓝 0) (𝓝 ((1 + 0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto 0
    simp only [add_zero, Complex.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨η, ⟨h2, h3, h4⟩, h5⟩ := ((e3.eventually (e1.and (e2.and ((φ x).open_target.mem_nhds (hc h1))))).and self_mem_nhdsWithin).exists
  refine ⟨_, h2, fun y hy hy' => ?_⟩
  by_cases hne : y = x
  · subst hne
    obtain ⟨w, hw, hw'⟩ := hy'
    have h6 := (φ y).symm.injOn (hc hw) h4 hw'
    rw [h6, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [show (0 : ℝ) < η from h5])] at hw
    linarith [show (0 : ℝ) < η from h5]
  · exact h3 y hy hne hy'

/-- **One point in every component**, off the closed discs. -/
theorem exists_regular_points {X : NodedSurface} {P : Set X.S} (hP : P.Finite) (φ : X.S → OpenPartialHomeomorph X.S ℂ) (hφ : ∀ x ∈ P, X.IsHolChart (φ x) x ∧ closedBall 0 1 ⊆ (φ x).target)
    (hd : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ((φ x).symm '' closedBall 0 1) ((φ y).symm '' closedBall 0 1)) :
    ∃ Z : Set X.S, Z.Finite ∧ (∀ w ∈ Z, ∀ x ∈ P, w ∉ (φ x).symm '' closedBall 0 1) ∧ ∀ z, ∃ w ∈ Z, z ∈ connectedComponent w := by
  have : Finite (ConnectedComponents X.S) := inferInstance
  choose f hf hf' using fun c : ConnectedComponents X.S => exists_off_discs hP φ hφ hd (Quot.out c)
  refine ⟨range f, finite_range f, ?_, fun z => ⟨f (ConnectedComponents.mk z), ⟨_, rfl⟩, ?_⟩⟩
  · rintro _ ⟨c, rfl⟩; exact hf' c
  · have h1 : connectedComponent (Quot.out (ConnectedComponents.mk z)) = connectedComponent z := ConnectedComponents.coe_eq_coe.1 (Quot.out_eq (ConnectedComponents.mk z))
    have h2 := connectedComponent_eq (hf (ConnectedComponents.mk z))
    rw [← h2, h1]; exact mem_connectedComponent

/-! ## 2. The derivative of the projection in coordinates -/

section Derivative

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

/-- **The projection in coordinates** has a derivative which preserves the orientation, if `k` induces the orientation of `j`. -/
theorem exists_derivative {z : (NodedSurface.sigma Y).S} (hz : z ∈ 𝒟.dom a) {φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} (hφ : (NodedSurface.sigma Y).IsHolChart φ z)
    {χ : OpenPartialHomeomorph (𝒟.glued a hk).S ℂ} (hχ : (𝒟.glued a hk).IsHolChart χ (𝒟.proj a hk z)) {v : E2} (hv : (NodedSurface.sigma Y).dφ φ z v = 1)
    (ho : 0 < ((NodedSurface.sigma Y).dφ φ z ((k z.1).J z.2 v)).im) :
    ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w => χ (𝒟.proj a hk (φ.symm w))) A 0 ∧ 0 < (conj (A 1) * A Complex.I).im := by
  have hne : Nonempty (NodedSurface.sigma Y).S := ⟨z⟩
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hz0 : φ.symm 0 = z := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have s1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm 0 := (hφ.holChart.smooth_symm _ h0t).mdifferentiableAt (by simp)
  have s2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.proj a hk) (φ.symm 0) := hz0.symm ▸ MultiDisks.mdifferentiableAt_proj hk hz
  have s3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) χ (𝒟.proj a hk (φ.symm 0)) := hz0.symm ▸ (hχ.2.2 _ hχ.1).1
  let S : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm 0
  let A : ℂ →L[ℝ] ℂ := (𝒟.glued a hk).dφ χ (𝒟.proj a hk z) ∘L (𝒟.D a hk z ∘L S)
  have hA : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => χ (𝒟.proj a hk (φ.symm w))) 0 A := by
    have h1 := s3.hasMFDerivAt.comp (0 : ℂ) (s2.hasMFDerivAt.comp (0 : ℂ) s1.hasMFDerivAt)
    have h2 : A = ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) χ (𝒟.proj a hk (φ.symm 0)) : E2 →L[ℝ] ℂ) ∘L ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.proj a hk) (φ.symm 0) : E2 →L[ℝ] E2) ∘L S)) := by
      rw [hz0]; rfl
    rw [h2]; exact h1
  -- `S` is the inverse of `dφ`
  have hS : ∀ w : E2, S ((NodedSurface.sigma Y).dφ φ z w) = w := fun w => by
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ z := (hφ.2.2 z hφ.1).1
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ z) := hφ.2.1.symm ▸ s1
    have h3 := mfderiv_comp z h2 h1
    have h4 : (φ.symm ∘ φ) =ᶠ[𝓝 z] id := by filter_upwards [φ.open_source.mem_nhds hφ.1] with r hr using φ.left_inv hr
    rw [h4.mfderiv_eq, mfderiv_id, hφ.2.1] at h3
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L w) h3).symm
  refine ⟨A, hasMFDerivAt_iff_hasFDerivAt.1 hA, ?_⟩
  -- the relation with the complex structures
  let D := (𝒟.glued a hk).dφ χ (𝒟.proj a hk z) ∘L 𝒟.D a hk z
  have hD : ∀ w, D ((k z.1).J z.2 w) = Complex.I * D w := fun w => by
    have h1 : 𝒟.D a hk z ((k z.1).J z.2 w) = (𝒟.glued a hk).j.J (𝒟.proj a hk z) (𝒟.D a hk z w) := MultiDisks.D_J hk hz w
    change (𝒟.glued a hk).dφ χ _ (𝒟.D a hk z ((k z.1).J z.2 w)) = _
    rw [h1]; exact hχ.dφ_J _
  have hAD : ∀ w, A ((NodedSurface.sigma Y).dφ φ z w) = D w := fun w => congrArg D (hS w)
  have hDinj : D v ≠ 0 := fun h0 => by
    have hne' : Nonempty (𝒟.glued a hk).S := ⟨𝒟.proj a hk z⟩
    have h1 : Injective ((𝒟.glued a hk).dφ χ (𝒟.proj a hk z)) := areaMD_injective hχ.holChart hχ.1
    have h2 : 𝒟.D a hk z v = 0 := h1 (by rw [map_zero]; exact h0)
    have h3 : v = 0 := (MultiDisks.D_bijective hk hz).1 (h2.trans (map_zero _).symm)
    rw [h3, map_zero] at hv
    exact zero_ne_one hv
  set κ : ℂ := (NodedSurface.sigma Y).dφ φ z ((k z.1).J z.2 v) with hκ
  have e1 : A 1 = D v := by rw [← hAD, hv]
  have e2 : Complex.I * A 1 = κ.re * A 1 + κ.im * A Complex.I := by
    rw [e1, ← hD, ← hAD, ← hκ, ← e1]
    conv_lhs => rw [← Complex.re_add_im κ]
    rw [map_add, show ((κ.re : ℂ)) = κ.re • (1 : ℂ) by simp, show ((κ.im : ℂ) * Complex.I) = κ.im • Complex.I by simp, map_smul, map_smul]
    simp
  have h5 : 0 < Complex.normSq (A 1) := Complex.normSq_pos.2 (e1 ▸ hDinj)
  have h6 : κ.im * (conj (A 1) * A Complex.I).im = Complex.normSq (A 1) := by
    have h7 : (κ.im : ℂ) * (conj (A 1) * A Complex.I) = (Complex.I - κ.re) * Complex.normSq (A 1) := by
      rw [← Complex.mul_conj]; linear_combination -(conj (A 1)) * e2
    have h8 := congrArg Complex.im h7
    simpa [Complex.sub_im, Complex.mul_im, Complex.sub_re] using h8
  exact (mul_pos_iff_of_pos_left ho).1 (h6 ▸ h5)

end Derivative

end SFT.Glue

namespace SFT.ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} (X : ChartData δ)

/-- **Near the centre `j(v)` induces the orientation of `j`** at the point `z`. -/
theorem eventually_orientation {z : (NodedSurface.sigma X.Y).S} {φ : OpenPartialHomeomorph (NodedSurface.sigma X.Y).S ℂ} (hφ : (NodedSurface.sigma X.Y).IsHolChart φ z) {v : E2}
    (hv : (NodedSurface.sigma X.Y).dφ φ z v = 1) : ∀ᶠ p in 𝓝 X.center, p ∈ X.O →
      0 < ((NodedSurface.sigma X.Y).dφ φ z (((X.𝓕.S.G z.1).𝔡.j (X.𝓕.parO p z.1).1.2).J z.2 v)).im := by
  let 𝔡 := (X.𝓕.S.G z.1).𝔡
  have h1 : ContinuousAt (fun w : 𝔡.E => (𝔡.j w).J z.2) 0 := (SmoothFamilyAt.contDiffAt (𝔡.smooth 0 𝔡.zero_mem) z.2).continuousAt
  let T : (E2 →L[ℝ] E2) →L[ℝ] ℝ := Complex.imCLM ∘L ((NodedSurface.sigma X.Y).dφ φ z ∘L ContinuousLinearMap.apply ℝ E2 v)
  have h2 : ContinuousAt (fun w : 𝔡.E => T ((𝔡.j w).J z.2)) 0 := T.continuous.continuousAt.comp h1
  have h3 : 0 < T ((𝔡.j 0).J z.2) := by
    have h4 : (𝔡.j 0).J z.2 = (NodedSurface.sigma X.Y).j.J z := by rw [𝔡.j_zero]; rfl
    have h5 : T ((𝔡.j 0).J z.2) = ((NodedSurface.sigma X.Y).dφ φ z ((NodedSurface.sigma X.Y).j.J z v)).im := by rw [h4]; rfl
    rw [h5, hφ.dφ_J, hv]; simp
  have h6 : Tendsto (fun p : X.Sp 0 => p.2 z.1) (𝓝 X.center) (𝓝 (0 : 𝔡.E)) := ((continuous_apply z.1).comp continuous_snd).tendsto X.center
  filter_upwards [h6.eventually (h2.eventually (lt_mem_nhds h3))] with p hp hO
  have h7 : (X.𝓕.parO p z.1).1 = X.𝓕.famPar p z.1 := optO_val _ ((goodAt hO).param z.1)
  rw [h7]
  exact hp

end SFT.ChartData
