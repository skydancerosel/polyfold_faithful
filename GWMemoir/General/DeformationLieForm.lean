import GWMemoir.General.DeformationReading

/-!
# The operator `∂̄` in arbitrary charts

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, p. 15.  The operator `∂̄` of a complex structure `k` is, up to the factor `-½ k`, the
variation `L_V k` of `k` along the vector field `V`.  In an arbitrary smooth chart, with `f` the reading of
`V` and `K` the reading of `k`,

  `2 ∂̄V = Df + K Df K - K DK(f)`.

This is the form in which the operators of two complex structures are compared.

## Main results

* **`isDbar_read`**: the formula.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S}

/-- **`2 ∂̄V = Df + K Df K - K DK(f)`** in every smooth chart. -/
theorem isDbar_read {V : X.S → E2} (hV : SmoothVectorField V) {A : Omega01 k}
    (h : IsDbar k V A.val) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : SmoothChart φ) {z : ℂ}
    (hz : z ∈ φ.target) (w : ℂ) :
    (2 : ℝ) • readE φ A.val z w = fderiv ℝ (readV φ V) z w +
      readE φ k.J z (fderiv ℝ (readV φ V) z (readE φ k.J z w)) -
        readE φ k.J z (fderiv ℝ (readE φ k.J) z (readV φ V z) w) := by
  have hx := φ.map_target hz
  obtain ⟨ψ, hψ, hx'⟩ := exists_holChart X k (φ.symm z)
  have hψs := hψ.smoothChart
  set τ : ℂ → ℂ := fun z => ψ (φ.symm z) with hτ
  set f := readV φ V with hf
  set K := readE φ k.J with hK
  set F := readV ψ V with hF
  have hτs : ContDiffAt ℝ ∞ τ z := by
    have := hφ.contDiffAt_change hψs hx hx'
    rwa [φ.right_inv hz] at this
  have hT := hτs.fderiv_right (m := ∞) (by simp)
  have hfd : DifferentiableAt ℝ f z := by
    have := hV.read hφ hx
    rw [φ.right_inv hz] at this
    exact this.differentiableAt (by simp)
  have hKd : DifferentiableAt ℝ K z := by
    have := (smoothField_J k).read hφ hx
    rw [φ.right_inv hz] at this
    exact this.differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ F (τ z) := (hV.read hψs hx').differentiableAt (by simp)
  have hτd := (hτs.differentiableAt (by simp)).hasFDerivAt
  have hTd := (hT.differentiableAt (by simp)).hasFDerivAt
  -- the points near `z`
  have hev : ∀ᶠ y in 𝓝 z, y ∈ φ.target ∧ φ.symm y ∈ ψ.source := by
    have := SmoothChart.eventually_symm (φ := φ) hx (ψ.open_source.mem_nhds hx')
    rwa [φ.right_inv hz] at this
  have hTeq : ∀ y, y ∈ φ.target → φ.symm y ∈ ψ.source →
      fderiv ℝ τ y = (dc ψ (φ.symm y)).comp (dci φ (φ.symm y)) := fun y h1 h2 => by
    have := (hφ.hasFDerivAt_change hψs (φ.map_target h1) h2).fderiv
    rwa [φ.right_inv h1] at this
  have e1 : (fun y => F (τ y)) =ᶠ[𝓝 z] fun y => fderiv ℝ τ y (f y) := by
    filter_upwards [hev] with y ⟨h1, h2⟩
    have := readV_change hφ hψs V (φ.map_target h1) h2
    rwa [φ.right_inv h1] at this
  have hTK : ∀ y, y ∈ φ.target → φ.symm y ∈ ψ.source → ∀ w,
      fderiv ℝ τ y (K y w) = I * fderiv ℝ τ y w := fun y h1 h2 w => by
    rw [hTeq y h1 h2, hK, readE]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hφ.dci_dc (φ.map_target h1)]
    exact hψ.holo _ h2 _
  have e2 : ∀ w, (fun y => fderiv ℝ τ y (K y w)) =ᶠ[𝓝 z] fun y => I * fderiv ℝ τ y w := fun w => by
    filter_upwards [hev] with y ⟨h1, h2⟩ using hTK y h1 h2 w
  -- their derivatives
  have d1 : ∀ u, fderiv ℝ F (τ z) (fderiv ℝ τ z u) =
      fderiv ℝ (fderiv ℝ τ) z u (f z) + fderiv ℝ τ z (fderiv ℝ f z u) := fun u => by
    have a := (hFd.hasFDerivAt.comp z hτd).fderiv
    have b := (hTd.clm_apply hfd.hasFDerivAt).fderiv
    have c := e1.fderiv_eq (𝕜 := ℝ)
    rw [b] at c
    have a' : fderiv ℝ (fun y => F (τ y)) z = _ := a
    rw [a'] at c
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) c
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
      ContinuousLinearMap.flip_apply] at this
    rw [this, add_comm]
  have d2 : ∀ u w, fderiv ℝ (fderiv ℝ τ) z u (K z w) + fderiv ℝ τ z (fderiv ℝ K z u w) =
      I * fderiv ℝ (fderiv ℝ τ) z u w := fun u w => by
    have a := (hTd.clm_apply (hKd.hasFDerivAt.clm_apply (hasFDerivAt_const w z))).fderiv
    have b := ((hTd.clm_apply (hasFDerivAt_const w z)).const_mul I).fderiv
    have c := (e2 w).fderiv_eq (𝕜 := ℝ)
    rw [a, b] at c
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) c
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add,
      smul_eq_mul] at this
    rw [← this, add_comm]
  have hsymm : ∀ u w, fderiv ℝ (fderiv ℝ τ) z u w = fderiv ℝ (fderiv ℝ τ) z w u := fun u w =>
    (hτs.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)).eq u w
  -- the equation in the holomorphic chart
  have h1 := h ψ hψ _ hx' (dci φ (φ.symm z) w)
  have hm := mdiffAt_readVF hψ hV hx'
  have e3 : ∀ v, dC (readVF ψ V) (φ.symm z) v = fderiv ℝ F (τ z) (dc ψ (φ.symm z) v) :=
    fun v => dC_eq_fderiv hψs hx' hm v
  have e4 : ∀ v, dC ψ (φ.symm z) v = dc ψ (φ.symm z) v := fun v => rfl
  have hinv : ∀ v, dci φ (φ.symm z) (dc φ (φ.symm z) v) = v := hφ.dci_dc hx
  have e5 : ∀ u, dc ψ (φ.symm z) (dci φ (φ.symm z) u) = fderiv ℝ τ z u := fun u => by
    rw [hTeq z hz hx']; rfl
  have e6 : dc ψ (φ.symm z) (A.val (φ.symm z) (dci φ (φ.symm z) w)) =
      fderiv ℝ τ z (readE φ A.val z w) := by
    rw [← e5, readE]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hinv]
  have e7 : dc ψ (φ.symm z) (k.J (φ.symm z) (dci φ (φ.symm z) w)) = I * fderiv ℝ τ z w := by
    rw [← e5]; exact hψ.holo _ hx' _
  rw [e4, e6, e3, e3, e5, e7, ← hTK z hz hx', d1, d1] at h1
  have hinj : Injective (fderiv ℝ τ z) := fun a b hab => by
    rw [← e5, ← e5] at hab
    have h2 := congrArg (dc φ (φ.symm z)) (hψ.dC_injective hx' hab)
    rwa [hφ.dc_dci hx, hφ.dc_dci hx] at h2
  refine hinj ?_
  have h3 := d2 (f z) w
  rw [hsymm (f z) w, hsymm (f z) (K z w)] at h3
  rw [map_smul, map_sub, map_add, hTK z hz hx', hTK z hz hx', real_smul]
  push_cast
  linear_combination h1 + I * h3 + (fderiv ℝ (fderiv ℝ τ) z w (f z)) * I_mul_I

end GWMemoir.General
