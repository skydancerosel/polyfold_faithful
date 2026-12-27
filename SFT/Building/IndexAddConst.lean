import SFT.Building.IndexOrbitClosed

/-!
# The Chern number of a constant map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Proposition 1.7.1. A map
`(a, u) : S → ℝ × Q` which is constant on every component of a closed surface has `c₁ = 0`, and its linearized operator is `∂̄` on the trivial bundle with fibre `ℂⁿ`.

* `constFrame`: the frame of the bundle, constant on every component.
* `exists_const_map`: constant maps satisfy the hypotheses.
* **`OrbitData.c1_const`**: `c₁ = 0`; **`OrbitData.index_const_map`**: the index is `2n (Σ_C (1 - g(C)) - #D)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.EndSystem SFT.EndSystem.EndBundle
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q}

/-- The derivative of a locally constant map. -/
lemma d_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X.S → V} (hf : IsLocallyConstant f) (y : X.S) : X.d f y = 0 := by
  have h1 : f =ᶠ[𝓝 y] fun _ => f y := hf.eventually_eq y
  have h2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) f y = 0 := h1.mfderiv_eq.trans mfderiv_const
  exact h2

/-- Locally constant maps are coefficients. -/
lemma isCoeff_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X.S → V} (hf : IsLocallyConstant f) : W.IsCoeff f :=
  isCoeff_iff_exists.2 ⟨fun y _ => (contMDiffAt_const (c := f y)).congr_of_eventuallyEq (hf.eventually_eq y), fun x hx => by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds (hf.eventually_eq x))
    exact ⟨φ, hφ, ((IsCoeff.const (W := W) (f x)).bdd x hx φ hφ).congr (s₁ := s) fun p hp => ((hs p hp).2).symm⟩⟩

/-- Their classes at the points. -/
lemma endClass_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X.S → V} (hf : IsLocallyConstant f) (x : X.S) : ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k →
    EndClass k (W.w m x) (fun p => f (X.polar φ p)) (f x) := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (nhdsWithin_le_nhds (hf.eventually_eq x))
  refine ⟨φ, hφ, fun k m _ => (end_zero (k := k) (W.w_pos m x).le).congr (s₁ := s) fun p hp => ?_⟩
  have h1 : f (X.polar φ p) = f x := (hs p hp).2
  change 0 = f (X.polar φ p) - f x
  rw [h1, sub_self]

/-- **The frame which is constant on the components.** -/
def constFrame (hu : IsLocallyConstant u) (h : W.IsSmoothCylMap J.Jtilde a u) : SurfFrame (CxE n) (mapBundle 𝒜 h) :=
  let g : Q → CxE n →L[ℝ] ℝ × (ι → ℝ) := fun q => Global.fibF (CxE n) (𝒜.aK (Φ q))
  let l : Q → ℝ × (ι → ℝ) →L[ℝ] CxE n := fun q => Global.lInv (g q) (𝒜.aK (Φ q))
  have hT := fun q => isCxMap_aK 𝒜 q
  have h1 : ∀ q v, g q (l q v) = 𝒜.aP (Φ q) v := fun q v => by
    rw [Global.lInv_right (hT q) (Global.fibF_inj (hT q)) (Global.fibF_cplx (hT q)), 𝒜.aK_aK, neg_neg]
  { G := fun y => g (u y)
    L := fun y => l (u y)
    G_coeff := isCoeff_const (hu.comp g)
    L_coeff := isCoeff_const (hu.comp l)
    inv := fun y _ v => Global.fibF_inj (hT (u y)) (by
      change g (u y) (l (u y) (g (u y) v)) = g (u y) v
      rw [Global.lInv_right (hT _) (Global.fibF_inj (hT _)) (Global.fibF_cplx (hT _)), Global.fibF_cplx (hT _), Global.fibF_cplx (hT _), smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg])
    proj := fun y _ v => h1 (u y) v
    cplx := fun y _ v => Global.fibF_cplx (hT (u y)) v
    lim_G := fun x _ _ => endClass_const (hu.comp g) x
    lim_L := fun x _ _ => endClass_const (hu.comp l) x
    pair_G := fun x y hxy => by rw [h.pair x y hxy]
    pair_L := fun x y hxy => by rw [h.pair x y hxy] }

/-- The term of order zero vanishes. -/
lemma mapTerm_const (ha : IsLocallyConstant a) (hu : IsLocallyConstant u) (y : X.S) : mapTerm 𝒜 a u y = 0 := by
  have h1 : IsLocallyConstant (ambMap Φ a u) := IsLocallyConstant.prodMk ha (hu.comp Φ)
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [mapTerm_apply, d_const h1]
  simp [Ambient.zB, Ambient.zA]

namespace OrbitData

variable (𝒪 : OrbitData W J a u) (h : W.IsSmoothCylMap J.Jtilde a u) [Nonempty X.S]

/-- **The index of `∂̄` at a constant map**: `2n (1 + #N - g_a - #D)` on the closed surface. -/
theorem index_const_map (ha : IsLocallyConstant a) (hu : IsLocallyConstant u) (hΓ : W.Γ = ∅) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ)
    {D : ScOperator (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((mapBundle 𝒜 h).sp ℓ hℓ)}
    (hD : ∀ m v y, (mapBundle 𝒜 h).ev hℓ m y (D m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) :
    fredholmIndex (D m) = 2 * n * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) := by
  obtain ⟨D₀, hD₀⟩ := exists_crOp (isMatched_triv W (CxE n)) (isZeroOrder_zero _) hℓ
  have h1 : ∀ y, (constFrame 𝒜 hu h).pull (mapTerm 𝒜 a u) y = 0 := fun y => by
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h2 : X.d (constFrame 𝒜 hu h).G y = 0 := d_const (hu.comp fun q => Global.fibF (CxE n) (𝒜.aK (Φ q))) y
    rw [SurfFrame.pull_apply, mapTerm_const 𝒜 ha hu, SurfFrame.dG_apply, h2]
    simp
  have h3 := (constFrame 𝒜 hu h).index_pull (isZeroOrder_mapTerm 𝒜 h) (isMatched_mapBundle 𝒜 h) hD (D₀ := D₀) (fun m v y => by
    rw [hD₀, show (constFrame 𝒜 hu h).pull (mapTerm 𝒜 a u) = 0 from funext h1]) m
  rw [h3, (index_triv hD₀ m).2, finrank_real_of_complex, finrank_euclideanSpace_fin, hΓ, ncard_empty]
  push_cast; ring

/-- **`c₁ = 0` for a map which is constant on every component** of a closed surface. -/
theorem c1_const (ha : IsLocallyConstant a) (hu : IsLocallyConstant u) (hΓ : W.Γ = ∅) : 𝒪.c1 𝒜 h = 0 := by
  have : IsEmpty W.Γ := isEmpty_coe_sort.2 hΓ
  let _ : Fintype W.Γ := Fintype.ofIsEmpty
  obtain ⟨D, hD⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (ℓ := 2) le_rfl
  have h1 := (𝒪.index_orbits_all 𝒜 h 0 hD).2
  rw [index_const_map 𝒜 h ha hu hΓ 0 hD, Finset.univ_eq_empty, Finset.sum_empty, hΓ, ncard_empty] at h1
  push_cast at h1
  linarith

end OrbitData

/-- **The hypotheses hold for every constant map** on a closed surface, with any nodal pairs. -/
theorem exists_const_map (J : H.CompatibleJ) (hΓ : W.Γ = ∅) (a₀ : ℝ) (q₀ : Q) :
    W.IsSmoothCylMap J.Jtilde (fun _ => a₀) (fun _ => q₀) ∧ Nonempty (OrbitData W J (fun _ : X.S => a₀) fun _ => q₀) := by
  refine ⟨⟨fun y _ => ⟨contMDiffAt_const, contMDiffAt_const⟩, fun x hx => ?_, fun x _ _ => ?_, fun _ _ _ => rfl⟩, OrbitData.exists_of_ends fun x hx => ?_⟩
  · rw [hΓ] at hx; exact hx.elim
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    refine ⟨φ, a₀, hφ, contMDiff_const, fun _ => rfl, fun t => ?_, fun k m => ?_, fun f _ k m => ?_⟩
    · have e1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => q₀) t : ℝ →L[ℝ] E) = 0 := mfderiv_const
      rw [e1, _root_.zero_apply]
      change ((0 : ℝ × E) + J.Jtilde q₀ 0) = 0
      rw [map_zero, add_zero]
    · exact (end_zero (k := k) (W.w_pos m x).le).congr (s₁ := 0) fun p _ => by simp
    · exact (end_zero (k := k) (W.w_pos m x).le).congr (s₁ := 0) fun p _ => by simp
  · rw [hΓ] at hx; exact hx.elim

end SFT
