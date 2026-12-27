import SFT.Building.IndexBundle

/-!
# The index of the linearized Cauchy–Riemann operator of a map with cylindrical ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Proposition 1.7.1.

Let `(a, u)` be a smooth map from the punctured surface to `ℝ × Q` which is asymptotic to cylinders over periodic orbits, with weights admissible for these orbits. The linearized operator acts on the
sections of `(a, u)^* T(ℝ × Q)`.

* `exists_punctureFrames_map`: the frames at the punctures, from the asymptotic forms over the periodic orbits.
* `finrank_mapFrame`: the fibre of a frame of the bundle has the dimension of `ℝ × Q`.
* **`index_mapBundle`**: on the decaying sections `ind = 2n (1 + #N - g_a - #W.D) - n #Γ + Σ_x μ(Φ_{S_x - ε}) + 2 c₁`, `c₁` relative to the frames at the punctures. This is the index of
  Proposition 1.7.1 before the asymptotic constants and the variations of the domain. The frame over the punctured surface, by which `c₁` is defined, is given.
* `TrivEnds.globalFrame`: the constant frame of a trivial bundle, with `c₁ = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop Ambient tanMap)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.EndSystem.EndBundle

/-! ## 1. The trivial bundle -/

section Triv

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The constant frame of the trivial bundle.** -/
def TrivEnds.globalFrame (T : TrivEnds W F) : GlobalFrame F T.frames where
  G _ := ContinuousLinearMap.id ℝ F
  L _ := ContinuousLinearMap.id ℝ F
  G_coeff := .const _
  L_coeff := .const _
  inv _ _ _ := rfl
  proj _ _ _ := rfl
  cplx _ _ _ := rfl
  lim_G x _ _ := by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    exact ⟨φ, hφ, fun k m _ => .const (W.w_pos m x).le _⟩
  lim_L x _ _ := by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    exact ⟨φ, hφ, fun k m _ => .const (W.w_pos m x).le _⟩
  pair_G _ _ _ := rfl
  pair_L _ _ _ := rfl
  e := T.e
  e_cplx := T.cplx
  β x := UnitaryLoop.one (T.J x)
  smooth_β _ := UnitaryLoop.isSmooth_one
  lim x k m := (end_zero (W.w_pos m x.1).le).congr (s₁ := 0) fun p _ => ContinuousLinearMap.ext fun v =>
    ((congrArg (· - (v : T.V x)) ((T.e x).symm_apply_apply v)).trans (sub_self (v : T.V x))).symm

/-- Its first Chern number is `0`. -/
theorem TrivEnds.chern_globalFrame [Fintype W.Γ] (T : TrivEnds W F) : T.globalFrame.chern = 0 := by
  have h : ∀ x, maslov (spLoop (T.globalFrame.β x)) = 0 := fun x => UnitaryLoop.maslov_one
  rw [GlobalFrame.chern, Finset.sum_congr rfl fun x _ => h x, Finset.sum_const_zero, neg_zero]

end Triv

/-! ## 2. Maps to `ℝ × Q` -/

section Maps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]

/-- **The frames at the punctures of a map with ends at periodic orbits.** -/
theorem exists_punctureFrames_map [T2Space Q] (ho : HasOrbitEnds W J a u) : Nonempty ((mapBundle 𝒜 h).PunctureFrames (mapTerm 𝒜 a u)) :=
  (isAsymptotic_mapBundle 𝒜 h ho).exists_punctureFrames (isZeroOrder_mapTerm 𝒜 h)

/-- **The rank**: `dim_ℂ F₀ = n`, for `dim Q = 2n - 1`. -/
theorem finrank_mapFrame [Nonempty X.S] (𝒢 : SurfFrame F₀ (mapBundle 𝒜 h)) : finrank ℂ F₀ = n := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ W.pts := by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart (Classical.arbitrary X.S)
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) _)
    exact ⟨_, (hs (s, 0) le_rfl).2⟩
  let T : ℝ × E →ₗ[ℝ] ℝ × (ι → ℝ) := LinearMap.prodMap LinearMap.id (tanMap E Φ (u y) : E →ₗ[ℝ] ι → ℝ)
  have hT : Injective T := fun v w hvw => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw
    exact Prod.ext h1 (𝒜.injective_tan (u y) h2)
  let G : F₀ →ₗ[ℝ] ℝ × (ι → ℝ) := (𝒢.G y : F₀ →ₗ[ℝ] ℝ × (ι → ℝ))
  have hG : Injective G := fun v w hvw => by rw [← 𝒢.inv y hy v, ← 𝒢.inv y hy w]; exact congrArg _ hvw
  have e : LinearMap.range T = LinearMap.range G := by
    ext v
    have h1 : v ∈ LinearMap.range T ↔ v ∈ (mapBundle 𝒜 h).fib y := by
      rw [mem_fib_mapBundle 𝒜 h hy]
      exact ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩
    rw [h1, mem_fib _ hy]
    exact ⟨fun hv => ⟨𝒢.L y v, (𝒢.proj y hy v).trans hv⟩, by rintro ⟨w, rfl⟩; exact 𝒢.P_G hy w⟩
  have h1 := LinearMap.finrank_range_of_inj hT
  have h2 := LinearMap.finrank_range_of_inj hG
  rw [e, h2, finrank_real_of_complex, finrank_prod, finrank_self, H.dim] at h1
  have := H.one_le
  omega

/-- **The index of the linearized Cauchy–Riemann operator on the decaying sections.** `S_x` are the loops of the operator in the frames `𝓕` at the punctures, and `c₁` is the first Chern number of
`(a, u)^* T(ℝ × Q)` relative to these frames. -/
theorem index_mapBundle [Nonempty X.S] [Fintype W.Γ] {𝓕 : (mapBundle 𝒜 h).PunctureFrames (mapTerm 𝒜 a u)} (𝒢 : GlobalFrame F₀ 𝓕) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ)
    {D : ScOperator (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((mapBundle 𝒜 h).sp ℓ hℓ)}
    (hD : ∀ m v y, (mapBundle 𝒜 h).ev hℓ m y (D m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    {ε : ℝ} (hε : 0 < ε) (hε' : ∀ x ∈ W.Γ, ε < W.w (m + 1) x) :
    (D m).IsFredholm ∧ fredholmIndex (D m) =
      2 * n * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - n * W.Γ.ncard + ∑ x, czE (𝓕.Φ x).J₀ (𝓕.Φ x).loop ε + 2 * 𝒢.chern :=
  finrank_mapFrame 𝒜 h 𝒢.toSurfFrame ▸ 𝒢.index_formula (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) m hD hε hε'

end Maps

end SFT.EndSystem.EndBundle
