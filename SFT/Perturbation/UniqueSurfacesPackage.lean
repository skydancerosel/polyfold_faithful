import SFT.Perturbation.UniqueSurfacesRealize

/-!
# The gluing of a surface from pieces with varying discs, with all neighbourhoods

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 2.

* `CutDiscs`: discs with given germs at the cut pairs; `exists_cutDiscs`.
* **`CutPackage`**: the surface `α`, cut into the pieces `β_b`; discs with given germs at the cut pairs, the gluing with varying discs, and the neighbourhoods and tests of `VaryGluing.CompareData`. **`exists_cutPackage`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

/-- **Discs with given germs** at the nodal points which are not in `I`. -/
structure CutDiscs {Y : NodalSurface 0} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (I : Set (nodalPts Y)) (gm : nodalPts Y → W → ℂ → ℂ) (w₀ : W) where
  O : Set W
  B : NodalDiscs Y W O
  isOpen : IsOpen O
  mem : w₀ ∈ O
  inner : ∀ x ∈ I, ∀ w ∈ O, ∀ ζ, (B.Γ x).G (w, ζ) = ζ
  germ : ∀ x ∉ I, ∀ᶠ w in 𝓝 w₀, ∀ᶠ ζ in 𝓝 (0 : ℂ), gm x w ζ = (B.Γ x).G (w, ζ)
  M₀ : ℝ
  M₀_pos : 0 < M₀
  scale : ∀ᶠ w in 𝓝 w₀, ∀ x, ∀ ζ : ℂ, ‖ζ‖ < M₀⁻¹ → ‖(B.Γ' x).G (w, ζ)‖ < 1 ∧ DifferentiableAt ℂ (fun z => (B.Γ' x).G (w, z)) ζ

theorem exists_cutDiscs {Y : NodalSurface 0} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (I : Set (nodalPts Y)) {gm : nodalPts Y → W → ℂ → ℂ} {w₀ : W} {G : nodalPts Y → W × ℂ → ℂ}
    (h : ∀ x ∉ I, IsHolFam (G x) w₀) (hg : ∀ x ∉ I, ∀ᶠ w in 𝓝 w₀, ∀ᶠ ζ in 𝓝 (0 : ℂ), gm x w ζ = ζ * Complex.exp (G x (w, ζ))) : Nonempty (CutDiscs I gm w₀) := by
  obtain ⟨O, B, r, h1, h2, hr, h3, h4⟩ := exists_nodalDiscs_inner I h
  have h5 : ∀ᶠ q : W × ℂ in 𝓝 (w₀, 0), ∀ x, ‖(B.Γ' x).G q‖ < 1 ∧ DifferentiableAt ℂ (fun z => (B.Γ' x).G (q.1, z)) q.2 := eventually_all.2 fun x => by
    refine Filter.Eventually.and ?_ ((B.Γ' x).holo w₀ h2)
    refine ((B.Γ' x).smooth w₀ h2 0).continuousAt.norm.eventually (gt_mem_nhds ?_)
    change ‖(B.Γ' x).G (w₀, 0)‖ < 1
    rw [(B.Γ' x).zero w₀ h2, norm_zero]; exact one_pos
  rw [nhds_prod_eq] at h5
  obtain ⟨pa, ha, pb, hb, h6⟩ := eventually_prod_iff.1 h5
  obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff_ball.1 hb
  refine ⟨⟨O, B, h1, h2, h3, fun x hx => ?_, ε⁻¹, inv_pos.2 hε, ?_⟩⟩
  · filter_upwards [hg x hx, h1.mem_nhds h2] with w a1 a2
    filter_upwards [a1, closedBall_mem_nhds (0 : ℂ) hr] with ζ b1 b2
    rw [b1, h4 x hx w a2 ζ (mem_closedBall_zero_iff.1 b2)]
  · filter_upwards [ha] with w hw x ζ hζ
    rw [inv_inv] at hζ
    exact h6 hw (h7 ζ (mem_ball_zero_iff.2 hζ)) x

variable {L : Type} {α : MarkedSurface L} {K : Type} [Fintype K] {β : K → MarkedSurface L} {κ : (NodedSurface.sigma fun b => (β b).X).S → α.X.S} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The data for a surface `α` which is cut into the pieces `β_b`**, with the families `F` and `F'_b` and the germs `gm_x(τ, ζ)` of coordinates at the cut pairs. -/
structure CutPackage (hκ : IsCut α.X (fun b => (β b).X) κ) (F : LocalFamily α) (F' : ∀ b, LocalFamily (β b)) (gm : nodalPts α.X → P → ℂ → ℂ) (τ₀ : P) where
  discs : CutDiscs (W := P × F.𝔡.E) (IsCut.inner κ hκ) (fun x w ζ => gm x w.1 ζ) (τ₀, 0)
  S : VaryGluing F discs.B τ₀
  lam : ∀ b, F.𝔡.E →L[ℝ] (F' b).𝔡.E
  bij : Bijective fun v b => lam b v
  hol : ∀ᶠ v in 𝓝 (0 : F.𝔡.E), ∀ b p, Intertwines ((F' b).𝔡.j (lam b v)) (F.𝔡.j v) (fun p => κ ⟨b, p⟩) p
  cmp : S.CompareData hκ (F' := F') bij

theorem exists_cutPackage {hκ : IsCut α.X (fun b => (β b).X) κ} {F : LocalFamily α} {F' : ∀ b, LocalFamily (β b)} {gm : nodalPts α.X → P → ℂ → ℂ} {τ₀ : P} (hF : IsUniformizing .exponential F) (hst : α.IsStable)
    (hd : hκ.IsDiscs F.𝒟 fun b => (F' b).𝒟) {lam : ∀ b, F.𝔡.E →L[ℝ] (F' b).𝔡.E} (hbij : Bijective fun v b => lam b v) (hlam : ∀ᶠ v in 𝓝 (0 : F.𝔡.E), ∀ b p, Intertwines ((F' b).𝔡.j (lam b v)) (F.𝔡.j v) (fun p => κ ⟨b, p⟩) p)
    {G : nodalPts α.X → P × ℂ → ℂ} (h : ∀ x ∉ IsCut.inner κ hκ, IsHolFam (G x) τ₀) (hg : ∀ x ∉ IsCut.inner κ hκ, ∀ᶠ w in 𝓝 τ₀, ∀ᶠ ζ in 𝓝 (0 : ℂ), gm x w ζ = ζ * Complex.exp (G x (w, ζ))) : Nonempty (CutPackage hκ F F' gm τ₀) := by
  have t : Tendsto (Prod.fst : P × F.𝔡.E → P) (𝓝 (τ₀, 0)) (𝓝 τ₀) := continuous_fst.tendsto _
  obtain ⟨C⟩ := exists_cutDiscs (W := P × F.𝔡.E) (IsCut.inner κ hκ) (gm := fun x w ζ => gm x w.1 ζ) (w₀ := (τ₀, 0)) (G := fun x q => G x (q.1.1, q.2)) (fun x hx => (h x hx).comp_clm (ContinuousLinearMap.fst ℝ P F.𝔡.E) rfl) fun x hx => t.eventually (hg x hx)
  obtain ⟨S⟩ := exists_varyGluing (B := C.B) hF C.isOpen C.mem
  obtain ⟨c⟩ := S.exists_compareData hF hst hκ C.mem C.inner hd hbij hlam
  exact ⟨⟨C, S, lam, hbij, hlam, c⟩⟩

end SFT
