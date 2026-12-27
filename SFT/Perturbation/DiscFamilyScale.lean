import SFT.Perturbation.DiscFieldFactor

/-!
# Coordinates at the nodal points with a prescribed leading coefficient

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13–16.

`exists_nodalDiscs` and `exists_nodalDiscs_const` give families of diffeomorphisms of the disc with the germ `c_x ζ exp G_x(w, ζ)` with a constant `c_x`. If several punctures of one piece are straightened at the same depth `L`, the constants
have to be the same at all of them. Here the germ is `ζ exp G_x(w, ζ)` itself.

* `DiscFamily.comp`: the composition of two families.
* `exists_scale`: for every `g : ℂ` a diffeomorphism of the disc which is `z ↦ e^g z` near `0` and the identity near the boundary; it is a composition of diffeomorphisms with small `g`.
* **`IsHolFam.exists_discFamily_full`**, **`exists_nodalDiscs_full`**: the families with the germ `ζ exp G_x(w, ζ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

section Comp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W}

/-- **The composition of two families**: `z ↦ Γ₁(w, Γ₂(w, z))`. -/
def DiscFamily.comp (Γ₁ Γ₂ : DiscFamily W O) : DiscFamily W O where
  G q := Γ₁.G (q.1, Γ₂.G q)
  smooth w hw z := (Γ₁.smooth w hw _).comp (w, z) (contDiffAt_fst.prodMk (Γ₂.smooth w hw z))
  holo w hw := by
    have t : Tendsto (fun q : W × ℂ => (q.1, Γ₂.G q)) (𝓝 (w, 0)) (𝓝 (w, 0)) := by
      have h := (continuous_fst.tendsto (w, (0 : ℂ))).prodMk_nhds (Γ₂.smooth w hw 0).continuousAt.tendsto
      rwa [Γ₂.zero w hw] at h
    filter_upwards [t.eventually (Γ₁.holo w hw), Γ₂.holo w hw] with q h1 h2
    exact DifferentiableAt.comp q.2 (g := fun z => Γ₁.G (q.1, z)) h1 h2
  zero w hw := by rw [Γ₂.zero w hw, Γ₁.zero w hw]
  ne_zero w hw z hz := Γ₁.ne_zero w hw _ (Γ₂.ne_zero w hw z hz)
  imm w hw z := by
    have d : ∀ (Γ : DiscFamily W O) (z : ℂ), DifferentiableAt ℝ (fun z => Γ.G (w, z)) z := fun Γ z =>
      ((Γ.smooth w hw z).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have e : fderiv ℝ (fun z => Γ₁.G (w, Γ₂.G (w, z))) z = (fderiv ℝ (fun z => Γ₁.G (w, z)) (Γ₂.G (w, z))).comp (fderiv ℝ (fun z => Γ₂.G (w, z)) z) :=
      fderiv_comp z (g := fun z => Γ₁.G (w, z)) (d Γ₁ _) (d Γ₂ z)
    rw [e]
    exact (Γ₁.imm w hw _).comp (Γ₂.imm w hw z)
  eq_self w hw z hz := by rw [Γ₂.eq_self w hw z hz, Γ₁.eq_self w hw z hz]
  maps w hw z hz := Γ₁.maps w hw _ (Γ₂.maps w hw z hz)

theorem DiscFamily.comp_G (Γ₁ Γ₂ : DiscFamily W O) (w : W) (z : ℂ) : (Γ₁.comp Γ₂).G (w, z) = Γ₁.G (w, Γ₂.G (w, z)) := rfl

end Comp

namespace Perturbation

/-- The multiplication by `e^w` near `0`, for small `w ∈ ℂ`, as a family of diffeomorphisms of the disc. -/
theorem exists_scale_small : ∃ (O : Set ℂ) (Γ Γ' : DiscFamily ℂ O) (r : ℝ), IsOpen O ∧ (0 : ℂ) ∈ O ∧ 0 < r ∧
    (∀ w ∈ O, ∀ z, Γ.G (w, Γ'.G (w, z)) = z) ∧ (∀ w ∈ O, ∀ z, Γ'.G (w, Γ.G (w, z)) = z) ∧ ∀ w ∈ O, ∀ z, ‖z‖ ≤ r → Γ.G (w, z) = z * Complex.exp w :=
  IsHolFam.exists_discFamily_of_zero (G := fun q : ℂ × ℂ => q.1) (w₀ := 0) ⟨Eventually.of_forall fun _ => contDiffAt_fst, Eventually.of_forall fun _ => differentiableAt_const _⟩ rfl

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The multiplication by `e^g` near `0`**, for every `g ∈ ℂ`, as a diffeomorphism of the disc which is the identity near the boundary. -/
theorem exists_scale (O : Set W) (hO : IsOpen O) (g : ℂ) : ∃ (Γ Γ' : DiscFamily W O) (r : ℝ), 0 < r ∧
    (∀ w ∈ O, ∀ z, Γ.G (w, Γ'.G (w, z)) = z) ∧ (∀ w ∈ O, ∀ z, Γ'.G (w, Γ.G (w, z)) = z) ∧ ∀ w ∈ O, ∀ z, ‖z‖ ≤ r → Γ.G (w, z) = z * Complex.exp g := by
  obtain ⟨V, Γ, Γ', r, hV, h0, hr, h1, h2, h3⟩ := exists_scale_small
  -- `g / n` is small
  obtain ⟨n, hn, hn0⟩ : ∃ n : ℕ, g / n ∈ V ∧ n ≠ 0 := by
    have : Tendsto (fun n : ℕ => g / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat g
    exact ((this.eventually (hV.mem_nhds h0)).and (eventually_ne_atTop 0)).exists
  have hπ : ContDiffOn ℝ ∞ (fun _ : W => g / (n : ℂ)) O := contDiffOn_const
  let Γ₁ := Γ.compPar (fun _ : W => g / (n : ℂ)) hO hπ fun _ _ => hn
  let Γ₁' := Γ'.compPar (fun _ : W => g / (n : ℂ)) hO hπ fun _ _ => hn
  have key : ∀ k : ℕ, ∃ (Δ Δ' : DiscFamily W O) (ρ : ℝ), 0 < ρ ∧ (∀ w ∈ O, ∀ z, Δ.G (w, Δ'.G (w, z)) = z) ∧ (∀ w ∈ O, ∀ z, Δ'.G (w, Δ.G (w, z)) = z) ∧
      ∀ w ∈ O, ∀ z, ‖z‖ ≤ ρ → Δ.G (w, z) = z * Complex.exp (k * (g / n)) := fun k => by
    induction k with
    | zero => exact ⟨DiscFamily.idFam O, DiscFamily.idFam O, 1, one_pos, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ z _ => by simp [DiscFamily.idFam]⟩
    | succ k ih =>
      obtain ⟨Δ, Δ', ρ, hρ, a1, a2, a3⟩ := ih
      set c := ‖Complex.exp (k * (g / n))‖ with hc
      have hc0 : 0 < c := norm_pos_iff.2 (Complex.exp_ne_zero _)
      refine ⟨Γ₁.comp Δ, Δ'.comp Γ₁', min ρ (r / c), lt_min hρ (div_pos hr hc0), fun w hw z => ?_, fun w hw z => ?_, fun w hw z hz => ?_⟩
      · rw [DiscFamily.comp_G, DiscFamily.comp_G, a1 w hw]; exact h1 _ hn z
      · rw [DiscFamily.comp_G, DiscFamily.comp_G]
        exact (congrArg (fun t => Δ'.G (w, t)) (h2 _ hn _)).trans (a2 w hw z)
      · rw [DiscFamily.comp_G, a3 w hw z (hz.trans (min_le_left _ _))]
        refine (h3 _ hn _ ?_).trans ?_
        · rw [norm_mul, ← hc, ← le_div_iff₀ hc0]; exact hz.trans (min_le_right _ _)
        · rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  obtain ⟨Δ, Δ', ρ, hρ, a1, a2, a3⟩ := key n
  refine ⟨Δ, Δ', ρ, hρ, a1, a2, fun w hw z hz => (a3 w hw z hz).trans ?_⟩
  rw [mul_div_cancel₀ g (Nat.cast_ne_zero.2 hn0)]

variable [FiniteDimensional ℝ W]

/-- **The coordinates `z exp G(w, z)` near `0`**, without a condition on `G(w₀, 0)`. -/
theorem IsHolFam.exists_discFamily_full {G : W × ℂ → ℂ} {w₀ : W} (h : IsHolFam G w₀) : ∃ (O : Set W) (Γ Γ' : DiscFamily W O) (r : ℝ), IsOpen O ∧ w₀ ∈ O ∧ 0 < r ∧
    (∀ w ∈ O, ∀ z, Γ.G (w, Γ'.G (w, z)) = z) ∧ (∀ w ∈ O, ∀ z, Γ'.G (w, Γ.G (w, z)) = z) ∧ ∀ w ∈ O, ∀ z, ‖z‖ ≤ r → Γ.G (w, z) = z * Complex.exp (G (w, z)) := by
  have hc : IsHolFam (fun q => G q - G (w₀, 0)) w₀ := h.sub ⟨Eventually.of_forall fun _ => contDiffAt_const, Eventually.of_forall fun _ => differentiableAt_const _⟩
  obtain ⟨O, Γ, Γ', r, hO, h0, hr, h1, h2, h3⟩ := hc.exists_discFamily_of_zero (sub_self _)
  obtain ⟨Δ, Δ', ρ, hρ, a1, a2, a3⟩ := exists_scale O hO (G (w₀, 0))
  -- the inner map has small values near `(w₀, 0)`
  have hs : ∀ᶠ q : W × ℂ in 𝓝 (w₀, 0), ‖Γ.G q‖ < ρ := by
    have := (Γ.smooth w₀ h0 0).continuousAt.norm
    refine this.eventually (gt_mem_nhds ?_)
    simp only [Γ.zero w₀ h0, norm_zero]; exact hρ
  obtain ⟨U, hU, P, hP, hUP⟩ := mem_nhds_prod_iff.1 hs
  obtain ⟨ε, hε, hεP⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hP
  obtain ⟨U', hU', hU'o, hU'0⟩ := _root_.mem_nhds_iff.1 hU
  have hO' : IsOpen (O ∩ U') := hO.inter hU'o
  have hm : MapsTo (id : W → W) (O ∩ U') O := fun _ hw => hw.1
  refine ⟨O ∩ U', (Δ.comp Γ).compPar id hO' contDiffOn_id hm, (Γ'.comp Δ').compPar id hO' contDiffOn_id hm, min r ε, hO', ⟨h0, hU'0⟩, lt_min hr hε, fun w hw z => ?_, fun w hw z => ?_, fun w hw z hz => ?_⟩
  · change Δ.G (w, Γ.G (w, Γ'.G (w, Δ'.G (w, z)))) = z
    rw [h1 w hw.1, a1 w hw.1]
  · change Γ'.G (w, Δ'.G (w, Δ.G (w, Γ.G (w, z)))) = z
    rw [a2 w hw.1, h2 w hw.1]
  · change Δ.G (w, Γ.G (w, z)) = _
    have h4 : ‖Γ.G (w, z)‖ < ρ := hUP (show (w, z) ∈ U ×ˢ P from ⟨hU' hw.2, hεP (mem_closedBall_zero_iff.2 (hz.trans (min_le_right _ _)))⟩)
    rw [a3 w hw.1 _ h4.le, h3 w hw.1 z (hz.trans (min_le_left _ _)), mul_assoc, ← Complex.exp_add, sub_add_cancel]

/-- **Coordinates at finitely many points with the germs `ζ exp G_x(w, ζ)`**, for parameters in one neighbourhood of `w₀`. -/
theorem exists_discFamilies_full {ι : Type} [Finite ι] {G : ι → W × ℂ → ℂ} {w₀ : W} (h : ∀ x, IsHolFam (G x) w₀) :
    ∃ (O : Set W) (Γ Γ' : ι → DiscFamily W O) (r : ℝ), IsOpen O ∧ w₀ ∈ O ∧ 0 < r ∧ (∀ x, ∀ w ∈ O, ∀ z, (Γ x).G (w, (Γ' x).G (w, z)) = z ∧ (Γ' x).G (w, (Γ x).G (w, z)) = z) ∧
      ∀ x, ∀ w ∈ O, ∀ ζ, ‖ζ‖ ≤ r → (Γ x).G (w, ζ) = ζ * Complex.exp (G x (w, ζ)) := by
  choose O Γ Γ' r hO h0 hr h1 h2 h3 using fun x => (h x).exists_discFamily_full
  have hO' : IsOpen (⋂ x, O x) := isOpen_iInter_of_finite hO
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ x, ρ ≤ r x := by
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x, ρ ≤ r x := eventually_all.2 fun x => nhdsWithin_le_nhds ((eventually_lt_nhds (hr x)).mono fun _ a => a.le)
    obtain ⟨ρ, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, b, a⟩
  have hm : ∀ x, MapsTo (id : W → W) (⋂ x, O x) (O x) := fun x w hw => mem_iInter.1 hw x
  exact ⟨_, fun x => (Γ x).compPar id hO' contDiffOn_id (hm x), fun x => (Γ' x).compPar id hO' contDiffOn_id (hm x), ρ, hO', mem_iInter.2 h0, hρ,
    fun x w hw z => ⟨h1 x w (hm x hw) z, h2 x w (hm x hw) z⟩, fun x w hw ζ hζ => h3 x w (hm x hw) ζ (hζ.trans (hρr x))⟩

/-- **Coordinates at the nodal points with the germs `ζ exp G_x(w, ζ)`** near `0`, as `NodalDiscs`. -/
theorem exists_nodalDiscs_full {Y : NodalSurface 0} {G : nodalPts Y → W × ℂ → ℂ} {w₀ : W} (h : ∀ x, IsHolFam (G x) w₀) :
    ∃ (O : Set W) (N : NodalDiscs Y W O) (r : ℝ), IsOpen O ∧ w₀ ∈ O ∧ 0 < r ∧ ∀ x, ∀ w ∈ O, ∀ ζ, ‖ζ‖ ≤ r → (N.Γ x).G (w, ζ) = ζ * Complex.exp (G x (w, ζ)) := by
  obtain ⟨O, Γ, Γ', r, hO, h0, hr, h1, h2⟩ := exists_discFamilies_full h
  exact ⟨O, ⟨Γ, Γ', fun x w hw z => (h1 x w hw z).1, fun x w hw z => (h1 x w hw z).2⟩, r, hO, h0, hr, h2⟩

end Perturbation

end SFT
