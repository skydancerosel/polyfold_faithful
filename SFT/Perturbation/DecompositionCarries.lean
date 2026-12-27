import SFT.Perturbation.DecompositionExact
import SFT.Perturbation.CoherentDiscsLocal

/-!
# The coordinates at the free punctures of the glued buildings, 1

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18.

* **`SurfaceGluing.Carries.carriesDiscs`**: a decomposition with the surface gluing `SG` carries the coordinates of the pieces, at the ends which are not paired, to the coordinates `endExpr` in the discs of the chart (`Decomposition.CarriesDiscs`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀}
  [CompactSpace Q] [HasProperEmbedding E Q]
  {ρ m L : ℝ} {z : Λ × X.Sp 0} {hp : z.2 ∈ X.O} {q : ∀ b, (𝔛.fam b).Sp 0} {φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ}
  {Ec : ∀ f : FreePunct X.B, (Λ × (X.𝓕.T.F f.1.1).Param) × ℂ → ℂ}

/-- The disc of an end which is not paired lies in the domain, and `Θ` is injective on it. -/
theorem SurfaceGluing.injOn_disc (SG : SurfaceGluing Γf S ρ m z hp q φ) {w : Σ b, ((𝔛.fam b).surf (q b)).S} (hw : w ∈ rawFree q) (hA : w ∉ SG.𝔓.A) :
    (endDiscs φ).D w ⊆ SG.𝔓.dom (endDiscs φ) (1 / 2) univ ∧ InjOn SG.Θ ((endDiscs φ).D w) := by
  have h0 : ∀ ζ ∈ (endDiscs φ).D w, ∀ e ∈ SG.𝔓.A, ζ ∉ (endDiscs φ).D e := fun ζ hζ e he h => hA (SG.discs.disj w hw e (SG.ends he) ζ hζ h ▸ he)
  have h1 : (endDiscs φ).D w ⊆ SG.𝔓.dom (endDiscs φ) (1 / 2) univ := fun ζ hζ => ⟨mem_univ _, fun e he _ h => absurd h (h0 ζ hζ e he)⟩
  refine ⟨h1, fun ζ hζ ζ' hζ' h => ?_⟩
  rcases (SG.gluing.eq_iff ζ (h1 hζ) ζ' (h1 hζ')).1 h with h2 | ⟨e, he, -, ⟨h2, -⟩, -⟩
  · exact h2
  · exact absurd h2 (h0 ζ hζ e he)

/-- **The coordinates of the pieces are carried to the coordinates `ζ exp E(…, ζ)`** at the free punctures of the glued building. -/
theorem SurfaceGluing.Carries.carriesDiscs {SG : SurfaceGluing Γf S ρ m z hp q φ} (hC : SG.Carries S Ec) {hq : ∀ b, q b ∈ (𝔛.fam b).O} {d : K → DiscFam δ}
    (hd : ∀ w ∈ rawFree q, ∃ h : ((𝔛.fam w.1).surf (q w.1)).IsHolChart (φ w) w.2, d w.1 ((𝔛.fam w.1).glued (q w.1) (hq w.1)) w.2 = DiscAt.mk (CoordAt.ofChart h))
    {str : EndStraightening H} (Dec : Decomposition str L d (fun b => (𝔛.fam b).glued (q b) (hq b)) (X.glued z.2 hp)) (h1 : ∀ b y, Dec.Θ ⟨b, y⟩ = SG.Θ ⟨b, y⟩) (h2 : Dec.𝔓 = SG.𝔓)
    (e : PtDiscs (X.glued z.2 hp)) (he : ∀ f : FreePunct X.B, Reads X z.2 f.2 e (endExpr Ec z f)) : Dec.CarriesDiscs (moved (Building.Iso.refl _) e) := by
  intro b (ζ : ((𝔛.fam b).surf (q b)).S) hζ hA hfree
  have hζ' : ζ ∈ ((𝔛.fam b).glued (q b) (hq b)).data.neg ∪ ((𝔛.fam b).glued (q b) (hq b)).data.pos := hζ
  rw [CenterFam.free_glued] at hζ'
  obtain ⟨y, hy, hyζ⟩ := hζ'
  have hw : (⟨b, ζ⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∈ rawFree q := ⟨b, y, hy, by rw [← hyζ]⟩
  have hwA : (⟨b, ζ⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∉ SG.𝔓.A := h2 ▸ hA
  obtain ⟨hφ, hdφ⟩ := hd _ hw
  have hΘ : Dec.Θ = SG.Θ := funext fun w => h1 w.1 w.2
  have hfree' : SG.Θ ⟨b, ζ⟩ ∈ (X.glued z.2 hp).data.neg ∪ (X.glued z.2 hp).data.pos := (congrArg (· ∈ (X.glued z.2 hp).data.neg ∪ (X.glued z.2 hp).data.pos) (h1 b ζ)).mp hfree
  rw [free_glued] at hfree'
  obtain ⟨x, hx, hxΘ⟩ := hfree'
  obtain ⟨-, h3⟩ := hC ⟨x, hx⟩
  obtain ⟨h, h4, κ, h5⟩ := h3 _ hw hwA hxΘ.symm e (he ⟨x, hx⟩)
  obtain ⟨hdom, hinj⟩ := SG.injOn_disc hw hwA
  -- near `ζ`
  have hmk : Tendsto (fun t : ((𝔛.fam b).surf (q b)).S => (⟨b, t⟩ : Σ b, ((𝔛.fam b).surf (q b)).S)) (𝓝 ζ) (𝓝 ⟨b, ζ⟩) := (continuous_sigmaMk (σ := fun b => ((𝔛.fam b).surf (q b)).S)).tendsto ζ
  have h6 : ∀ᶠ t in 𝓝 ζ, h.1 (SG.Θ ⟨b, t⟩) = κ * φ ⟨b, ζ⟩ t := (hmk.eventually h5).mono fun t ht => ht.trans (congrArg (κ * ·) (endDiscs_h φ ⟨b, ζ⟩ t))
  have hD : ∀ᶠ t in 𝓝 ζ, (⟨b, t⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∈ (endDiscs φ).D ⟨b, ζ⟩ := by
    have h7 : ∀ᶠ t in 𝓝 ζ, ‖φ ⟨b, ζ⟩ t‖ < 1 := by
      have h8 := ((φ ⟨b, ζ⟩).continuousAt hφ.1).norm
      have h9 : φ ⟨b, ζ⟩ ζ = 0 := hφ.2.1
      refine h8.eventually_lt_const (?_ : ‖φ ⟨b, ζ⟩ ζ‖ < 1)
      rw [h9, norm_zero]; exact one_pos
    filter_upwards [(φ ⟨b, ζ⟩).open_source.mem_nhds hφ.1, h7] with t a1 a2 using ⟨t, ⟨a1, a2⟩, rfl⟩
  -- the factor is not zero
  have hκ : κ ≠ 0 := by
    rintro rfl
    have hcont : Tendsto (fun t => SG.Θ ⟨b, t⟩) (𝓝 ζ) (𝓝 (X.pr z.2 x)) := by
      rw [hxΘ]; exact Intertwines.continuousAt' (SG.hol b ζ (hdom hD.self_of_nhds))
    obtain ⟨ψ, hψ, h7⟩ := h.2
    have h8 : ∀ᶠ t in 𝓝 ζ, t = ζ := by
      filter_upwards [h6, hD, hcont.eventually h7, hcont.eventually (ψ.open_source.mem_nhds hψ.1)] with t a1 a2 a3 a4
      have h9 : SG.Θ ⟨b, t⟩ = SG.Θ ⟨b, ζ⟩ := by
        rw [← hxΘ]
        refine ψ.injOn a4 hψ.1 ?_
        rw [hψ.2.1, ← a3, a1, zero_mul]
      exact eq_of_heq (Sigma.mk.inj (hinj a2 hD.self_of_nhds h9)).2
    have h9 : ∀ᶠ s in 𝓝 (0 : ℂ), s = 0 := by
      have h10 : (0 : ℂ) ∈ (φ ⟨b, ζ⟩).target := hφ.2.1 ▸ (φ ⟨b, ζ⟩).map_source hφ.1
      filter_upwards [(tendsto_chart_symm hφ).eventually h8, (φ ⟨b, ζ⟩).open_target.mem_nhds h10] with s a1 a2
      rw [← (φ ⟨b, ζ⟩).right_inv a2, a1]; exact hφ.2.1
    obtain ⟨s, hs, hs0⟩ := ((h9.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    exact hs0 hs
  have hk : IsCoord fun s : ℂ => κ * s := ⟨by fun_prop, mul_zero _, by simpa using hκ⟩
  have key : ∀ s, s = SG.Θ ⟨b, ζ⟩ → ∀ h : CoordAt (surf X z.2) s, e s = DiscAt.mk h → (∀ᶠ t in 𝓝 ζ, h.1 (SG.Θ ⟨b, t⟩) = κ * φ ⟨b, ζ⟩ t) →
      ∃ h' : CoordAt (X.glued z.2 hp).dom (SG.Θ ⟨b, ζ⟩), moved (Building.Iso.refl _) e (X.glued z.2 hp) (SG.Θ ⟨b, ζ⟩) = DiscAt.mk h' ∧ ∀ᶠ t in 𝓝 ζ, h'.1 (SG.Θ ⟨b, t⟩) = κ * φ ⟨b, ζ⟩ t := by
    rintro _ rfl h h4 h6
    refine ⟨CoordAt.pull (Building.Iso.refl (X.glued z.2 hp)).φ h, ?_, h6⟩
    rw [moved_self]
    exact (congrArg (DiscAt.pull (Building.Iso.refl (X.glued z.2 hp)).φ) h4).trans (DiscAt.pull_mk _ _)
  obtain ⟨h', h7, h8⟩ := key _ hxΘ h h4 h6
  rw [hΘ]
  refine ⟨CoordAt.ofIsCoord hφ hk, h', hdφ.trans (DiscAt.mk_eq.2 ⟨κ⁻¹, inv_ne_zero hκ, Eventually.of_forall fun t => ?_⟩), h7, h8⟩
  exact (inv_mul_cancel_left₀ hκ _).symm

end SFT.Perturbation
