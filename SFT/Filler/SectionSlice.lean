import SFT.Filler.SectionChart
import SFT.Building.SliceChart

/-!
# Charts of the target in which a submanifold is linear

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.4: at the additional marked points `z ∈ Ξ` the maps satisfy `u(z) ∈ H_z` for submanifolds `H_z ⊂ Q`.

* **`Transversal.exists_chart`**: for a submanifold `H = {h = 0}` of codimension `d` near `q₀` there is a chart `κ` of `Q` at `q₀` with `h = L ∘ κ` and `L` linear.
* **`SectionChart.transversal_map`**: if `κ_z` is such a chart, then `h(q) = Dh(u(z)) v` for the point `q` with `e_z(b, DΦ v) = (a(z) + b, Φ(q))`. Thus **`mem_carrier_iff`**: the condition `q ∈ H_z` is the linear
  condition `Dh(u(z)) v = 0` on `v`.
* `exists_transLin`: a linear map `ℓ` on `ℝ^ι` with `ℓ(DΦ v) = Dh(u(z)) v`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SFT.Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {d : ℕ}

/-- The derivative of the equation of `H`. -/
def Transversal.der (T : Transversal E Q d) (q : Q) : E →L[ℝ] RN d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN d) T.h q

lemma Transversal.hasMFDerivAt (T : Transversal E Q d) (q : Q) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, RN d) T.h q (T.der q) :=
  ((T.smooth q).mdifferentiableAt (by simp)).hasMFDerivAt

lemma Transversal.surj_der (T : Transversal E Q d) : Surjective (T.der T.q₀) := T.surj

/-- **A chart of `Q` in which `H` is linear.** -/
theorem Transversal.exists_chart (T : Transversal E Q d) {ι' : Type} [Fintype ι'] (hι : Fintype.card ι' = finrank ℝ E) :
    ∃ (κ : OpenPartialHomeomorph Q (ι' → ℝ)) (L : (ι' → ℝ) →L[ℝ] RN d), IsDiffeoChart E κ ∧ T.q₀ ∈ κ.source ∧ κ.source ⊆ T.dom ∧ ∀ q ∈ κ.source, T.h q = L (κ q) := by
  obtain ⟨φ, hφ, hq⟩ := exists_smoothChart (E := E) hι T.q₀
  set y₀ := φ T.q₀ with hy₀
  have hy : y₀ ∈ φ.target := φ.map_source hq
  let g : (ι' → ℝ) → RN d := fun y => T.h (φ.symm y)
  have hg : ContDiffOn ℝ ∞ g φ.target := (T.smooth.comp_contMDiffOn hφ.smooth_symm).contDiffOn
  have hgd : ∀ y ∈ φ.target, DifferentiableAt ℝ g y := fun y hy => (hg.contDiffAt (φ.open_target.mem_nhds hy)).differentiableAt (by simp)
  let L : (ι' → ℝ) →L[ℝ] RN d := fderiv ℝ g y₀
  -- the derivative is surjective
  have hLs : Surjective L := by
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, RN d) (fun q => g (φ q)) T.q₀ (L.comp (chartD (F := ι' → ℝ) E φ T.q₀)) :=
      ((hgd y₀ hy).hasFDerivAt.hasMFDerivAt).comp T.q₀ (hφ.hasMFDerivAt hq)
    have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, RN d) T.h T.q₀ (L.comp (chartD (F := ι' → ℝ) E φ T.q₀)) := h1.congr_of_eventuallyEq (by
      filter_upwards [φ.open_source.mem_nhds hq] with q hq'
      change T.h q = T.h (φ.symm (φ q)); rw [φ.left_inv hq'])
    have h3 : T.der T.q₀ = L.comp (chartD (F := ι' → ℝ) E φ T.q₀) := hasMFDerivAt_unique (T.hasMFDerivAt T.q₀) h2
    intro e
    obtain ⟨v, hv⟩ := T.surj_der e
    exact ⟨chartD (F := ι' → ℝ) E φ T.q₀ v, by rw [← hv, h3]; rfl⟩
  obtain ⟨s₀, hs₀⟩ := (L : (ι' → ℝ) →ₗ[ℝ] RN d).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hLs)
  let s : RN d →L[ℝ] (ι' → ℝ) := LinearMap.toContinuousLinearMap s₀
  have hs : ∀ e, L (s e) = e := fun e => LinearMap.congr_fun hs₀ e
  let ψ : (ι' → ℝ) → (ι' → ℝ) := fun y => y + s (g y - L y)
  have hψ : ContDiffOn ℝ ∞ ψ φ.target := contDiffOn_id.add (s.contDiff.comp_contDiffOn (hg.sub L.contDiff.contDiffOn))
  have hψd : ∀ y ∈ φ.target, DifferentiableAt ℝ ψ y := fun y hy => (hψ.contDiffAt (φ.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hLψ : ∀ y, L (ψ y) = g y := fun y => by simp only [ψ, map_add, hs]; abel
  have hd : HasFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ (ι' → ℝ) : (ι' → ℝ) ≃L[ℝ] (ι' → ℝ)) : (ι' → ℝ) →L[ℝ] (ι' → ℝ)) y₀ := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) y₀).add (s.hasFDerivAt.comp y₀ ((hgd y₀ hy).hasFDerivAt.sub L.hasFDerivAt))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change v + s (L v - L v) = v
    rw [sub_self, map_zero, add_zero]
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hψa : ContDiffAt ℝ ∞ ψ y₀ := hψ.contDiffAt (φ.open_target.mem_nhds hy)
  let Ψ := hψa.toOpenPartialHomeomorph ψ hd h0
  let D : Set (ι' → ℝ) := φ.target ∩ fderiv ℝ ψ ⁻¹' range ((↑) : ((ι' → ℝ) ≃L[ℝ] (ι' → ℝ)) → (ι' → ℝ) →L[ℝ] (ι' → ℝ))
  have hD : IsOpen D := (hψ.continuousOn_fderiv_of_isOpen φ.open_target (by simp)).isOpen_inter_preimage φ.open_target ContinuousLinearEquiv.isOpen
  let S : Set (ι' → ℝ) := D ∩ (φ.target ∩ φ.symm ⁻¹' T.dom)
  have hS : IsOpen S := hD.inter (φ.symm.continuousOn.isOpen_inter_preimage φ.open_target T.isOpen_dom)
  have hyS : y₀ ∈ S := ⟨⟨hy, _, hd.fderiv.symm⟩, hy, by change φ.symm (φ T.q₀) ∈ T.dom; rw [φ.left_inv hq]; exact T.mem⟩
  let Θ := Ψ.restrOpen S hS
  have hΘs : Θ.source = Ψ.source ∩ S := rfl
  let κ := φ.trans Θ
  have hκs : ∀ q, q ∈ κ.source ↔ q ∈ φ.source ∧ φ q ∈ Θ.source := fun q => Iff.rfl
  have hκt : ∀ y, y ∈ κ.target ↔ y ∈ Θ.target ∧ Θ.symm y ∈ φ.target := fun y => Iff.rfl
  refine ⟨κ, L, ⟨?_, ?_⟩, (hκs _).2 ⟨hq, ContDiffAt.mem_toOpenPartialHomeomorph_source hψa hd h0, hyS⟩, fun (q : Q) h => ?_, fun (q : Q) h => ?_⟩
  · exact hψ.contMDiffOn.comp (hφ.smooth.mono fun q h => ((hκs q).1 h).1) fun q h => ((hκs q).1 h).2.2.1.1
  · have h1 : ContDiffOn ℝ ∞ Θ.symm Θ.target := fun y hy => by
      have h2 : Θ.symm y ∈ Ψ.source ∩ S := Θ.map_target hy
      obtain ⟨e, he⟩ := h2.2.1.2
      refine (Θ.contDiffAt_symm (f₀' := e) hy ?_ (hψ.contDiffAt (φ.open_target.mem_nhds h2.2.1.1))).contDiffWithinAt
      rw [he]
      exact (hψd _ h2.2.1.1).hasFDerivAt
    exact hφ.smooth_symm.comp (h1.contMDiffOn.mono fun y h => ((hκt y).1 h).1) fun y h => ((hκt y).1 h).2
  · obtain ⟨h1, h2⟩ := (hκs q).1 h
    have := h2.2.2.2
    rwa [mem_preimage, φ.left_inv h1] at this
  · obtain ⟨h1, -⟩ := (hκs q).1 h
    change _ = L (ψ (φ q))
    rw [hLψ]
    change _ = T.h (φ.symm (φ q)); rw [φ.left_inv h1]

namespace Filler

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] {Φ : Q → ι → ℝ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {a : X.S → ℝ} {u : X.S → Q} {P : Finset X.S} {κ : X.S → OpenPartialHomeomorph Q F}
  (S : SectionChart E W P Φ u κ)

/-- In a chart with `h = L ∘ κ` the derivative is `Dh = L ∘ Dκ`. -/
lemma der_eq (T : Transversal E Q d) {ψ : OpenPartialHomeomorph Q F} (hψ : IsDiffeoChart E ψ) {L : F →L[ℝ] RN d} (hL : ∀ q ∈ ψ.source, T.h q = L (ψ q)) {q : Q} (hq : q ∈ ψ.source) (v : E) :
    T.der q v = L (chartD (F := F) E ψ q v) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, RN d) (fun q => L (ψ q)) q (L.comp (chartD (F := F) E ψ q)) := L.hasFDerivAt.hasMFDerivAt.comp q (hψ.hasMFDerivAt hq)
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, RN d) T.h q (L.comp (chartD (F := F) E ψ q)) := h1.congr_of_eventuallyEq (by
    filter_upwards [ψ.open_source.mem_nhds hq] with q' hq' using hL q' hq')
  rw [hasMFDerivAt_unique (T.hasMFDerivAt q) h2]; rfl

/-- **The equation of `H_z` is linear in `v`**, if the chart `κ_z` is one in which `H_z` is linear. -/
theorem SectionChart.transversal_map {z : X.S} (hz : z ∈ P) (hzΓ : z ∉ W.Γ) (hκ : IsDiffeoChart E (κ z)) (T : Transversal E Q d) (hTz : T.h (u z) = 0) {L : F →L[ℝ] RN d}
    (hL : ∀ q ∈ (κ z).source, T.h q = L (κ z q)) (hd : (κ z).source ⊆ T.dom) :
    ∃ ρ > 0, ∀ (b : ℝ) (v : E), ‖tanMap E Φ (u z) v‖ < ρ → ∃ q ∈ T.dom, S.map a z (b, tanMap E Φ (u z) v) = (a z + b, Φ q) ∧ T.h q = T.der (u z) v := by
  obtain ⟨ρ, hρ, h1⟩ := S.map_near (a := a) hz
  obtain ⟨K, hK, -, h2, -⟩ := S.near z hz
  have hu : u z ∈ (κ z).source := hK (h2.self_of_nhds hzΓ)
  refine ⟨ρ, hρ, fun b v hv => ?_⟩
  obtain ⟨q, hq, h3, h4⟩ := h1.self_of_nhds hzΓ b v hv
  refine ⟨q, hd hq, h3, ?_⟩
  rw [hL q hq, h4, map_add, ← hL _ hu, hTz, zero_add, der_eq T hκ hL hu]

/-- **The condition `q ∈ H_z` is a linear condition on `v`.** -/
theorem SectionChart.mem_carrier_iff (hΦ : Injective Φ) {z : X.S} (hz : z ∈ P) (hzΓ : z ∉ W.Γ) (hκ : IsDiffeoChart E (κ z)) (T : Transversal E Q d) (hTz : T.h (u z) = 0)
    {L : F →L[ℝ] RN d} (hL : ∀ q ∈ (κ z).source, T.h q = L (κ z q)) (hd : (κ z).source ⊆ T.dom) :
    ∃ ρ > 0, ∀ (b : ℝ) (v : E), ‖tanMap E Φ (u z) v‖ < ρ → ((S.map a z (b, tanMap E Φ (u z) v)).2 ∈ Φ '' T.carrier ↔ T.der (u z) v = 0) := by
  obtain ⟨ρ, hρ, h1⟩ := S.transversal_map (a := a) hz hzΓ hκ T hTz hL hd
  refine ⟨ρ, hρ, fun b v hv => ?_⟩
  obtain ⟨q, hq, h2, h3⟩ := h1 b v hv
  rw [h2, ← h3]
  exact ⟨fun ⟨q', h4, h5⟩ => hΦ h5 ▸ h4.2, fun h4 => ⟨q, ⟨hq, h4⟩, rfl⟩⟩

/-- The derivative of the equation as a linear map on the ambient space. -/
theorem exists_transLin (hΦ : IsProperEmbedding E Φ) (T : Transversal E Q d) (q : Q) : ∃ l : (ι → ℝ) →L[ℝ] RN d, ∀ v : E, l (tanMap E Φ q v) = T.der q v := by
  have h1 : Injective (tanMap E Φ q) := hΦ.injective_mfderiv q
  obtain ⟨g, hg⟩ := (tanMap E Φ q : E →ₗ[ℝ] (ι → ℝ)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h1)
  exact ⟨(T.der q).comp (LinearMap.toContinuousLinearMap g), fun v => congrArg (T.der q) (LinearMap.congr_fun hg v)⟩

end Filler

end SFT
