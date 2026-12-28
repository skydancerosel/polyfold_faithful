import SFT.Hamiltonian.BranchSolutions
import SFT.Invariance.UnionSign

/-!
# The product along a germ of variations with two parts and a common part

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17 and 18.3.

`α = b₁ ⊔ b₂ ⊔ c` is a building with one floor, with the three parts `b₁ ⊔ c`, `b₂ ⊔ c`, `c`.

* `RestrictsToPart.exists_value`: the value of a multisection at the restriction of a vector to a part.
* `IsProductOnParts.exists_restrictions`: at one variation a vector has restrictions to the three parts, and its value is the product of their values, if the product formula holds.
* **`commonGermProduct`**: if the product formula holds for the buildings near `α`, then the multisection is along the germ the product of the three multisections at the parts (`CommonGermProduct`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q} {q₀ : Q} {m : ℕ}

/-! ## 1. The value at a part -/

/-- The two restrictions of forms to a part are equal. -/
theorem resPart_up {β : Building H 3 (δ.δ 0).δ} {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (η : β.mu δ 0) : resPart hp (Forms.up _ η) = Forms.up _ (partForm hp η) :=
  Forms.ext_eval fun y v => resPart_eval hp _ y v

/-- **The value at the restriction of a vector to a part.** -/
theorem RestrictsToPart.exists_value {x x' y y' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} {W : Set (T.bld y).dom.S} {Rel : R.S.A.W → R.S.A.W → Prop} (h : RestrictsToPart T T' y y' W Rel) (hy' : y' ∈ T'.V) :
    ∃ hp : (T.bld y).data.IsPart W 0 0, Nonempty (Building.Iso (Building.part hp) (T'.bld y')) ∧ ∀ w : R.S.A.P ⁻¹' {y}, ∃ w' : R.S.A.P ⁻¹' {y'}, Rel w w' ∧ ∀ Λ : FormSpace δ → ℚ≥0, pullΛ R Λ w' = Λ (formClass (Building.part hp) (resPart hp (Forms.up _ (T.form y w)))) := by
  obtain ⟨hp, f, hf⟩ := h
  refine ⟨hp, ⟨f⟩, fun w => ?_⟩
  obtain ⟨w', h1, h2⟩ := hf w
  refine ⟨w', h1, fun Λ => ?_⟩
  rw [pullΛ_form hy' Λ w', h2, resPart_up]
  exact congrArg Λ (formClass_iso f (Forms.up _ (partForm hp (T.form y w))))

/-! ## 2. The product along the germ -/

/-- **The product at one variation**: a vector `w` over `y` has restrictions to the three parts, and the value at `w` is the product of the values at the restrictions. -/
theorem IsProductOnParts.exists_restrictions {Λ Λ₁ Λ₂ Λc : FormSpace δ → ℚ≥0} {x x₁ x₂ x₃ y y₁ y₂ y₃ : R.S.A.Obj} {T : ChartTriv R x} {T₁ : ChartTriv R x₁} {T₂ : ChartTriv R x₂} {T₃ : ChartTriv R x₃} (hv : IsProductOnParts Λ Λ₁ Λ₂ Λc (T.bld y) (T₁.bld y₁) (T₂.bld y₂) (T₃.bld y₃))
    (hy : y ∈ T.V) (hy₁ : y₁ ∈ T₁.V) (hy₂ : y₂ ∈ T₂.V) (hy₃ : y₃ ∈ T₃.V) {V₁ V₂ : Set (T.bld y).dom.S} (hV : V₁ ∪ V₂ = univ) {r₁ r₂ r₃ : R.S.A.W → R.S.A.W → Prop} (h₁ : RestrictsToPart T T₁ y y₁ V₁ r₁) (h₂ : RestrictsToPart T T₂ y y₂ V₂ r₂) (h₃ : RestrictsToPart T T₃ y y₃ (V₁ ∩ V₂) r₃)
    (w : R.S.A.P ⁻¹' {y}) : ∃ (w₁ : R.S.A.P ⁻¹' {y₁}) (w₂ : R.S.A.P ⁻¹' {y₂}) (w₃ : R.S.A.P ⁻¹' {y₃}), r₁ w w₁ ∧ r₂ w w₂ ∧ r₃ w w₃ ∧ pullΛ R Λ w.1 = pullΛ R Λ₁ w₁.1 * pullΛ R Λ₂ w₂.1 * pullΛ R Λc w₃.1 := by
  obtain ⟨k₁, i₁, e₁⟩ := h₁.exists_value hy₁
  obtain ⟨k₂, i₂, e₂⟩ := h₂.exists_value hy₂
  obtain ⟨k₃, i₃, e₃⟩ := h₃.exists_value hy₃
  obtain ⟨w₁, a₁, v₁⟩ := e₁ w
  obtain ⟨w₂, a₂, v₂⟩ := e₂ w
  obtain ⟨w₃, a₃, v₃⟩ := e₃ w
  refine ⟨w₁, w₂, w₃, a₁, a₂, a₃, ?_⟩
  rw [v₁, v₂, v₃, pullΛ_form hy Λ w]
  exact hv k₁ k₂ k₃ hV i₁ i₂ i₃ _

/-- **The product along the germ follows from the product formula near `α`**, for the germs with the three parts `b₁ ⊔ c`, `b₂ ⊔ c`, `c`: a vector over a variation is determined by its restrictions to the first two parts, since these cover the building, and its value is the product of the values of the three restrictions. -/
theorem commonGermProduct (R : CRRep δ) : CommonGermProduct R := by
  intro α W₁ W₂ h₁ h₂ hc x T xb Tb Y G 𝔤 hg Λ Λ₁ Λ₂ Λc hv
  have t0 : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤.pt u ∈ T.V := by
    have h3 := 𝔤.toVarGerm.continuousAt_pt.tendsto
    rw [𝔤.toVarGerm.pt_zero] at h3
    exact h3.eventually (T.iso.base.isOpen_source.mem_nhds T.mem)
  have tb : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, 𝔤.ptb b u ∈ (Tb b).V := eventually_all.2 fun b => by
    have h2 : ContinuousAt (𝔤.toVarGerm.ptb b) 0 := ((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)
    have h3 := h2.tendsto
    rw [𝔤.toVarGerm.ptb_zero] at h3
    exact h3.eventually ((Tb b).iso.base.isOpen_source.mem_nhds (Tb b).mem)
  have hU : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), u ∈ 𝔤.U := 𝔤.isOpen.mem_nhds 𝔤.zero_mem
  filter_upwards [hv, hg.near, t0, tb, hU] with u hv hn hy hyb hu
  obtain ⟨V₁, V₂, hV, r₁, r₂, r₃⟩ := hn
  constructor
  · intro w hw _
    have h5 := hv.exists_restrictions hy (hyb 0) (hyb 1) (hyb 2) hV r₁ r₂ r₃ ⟨w, hw⟩
    refine Exists.elim h5 fun w₁ h5 => Exists.elim h5 fun w₂ h5 => Exists.elim h5 fun w₃ h5 => ?_
    refine ⟨Fin.cons w₁.1 (Fin.cons w₂.1 (Fin.cons w₃.1 Fin.elim0)), fun b => ?_, ?_⟩
    · match b with
      | 0 => exact ⟨w₁.2, h5.1⟩
      | 1 => exact ⟨w₂.2, h5.2.1⟩
      | 2 => exact ⟨w₃.2, h5.2.2.1⟩
    · rw [Fin.prod_univ_three]
      exact h5.2.2.2
  · intro w w' hw hw' _ _ hb
    have hs : ∀ b, 𝔤.ptb b u ∈ (𝔤.cb b).φ.source := fun b => (𝔤.cb b).φ.symm_mapsTo (𝔤.maps_gb b hu)
    have hs0 : 𝔤.pt u ∈ 𝔤.c.φ.source := 𝔤.c.φ.symm_mapsTo (𝔤.maps_g hu)
    have h0 : (⟨w, hw⟩ - ⟨w', hw'⟩ : R.S.A.P ⁻¹' {𝔤.pt u}) = 0 := by
      refine eq_zero_of_coveringParts (𝔤 := 𝔤.toVarGerm) (u := u) (Tb := Tb) (y' := fun b => 𝔤.ptb b u) hy _ (fun z => ?_) hs fun b => ?_
      · rcases hV.superset (mem_univ z) with hz | hz
        exacts [⟨0, V₁, hz, r₁⟩, ⟨1, V₂, hz, r₂⟩]
      · change 𝔤.n b u (𝔤.c.fiberLin hs0 _) = 0
        rw [map_sub, map_sub]
        exact sub_eq_zero.2 (hb b)
    exact congrArg Subtype.val (sub_eq_zero.1 h0)

end SFT
