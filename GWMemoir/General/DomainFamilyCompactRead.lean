import GWMemoir.General.DomainFamilyFixedType

/-!
# Readings on compact spaces of the maps `ψ_u`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19.

Let `γ : K → S` be a continuous map of a compact space whose image lies in the domain of a chart `χ`.  For
small fields `u` the map `u ↦ χ ∘ ψ_u ∘ γ` is smooth into the continuous functions on `K`.

## Main results

* `DiscAtlas.readC`: the function `χ ∘ ψ_u ∘ γ` as a continuous function on `K`.
* **`DiscAtlas.contDiffAt_readC`**: its smoothness in `u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S} {k : AlmostComplexStructure E2 X.S}

namespace DiscAtlas

variable (𝒜 : DiscAtlas k Z) (L : LocalAddition E2 X.S) {K : Type} [TopologicalSpace K] [CompactSpace K]

open Classical in
/-- **The function `χ ∘ ψ_u ∘ γ`** on `K` (and `0` if it is not continuous). -/
def readC (χ : OpenPartialHomeomorph X.S ℂ) (γ : C(K, X.S)) (u : 𝒜.FieldSpace) : C(K, ℂ) :=
  if h : Continuous fun θ => χ (𝒜.psi L u (γ θ)) then ⟨_, h⟩ else 0

/-- The condition for `readC` to be the expected function. -/
def ReadOK (χ : OpenPartialHomeomorph X.S ℂ) (γ : C(K, X.S)) (u : 𝒜.FieldSpace) : Prop :=
  𝒜.GoodData L u ∧ ∀ θ, 𝒜.psi L u (γ θ) ∈ χ.source

variable {L} {χ : OpenPartialHomeomorph X.S ℂ} {γ : C(K, X.S)}

lemma ReadOK.apply {u : 𝒜.FieldSpace} (h : 𝒜.ReadOK L χ γ u) (θ : K) :
    𝒜.readC L χ γ u θ = χ (𝒜.psi L u (γ θ)) := by
  have hc : Continuous fun θ => χ (𝒜.psi L u (γ θ)) := continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (g := χ) (f := fun θ => 𝒜.psi L u (γ θ)) (χ.continuousAt (h.2 θ))
      (h.1.continuous.comp γ.continuous).continuousAt
  rw [readC, dif_pos hc]; rfl

variable (L) in
lemma eventually_readOK (hγ : ∀ θ, γ θ ∈ χ.source) : ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, 𝒜.ReadOK L χ γ u := by
  have h2 : ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ x ∈ range γ, 𝒜.psi L u x ∈ χ.source := by
    refine domainFamily_eventually_forall_compact (p₀ := (0 : 𝒜.FieldSpace)) (isCompact_range γ.continuous)
      (Q := fun u x => 𝒜.psi L u x ∈ χ.source) ?_
    rintro _ ⟨θ, rfl⟩
    exact (𝒜.tendsto_psi L (γ θ)).eventually (χ.open_source.mem_nhds (hγ θ))
  filter_upwards [𝒜.eventually_goodData L, h2] with u h1 h2 using ⟨h1, fun θ => h2 _ ⟨θ, rfl⟩⟩

/-- The part of `K` mapped into the closed disc `i`. -/
def partC (γ : C(K, X.S)) (i : 𝒜.ι) : Set K := γ ⁻¹' ((𝒜.ψ i).symm '' Disc)

lemma mem_partC {i : 𝒜.ι} {θ : K} (h : θ ∈ 𝒜.partC γ i) : γ θ ∈ (𝒜.ψ i).source ∧ 𝒜.ψ i (γ θ) ∈ Disc := by
  obtain ⟨z, hz, hzθ⟩ := h
  have ht := 𝒜.closedBall_subset_target i hz
  rw [← hzθ, (𝒜.ψ i).right_inv ht]
  exact ⟨(𝒜.ψ i).map_target ht, hz⟩

instance (i : 𝒜.ι) : CompactSpace (𝒜.partC γ i) := by
  have h1 : IsCompact ((𝒜.ψ i).symm '' Disc) := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    ((𝒜.ψ i).continuousOn_symm.mono (𝒜.closedBall_subset_target i))
  exact isCompact_iff_compactSpace.1 ((h1.isClosed.preimage γ.continuous).isCompact)

lemma exists_partC (θ : K) : ∃ i, θ ∈ 𝒜.partC γ i := by
  obtain ⟨i, hx, hd⟩ := 𝒜.cover (γ θ)
  exact ⟨i, 𝒜.ψ i (γ θ), mem_closedBall_zero_iff.2 hd.le, (𝒜.ψ i).left_inv hx⟩

/-- The restrictions to the parts. -/
def partsL (γ : C(K, X.S)) : C(K, ℂ) →L[ℝ] ∀ i, C(𝒜.partC γ i, ℂ) :=
  ContinuousLinearMap.pi fun i => LinearMap.mkContinuous
    { toFun := fun f => ⟨fun θ => f θ, f.continuous.comp continuous_subtype_val⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun θ => f.norm_coe_le_norm _

lemma partsL_apply (f : C(K, ℂ)) (i : 𝒜.ι) (θ : 𝒜.partC γ i) : 𝒜.partsL γ f i θ = f θ := rfl

lemma norm_partsL (f : C(K, ℂ)) : ‖𝒜.partsL γ f‖ = ‖f‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun θ => f.norm_coe_le_norm _) ?_
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun θ => ?_
  obtain ⟨i, hi⟩ := 𝒜.exists_partC (γ := γ) θ
  exact ((𝒜.partsL γ f i).norm_coe_le_norm ⟨θ, hi⟩).trans (norm_le_pi_norm (𝒜.partsL γ f) i)

/-- The coordinate `z_i ∘ γ` on the part `i`. -/
def coordC (γ : C(K, X.S)) (i : 𝒜.ι) : C(𝒜.partC γ i, ℂ) :=
  ⟨fun θ => 𝒜.ψ i (γ θ), continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (g := 𝒜.ψ i) (f := fun θ : 𝒜.partC γ i => γ θ)
      ((𝒜.ψ i).continuousAt (𝒜.mem_partC θ.2).1) (γ.continuous.comp continuous_subtype_val).continuousAt⟩

/-- `u ↦ u_i ∘ z_i ∘ γ`. -/
def pullC (γ : C(K, X.S)) (i : 𝒜.ι) : 𝒜.FieldSpace →L[ℝ] C(𝒜.partC γ i, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun θ => (u.1 i).1.fn (𝒜.ψ i (γ θ)), by
        have h1 : ContinuousOn ((u.1 i).1.fn) Disc := (u.1 i).1.continuousOn_fn
        exact h1.comp_continuous (𝒜.coordC γ i).continuous fun θ => (𝒜.mem_partC θ.2).2⟩
      map_add' := fun u v => by ext θ; exact HolderSpace.fn_add _ _ _
      map_smul' := fun r u => by ext θ; exact HolderSpace.fn_smul _ _ _ } 1 fun u => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun θ => 𝒜.norm_value_le i u _

/-- **Smoothness of `u ↦ χ ∘ ψ_u ∘ γ`** into the continuous functions on `K`. -/
theorem contDiffAt_readC (hχ : SmoothChart χ) {u : 𝒜.FieldSpace} (hu : ∀ᶠ v in 𝓝 u, 𝒜.ReadOK L χ γ v) :
    ContDiffAt ℝ ∞ (𝒜.readC L χ γ) u := by
  refine contDiffAt_infty.2 fun n => contDiffAt_of_isometry n (𝒜.partsL γ) 𝒜.norm_partsL _ u ?_
  refine contDiffAt_pi.2 fun i => ?_
  let ι₁ : C(𝒜.partC γ i, ℂ) →L[ℝ] C(𝒜.partC γ i, ℂ × ℂ) :=
    ContinuousLinearMap.compLeftContinuous ℝ _ (ContinuousLinearMap.inl ℝ ℂ ℂ)
  let ι₂ : C(𝒜.partC γ i, ℂ) →L[ℝ] C(𝒜.partC γ i, ℂ × ℂ) :=
    ContinuousLinearMap.compLeftContinuous ℝ _ (ContinuousLinearMap.inr ℝ ℂ ℂ)
  let g : 𝒜.FieldSpace → C(𝒜.partC γ i, ℂ × ℂ) := fun u => ι₁ (𝒜.coordC γ i) + ι₂ (𝒜.pullC γ i u)
  have hgv : ∀ v θ, g v θ = (𝒜.ψ i (γ θ), (v.1 i).1.fn (𝒜.ψ i (γ θ))) := fun v θ => by
    change ((𝒜.ψ i (γ θ), (0 : ℂ)) + ((0 : ℂ), (v.1 i).1.fn (𝒜.ψ i (γ θ))) : ℂ × ℂ) = _
    simp
  have hg : ContDiffAt ℝ n g u := (contDiff_const.add (ι₂.comp (𝒜.pullC γ i)).contDiff).contDiffAt
  have hu0 := hu.self_of_nhds
  obtain ⟨G, hG, hG'⟩ := exists_superposeC (Φ := fun p : ℂ × ℂ => χ ((𝒜.ψ i).symm (exR L (𝒜.ψ i) p))) hg
    (fun θ => by
      rw [hgv]
      obtain ⟨h1, h2⟩ := 𝒜.mem_partC θ.2
      obtain ⟨h3, h4⟩ := hu0.1.read h1 h2
      have h5 := (hu0.1 i _ h2).1
      refine ContDiffAt.of_le ?_ (WithTop.coe_le_coe.2 le_top)
      refine ContDiffAt.comp _ (g := fun z => χ ((𝒜.ψ i).symm z)) ?_ (contDiffAt_exR (𝒜.smooth i) h5)
      rw [← h4]
      exact (𝒜.smooth i).contDiffAt_change hχ h3 (hu0.2 θ))
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [hu, hG'] with v hv hv'
  ext θ
  obtain ⟨h1, h2⟩ := 𝒜.mem_partC θ.2
  obtain ⟨h3, h4⟩ := hv.1.read h1 h2
  change 𝒜.readC L χ γ v θ = _
  rw [hv.apply, hv' θ, hgv, ← h4, (𝒜.ψ i).left_inv h3]

end DiscAtlas

end GWMemoir.General
