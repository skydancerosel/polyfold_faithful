import SFT.Perturbation.VisibleRigidValues
import SFT.Perturbation.PieceLimitsAssembly
import SFT.Perturbation.ModuliCompactOf
import SFT.Perturbation.CollarExistsSame
import SFT.Perturbation.DecompositionValue

/-!
# The product formula, 2: values, classes and isomorphisms

Blueprint for the consistent perturbations, D1.11. Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* **`EndBlind.exists_depth`**: near a building `q` of the class `a` there is a depth `ℓ` such that `Λ_a` has the same values at `Ψ(r)` and at every building of `U_a` which agrees with `Ψ(r)` up to the depth `ℓ`.
* `Building.type_eq_of_agrees`: buildings which agree up to some depth have the same type.
* `Building.resForm_act`: restrictions of forms to the pieces and isomorphisms.
* **`isProductAt_of_iso`**: the product formula is invariant under isomorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-! ## 1. The type -/

/-- **Buildings which agree up to some depth have the same type.** -/
theorem Building.type_eq_of_agrees {α γ : Building H 3 (δ.δ 0).δ} {e : α.dom.Iso γ.dom} {S : Set α.dom.S} (h : BuildingData.AgreesAlong e α.data γ.data S) : γ.type = α.type := by
  obtain ⟨h1, h2⟩ := agreesAlong_labels h
  refine Prod.ext (NodedSurface.genera_iso e) (Prod.ext ?_ (Prod.ext h1 h2))
  have h3 : e.φ '' α.data.mark = γ.data.mark := by
    rw [show α.data.mark = e.φ ⁻¹' γ.data.mark from Set.ext fun x => (h.mark x).symm]
    exact image_preimage_eq _ e.φ.surjective
  change γ.data.mark.ncard = α.data.mark.ncard
  rw [← h3]
  exact ncard_image_of_injective _ e.φ.injective

variable [HasProperEmbedding E Q]

/-! ## 2. The values of an end-blind functor -/

/-- **A depth for one set `M`** of (EB). -/
theorem EBSet.exists_depth {R : CRRep δ} {Λ : FormSpace δ → ℚ≥0} {Up : Set (BldSpace δ)} {K : Type} [DataKeys δ K] {a : K} (C : EBSet R Λ Up a) (hUp : Up ⊆ DataKeys.memSet a) {X : ChartData δ} (hX : X.IsFull) (hqa : (X.glued X.center X.center_mem).cls = DataKeys.cls (δ := δ) a) :
    ∃ ℓ : ℝ, ∀ᶠ r in 𝓝 X.center, ∀ (hr : r ∈ X.O) (γ : Building H 3 (δ.δ 0).δ), buildingClass δ γ ∈ C.M → ∀ e : (X.glued r hr).dom.Iso γ.dom, BuildingData.AgreesAlong e (X.glued r hr).data γ.data (ChartData.hidden r ℓ) → SameAlong Λ e := by
  by_contra hcon
  have h1 : ∀ m : ℕ, ∃ r ∈ Metric.ball X.center (1 / ((m : ℝ) + 1)), ∃ (hr : r ∈ X.O) (γ : Building H 3 (δ.δ 0).δ), buildingClass δ γ ∈ C.M ∧ ∃ e : (X.glued r hr).dom.Iso γ.dom, BuildingData.AgreesAlong e (X.glued r hr).data γ.data (ChartData.hidden r (m : ℝ)) ∧ ¬ SameAlong Λ e := fun m => by
    by_contra h2
    push Not at h2
    exact hcon ⟨m, mem_of_superset (ball_mem_nhds _ Nat.one_div_pos_of_nat) fun r hr hrO γ hγ e he => h2 r hr hrO γ hγ e he⟩
  choose r hr hrO γ hγ e he hne using h1
  have hl : Tendsto r (hyperfilter ℕ : Filter ℕ) (𝓝 X.center) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (mem_ball.1 (hr m)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
  obtain ⟨m, hm⟩ := (C.eventually_values hUp hX (𝒰 := hyperfilter ℕ) hrO X.center_mem hl hqa hγ (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) e (Eventually.of_forall he)).exists
  exact hne m hm

/-- **A depth for `U_a`**: the values of `Λ_a` at `Ψ(r)` and at the buildings of `U_a` which agree with `Ψ(r)` up to this depth are the same. -/
theorem EndBlind.exists_depth {R : CRRep δ} {D : ClassData δ} {K : Type} [DataKeys δ K] {a : K} (h : EndBlind R D a) (hUp : D.Up ⊆ DataKeys.memSet a) {X : ChartData δ} (hX : X.IsFull) (hqa : (X.glued X.center X.center_mem).cls = DataKeys.cls (δ := δ) a) :
    ∃ ℓ : ℝ, ∀ᶠ r in 𝓝 X.center, ∀ (hr : r ∈ X.O) (γ : Building H 3 (δ.δ 0).δ), buildingClass δ γ ∈ D.U → ∀ e : (X.glued r hr).dom.Iso γ.dom, BuildingData.AgreesAlong e (X.glued r hr).data γ.data (ChartData.hidden r ℓ) → SameAlong D.Λ e := by
  obtain ⟨k, C, -, hcov⟩ := h
  choose ℓ hℓ using fun j => (C j).exists_depth hUp hX hqa
  obtain ⟨M, hM⟩ := (finite_range ℓ).bddAbove
  refine ⟨M, ?_⟩
  filter_upwards [eventually_all.2 hℓ] with r hr hrO γ hγ e he
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hγ)
  exact hr j hrO γ hj e (he.mono (hidden_anti r (hM ⟨j, rfl⟩)))

/-! ## 3. Isomorphisms -/

section Iso

variable {α β : Building H 3 (δ.δ 0).δ}

/-- **Restrictions to the pieces and isomorphisms.** -/
theorem Building.resForm_act [α.Partition] [β.Partition] (f : Building.Iso α β) {c : α.floorPieces} {c' : β.floorPieces} (g : Building.Iso (α.piece c) (β.piece c')) (hg : ∀ y, β.pieceIncl c' (g.φ.φ y) = f.φ.φ (α.pieceIncl c y)) (e : α.Forms) : g.actCLE (α.resForm c e) = β.resForm c' (f.actCLE e) := by
  refine (g.corr_act (α.resForm c e)).unique_right fun ζ v => ?_
  have hD : g.φ.D ζ v = f.φ.D (α.pieceIncl c ζ) v := by
    have a1 := tm_comp (X := (α.piece c).dom) (Y := (β.piece c').dom) (Z := β.dom) (g := β.pieceIncl c') (f := g.φ.φ) (x := ζ) ((β.agree_piece c').emb.mdiff _) (g.φ.φ.contMDiff.mdifferentiableAt (by simp)) v
    have a2 := tm_comp (X := (α.piece c).dom) (Y := α.dom) (Z := β.dom) (g := f.φ.φ) (f := α.pieceIncl c) (x := ζ) (f.φ.φ.contMDiff.mdifferentiableAt (by simp)) ((α.agree_piece c).emb.mdiff _) v
    have a3 : (fun y => β.pieceIncl c' (g.φ.φ y)) = fun y => f.φ.φ (α.pieceIncl c y) := funext hg
    have a4 : tm (β.piece c').dom β.dom (β.pieceIncl c') (g.φ.φ ζ) (g.φ.D ζ v) = g.φ.D ζ v := congrArg (fun L : E2 →L[ℝ] E2 => L (g.φ.D ζ v)) (NodedSurface.tm_incl β.dom (Building.isPart_pieceSet c').clopen (g.φ.φ ζ))
    have a5 : tm (α.piece c).dom α.dom (α.pieceIncl c) ζ v = v := congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl α.dom (Building.isPart_pieceSet c).clopen ζ)
    rw [a3] at a1
    rw [a5] at a2
    exact a4.symm.trans (a1.symm.trans a2)
  rw [Building.resForm_eval, Building.resForm_eval, hD]
  exact (congrArg (fun z => (f.actCLE e).eval z (f.φ.D (α.pieceIncl c ζ) v)) (hg ζ)).trans (f.corr_act e (α.pieceIncl c ζ) v)

/-- **The product formula is invariant under isomorphisms.** -/
theorem isProductAt_of_iso {K : Type} [DataKeys δ K] {a : K} {𝒟 : K → ClassData δ} {Λ : FormSpace δ → ℚ≥0} (hα : DataKeys.Mem a α) (f : Building.Iso α β) {e : α.Forms} (h : letI := DataKeys.part a β; IsProductAt (Λ (formClass β (f.actCLE e))) (fun c => (𝒟 (DataKeys.key a β c)).Λ) (f.actCLE e)) :
    letI := DataKeys.part a α; IsProductAt (Λ (formClass α e)) (fun c => (𝒟 (DataKeys.key a α c)).Λ) e := by
  classical
  letI := DataKeys.part a α
  letI := DataKeys.part a β
  obtain ⟨κ, hκ, hg⟩ := Building.exists_partsEquiv f (DataKeys.carries a α β hα f)
  choose g hg using hg
  have hk : ∀ c, DataKeys.key a β (κ c) = DataKeys.key a α c := fun c => DataKeys.key_iso a α β hα f c (κ c) (g c) (hg c)
  unfold IsProductAt at h ⊢
  rw [formClass_iso] at h
  have h1 : Building.VanishesOnCyl (f.actCLE e) ↔ Building.VanishesOnCyl e := ⟨fun h => by
    have h2 := h.iso f.symm
    rwa [actCLE_symm] at h2, fun h => h.iso f⟩
  have h2 : ∏ c : α.floorPieces, (𝒟 (DataKeys.key a α c)).Λ (formClass (α.piece c) (α.resForm c e)) = ∏ c : β.floorPieces, (𝒟 (DataKeys.key a β c)).Λ (formClass (β.piece c) (β.resForm c (f.actCLE e))) :=
    Fintype.prod_bijective κ hκ _ _ fun c => by
      rw [hk c, ← Building.resForm_act f (g c) (hg c) e, formClass_iso]
  rw [h, h2]
  exact if_congr h1 rfl rfl

end Iso

end SFT
