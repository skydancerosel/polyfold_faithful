import SFT.Invariance.FloorGluing
import SFT.Invariance.FloorCoordChange
import SFT.Invariance.FloorPartition
import SFT.Invariance.DecoOrientationLaws
import SFT.Orientation.CrossChange

/-!
# Two germs of variations with the same parts

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 7.1.3, Theorem 7.1.13 and §13.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15.

Let two germs of variations of the same object `x` have the floors of the buildings as their parts. If the second one contains the variations of the first one, `pt(u) = pt'(u'(u))`, then the parts at `u` and at `u'(u)` are isomorphic, by a morphism which carries the restriction of the forms of the second germ to that of the first one. No restriction on the nodes of the
buildings is made.

* `EpGroupoid.eventually_mem_of_mor`, **`EpGroupoid.eventually_mem_sheets`**: by properness the morphisms from an object near `x'` to an object near `x` lie in the sheets of the finitely many morphisms `x' → x`.
* `Building.floorIso`, `Building.floorIso_act`: an isomorphism of buildings restricts to the floors, together with the forms.
* **`RestrictsToFloor.exists_mor`**: two restrictions to the same floor differ by a morphism.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

/-! ## 1. The morphisms between objects near two given objects -/

namespace Polyfold.EpGroupoid

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] (X : EpGroupoid Obj Mor)

/-- An ultrafilter of morphisms whose sources and targets converge converges to a morphism between the limits. -/
theorem exists_le_nhds_of_ultrafilter {x' x : Obj} (𝒰 : Ultrafilter Mor) (h1 : Tendsto X.src 𝒰 (𝓝 x')) (h2 : Tendsto X.tgt 𝒰 (𝓝 x)) : ∃ φ, X.src φ = x' ∧ X.tgt φ = x ∧ (𝒰 : Filter Mor) ≤ 𝓝 φ := by
  obtain ⟨V, hV, hx, hp⟩ := X.exists_isProperMap x'
  have h3 : X.src ⁻¹' closure V ∈ 𝒰 := mem_of_superset (h1 (hV.mem_nhds hx)) fun φ hφ => subset_closure hφ
  let 𝒱 : Ultrafilter (X.src ⁻¹' closure V) := 𝒰.comap Subtype.val_injective (by rw [Subtype.range_coe]; exact h3)
  have h4 : map Subtype.val (𝒱 : Filter (X.src ⁻¹' closure V)) = 𝒰 := by
    rw [Ultrafilter.coe_comap, map_comap_of_mem (by rw [Subtype.range_coe]; exact h3)]
  have h5 : Tendsto ((X.src ⁻¹' closure V).domRestrict X.tgt) 𝒱 (𝓝 x) := by
    have h6 : Tendsto X.tgt (map Subtype.val (𝒱 : Filter (X.src ⁻¹' closure V))) (𝓝 x) := by rw [h4]; exact h2
    exact h6
  obtain ⟨φ, h6, h7⟩ := (isProperMap_iff_ultrafilter.1 hp).2 h5
  have h8 : (𝒰 : Filter Mor) ≤ 𝓝 φ.1 := by
    rw [← h4]; exact (continuous_subtype_val.tendsto φ).comp h7
  exact ⟨φ.1, tendsto_nhds_unique ((X.continuous_src.tendsto φ.1).mono_left h8) h1, h6, h8⟩

/-- **The morphisms near the morphisms `x' → x`**: a set which is a neighbourhood of every morphism `x' → x` contains all morphisms from objects near `x'` to objects near `x`. -/
theorem eventually_mem_of_mor {x' x : Obj} {N : Set Mor} (hN : ∀ φ, X.src φ = x' → X.tgt φ = x → N ∈ 𝓝 φ) : N ∈ comap X.src (𝓝 x') ⊓ comap X.tgt (𝓝 x) := by
  refine mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  obtain ⟨φ, h1, h2, h3⟩ := X.exists_le_nhds_of_ultrafilter 𝒰 (tendsto_iff_comap.2 (h𝒰.trans inf_le_left)) (tendsto_iff_comap.2 (h𝒰.trans inf_le_right))
  exact h3 (hN φ h1 h2)

/-- There are finitely many morphisms between two objects. -/
theorem finite_mor (x' x : Obj) : {φ | X.src φ = x' ∧ X.tgt φ = x}.Finite := by
  by_contra h
  have h : {φ | X.src φ = x' ∧ X.tgt φ = x}.Infinite := h
  have hne : NeBot (cofinite ⊓ 𝓟 {φ | X.src φ = x' ∧ X.tgt φ = x}) := h.cofinite_inf_principal_neBot
  let 𝒰 : Ultrafilter Mor := Ultrafilter.of (cofinite ⊓ 𝓟 {φ | X.src φ = x' ∧ X.tgt φ = x})
  have h0 : (𝒰 : Filter Mor) ≤ cofinite ⊓ 𝓟 {φ | X.src φ = x' ∧ X.tgt φ = x} := Ultrafilter.of_le _
  have h1 : {φ | X.src φ = x' ∧ X.tgt φ = x} ∈ (𝒰 : Filter Mor) := h0 (mem_inf_of_right (mem_principal_self _))
  obtain ⟨φ, h2, h3, h4⟩ := X.exists_le_nhds_of_ultrafilter 𝒰 (tendsto_nhds.2 fun s _ hs => mem_of_superset h1 fun ψ hψ => by rw [mem_preimage, hψ.1]; exact hs) (tendsto_nhds.2 fun s _ hs => mem_of_superset h1 fun ψ hψ => by rw [mem_preimage, hψ.2]; exact hs)
  have h5 : (X.sheetAt φ).carrier ∈ (𝒰 : Filter Mor) := h4 ((X.sheetAt φ).isScDiffeoOn_src.isOpen_source.mem_nhds (X.mem_sheetAt φ))
  have h6 : {φ}ᶜ ∈ (𝒰 : Filter Mor) := h0 (mem_inf_of_left (finite_singleton φ).compl_mem_cofinite)
  obtain ⟨ψ, ⟨h7, h8⟩, h9⟩ := 𝒰.nonempty_of_mem (inter_mem (inter_mem h1 h5) h6)
  exact h9 ((X.sheetAt φ).isScDiffeoOn_src.injOn h8 (X.mem_sheetAt φ) (h7.1.trans h2.symm))

/-- **The morphisms from objects near `x'` to objects near `x`** lie in the sheets of the finitely many morphisms `x' → x`. -/
theorem eventually_mem_sheets (x' x : Obj) : ∀ᶠ φ in comap X.src (𝓝 x') ⊓ comap X.tgt (𝓝 x), ∃ σ : {φ | X.src φ = x' ∧ X.tgt φ = x}, φ = (X.sheetAt σ.1).srcInv (X.src φ) := by
  refine mem_of_superset (X.eventually_mem_of_mor (N := ⋃ σ : {φ | X.src φ = x' ∧ X.tgt φ = x}, (X.sheetAt σ.1).carrier) fun φ h1 h2 =>
    mem_of_superset ((X.sheetAt φ).isScDiffeoOn_src.isOpen_source.mem_nhds (X.mem_sheetAt φ)) (subset_iUnion (fun σ : {φ | X.src φ = x' ∧ X.tgt φ = x} => (X.sheetAt σ.1).carrier) ⟨φ, h1, h2⟩)) fun φ hφ => ?_
  obtain ⟨σ, hσ⟩ := mem_iUnion.1 hφ
  exact ⟨σ, ((X.sheetAt σ.1).isScDiffeoOn_src.left_inv _ hσ).symm⟩

end Polyfold.EpGroupoid

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-! ## 2. The restriction of an isomorphism to a floor -/

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) {i : ℕ} (hi : i ≤ α.data.top) (hi' : i ≤ β.data.top)

private theorem image_floorPart : (fun y => f.φ.φ (partIncl (α.isPart_floorPart hi) y)) '' univ = range (partIncl (β.isPart_floorPart hi')) := by
  refine image_univ.trans ((range_comp f.φ.φ _).trans ((congrArg (image f.φ.φ) (α.dom.range_incl (α.isPart_floorPart hi).clopen)).trans (Eq.trans ?_ (β.dom.range_incl (β.isPart_floorPart hi').clopen).symm)))
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨(f.floor x).trans h1, fun h3 => h2 ((isTrivialCyl_iso f x).1 h3)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, rfl⟩ := f.φ.φ.surjective y
    exact ⟨x, ⟨(f.floor x).symm.trans h1, fun h3 => h2 ((isTrivialCyl_iso f x).2 h3)⟩, rfl⟩

/-- **The restriction of an isomorphism to a floor**, without the trivial cylinders. -/
def floorIso : Iso (α.floorBlock hi) (β.floorBlock hi') := isoOfAgree (agree_part (α.isPart_floorPart hi)) (agree_part (β.isPart_floorPart hi')) f (image_floorPart f hi hi')

theorem floorIso_apply (y : (α.floorBlock hi).dom.S) : partIncl (β.isPart_floorPart hi') ((floorIso f hi hi').φ.φ y) = f.φ.φ (partIncl (α.isPart_floorPart hi) y) := isoOfAgree_apply _ _ _ _ y

theorem floorIso_D (y : (α.floorBlock hi).dom.S) (v : E2) : (floorIso f hi hi').φ.D y v = f.φ.D (partIncl (α.isPart_floorPart hi) y) v := by
  set g := floorIso f hi hi'
  have hA := agree_part (α.isPart_floorPart hi)
  have hA' := agree_part (β.isPart_floorPart hi')
  have a1 := tm_comp (X := (α.floorBlock hi).dom) (Y := (β.floorBlock hi').dom) (Z := β.dom) (g := partIncl (β.isPart_floorPart hi')) (f := g.φ.φ) (x := y) (hA'.emb.mdiff _) (g.φ.φ.contMDiff.mdifferentiableAt (by simp)) v
  have a2 := tm_comp (X := (α.floorBlock hi).dom) (Y := α.dom) (Z := β.dom) (g := f.φ.φ) (f := partIncl (α.isPart_floorPart hi)) (x := y) (f.φ.φ.contMDiff.mdifferentiableAt (by simp)) (hA.emb.mdiff _) v
  have a3 : (fun y => partIncl (β.isPart_floorPart hi') (g.φ.φ y)) = fun y => f.φ.φ (partIncl (α.isPart_floorPart hi) y) := funext (floorIso_apply f hi hi')
  have a4 : tm (β.floorBlock hi').dom β.dom (partIncl (β.isPart_floorPart hi')) (g.φ.φ y) (g.φ.D y v) = g.φ.D y v := congrArg (fun L : E2 →L[ℝ] E2 => L (g.φ.D y v)) (NodedSurface.tm_incl β.dom (β.isPart_floorPart hi').clopen (g.φ.φ y))
  have a5 : tm (α.floorBlock hi).dom α.dom (partIncl (α.isPart_floorPart hi)) y v = v := congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl α.dom (α.isPart_floorPart hi).clopen y)
  rw [a3] at a1
  rw [a5] at a2
  exact a4.symm.trans (a1.symm.trans a2)

/-- **The restriction of the forms commutes with the isomorphisms.** -/
theorem floorIso_act (e : α.mu δ 0) : (floorIso f hi hi').act 0 (partForm (α.isPart_floorPart hi) e) = partForm (β.isPart_floorPart hi') (f.act 0 e) := by
  refine Subtype.ext (funext fun z => ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨y, rfl⟩ := (floorIso f hi hi').φ.φ.surjective z
  obtain ⟨v, rfl⟩ : ∃ v, (floorIso f hi hi').φ.D y v = w := (LinearMap.injective_iff_surjective (f := ((floorIso f hi hi').φ.D y : E2 →ₗ[ℝ] E2))).1 ((floorIso f hi hi').φ.D_injective y) w
  refine ((floorIso f hi hi').act_apply_φ (partForm (α.isPart_floorPart hi) e) y v).trans ?_
  have e1 : (partForm (α.isPart_floorPart hi) e).1 y v = e.1 (partIncl (α.isPart_floorPart hi) y) v := rfl
  have e2 : (partForm (β.isPart_floorPart hi') (f.act 0 e)).1 ((floorIso f hi hi').φ.φ y) ((floorIso f hi hi').φ.D y v) = (f.act 0 e).1 (partIncl (β.isPart_floorPart hi') ((floorIso f hi hi').φ.φ y)) ((floorIso f hi hi').φ.D y v) := rfl
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [floorIso_D f hi hi' y v]
  exact (f.act_apply_φ e (partIncl (α.isPart_floorPart hi) y) v).symm.trans (congrArg (fun z => (f.act 0 e).1 z (f.φ.D (partIncl (α.isPart_floorPart hi) y) v)) (floorIso_apply f hi hi' y).symm)

end Building

/-! ## 3. Two restrictions to the same floor -/

variable [HasProperEmbedding E Q] {R : CRRep δ}

/-- **Two restrictions to the same floor differ by a morphism.** Let the vectors over `y` be restricted to the floor `s` in two ways, to vectors over `z` and to vectors over `z'`. Then there is a morphism `z' → z` which carries the second restriction of each vector to the first one. -/
theorem RestrictsToFloor.exists_mor {x₀ x₀' x₁ x₁' : R.S.A.Obj} {T : ChartTriv R x₀} {T' : ChartTriv R x₀'} {T₁ : ChartTriv R x₁} {T₁' : ChartTriv R x₁'} {y z z' : R.S.A.Obj} (hy : y ∈ T.V) (hy' : y ∈ T'.V) (hz : z ∈ T₁.V) (hz' : z' ∈ T₁'.V) {s : ℕ} {Rel Rel' : R.S.A.W → R.S.A.W → Prop}
    (h : RestrictsToFloor T T₁ y z s Rel) (h' : RestrictsToFloor T' T₁' y z' s Rel') :
    ∃ φ : R.S.A.Mor, R.S.A.X.src φ = z' ∧ R.S.A.X.tgt φ = z ∧ ∀ w, R.S.A.P w = y → ∃ (w₁ w₂ : R.S.A.W) (h2 : R.S.A.P w₂ = R.S.A.X.src φ), Rel w w₁ ∧ Rel' w w₂ ∧ R.S.A.E.μ ⟨(φ, w₂), h2⟩ = w₁ := by
  obtain ⟨hs, f, hf⟩ := h
  obtain ⟨hs', f', hf'⟩ := h'
  let g : (T.bld y).Iso (T'.bld y) := ChartTriv.morIso (T := T) (T' := T') (R.S.A.X.unit y) (R.S.A.X.src_unit y) (R.S.A.X.tgt_unit y) hy hy'
  have hg : ∀ w : R.S.A.P ⁻¹' {y}, g.act 0 (T.form y w) = T'.form y w := fun w => by
    have h1 : R.S.A.P w.1 = R.S.A.X.src (R.S.A.X.unit y) := w.2.trans (R.S.A.X.src_unit y).symm
    have h2 : R.S.A.E.μ ⟨(R.S.A.X.unit y, w.1), h1⟩ = w.1 := by
      have h3 : R.S.A.E.μ ⟨(R.S.A.X.unit (R.S.A.P w.1), w.1), (R.S.A.X.src_unit _).symm⟩ = w.1 := R.S.A.E.μ_unit w.1
      exact (R.S.A.E.μ_congr (q := ⟨(R.S.A.X.unit y, w.1), h1⟩) (q' := ⟨(R.S.A.X.unit (R.S.A.P w.1), w.1), (R.S.A.X.src_unit _).symm⟩) (Prod.ext (congrArg R.S.A.X.unit w.2.symm) rfl)).trans h3
    exact (ChartTriv.isMorIso_morIso (T := T) (T' := T') (h1 := R.S.A.X.src_unit y) (h2 := R.S.A.X.tgt_unit y) (hy := hy) (hy' := hy') w.1 h1 w.2 ((congrArg R.S.A.P h2).trans w.2)).trans (congrArg (T'.form y) (Subtype.ext h2))
  let k := floorIso g hs hs'
  obtain ⟨φ, h1, h2, h3⟩ := ChartTriv.exists_morIso_eq (T := T₁') (T' := T₁) hz' hz (f'.symm.trans (k.symm.trans f))
  refine ⟨φ, h1, h2, fun w hw => ?_⟩
  obtain ⟨w₁, r1, e1⟩ := hf ⟨w, hw⟩
  obtain ⟨w₂, r2, e2⟩ := hf' ⟨w, hw⟩
  have h4 : R.S.A.P w₂.1 = R.S.A.X.src φ := w₂.2.trans h1.symm
  have h5 : R.S.A.P (R.S.A.E.μ ⟨(φ, w₂.1), h4⟩) = z := (R.S.A.E.P_μ _).trans h2
  refine ⟨w₁.1, w₂.1, h4, r1, r2, congrArg Subtype.val (T₁.form_injective hz (a₁ := ⟨_, h5⟩) (a₂ := w₁) ?_)⟩
  have h6 := ChartTriv.isMorIso_morIso (T := T₁') (T' := T₁) (h1 := h1) (h2 := h2) (hy := hz') (hy' := hz) w₂.1 h4 w₂.2 h5
  rw [h3] at h6
  refine h6.symm.trans (Eq.trans ?_ e1.symm)
  have h7 : T₁'.form z' ⟨w₂.1, w₂.2⟩ = f'.act 0 (k.act 0 (partForm ((T.bld y).isPart_floorPart hs) (T.form y ⟨w, hw⟩))) :=
    e2.trans (congrArg (f'.act 0) ((congrArg (partForm ((T'.bld y).isPart_floorPart hs')) (hg ⟨w, hw⟩).symm).trans (floorIso_act g hs hs' _).symm))
  rw [h7, Iso.act_trans, Iso.act_trans, Iso.act_symm, Iso.act_symm, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end SFT
