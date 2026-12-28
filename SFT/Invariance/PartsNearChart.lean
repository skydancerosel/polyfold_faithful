import SFT.Invariance.PartsNearOpen
import SFT.Invariance.HiddenAlong
import SFT.Invariance.OverTest

/-!
# The parts near `P` in two charts at `p`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 10, 12.3 and 13; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

Let `X` and `X'` be charts at `p`. The condition that a part of a member is near a part `P` of `p`, for a test, is given in one chart. For every cover by parts with tests in `X` there is a cover with tests in `X'`, such that the condition in `X'` implies the condition in `X` for the isomorphic members.

* `exists_test_change`: the tests for one part.
* **`exists_partsNear_in_chart`**: the solutions of the collar formula near `p` are isomorphic to members of an arbitrary full chart at `p` whose parts are near the parts of a cover and lie over them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface BuildingDisks SFT.Perturbation ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

section Two

variable {p : Building H 3 (δ.δ 0).δ} {X X' : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φ' : Building.Iso p (X'.glued X'.center X'.center_mem))
  (C : Change X' X X.center_mem (Φ'.symm.trans Φ))

/-- The image of a point of `p`, read in the two charts. -/
theorem change_base (s' : (NodedSurface.sigma X'.Y).S) (s : (NodedSurface.sigma X.Y).S) (h : (readIso Φ').φ.φ s' = (readIso Φ).φ.φ s) : (Φ'.symm.trans Φ).φ.φ (X'.pr X'.center s') = X.pr X.center s := by
  have h1 : Φ'.φ.symm.φ (X'.pr X'.center s') = (readIso Φ).φ.φ s := (ptAt_symm_eq Φ' s').trans h
  exact (congrArg Φ.φ.φ h1).trans (apply_readIso Φ s)

theorem mem_dom_center (s : (NodedSurface.sigma X.Y).S) : s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar X.center.1) := by
  rw [gluePar_center_zero, SFT.dom_zero]; exact mem_univ _

/-- **A test for `P` in the chart `X'`** which implies the given test in `X` for the isomorphisms over the change of charts. -/
theorem exists_test_change (P : PartData p) {Xc : ChartData δ} (Φc : Building.Iso P.y (Xc.glued Xc.center Xc.center_mem)) (𝒩 : PartTest Φ P Φc) :
    ∃ 𝒩' : PartTest Φ' P Φc, ∃ hm : 𝒩'.m = 𝒩.m, (∀ j, 𝒩'.C () (Fin.cast (congrFun hm ()).symm j) = 𝒩.C () j) ∧ ∀ᶠ r in 𝓝 X'.center, ∀ (hr : r ∈ X'.O) (hf : C.f r ∈ X.O) (e : Building.Iso (X'.glued r hr) (X.glued (C.f r) hf)), C.Over hr hf e →
      ∀ j, ∀ w ∈ 𝒩'.V () (Fin.cast (congrFun hm ()).symm j), ∃ s ∈ 𝒩.V () j, e.φ.φ (X'.pr r w) = X.pr (C.f r) s := by
  let K : Fin (𝒩.m ()) → Set (NodedSurface.sigma X'.Y).S := fun j => partIncl Φ' P Φc '' 𝒩.C () j
  have hK : ∀ j, IsCompact (K j) := fun j => (𝒩.compact () j).image continuous_partIncl
  have key : ∀ j, ∃ V' : Set (NodedSurface.sigma X'.Y).S, IsOpen V' ∧ K j ⊆ V' ∧ ∀ᶠ r in 𝓝 X'.center, ∀ w ∈ V', ∀ (hr : r ∈ X'.O) (hf : C.f r ∈ X.O) (e : Building.Iso (X'.glued r hr) (X.glued (C.f r) hf)), C.Over hr hf e → ∃ s ∈ 𝒩.V () j, e.φ.φ (X'.pr r w) = X.pr (C.f r) s := fun j => by
    let T : X'.Sp 0 × (NodedSurface.sigma X'.Y).S → Prop := fun z => ∀ (hr : z.1 ∈ X'.O) (hf : C.f z.1 ∈ X.O) (e : Building.Iso (X'.glued z.1 hr) (X.glued (C.f z.1) hf)), C.Over hr hf e → ∃ s ∈ 𝒩.V () j, e.φ.φ (X'.pr z.1 z.2) = X.pr (C.f z.1) s
    have h1 : ∀ᶠ z in 𝓝ˢ ({X'.center} ×ˢ K j), T z := by
      rw [eventually_nhdsSet_iff_forall]
      rintro ⟨c, _⟩ ⟨rfl, z, hz, rfl⟩
      have a1 : (readIso Φ').φ.φ (partIncl Φ' P Φc z) = (readIso Φ).φ.φ (partIncl Φ P Φc z) := ((readIso Φ').φ.φ.apply_symm_apply _).trans ((readIso Φ).φ.φ.apply_symm_apply _).symm
      have a2 : partIncl Φ P Φc z ∈ 𝒩.V () j := 𝒩.mem () j z hz _ (by
        change X.pr X.center _ = _
        rw [← apply_readIso Φ]
        exact congrArg Φ.φ.φ (((readIso Φ).φ.φ.apply_symm_apply _).trans (congrArg P.ε (ptAt_symm_eq Φc z).symm)))
      exact C.eventually_push (fun h => 𝒩.off () j z hz (partIncl_special_iff.1 (Or.inr h))) (mem_dom_center _) (change_base Φ Φ' _ _ a1) ((𝒩.isOpen () j).mem_nhds a2)
    rw [isCompact_singleton.nhdsSet_prod_eq (hK j), nhdsSet_singleton] at h1
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h1
    obtain ⟨V', b1, b2, b3⟩ := mem_nhdsSet_iff_exists.1 hB
    exact ⟨V', b1, b2, mem_of_superset hA fun r hr w hw => hAB (mk_mem_prod hr (b3 hw))⟩
  choose V' v1 v2 v3 using key
  refine ⟨{ m := 𝒩.m, C := 𝒩.C, V := fun _ j => V' j, compact := 𝒩.compact, off := 𝒩.off, isOpen := fun _ j => v1 j, mem := fun _ j z hz s hs => ?_ }, rfl, fun j => rfl, ?_⟩
  · have a1 : s = partIncl Φ' P Φc z := (readIso Φ').φ.φ.injective (Φ'.φ.φ.injective (((apply_readIso Φ' s).trans hs).trans (congrArg Φ'.φ.φ ((congrArg P.ε (ptAt_symm_eq Φc z)).trans ((readIso Φ').φ.φ.apply_symm_apply _).symm))))
    exact v2 j ⟨z, hz, a1.symm⟩
  · filter_upwards [eventually_all.2 v3] with r h hr hf e he j w hw using h j w hw hr hf e he

/-- **The components over which a part lies** are the same in the two charts. -/
theorem eventually_over_change {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (P : PartData p) :
    ∀ᶠ r in 𝓝 X'.center, ∀ (hr : r ∈ X'.O) (hf : C.f r ∈ X.O) (e : Building.Iso (X'.glued r hr) (X.glued (C.f r) hf)), C.Over hr hf e →
      ∀ S' : Set (X'.glued r hr).dom.S, (∀ y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar r.1), X'.pr r y ∈ S' ↔ y ∈ partSet Φ' P) → (X.pr (C.f r) y ∈ e.φ.φ '' S' ↔ y ∈ partSet Φ P) := by
  obtain ⟨θ, V, K₀, v1, v2, v3, v4, v5⟩ := C.exists_coreLift (C' := {y}) ⟨isCompact_singleton, fun x hx => (mem_singleton_iff.1 hx) ▸ hy⟩ fun x hx => mem_dom_center x
  obtain ⟨a1, a2, -, -⟩ := v5 _ v2 y rfl
  have h1 : Tendsto (fun b : C.Par => θ b y) (𝓝 C.b₀) (𝓝 (θ C.b₀ y)) := by
    have b1 : Tendsto (fun z : C.Par × (NodedSurface.sigma X.Y).S => θ z.1 z.2) (𝓝 (C.b₀, y)) (𝓝 (θ C.b₀ y)) := a1.continuousAt
    exact b1.comp ((Continuous.prodMk_left y).tendsto C.b₀)
  have h2 : ∀ᶠ w in 𝓝 (θ C.b₀ y), (w ∈ partSet Φ' P ↔ θ C.b₀ y ∈ partSet Φ' P) := by
    have hc := (isRange_partSet Φ' P).clopen
    by_cases h : θ C.b₀ y ∈ partSet Φ' P
    · filter_upwards [hc.isOpen.mem_nhds h] with w hw using iff_of_true hw h
    · filter_upwards [hc.compl.isOpen.mem_nhds h] with w hw using iff_of_false hw h
  filter_upwards [C.tendsto_parAt.eventually ((h1.eventually h2).and (v1.mem_nhds v2))] with r ⟨h3, h4⟩ hr hf e he S' hS'
  obtain ⟨b0, b1⟩ := he.of_lift (v5 _ h4 y rfl).2.1
  refine (Iff.of_eq (congrArg (· ∈ _) b1.symm)).trans ((Function.Injective.mem_set_image e.φ.φ.injective).trans ((hS' _ b0).trans (h3.trans ?_)))
  have h5 : Φ.φ.φ ((readIso Φ').φ.φ (θ C.b₀ y)) = X.pr X.center y := (congrArg Φ.φ.φ (ptAt_symm_eq Φ' _).symm).trans (C.apply_of_liftAt a2)
  have h6 : (readIso Φ').φ.φ (θ C.b₀ y) = (readIso Φ).φ.φ y := Φ.φ.φ.injective (h5.trans (apply_readIso Φ y).symm)
  exact Iff.of_eq (congrArg (· ∈ P.W) h6)

end Two

section Collar

variable {K : Type} [DataKeys δ K] {𝒟 : K → ClassData δ} {a : K} {R : CRRep δ} {p : Building H 3 (δ.δ 0).δ} {t : ℝ} {Λ : FormSpace δ → ℚ≥0}

/-- **The parts of the solutions near `p`, in a given chart.** For every full chart `X` at `p`, every cover by parts of `p` with charts, neighbourhoods and tests, and every neighbourhood `W` of the centre: the solutions of the collar formula near `p` are isomorphic to members `Ψ(x)`, `x ∈ W`, all parts of which, between equal floors, are near parts of the cover and lie over them. -/
theorem exists_partsNear_in_chart (hn : 2 ≤ n) (hE : CollarExists K R) (hU : CollarUnique K R) (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 a) (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a) (hΛ : IsCollar stdRho 𝒟 a p Λ)
    {X : ChartData δ} (hX : X.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (𝒞 : PartCover Φ p.cls) {W : Set (X.Sp 0)} (hW : W ∈ 𝓝 X.center) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ p ∈ N ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ N → (∃ (s : ℝ) (e : α.Forms), 0 < Λ (formClass α e) ∧ α.cr = s • e) →
      ∃ x ∈ W, ∃ hx : x ∈ X.O, Nonempty (Building.Iso α (X.glued x hx)) ∧ ∀ (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m),
        ∃ i, ((X.glued x hx).data.sphereMark ⊆ S → p.data.sphereMark ⊆ (𝒞.P i).W) ∧ (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x y ∈ S ↔ y ∈ partSet Φ (𝒞.P i)) ∧ (𝒞.partChart i).Near hx hS := by
  have := 𝒞.fin
  obtain ⟨X', Φ', hX', hN⟩ := exists_partsNearOver_of_collar hn hE hU hc h𝒟 hp hΛ
  obtain ⟨C⟩ := Change.nonempty (X := X') X.center_mem (Φ'.symm.trans Φ)
  choose 𝒩' hm hC hV using fun i => exists_test_change Φ Φ' C (𝒞.P i) (𝒞.Φc i) (𝒞.𝒩 i)
  let 𝒞' : PartCover Φ' p.cls := ⟨𝒞.ι, 𝒞.fin, 𝒞.P, 𝒞.fits, 𝒞.all, 𝒞.Xc, 𝒞.full, 𝒞.Φc, 𝒞.U, 𝒞.mem_U, 𝒩'⟩
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  obtain ⟨F, hF, hF', hF2⟩ := exists_finite_meets (NodedSurface.sigma X.Y) (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts)
  have hFd : ∀ᶠ x in 𝓝 X.center, ∀ s ∈ F, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) := (eventually_all_finite hF).2 fun s hs => by
    filter_upwards [visible_center' (X := X) (K := {s}) ⟨isCompact_singleton, fun y hy => (mem_singleton_iff.1 hy) ▸ hF' s hs⟩] with x h using (h s rfl).1
  have hover := (eventually_all_finite hF).2 fun s hs => eventually_all.2 fun i => eventually_over_change Φ Φ' C (hF' s hs) (𝒞.P i)
  obtain ⟨N, n1, n2, n3⟩ := exists_open_member hX' Φ' (((hN 𝒞').and (eventually_all.2 hV)).and (hover.and ((eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually (inter_mem hW hFd))).and C.eventually_iso)))
  refine ⟨N, n1, n2, fun α hα ⟨s, e₀, he₀, hs⟩ => ?_⟩
  obtain ⟨r, ⟨⟨k1, k2⟩, k3, k4, k5⟩, hr, ⟨g⟩⟩ := n3 α hα
  obtain ⟨-, -, hf, e, he⟩ := k5 hr
  refine ⟨C.f r, (k4 hr).1, hf, ⟨g.trans e⟩, fun S m hS => ?_⟩
  -- the part in the chart `X'`
  have hS' : (X'.glued r hr).data.IsPart (e.φ.φ ⁻¹' S) m m := by
    have h1 := Building.isPart_image e.symm hS
    have h2 : e.symm.φ.φ '' S = e.φ.φ ⁻¹' S := e.φ.φ.toEquiv.image_symm_eq_preimage S
    exact h2 ▸ h1
  have himg : e.φ.φ '' (e.φ.φ ⁻¹' S) = S := image_preimage_eq S e.φ.φ.surjective
  obtain ⟨i, i1, i2, r', hr', G, i3, i4⟩ := k1 hr ⟨s, g.actCLE e₀, by rw [formClass_iso]; exact he₀, by
    rw [← Building.actCLE_cr g, hs, map_smul]⟩ _ m hS'
  obtain ⟨g', hg'⟩ := Building.exists_iso_isPart e hS' hS himg
  refine ⟨i, fun h => i1 fun y hy => h ?_, over_of_points hF2 (k4 hr).2 hS.clopen (isRange_partSet Φ _).clopen fun y hy => ?_, r', hr', G.trans g', i3, fun j z hz => ?_⟩
  · rw [← e.sphereMark]; exact mem_image_of_mem _ hy
  · have h1 := k3 y hy i hr hf e he _ i2
    rwa [himg] at h1
  · obtain ⟨w, hw, hw'⟩ := i4 (Fin.cast (congrFun (hm i) ()).symm j) z ((Set.ext_iff.1 (hC i j) z).2 hz)
    obtain ⟨s', hs', hs2⟩ := k2 i hr hf e he j w hw
    exact ⟨s', hs', (hg' _).trans ((congrArg e.φ.φ hw').trans hs2)⟩

end Collar

end SFT
