/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.PiecesNearChart
import SFT.Perturbation.PiecesNumbers
import SFT.Perturbation.PiecesNearHolomorphic

/-!
# The pieces of products of solutions near a product of solutions

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 9.2–9.3 and 12.3, §18.1; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (arXiv 1707.08941), Chapter 15.

* `exists_params_of_tendsto`: if the classes of buildings `α_i` tend to the class of the centre of a full chart, then the `α_i` are members of the chart with parameters which tend to the centre;
* `finite_classes_of_pieces`: only finitely many classes occur for the pieces of buildings of a given class, if all pieces have classes with holomorphic buildings;
* `nonempty_iso_of_visible`, `exists_strong_of_visible`: buildings `α_i` which agree with members of a chart near the centre up to depths `ℓ_i → ∞`, and whose classes converge, converge to the centre, and are isomorphic to members near the centre by isomorphisms near the given identifications;
* **`piecesNearOfSolutions`**: `PiecesNearOfSolutions δ R`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure SFT.Perturbation

/-! ## 1. Sequences -/

/-- A statement which holds eventually holds always after the restriction of the index set. -/
theorem exists_ultrafilter_subtype {ι : Type} {𝒰 : Ultrafilter ι} {P : ι → Prop} (h : ∀ᶠ i in 𝒰, P i) : ∃ 𝒱 : Ultrafilter {i // P i}, Tendsto Subtype.val (𝒱 : Filter {i // P i}) 𝒰 :=
  ⟨𝒰.comap Subtype.val_injective (Subtype.range_coe.symm ▸ h : range Subtype.val ∈ 𝒰), by rw [Ultrafilter.coe_comap]; exact tendsto_comap⟩

/-- A function with values in a finite set is constant for an ultrafilter. -/
theorem exists_eventually_eq {ι T : Type*} (𝒰 : Ultrafilter ι) {F : Set T} (hF : F.Finite) {f : ι → T} (h : ∀ i, f i ∈ F) : ∃ t, ∀ᶠ i in 𝒰, f i = t := by
  obtain ⟨t, -, ht⟩ := (Ultrafilter.finite_biUnion_mem_iff (f := 𝒰) hF (s := fun t => {i | f i = t})).1 (univ_mem' fun i => mem_iUnion₂.2 ⟨f i, h i, rfl⟩)
  exact ⟨t, ht⟩

/-- Points which can be chosen, eventually, in each neighbourhood of `y₀` can be chosen such that they converge to `y₀`. -/
theorem exists_tendsto_of_nhds {ι S : Type*} [TopologicalSpace S] [FirstCountableTopology S] {l : Filter ι} {k : ι → ℕ} (hk : Tendsto k l atTop) {R : ι → S → Prop} {y₀ : S} (h : ∀ W ∈ 𝓝 y₀, ∀ᶠ i in l, ∃ y ∈ W, R i y) :
    ∃ y : ι → S, Tendsto y l (𝓝 y₀) ∧ ∀ᶠ i in l, R i (y i) := by
  classical
  obtain ⟨W, hW⟩ := (𝓝 y₀).exists_antitone_basis
  have h1 : ∀ m, ∀ᶠ i in l, ∃ y ∈ W m, R i y := fun m => h _ (hW.1.mem_of_mem trivial)
  let m : ι → ℕ := fun i => Nat.findGreatest (fun j => ∃ y ∈ W j, R i y) (k i)
  have h2 : ∀ i, ∃ y, (∃ y ∈ W 0, R i y) → y ∈ W (m i) ∧ R i y := fun i => by
    by_cases h3 : ∃ y ∈ W 0, R i y
    · obtain ⟨y, h4⟩ := Nat.findGreatest_spec (P := fun j => ∃ y ∈ W j, R i y) (Nat.zero_le (k i)) h3
      exact ⟨y, fun _ => h4⟩
    · exact ⟨y₀, fun h4 => absurd h4 h3⟩
  choose y hy using h2
  refine ⟨y, hW.1.tendsto_right_iff.2 fun j _ => ?_, (h1 0).mono fun i hi => (hy i hi).2⟩
  filter_upwards [h1 0, h1 j, hk.eventually (eventually_ge_atTop j)] with i a b d
  exact hW.2 (Nat.le_findGreatest d b) (hy i a).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Compact

variable [CompactSpace Q]

/-- The class of a building, as a point of the topological space `BldSpace δ`. -/
abbrev bldClass (α : Building H 3 (δ.δ 0).δ) : BldSpace δ := buildingClass δ α

/-- **Buildings whose classes tend to the class of the centre of a full chart** are members of the chart, with parameters which tend to the centre. -/
theorem exists_params_of_tendsto {X : ChartData δ} (hX : X.IsFull) {ι : Type} {l : Filter ι} {k : ι → ℕ} (hk : Tendsto k l atTop) {α : ι → Building H 3 (δ.δ 0).δ}
    (h : Tendsto (fun i => bldClass (α i)) l (𝓝 (bldClass (X.glued X.center X.center_mem)))) :
    ∃ p : ι → X.Sp 0, Tendsto p l (𝓝 X.center) ∧ ∀ᶠ i in l, ∃ hp : p i ∈ X.O, Nonempty (Building.Iso (X.glued (p i) hp) (α i)) := by
  refine exists_tendsto_of_nhds hk (R := fun i p => ∃ hp : p ∈ X.O, Nonempty (Building.Iso (X.glued p hp) (α i))) fun W hW => ?_
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨M, h1, h2, h3⟩ := ChartData.exists_nhds_ball hX hr
  have h1' : IsOpen (X := BldSpace δ) M := h1
  filter_upwards [h (h1'.mem_nhds h2)] with i hi
  obtain ⟨p, hp, h4, ⟨e⟩⟩ := h3 _ hi
  exact ⟨p, hrW h4, hp, ⟨e.symm⟩⟩

/-- **Only finitely many classes occur for the pieces** of buildings of the class `a`, if the classes of all pieces have holomorphic buildings. -/
theorem finite_classes_of_pieces (hc : ModuliCompact δ) (a : BClass H) :
    {b : BClass H | ∃ (α : Building H 3 (δ.δ 0).δ) (c : α.floorPieces), α.cls = a ∧ (∀ c, (α.piece c).cls ∉ emptyClasses δ) ∧ (α.piece c).cls = b}.Finite := by
  classical
  refine ((hc.finite_piece_classes a.inv).biUnion fun m _ => m.toFinset.finite_toSet).subset ?_
  rintro _ ⟨α, c, h1, h2, rfl⟩
  refine mem_iUnion₂.2 ⟨_, ⟨α, by rw [← h1, Building.inv_cls], fun c => by rw [← Building.height_cls]; exact h2 c, rfl⟩, ?_⟩
  exact Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨c, Finset.mem_univ c, rfl⟩)

/-- The number of the negative punctures of a glued building. -/
theorem ncard_neg_glued {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) : (X.glued p hp).data.neg.ncard = X.B.neg.ncard :=
  ((MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (X.𝓕.agrees_parO p)).mono ((subset_union_left.trans subset_union_left).trans (X.𝓕.𝔅.free_subset_core (gluePar p.1)))).ncard_image

theorem ncard_neg_eq {k : ℕ} {δ₁ : OrbitsStar H → ℝ} {α β : Building H k δ₁} (h : β.inv = α.inv) : β.data.neg.ncard = α.data.neg.ncard := by
  rw [← card_labels β.isBuilding.finite_neg β.data.orbit, ← card_labels α.isBuilding.finite_neg α.data.orbit]
  exact congrArg (fun t => Multiset.card t.2.1) h

/-! ## 2. Visible limits in a compact set of classes -/

section Visible

variable {X : ChartData δ} {ι : Type} {𝒰 : Ultrafilter ι} {k : ι → ℕ} {α : ι → Building H 3 (δ.δ 0).δ} {r : ι → X.Sp 0} {ℓ : ι → ℝ}

/-- **The limit of buildings `α_i` which agree with members of `X` near the centre up to depths `ℓ_i → ∞`**: if the classes of the `α_i` converge, then the limit is the building at the centre. -/
theorem nonempty_iso_of_visible (hk : Tendsto k 𝒰 atTop) (hr : ∀ i, r i ∈ X.O) (hrl : Tendsto r 𝒰 (𝓝 X.center)) (hℓ : Tendsto ℓ 𝒰 atTop) (e : ∀ i, (X.glued (r i) (hr i)).dom.Iso (α i).dom)
    (he : ∀ i, AgreesAlong (e i) (X.glued (r i) (hr i)).data (α i).data (ChartData.hidden (r i) (ℓ i))) (hnum : ∀ i, (α i).data.partInv univ = (X.glued X.center X.center_mem).data.partInv univ)
    {y : Building H 3 (δ.δ 0).δ} (hy : Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass y))) (hinv : ∀ i, y.inv = (α i).inv) : Nonempty (Building.Iso y (X.glued X.center X.center_mem)) := by
  obtain ⟨X', hX', ⟨Θ⟩⟩ := SFT.Perturbation.exists_center y
  rw [show bldClass y = bldClass (X'.glued X'.center X'.center_mem) from buildingClass_eq.2 ⟨Θ⟩] at hy
  obtain ⟨p, hp, hiso⟩ := exists_params_of_tendsto hX' hk hy
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_subtype hiso
  choose hpO hi using fun t : {i // ∃ hp : p i ∈ X'.O, Nonempty (Building.Iso (X'.glued (p i) hp) (α i))} => t.2
  have h1 := Building.inv_iso Θ le_rfl (δ.δ 0).pos (δ.δ 0).lt
  obtain ⟨i₀, -⟩ := (Eventually.of_forall fun _ => trivial : ∀ᶠ _ in (𝒰 : Filter ι), True).exists
  have h2 : (α i₀).data.neg.ncard = X.B.neg.ncard := by
    rw [← ncard_neg_glued (hr i₀), ← ncard_image_of_injective _ (e i₀).φ.injective]
    congr 1
    ext y
    obtain ⟨x, rfl⟩ := (e i₀).φ.surjective y
    exact ((he i₀).neg x).trans (e i₀).φ.injective.mem_set_image.symm
  obtain ⟨g, -⟩ := ChartData.exists_iso_points (X := X) (X' := X') (𝒰 := 𝒱) (p := fun t => r t.1) (hp := fun t => hr t.1) (hl := hrl.comp h𝒱) (p' := fun t => p t.1) hpO (hp.comp h𝒱) (hℓ.comp h𝒱) (fun t => (e t.1).trans (hi t).some.symm.φ)
    (Eventually.of_forall fun t => ((he t.1).trans ((hi t).some.symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)).mono (union_subset subset_rfl fun _ h => h.elim))
    ((congrArg (fun t => t.1) (h1.trans (hinv i₀))).trans (hnum i₀)) ((ncard_neg_eq h1).trans ((ncard_neg_eq (hinv i₀)).trans (h2.trans (ncard_neg_glued X.center_mem).symm)))
  obtain ⟨Φ, -⟩ := X.exists_isoCenter
  obtain ⟨Φ', -⟩ := X'.exists_isoCenter
  exact ⟨Θ.trans (Φ'.symm.trans (g.symm.trans Φ))⟩

variable [HasProperEmbedding E Q]

/-- **Isomorphisms near given identifications.** Let the `α_i` agree with members of the full chart `X` near the centre by identifications `e_i`, up to depths `ℓ_i → ∞`, and let their classes tend to the class of the centre. Then the `α_i` are isomorphic to members of `X` near the centre, by isomorphisms `Ψ_i` which are near `e_i`:
for finitely many compact sets `C_j` off the punctures and the nodal points, with neighbourhoods `N_j`, the point `Ψ_i([z])`, `z ∈ C_j`, is `e_i([w])` with a point `w ∈ N_j`. The parameters which are given by the topology are moved by an automorphism of the centre. -/
theorem exists_strong_of_visible (hX : X.IsFull) (hk : Tendsto k 𝒰 atTop) (hr : ∀ i, r i ∈ X.O) (hrl : Tendsto r 𝒰 (𝓝 X.center)) (hℓ : Tendsto ℓ 𝒰 atTop) (e : ∀ i, (X.glued (r i) (hr i)).dom.Iso (α i).dom)
    (he : ∀ i, AgreesAlong (e i) (X.glued (r i) (hr i)).data (α i).data (ChartData.hidden (r i) (ℓ i)))
    (hy : Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass (X.glued X.center X.center_mem)))) {U : Set (X.Sp 0)} (hU : U ∈ 𝓝 X.center) {T : Type} [Finite T] {C N : T → Set (NodedSurface.sigma X.Y).S} (hC : ∀ j, IsCompact (C j))
    (hCn : ∀ j, ∀ z ∈ C j, z ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (hN : ∀ j, ∀ z ∈ C j, N j ∈ 𝓝 z) :
    ∃ i, ∃ (ρ : X.Sp 0) (hρ : ρ ∈ X.O) (Ψ : Building.Iso (X.glued ρ hρ) (α i)), ρ ∈ U ∧ ∀ j, ∀ z ∈ C j, ∃ w ∈ N j, Ψ.φ.φ (X.pr ρ z) = (e i).φ (X.pr (r i) w) := by
  obtain ⟨p, hp, hiso⟩ := exists_params_of_tendsto hX hk hy
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_subtype hiso
  choose hpO hi using fun t : {i // ∃ hp : p i ∈ X.O, Nonempty (Building.Iso (X.glued (p i) hp) (α i))} => t.2
  let h : ∀ t, Building.Iso (X.glued (p t.1) (hpO t)) (α t.1) := fun t => (hi t).some
  obtain ⟨g, hg⟩ := ChartData.exists_iso_points (X := X) (X' := X) (𝒰 := 𝒱) (p := fun t => r t.1) (hp := fun t => hr t.1) (hl := hrl.comp h𝒱) (p' := fun t => p t.1) hpO (hp.comp h𝒱) (hℓ.comp h𝒱) (fun t => (e t.1).trans (h t).symm.φ)
    (Eventually.of_forall fun t => ((he t.1).trans ((h t).symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)).mono (union_subset subset_rfl fun _ h => h.elim)) rfl rfl
  have hρ : ∀ t : {i // ∃ hp : p i ∈ X.O, Nonempty (Building.Iso (X.glued (p i) hp) (α i))}, ChartData.act g.symm (p t.1) ∈ X.O := fun t => ChartData.act_mem g.symm (hpO t)
  let Ψ : ∀ t, Building.Iso (X.glued _ (hρ t)) (α t.1) := fun t => (ChartData.famIso g.symm (hpO t) (hρ t) rfl).symm.trans (h t)
  have hρl : Tendsto (fun t : {i // ∃ hp : p i ∈ X.O, Nonempty (Building.Iso (X.glued (p i) hp) (α i))} => ChartData.act g.symm (p t.1)) 𝒱 (𝓝 X.center) := by
    have h1 := (continuous_of_isScSmooth (ChartData.isScSmooth_act g.symm)).tendsto X.center
    rw [ChartData.act_center] at h1
    exact h1.comp (hp.comp h𝒱)
  have key : ∀ᶠ t in 𝒱, ∀ j, ∀ z ∈ C j, ∃ w ∈ N j, (Ψ t).φ.φ (X.pr (ChartData.act g.symm (p t.1)) z) = (e t.1).φ (X.pr (r t.1) w) := by
    refine eventually_all.2 fun j => ?_
    by_contra hcon
    have h1 : ∀ᶠ t in 𝒱, ∃ z, z ∈ C j ∧ ¬ ∃ w ∈ N j, (Ψ t).φ.φ (X.pr (ChartData.act g.symm (p t.1)) z) = (e t.1).φ (X.pr (r t.1) w) := by
      filter_upwards [Ultrafilter.eventually_not.2 hcon] with t ht
      push Not at ht ⊢
      exact ht
    obtain ⟨z, hz⟩ := h1.choice
    obtain ⟨z₀, hz₀, hzl⟩ := (hC j).ultrafilter_le_nhds (𝒱.map z) (le_principal_iff.2 (hz.mono fun _ h => h.1))
    replace hzl : Tendsto z 𝒱 (𝓝 z₀) := hzl
    have hoff := hCn j z₀ hz₀
    have h2 : g.φ.φ z₀ ∉ X.B.punct := fun h' => hoff (.inl ((g.punct_iff _).1 h'))
    have h3 : g.φ.φ z₀ ∉ (NodedSurface.sigma X.Y).nodalPts := fun h' => hoff (.inr ((Set.ext_iff.1 g.φ.preimage_nodalPts _).1 h'))
    have hgz : Tendsto (fun t => g.φ.φ (z t)) 𝒱 (𝓝 (g.φ.φ z₀)) := (g.φ.φ.continuous.tendsto _).comp hzl
    obtain ⟨w, hwl, hw⟩ := hg _ _ hgz h2 h3
    rw [show g.φ.φ.symm (g.φ.φ z₀) = z₀ from g.φ.φ.symm_apply_apply z₀] at hwl
    have hd : ∀ᶠ t in 𝒱, g.φ.φ (z t) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p t.1).1) := by
      have h4 := (hp.comp h𝒱).eventually (eventually_subset_dom (𝓕 := X.𝓕) X.v₀ (K := g.φ.φ '' C j) ((hC j).image g.φ.φ.continuous).isClosed (by
        rintro _ hx ⟨z, hz, rfl⟩
        exact hCn j z hz (hx.imp (g.punct_iff _).1 (Set.ext_iff.1 g.φ.preimage_nodalPts _).1)))
      filter_upwards [h4, hz] with t a b using a (ChartData.mem_glueDom (hpO t)) ⟨_, b.1, rfl⟩
    obtain ⟨t, ⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := (hz.and (hw.and (hd.and (hwl.eventually (hN j z₀ hz₀))))).exists
    refine a2 ⟨w t, a6, ?_⟩
    have b1 := ChartData.famIso_pr g.symm (hpO t) (hρ t) rfl a5
    have b2 : g.symm.φ.φ (g.φ.φ (z t)) = z t := g.φ.φ.symm_apply_apply _
    rw [b2] at b1
    have b3 : (ChartData.famIso g.symm (hpO t) (hρ t) rfl).symm.φ.φ (X.pr (ChartData.act g.symm (p t.1)) (z t)) = X.pr (p t.1) (g.φ.φ (z t)) := by
      rw [← b1]; exact (ChartData.famIso g.symm (hpO t) (hρ t) rfl).φ.φ.symm_apply_apply _
    refine (congrArg (h t).φ.φ (b3.trans a4.symm)).trans ?_
    exact (h t).φ.φ.apply_symm_apply _
  obtain ⟨t, a1, a2⟩ := ((hρl.eventually hU).and key).exists
  exact ⟨t.1, _, hρ t, Ψ t, a1, a2⟩

end Visible

/-! ## 3. The pieces of the products of solutions -/

/-- **Convergence of the pieces with their inclusions, for products of solutions**: if `p` is a product of solutions of the perturbed equations, then all pieces of the products of solutions near `p` are near parts of `p`. The sets of solutions of the classes before `a` are compact, and the pieces converge visibly. -/
theorem piecesNearOfSolutions [HasProperEmbedding E Q] (R : CRRep δ) : PiecesNearOfSolutions δ R := by
  intro hc 𝒟 a hg p t hp X Φ hX 𝒞
  have := 𝒞.fin
  have hcyl := (mem_prodSols.1 hp).2.2.1
  choose C' hC' using fun i => exists_test_sets Φ (𝒞.P i) (𝒞.Φc i) (𝒞.𝒩 i)
  let 𝒩' : ∀ i, PartTest Φ (𝒞.P i) (𝒞.Φc i) := fun i =>
    { m := (𝒞.𝒩 i).m
      C := fun _ => C' i
      V := (𝒞.𝒩 i).V
      compact := fun _ j => (hC' i j).1
      off := fun _ j => (hC' i j).2.2.1
      isOpen := (𝒞.𝒩 i).isOpen
      mem := fun _ j z hz s hs => (hC' i j).2.2.2 ⟨z, hz, ((partRel_iff Φ (𝒞.P i) (𝒞.Φc i) z s).1 hs).symm⟩ }
  let 𝒞' : ℕ → PartCover Φ := fun k => { 𝒞 with U := fun i => ball (𝒞.Xc i).center (1 / ((k : ℝ) + 1)), mem_U := fun i => ball_mem_nhds _ Nat.one_div_pos_of_nat, 𝒩 := 𝒩' }
  by_contra hcon
  have h1 : ∀ k : ℕ, ∃ (i : 𝒞.ι) (b : BClass H) (x : X.Sp 0) (hx : x ∈ X.O) (s : ℝ) (_ : (buildingClass δ (X.glued x hx), s) ∈ prodSols 𝒟 a) (c : (X.glued x hx).floorPieces), ((X.glued x hx).piece c).cls = b ∧
      (𝒞' k).VisiblyNear i hx c k ∧ ((X.glued x hx).piece c).data.partInv univ = (𝒞.P i).y.data.partInv univ ∧ ¬ 𝒞.StronglyNear i hx c := fun k => by
    obtain ⟨x, h1, h2⟩ := ((not_eventually.1 hcon).and_eventually (piecesVisiblyNear_numbers hcyl (𝒞' k) k)).exists
    push Not at h1
    obtain ⟨hx, ⟨s, hs⟩, h1⟩ := h1
    obtain ⟨i, h3, h4⟩ := h2 hx
    have h5 : ∃ c, ¬ 𝒞.StronglyNear (i c) hx c := by
      by_contra h5
      push Not at h5
      exact h1 ⟨i, h5, h4⟩
    obtain ⟨c, hc⟩ := h5
    exact ⟨i c, _, x, hx, s, hs, c, rfl, (h3 c).1, (h3 c).2, hc⟩
  choose i b h1 using h1
  have hb : ∀ k, b k ∈ {b : BClass H | ∃ (α : Building H 3 (δ.δ 0).δ) (c : α.floorPieces), α.cls = a ∧ (∀ c, (α.piece c).cls ∉ emptyClasses δ) ∧ (α.piece c).cls = b} := fun k => by
    obtain ⟨x, hx, s, hs, c, h2, -⟩ := h1 k
    exact ⟨_, c, (mem_prodSols.1 hs).1, fun c => (hg.isGood_piece hc hs c).1, h2⟩
  obtain ⟨i₀, hi₀⟩ := exists_eventually_eq (hyperfilter ℕ) (toFinite (univ : Set 𝒞.ι)) (f := i) fun _ => mem_univ _
  obtain ⟨b₀, hb₀⟩ := exists_eventually_eq (hyperfilter ℕ) (finite_classes_of_pieces hc a) hb
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_subtype (hi₀.and hb₀)
  have hk : Tendsto (fun t : {k // i k = i₀ ∧ b k = b₀} => t.1) 𝒱 atTop := h𝒱.mono_right Nat.hyperfilter_le_atTop
  have hℓ : Tendsto (fun t : {k // i k = i₀ ∧ b k = b₀} => ((t.1 : ℕ) : ℝ)) 𝒱 atTop := tendsto_natCast_atTop_atTop.comp hk
  replace h1 := fun t : {k // i k = i₀ ∧ b k = b₀} => t.2.2 ▸ t.2.1 ▸ h1 t.1
  choose x hx s hs c hcls hvis hnum hbad using h1
  choose r hr e hrU hag hC using hvis
  have hsol : ∀ t, (bldClass ((X.glued (x t) (hx t)).piece (c t)), s t) ∈ (𝒟 b₀).sols := fun t => hcls t ▸ (mem_prodSols.1 (hs t)).2.2.2 (c t)
  obtain ⟨t₀, -⟩ := (Eventually.of_forall fun _ => trivial : ∀ᶠ _ in (𝒱 : Filter {k // i k = i₀ ∧ b k = b₀}), True).exists
  have hgood : IsGood R stdRho 𝒟 b₀ := hcls t₀ ▸ (hg.isGood_piece hc (hs t₀) (c t₀)).2.2
  let q : {k // i k = i₀ ∧ b k = b₀} → BldSpace δ × ℝ := fun t => (bldClass ((X.glued (x t) (hx t)).piece (c t)), s t)
  have hq : ∀ᶠ w in ((𝒱.map q : Ultrafilter _) : Filter (BldSpace δ × ℝ)), w ∈ (𝒟 b₀).sols := eventually_map.2 (Eventually.of_forall hsol)
  obtain ⟨⟨z, s₀⟩, hz, hzl⟩ := hgood.compact.ultrafilter_le_nhds (𝒱.map q) (le_principal_iff.2 hq)
  obtain ⟨y, rfl⟩ := exists_buildingClass z
  have hql : Tendsto q 𝒱 (𝓝 (bldClass y, s₀)) := hzl
  have hy : Tendsto (fun t => bldClass ((X.glued (x t) (hx t)).piece (c t))) 𝒱 (𝓝 (bldClass y)) := (continuous_fst.tendsto (bldClass y, s₀)).comp hql
  have hycls : y.cls = b₀ := mem_classSet_iff.1 (hgood.sub_class (hgood.sub hz.1))
  have hinv : ∀ t, y.inv = ((X.glued (x t) (hx t)).piece (c t)).inv := fun t => by rw [← Building.inv_cls, ← Building.inv_cls, hycls, hcls t]
  have hrl : Tendsto r 𝒱 (𝓝 (𝒞.Xc i₀).center) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => (mem_ball.1 (hrU t)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk))
  have hnum' : ∀ t, ((X.glued (x t) (hx t)).piece (c t)).data.partInv univ = ((𝒞.Xc i₀).glued (𝒞.Xc i₀).center (𝒞.Xc i₀).center_mem).data.partInv univ := fun t =>
    (hnum t).trans (congrArg (fun t => t.1) (Building.inv_iso (𝒞.Φc i₀) le_rfl (δ.δ 0).pos (δ.δ 0).lt)).symm
  obtain ⟨Θ⟩ := nonempty_iso_of_visible hk hr hrl hℓ e hag hnum' hy hinv
  rw [show bldClass y = bldClass _ from buildingClass_eq.2 ⟨Θ⟩] at hy
  obtain ⟨t, ρ, hρ, Ψ, hU, hΨ⟩ := exists_strong_of_visible (𝒞.full i₀) hk hr hrl hℓ e hag hy (𝒞.mem_U i₀) (C := (𝒞.𝒩 i₀).C ()) (N := C' i₀) ((𝒞.𝒩 i₀).compact ()) ((𝒞.𝒩 i₀).off ())
    fun j z hz => mem_interior_iff_mem_nhds.1 ((hC' i₀ j).2.1 hz)
  refine hbad t ⟨ρ, hρ, Ψ, hU, fun j z hz => ?_⟩
  obtain ⟨w, hw, h2⟩ := hΨ j z hz
  obtain ⟨s, hs, h3⟩ := hC t j w hw
  exact ⟨s, hs, (congrArg _ h2).trans h3⟩

end Compact

end SFT
