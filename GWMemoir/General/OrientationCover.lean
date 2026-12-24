import GWMemoir.General.CoreJoinConclusion
import GWMemoir.General.TopologyLiftedCharts

/-!
# Lifted families with complex deformations, centred at the maps on surfaces without nodes

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Proposition 2.7, Lemma 3.7, Proposition 3.10, Appendix 5.11.

The good data of Definition 3.6 contain a good deformation `v ↦ j(v)` of the stabilized surface.  By Proposition 2.7 it may
be taken complex: the Kodaira differentials `E → H¹(S, j(v), M ∪ Σ ∪ |D|)` are complex linear.

* `GoodDeformation.exists_restrict_oriented_isComplex`: a complex good deformation for which `j(v)` induces the
  orientation of `j`;
* **`GoodDiscs.exists_isComplex`**: in given data of the clauses (1)–(4), (6), (7) of Definition 3.6 the family of surfaces may be
  replaced by one with a complex deformation;
* `exists_goodData_isTightShort_isComplex`: good data with short sections and a complex deformation;
* **`exists_liftedChart_centre_isComplex`**: a lifted family with the estimates of Chapter 4 centred at a given stable map with a
  smooth map, with a complex deformation, in a given neighbourhood of the centre;
* **`exists_countable_family_isComplex`**: countably many lifted families with the estimates which contain all stable
  maps, such that the smooth maps on surfaces without nodes lie in the given neighbourhoods of the centres of families
  with complex deformations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff)

/-! ## 1. Complex deformations -/

/-- **A complex good deformation for which `j(v)` induces the orientation of `j`.** -/
theorem GoodDeformation.exists_restrict_oriented_isComplex {L : Type} {β : MarkedSurface L} (hst : β.IsStable)
    (𝔡 : GoodDeformation β) (h𝔡 : 𝔡.IsComplex) :
    ∃ 𝔡' : GoodDeformation β, 𝔡'.IsComplex ∧ ∀ v ∈ 𝔡'.V, PreservesOrientation β.X (𝔡'.j v) := by
  have : Finite β.Aut := hst
  letI : NormedSpace ℝ 𝔡.E := NormedSpace.restrictScalars ℝ ℂ 𝔡.E
  obtain ⟨t, ht, hto, h0t⟩ := _root_.eventually_nhds_iff.1
    (eventually_preservesOrientation (𝔡.smooth 0 𝔡.zero_mem) 𝔡.j_zero)
  have ho : IsOpen (𝔡.V ∩ ⋂ g : β.Aut, 𝔡.ρ g ⁻¹' t) :=
    𝔡.isOpen_V.inter (isOpen_iInter_of_finite fun g => hto.preimage (𝔡.ρ g).continuous)
  refine ⟨𝔡.restrict _ ho ⟨𝔡.zero_mem, mem_iInter.2 fun g => ?_⟩ inter_subset_left
    fun g v hv => ⟨𝔡.invariant g v hv.1, mem_iInter.2 fun h => ?_⟩, fun v hv => h𝔡 v hv.1, fun v hv => ?_⟩
  · rw [mem_preimage, map_zero]; exact h0t
  · have h1 := mem_iInter.1 hv.2 (h * g)
    rw [mem_preimage, map_mul] at h1
    exact h1
  · have h1 : ∀ v : 𝔡.E, 𝔡.ρ 1 v = v := fun v => by rw [map_one]; rfl
    have h2 : 𝔡.ρ 1 v ∈ t := mem_iInter.1 hv.2 1
    exact ht v (h1 v ▸ h2)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q}

/-! ## 2. Good data with complex deformations -/

/-- **The family of surfaces with a complex deformation.**  In data as in the clauses (1)–(4), (6), (7) of Definition 3.6 the
uniformizing family may be replaced by one whose deformation is complex; its discs at the nodal points are contained
in the given ones. -/
theorem GoodDiscs.exists_isComplex {δ₀ : ℝ} {α : StableMap om m 3 δ₀} (h213 : Theorem_2_13 Unit .exponential)
    (G : GoodDiscs α) : ∃ G' : GoodDiscs α, G'.family.𝔡.IsComplex := by
  have hadm := admissible_stabSurface G.stab.toIsPartialStabilization
  have hst := isStable_stabSurface G.stab
  obtain ⟨𝔡₀, h𝔡₀⟩ := prop_2_7 Unit _ hadm hst
  obtain ⟨𝔡, hcx, hor⟩ := 𝔡₀.exists_restrict_oriented_isComplex hst h𝔡₀.isComplex
  obtain ⟨U, hU, hZU, hj⟩ := 𝔡.constant
  have hO : IsOpen (U ∩ (stabSurface α G.stabSet).marksᶜ) := hU.inter hadm.finite.isClosed.isOpen_compl
  have hm : ∀ x : nodalPts (stabSurface α G.stabSet).X,
      (U ∩ (stabSurface α G.stabSet).marksᶜ) ∩
        ((G.family.𝒟.chart x).source ∩ G.family.𝒟.chart x ⁻¹' ball 0 1) ∈ 𝓝 x.1 := fun x =>
    inter_mem (hO.mem_nhds ⟨hZU (Or.inr x.2), fun h => disjoint_left.1 hadm.off_nodes h x.2⟩)
      (((G.family.𝒟.chart x).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨G.family.𝒟.mem x, by
        rw [mem_preimage, G.family.𝒟.zero x]; exact mem_ball_self one_pos⟩)
  obtain ⟨𝒟, h1, h2⟩ := exists_smallDiskStructure_invariant (stabSurface α G.stabSet).X
    (stabSurface α G.stabSet).Aut (@toFinite _ _ hst) (stabSurface α G.stabSet).Aut.one_mem
    (fun g hg h hh => (stabSurface α G.stabSet).Aut.mul_mem hh hg)
    (fun g hg => (stabSurface α G.stabSet).Aut.inv_mem hg) hm
  have h3 : 𝒟.union ⊆ U ∩ (stabSurface α G.stabSet).marksᶜ :=
    SmallDiskStructure.union_subset fun x => (h1 x).trans inter_subset_left
  have h4 : 𝒟.union ⊆ G.family.𝒟.union := SmallDiskStructure.union_subset fun x p hp =>
    SmallDiskStructure.mem_union.2 ⟨x, (h1 x hp).2.1, (mem_ball_zero_iff.1 (h1 x hp).2.2).le⟩
  obtain ⟨F, hF, hun⟩ := h213 _ hadm hst ⟨𝔡, 𝒟, fun g => h2 g.1 g.2,
    disjoint_left.2 fun p hp => (h3 hp).2,
    fun v hv x p hp => hj v hv p (h3 (SmallDiskStructure.mem_union.2 ⟨x, hp⟩)).1⟩
  have e1 : ∀ x, (F.𝒟.chart x).source ⊆ (G.family.𝒟.chart x).source := by
    rw [hF]; exact fun x p hp => (h1 x hp).2.1
  have e2 : F.𝒟.union ⊆ G.family.𝒟.union := by rw [hF]; exact h4
  refine ⟨{ G with
    family := F
    uniformizing := hun
    orient := by rw [hF]; exact hor
    disc_off := fun z hz => (G.disc_off z hz).mono_right e2
    nodal_image := fun x p hp => G.nodal_image x (e1 x hp)
    nodal_sep := fun x y hy => G.nodal_sep x y (e1 x hy) }, ?_⟩
  change F.𝔡.IsComplex
  rw [hF]; exact hcx

variable [T2Space Q] {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

/-- **Good data with short sections and a complex deformation.** -/
theorem exists_goodData_isTightShort_isComplex [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential)
    (α : StableMap om m 3 (δ 0)) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) (J : AlmostComplexStructure E Q) :
    ∃ D : GoodData α, D.IsTightShort J ∧ D.IsWithinExpRadius ∧ D.family.𝔡.IsComplex := by
  obtain ⟨A, hA⟩ := exists_isStabilization le_rfl α
  obtain ⟨G₀, -⟩ := exists_goodDiscs_of_stab (prop_2_7 Unit) h213 α hA
  obtain ⟨G, hG⟩ := G₀.exists_isComplex h213
  obtain ⟨D, rfl⟩ := G.exists_goodData hu h0 hmono hlt
  obtain ⟨ρ, ε, hρ, ht⟩ := exists_tightRadius_lt J D.L D.g
  have hsub : Tendsto (fun v : D.centre.sections 0 => v.1) (𝓝 0) (𝓝 (0 : _)) :=
    (continuous_subtype_val (p := fun x => x ∈ D.A.sectionSpace δ D.centre.pos.le
      D.centre.mono)).tendsto (0 : D.centre.sections 0)
  have e1 := hsub.eventually (HolAtlas.eventually_vecAt_mem (A := D.A) (h0 := D.centre.pos.le)
    (hmono := D.centre.mono) α.continuous
    (isOpen_lt (continuous_metricNorm D.g) (continuous_const (y := ρ.ε))) fun z => by
      rw [mem_ofPred_eq, metricNorm_zero]; exact ρ.pos)
  have e2 : ∀ᶠ v in 𝓝 (0 : D.centre.sections 0),
      ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε := e1.mono fun v hv z =>
    hv _ (D.centre.isContSection_sec v) (D.centre.isRep_sec v) z
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 e2
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  have key : ∀ v : D.centre.sections 0, (∀ g : StableMap.Iso α α, D.centre.act g 0 v ∈ V) →
      ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε := fun v hv z => by
    have h5 : D.centre.act (1 : StableMap.Iso α α) 0 v = v := D.centre.push_refl v
    exact hV v (h5 ▸ hv 1) z
  let U' : Set (D.centre.sections 0) := D.U ∩ ⋂ g : StableMap.Iso α α, D.centre.act g 0 ⁻¹' V
  refine ⟨D.restrict U'
    (D.isOpen_U.inter (isOpen_iInter_of_finite fun g => hVo.preimage (D.centre.act g 0).continuous))
    ⟨D.zero_mem_U, mem_iInter.2 fun g => by rw [mem_preimage, map_zero]; exact h0V⟩
    inter_subset_left (fun g v hv => ⟨D.invariant_U g v hv.1, mem_iInter.2 fun g' => ?_⟩),
    ⟨ρ.ε, ε, hρ, ht, fun v hv z => key v (fun g => mem_iInter.1 hv.2 g) z⟩,
    ⟨ρ, fun v hv z => key v (fun g => mem_iInter.1 hv.2 g) z⟩, hG⟩
  have h4 : D.centre.act (g' * g) 0 v ∈ V := mem_iInter.1 hv.2 (g' * g)
  have h5 : D.centre.act (g' * g) 0 v = D.centre.act g' 0 (D.centre.act g 0 v) :=
    D.centre.push_trans D.centre D.centre g.φ g.comm g'.φ g'.comm v
  rwa [h5] at h4

/-! ## 3. Lifted families -/

open GoodData GoodData.UniformizingDomain LiftedChart

/-- **Lifted families centred at a given stable map** `γ` with a smooth map: with the estimates of Chapter 4, with a complex
deformation, and with the set `O` in a given neighbourhood `S` of the centre. -/
theorem exists_liftedChart_centre_isComplex [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (J : AlmostComplexStructure E Q)
    {γ : StableMap om m 3 (δ 0)} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u) (S : ∀ D : GoodData γ, Set (D.ParSp 0))
    (hS : ∀ D : GoodData γ, D.IsTightShort J → D.IsWithinExpRadius → D.family.𝔡.IsComplex →
      IsOpen (S D) ∧ 0 ∈ S D) :
    ∃ (D : GoodData γ) (hD : D.IsTightShort J) (_ : D.IsWithinExpRadius) (o : NodeOrder γ.dom)
      (hT : SmallDiskStructure.TorusConstituents γ.dom) (V : D.UniformizingDomain o Neck.isCutoff_stdCutoff hT),
      D.family.𝔡.IsComplex ∧ V.W ⊆ S D ∧ V.CRSectionEstimates hD.short ∧
        Nonempty (StableMap.Iso γ (fam hT (par (centrePt V)))) := by
  have hT := SmallDiskStructure.torusConstituents γ.dom
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  obtain ⟨D, hD, hR, hcx⟩ := exists_goodData_isTightShort_isComplex h213 γ hs h0 hmono hlt J
  obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := Neck.isCutoff_stdCutoff) (hT := hT)
  have hfix : ∀ g : StableMap.Iso γ γ, D.act g 0 = 0 := fun g =>
    congrArg Subtype.val (GoodData.smul_zeroPar (o := o) (hβ := Neck.isCutoff_stdCutoff) g)
  obtain ⟨V₁, h1, h2⟩ := V.exists_subset_of_fixed (hS D hD hR hcx).1 (hS D hD hR hcx).2 V.zero_mem (hS D hD hR hcx).2 hfix
  obtain ⟨V₂, h3, -, h4⟩ := V₁.exists_subset_crSectionEstimates hD hR h2 (by rw [map_zero]; rfl) hfix
  exact ⟨D, hD, hR, o, hT, V₂, hcx, h3.trans (h1.trans inter_subset_right), h4, ⟨GoodData.isoZero hT⟩⟩

variable {J : AlmostComplexStructure E Q} {CS : CSPred (goodUniformizers om m δ)}

/-- **Countable subfamilies**: among arbitrarily many lifted families there are countably many which contain the same
isomorphism classes of stable maps. -/
theorem exists_countable_subfamily (D : PolyfoldData (goodUniformizers om m δ) CS) {ι : Type*}
    (B : ι → LiftedChart om m δ J) : ∃ T : Set ι, T.Countable ∧ ∀ (γ : StableMap om m 3 (δ 0)) (i : ι) (x : (B i).V.Space),
      Nonempty (StableMap.Iso γ (fam (B i).hT (par x))) →
        ∃ t ∈ T, ∃ y : (B t).V.Space, Nonempty (StableMap.Iso γ (fam (B t).hT (par y))) := by
  have hm := D.metrizable_natTop
  have hsc' : SecondCountableTopology (liftedGCT hm).toGroupoidStr.OrbitSpace := D.theorem_1_6_sc
  let foot : ι → Set (liftedGCT hm).toGroupoidStr.OrbitSpace := fun i =>
    (liftedLU hm (fun _ : Unit => B i) ()).footprint
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable foot fun i =>
    (liftedLU hm (fun _ : Unit => B i) ()).isOpen_footprint
  refine ⟨T, hT, fun γ i x hx => ?_⟩
  have h1 : (stableMaps om m δ).π (γ, none) ∈ ⋃ i, foot i := mem_iUnion.2 ⟨i,
    (liftedLU hm (fun _ : Unit => B i) ()).mem_footprint_iff.2
      ⟨x, ((namedCategory_π_eq_iff le_rfl _ _).2 hx).symm⟩⟩
  rw [← hTU] at h1
  obtain ⟨t, h2⟩ := mem_iUnion.1 h1
  obtain ⟨ht, h3⟩ := mem_iUnion.1 h2
  obtain ⟨y, hy⟩ := (liftedLU hm (fun _ : Unit => B t) ()).mem_footprint_iff.1 h3
  obtain ⟨g⟩ := (namedCategory_π_eq_iff le_rfl _ _).1 hy
  exact ⟨t, ht, y, ⟨g.symm⟩⟩

/-- **A countable covering by lifted families for the orientations of Appendix 5.11.**  Let `S(D)` be a neighbourhood of
the centre in the parameters of the good data `D`, for all good data at maps on surfaces without nodes with short sections and
a complex deformation.  Countably many lifted families, with the estimates of Chapter 4, contain all stable maps, and every
stable map with a smooth map on a surface without nodes is isomorphic to a member of a family centred at such a map, with a
complex deformation and with `O ⊆ S(D)`. -/
theorem exists_countable_family_isComplex [CompactSpace Q] (D : PolyfoldData (goodUniformizers om m δ) CS)
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (S : ∀ {α : StableMap om m 3 (δ 0)} (D : GoodData α), Set (D.ParSp 0))
    (hS : ∀ {α : StableMap om m 3 (δ 0)} (D : GoodData α), IsEmpty α.dom.nodes → D.IsShort J → D.IsWithinExpRadius →
      D.family.𝔡.IsComplex → IsOpen (S D) ∧ 0 ∈ S D) :
    ∃ (κ : Type) (_ : Countable κ) (A : κ → LiftedChart om m δ J),
      (∀ i, (A i).V.CRSectionEstimates (A i).short) ∧
      (∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
        Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))) ∧
      ∀ γ : StableMap om m 3 (δ 0), IsEmpty γ.dom.nodes → ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u →
        ∃ (i : κ) (x : (A i).V.Space), Nonempty (StableMap.Iso γ (fam (A i).hT (par x))) ∧
          IsEmpty (A i).α.dom.nodes ∧ (A i).D.family.𝔡.IsComplex ∧ (A i).V.W ⊆ S (A i).D := by
  choose B x hR hx using exists_liftedChart_estimates (om := om) (m := m) h213 h0 hmono hlt J
  let ι : Type 1 := {γ : StableMap om m 3 (δ 0) // IsEmpty γ.dom.nodes ∧ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u}
  have hc : ∀ γ : ι, ∃ (B : LiftedChart om m δ J) (x : B.V.Space), Nonempty (StableMap.Iso γ.1 (fam B.hT (par x))) ∧
      B.V.CRSectionEstimates B.short ∧ IsEmpty B.α.dom.nodes ∧ B.D.family.𝔡.IsComplex ∧ B.V.W ⊆ S B.D := fun γ => by
    obtain ⟨D', hD, hR', o, hT, V, h1, h2, h3, h4⟩ := exists_liftedChart_centre_isComplex h213 h0 hmono hlt J γ.2.2
      (fun D => S D) fun D a b c => hS D γ.2.1 a.short b c
    exact ⟨⟨γ.1, D', hD.short, hR', o, _, Neck.isCutoff_stdCutoff, hT, V⟩, centrePt V, h4, h3, γ.2.1, h1, h2⟩
  choose C y hy using hc
  obtain ⟨T, hTc, hT⟩ := exists_countable_subfamily D B
  obtain ⟨T', hTc', hT'⟩ := exists_countable_subfamily D C
  have i1 : Countable T := hTc
  have i2 : Countable T' := hTc'
  obtain ⟨f, hf⟩ := exists_injective_nat T
  obtain ⟨f', hf'⟩ := exists_injective_nat T'
  let e := Equiv.ofInjective f hf
  let e' := Equiv.ofInjective f' hf'
  refine ⟨range f ⊕ range f', inferInstance, Sum.elim (fun n => B (e.symm n).1) fun n => C (e'.symm n).1, ?_, ?_, ?_⟩
  · rintro (n | n)
    · exact hR _
    · exact (hy _).2.1
  · intro γ
    obtain ⟨t, ht, z, hz⟩ := hT γ γ (x γ) (hx γ)
    have key : ∀ s : T, s = ⟨t, ht⟩ → ∃ z : (B s.1).V.Space, Nonempty (StableMap.Iso γ (fam (B s.1).hT (par z))) := by
      rintro _ rfl; exact ⟨z, hz⟩
    exact ⟨Sum.inl (e ⟨t, ht⟩), key _ (e.symm_apply_apply _)⟩
  · intro γ h1 h2
    obtain ⟨t, ht, z, hz⟩ := hT' γ ⟨γ, h1, h2⟩ (y _) (hy ⟨γ, h1, h2⟩).1
    have key : ∀ s : T', s = ⟨t, ht⟩ → ∃ z : (C s.1).V.Space, Nonempty (StableMap.Iso γ (fam (C s.1).hT (par z))) := by
      rintro _ rfl; exact ⟨z, hz⟩
    obtain ⟨z', hz'⟩ := key _ (e'.symm_apply_apply ⟨t, ht⟩)
    exact ⟨Sum.inr (e' ⟨t, ht⟩), z', hz', (hy _).2.2⟩

end GWMemoir.General
