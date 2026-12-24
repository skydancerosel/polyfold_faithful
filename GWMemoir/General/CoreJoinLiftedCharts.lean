import GWMemoir.General.CoreJoinParametrices
import GWMemoir.General.TopologyLiftedCharts
import GWMemoir.General.RegularityFilled

/-!
# Lifted families with the estimates of Chapter 4

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 3.10, 4.7, 4.23 and 4.25.

The sets `U` of the sections of a good uniformizing family and the sets `O` of parameters may be taken small.  If the sections in
`U` are shorter than the radius of `exists_tightRadius`, and `O` is contained in a set `{|a| < r₀, ‖η‖ < b}`, then the filled section
has the properties of Propositions 4.7, 4.23 and 4.25 at all smooth points of `O`.

* `GoodData.UniformizingDomain.exists_subset_of_fixed`: smaller sets `O` which contain a given invariant parameter.
* `exists_goodData_isTightShort`, `exists_goodData_near_isTightShort`: good data with short sections.
* **`GoodData.UniformizingDomain.exists_crSectionEstimates`**: smaller sets `O` with the estimates.
* **`exists_liftedChart_crSectionEstimates`**: every stable map belongs to a lifted family with the estimates, if the filled operators
  on the necks have parametrices.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {J : AlmostComplexStructure E Q}

/-! ## 1. Short sections -/

/-- Radii `ρ' < ρ` such that the vectors shorter than `ρ` satisfy the conditions `IsTightVec`. -/
theorem exists_tightRadius_lt [CompactSpace Q] (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (g : RiemMetric E Q) :
    ∃ (ρ' : ExpRadius L g) (ε : ℝ), ρ'.ε < ε ∧
      ∀ (q : Q) (w : E), metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε → IsTightVec J L g q w := by
  obtain ⟨ρ, h1⟩ := exists_tightRadius J L g
  obtain ⟨ε₀, hε₀, h2⟩ := exists_expRadius L g
  obtain ⟨ρ', h3⟩ := h2 (min (ρ.ε / 2) ε₀) (lt_min (half_pos ρ.pos) hε₀) (min_le_right _ _)
  exact ⟨ρ', ρ.ε, h3.le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self ρ.pos)), h1⟩

namespace GoodData

/-- After `U` is replaced by a smaller neighbourhood the sections in `U` are short. -/
theorem exists_isTightShort (D : GoodData α) [CompactSpace Q] (J : AlmostComplexStructure E Q) :
    ∃ D' : GoodData α, D'.IsTightShort J ∧ D'.IsWithinExpRadius := by
  obtain ⟨ρ, ε, hρ, ht⟩ := exists_tightRadius_lt J D.L D.g
  have hsub : Tendsto (fun v : D.centre.sections 0 => v.1) (𝓝 0) (𝓝 (0 : _)) :=
    (continuous_subtype_val (p := fun x => x ∈ D.A.sectionSpace δ D.centre.pos.le
      D.centre.mono)).tendsto (0 : D.centre.sections 0)
  have e1 := hsub.eventually (HolAtlas.eventually_vecAt_mem (A := D.A) (h0 := D.centre.pos.le)
    (hmono := D.centre.mono) α.continuous
    (isOpen_lt (continuous_metricNorm D.g) (continuous_const (y := ρ.ε))) fun z => by
      rw [mem_setOf_eq, metricNorm_zero]; exact ρ.pos)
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
    ⟨ρ, fun v hv z => key v (fun g => mem_iInter.1 hv.2 g) z⟩⟩
  have h4 : D.centre.act (g' * g) 0 v ∈ V := mem_iInter.1 hv.2 (g' * g)
  have h5 : D.centre.act (g' * g) 0 v = D.centre.act g' 0 (D.centre.act g 0 v) :=
    D.centre.push_trans D.centre D.centre g.φ g.comm g'.φ g'.comm v
  rwa [h5] at h4

end GoodData

/-- **Good data with short sections exist** for every stable map with a smooth map into a closed manifold. -/
theorem exists_goodData_isTightShort [CompactSpace Q] (h27 : Prop_2_7 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (α : StableMap om m 3 (δ 0)) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) (J : AlmostComplexStructure E Q) :
    ∃ D : GoodData α, D.IsTightShort J ∧ D.IsWithinExpRadius :=
  let ⟨D⟩ := exists_goodData h27 h213 α hu h0 hmono hlt
  D.exists_isTightShort J

/-- **Theorem 3.8 with short sections**: good data at a nearby smooth map `v` with an invariant section `η ∈ U`,
`u = exp_v(η)`. -/
theorem exists_goodData_near_isTightShort [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential)
    (J : AlmostComplexStructure E Q) (α : StableMap om m 3 (δ 0)) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) {A : Set α.dom.S} (hA : IsStabilization α A) :
    ∃ (v : C(α.dom.S, Q)) (h : IsStableMapOn α v) (D : GoodData (replaceMap α v h))
      (t : D.centre.sections 0), D.IsTightShort J ∧ D.IsWithinExpRadius ∧ t ∈ D.U ∧
      expMap D.L v (D.centre.sec t) = α.u ∧
      (∀ g : StableMap.Iso (replaceMap α v h) (replaceMap α v h), D.centre.act g 0 t = t) ∧
      (∀ z ∈ D.stabSet, (D.centre.sec t z : E) ∈ D.T.tangent (v z) (v z)) ∧
      ∀ F : α.dom.Iso α.dom, (∀ p, v (F.φ p) = v p) ↔ ∀ p, α.u (F.φ p) = α.u p := by
  choose R ε hR hT using fun (L : LocalAddition E Q) (g : RiemMetric E Q) => exists_tightRadius_lt J L g
  obtain ⟨v, h, D, t, -, h2, h3⟩ := exists_goodData_near_short h213 R α h0 hmono hlt hA
  exact ⟨v, h, D, t, ⟨_, _, hR _ _, hT _ _, h2⟩, ⟨_, h2⟩, h3⟩

/-! ## 2. Small sets of parameters -/

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom}

/-- **The set `O` may be taken small** and such that it contains a given parameter which is fixed by the automorphisms. -/
theorem UniformizingDomain.exists_subset_of_fixed (V : D.UniformizingDomain o hβ hT) {U₀ : Set (D.ParSp 0)} (h₀ : IsOpen U₀)
    (h0 : (0 : D.ParSp 0) ∈ U₀) {q : D.ParSp 0} (hqV : q ∈ V.W) (hq : q ∈ U₀)
    (hfix : ∀ g : StableMap.Iso α α, D.act g q = q) :
    ∃ V' : D.UniformizingDomain o hβ hT, V'.W ⊆ V.W ∩ U₀ ∧ q ∈ V'.W := by
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  refine ⟨⟨V.W ∩ ⋂ g : StableMap.Iso α α, D.act g ⁻¹' U₀,
    V.isOpen.inter (isOpen_iInter_of_finite fun g => h₀.preimage (D.continuous_act g)),
    ⟨V.zero_mem, mem_iInter.2 fun g => ?_⟩, fun g p hp hpW => ⟨V.invariant g p hp hpW.1,
      mem_iInter.2 fun g' => ?_⟩, fun q q' hq hq' => V.canonical q q' hq.1 hq'.1⟩, fun p hp => ⟨hp.1, ?_⟩,
      ⟨hqV, mem_iInter.2 fun g => by rw [mem_preimage, hfix g]; exact hq⟩⟩
  · change D.act g 0 ∈ U₀
    have e : D.act g 0 = 0 := congrArg Subtype.val (smul_zeroPar (o := o) (hβ := hβ) g)
    rw [e]; exact h0
  · change D.act g' (D.act g p) ∈ U₀
    rw [← D.act_mul]; exact mem_iInter.1 hpW.2 (g' * g)
  · have := mem_iInter.1 hp.2 1
    change D.act 1 p ∈ U₀ at this
    rwa [D.act_one] at this

/-- **Smaller sets of parameters with the estimates**: every parameter `q ∈ O` with `a = 0` which is fixed by the automorphisms lies in a
set `O' ⊆ O` of parameters at whose smooth points the statements of Propositions 4.7, 4.23 and 4.25 hold. -/
theorem UniformizingDomain.exists_crSectionEstimates (V : D.UniformizingDomain o hβ hT) (hS : D.IsTightShort J)
    (hR : D.IsWithinExpRadius) (hN : (fillTight hβ hS).HasNeckParametrices) {q : D.ParSp 0} (hqV : q ∈ V.W)
    (hq : (D.finPart 0 q).1 = 0) (hfix : ∀ g : StableMap.Iso α α, D.act g q = q) :
    ∃ V' : D.UniformizingDomain o hβ hT, V'.W ⊆ V.W ∧ q ∈ V'.W ∧ V'.CRSectionEstimates hS.short := by
  obtain ⟨r₀, hr₀, h1⟩ := exists_filledEstimates hβ hS hN (o := o) (‖D.secPart 0 q‖ + 1)
  let U₀ : Set (D.ParSp 0) := {p | ‖(D.finPart 0 p).1‖ < r₀ ∧ ‖D.secPart 0 p‖ < ‖D.secPart 0 q‖ + 1}
  have h₀ : IsOpen U₀ := (isOpen_lt (continuous_fst.comp (D.finPart 0).continuous).norm continuous_const).inter
    (isOpen_lt (D.secPart 0).continuous.norm continuous_const)
  have h0 : (0 : D.ParSp 0) ∈ U₀ := by
    refine ⟨?_, ?_⟩
    · rw [map_zero]; exact norm_zero.trans_lt hr₀
    · rw [map_zero, norm_zero]; positivity
  obtain ⟨V', h2, h3⟩ := V.exists_subset_of_fixed h₀ h0 hqV ⟨by rw [hq, norm_zero]; exact hr₀, lt_add_one _⟩ hfix
  refine ⟨V', h2.trans inter_subset_left, h3, V'.crSectionEstimates_of_nhds (hU := hS.short) h₀ (prop_4_7_fill hS.short hT hR h₀) (fun e he hep heU => ?_)
    (h2.trans inter_subset_right)⟩
  have heo : e ∈ D.fillOpen J o hβ := p1bg_mem_O_U (D.fillBase J o hβ) hep
  obtain ⟨N, k1, k2, k3, hf, k4⟩ := h1 e heo (fillOpen_subset o hβ heo) heU.1 heU.2
  exact ⟨N, k1, k2, k3, hf, k4 e he k2⟩

end GoodData

/-! ## 3. Every stable map -/

/-- **Proposition 3.10 for the lifted families with the estimates of Chapter 4**: every stable map is isomorphic to a member of a
lifted family for which the statements of Propositions 4.7, 4.23 and 4.25 hold at all smooth points of `O`, if the filled operators
on the necks have parametrices for all good data with short sections. -/
theorem exists_liftedChart_crSectionEstimates [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (J : AlmostComplexStructure E Q)
    (hN : ∀ (α : StableMap om m 3 (δ 0)) (D : GoodData α) (hS : D.IsTightShort J),
      (GoodData.fillTight Neck.isCutoff_stdCutoff hS).HasNeckParametrices)
    (γ : StableMap om m 3 (δ 0)) : ∃ (B : LiftedChart om m δ J) (x : B.V.Space), B.V.CRSectionEstimates B.short ∧
      Nonempty (StableMap.Iso γ (GoodData.fam B.hT (GoodData.UniformizingDomain.par x))) := by
  have hT := SmallDiskStructure.torusConstituents γ.dom
  obtain ⟨A, hA⟩ := exists_isStabilization le_rfl γ
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  by_cases hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u
  · obtain ⟨D, hD, hR⟩ := exists_goodData_isTightShort (prop_2_7 Unit) h213 γ hs h0 hmono hlt J
    obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := Neck.isCutoff_stdCutoff) (hT := hT)
    obtain ⟨V', -, -, hE⟩ := V.exists_crSectionEstimates hD hR (hN _ D hD) V.zero_mem (by rw [map_zero]; rfl)
      fun g => congrArg Subtype.val (GoodData.smul_zeroPar (o := o) (hβ := Neck.isCutoff_stdCutoff) g)
    exact ⟨⟨γ, D, hD.short, hR, o, _, Neck.isCutoff_stdCutoff, hT, V'⟩, GoodData.centrePt V', hE, ⟨GoodData.isoZero hT⟩⟩
  · obtain ⟨v, h, D, t, hD, hR, htU, he, hinv, htan, haut⟩ := exists_goodData_near_isTightShort h213 J γ h0 hmono hlt hA
    obtain ⟨w, rfl⟩ := D.exists_sec_eq htan
    have he' : expMap D.L v (D.sec w) = γ.u := he
    have hinv' : ∀ g : StableMap.Iso (replaceMap γ v h) (replaceMap γ v h),
        pushSec g.φ (D.sec w) = D.sec w := fun g =>
      (D.centre.push_eq_iff D.centre g.φ g.comm _ _).1 (hinv g)
    obtain ⟨V, hV⟩ := D.exists_uniformizingDomain_sectionPar o Neck.isCutoff_stdCutoff hT htU hinv'
      (fun F hF => (haut F).2 fun p => by
        have h1 := hF p
        change expMap D.L v (D.sec w) (F.φ p) = expMap D.L v (D.sec w) p at h1
        rwa [he'] at h1)
      (by change ¬ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap D.L v (D.sec w)); rwa [he'])
    obtain ⟨V', -, hV', hE⟩ := V.exists_crSectionEstimates hD hR (hN _ D hD) hV rfl
      fun g => congrArg Subtype.val (GoodData.smul_sectionPar htU g (hinv' g))
    have e1 : ∀ p, expMap D.L (replaceMap γ v h).u (D.sec w) p = γ.u p := fun p => congrFun he' p
    have e2 : γ.dom = (replaceMap γ v h).dom := rfl
    have F := GoodData.sectionStableIso (D := D) (w := w) o Neck.isCutoff_stdCutoff hT htU γ e2 e1
    exact ⟨⟨replaceMap γ v h, D, hD.short, hR, o, _, Neck.isCutoff_stdCutoff, hT, V'⟩,
      ULift.up ⟨_, (D.sectionPar o Neck.isCutoff_stdCutoff w htU).2, hV'⟩, hE, ⟨F⟩⟩

end GWMemoir.General
