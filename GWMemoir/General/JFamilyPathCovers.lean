import GWMemoir.General.JFamilyPathFredholm
import GWMemoir.General.JFamilyGluingType

/-!
# Coverings for a path of almost complex structures with estimates for all `t`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017),
Definition 3.6, Proposition 3.10, Propositions 4.7, 4.23 and 4.25, Theorem 1.12 with the paragraph after Remark 1.13, Appendix 5.11.

Let `J_t` be the path of `CayleyPath`.  Every stable map lies in a good uniformizing family whose sections are so short that the
estimates of Chapter 4 hold for all `J_t` on one set of parameters, and countably many such families cover the space of stable maps.  The
orientation of the Cauchy–Riemann sections is compared along the path in families which are centred at maps on surfaces without nodes,
and whose parameters lie in the open sets of `exists_constraintFamily` for `J_0` and for `J_1`.  The covering is chosen such that
every smooth map on a surface without nodes lies in such a family.

## Main definitions and results

* `PathChart.HasPathEstimates`: the estimates of Chapter 4 for all `J_t` and for the filled section of the path;
* **`exists_pathChart_pathEstimates`**: every stable map lies in a family with these estimates;
* **`exists_countable_pathCharts_pathEstimates`**: the countable covering, with given neighbourhoods `S(D)` of the centres without nodes;
* `CoversOrientedPart`: every smooth map on a surface without nodes lies in one family for both `J_0` and `J_1`;
  `CoversOrientedPart.zero`, `CoversOrientedPart.one`: the property `CoversSmoothPart` for `J_0` and for `J_1`;
* **`exists_countable_pathCharts_coversOrientedPart`**: the covering with this property;
* **`exists_mor_of_coversOrientedPart`**: in the model for `J_0` every smooth object without nodes is the target of a morphism
  whose source lies in a chart without nodes with its parameter in both open sets.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric TopologicalSpace
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

open GoodData GoodData.UniformizingDomain LiftedChart

/-! ## 1. Families with the estimates for all `t` -/

/-- **The estimates of Chapter 4 for the path**: Propositions 4.7, 4.23 and 4.25 for all `J_t`, and Propositions 4.23 and 4.25 for the
filled section of the path. -/
structure PathChart.HasPathEstimates {P : CayleyPath om} (B : PathChart m δ P) : Prop where
  estimates : ∀ t, B.V.CRSectionEstimates (B.short t)
  family : B.FamilyEstimates

/-- Sections shorter than the radius of `exists_tightRadius_path` are short for all `J_t`. -/
private lemma isPathTight_of_lt {α : StableMap om m 3 (δ 0)} {D : GoodData α} {P : CayleyPath om} {ρ : ExpRadius D.L D.g} {ε : ℝ}
    (hρ : ρ.ε < ε) (h1 : ∀ t, ∀ (q : Q) (w : E), metricNorm D.g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε → IsTightVec (P.J t) D.L D.g q w)
    (h : ∀ v ∈ D.U, ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε) : D.IsPathTight P ∧ D.IsWithinExpRadius :=
  ⟨⟨_, _, hρ, h1, h⟩, ⟨ρ, h⟩⟩

/-- **A smaller set of parameters** `O' ∋ q` with the estimates for the path. -/
private lemma exists_subset_hasPathEstimates {α : StableMap om m 3 (δ 0)} {D : GoodData α} {P : CayleyPath om} {o : NodeOrder α.dom}
    {β : ℝ → ℝ} {hβ : Neck.IsCutoff β} {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT)
    (hS : D.IsPathTight P) (hR : D.IsWithinExpRadius) {q : D.ParSp 0} (hqV : q ∈ V.W) (hq : (D.finPart 0 q).1 = 0)
    (hfix : ∀ g : StableMap.Iso α α, D.act g q = q) :
    ∃ V' : D.UniformizingDomain o hβ hT, V'.W ⊆ V.W ∧ q ∈ V'.W ∧
      (⟨α, D, fun t => (hS.tight t).short, hR, o, β, hβ, hT, V'⟩ : PathChart m δ P).HasPathEstimates := by
  obtain ⟨V', h1, h2, h3, h4⟩ := V.exists_subset_estimates_path hS hR hqV hq hfix
  refine ⟨V', h1, h2, h3, PathChart.familyEstimates _ fun t e₀ he₀ hV => ?_⟩
  obtain ⟨N, k1, k2, -, hf, k4⟩ := h4 t e₀ he₀ hV
  exact ⟨N, k1, k2, hf, k4⟩

/-- **Every stable map is isomorphic to a member of a family for the path** with the estimates of Chapter 4 for all `J_t`. -/
theorem exists_pathChart_pathEstimates [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (P : CayleyPath om)
    (γ : StableMap om m 3 (δ 0)) : ∃ (B : PathChart m δ P) (x : B.V.Space), B.HasPathEstimates ∧
      Nonempty (StableMap.Iso γ (fam B.hT (par x))) := by
  have hT := SmallDiskStructure.torusConstituents γ.dom
  obtain ⟨A, hA⟩ := exists_isStabilization le_rfl γ
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  by_cases hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u
  · obtain ⟨D₀⟩ := exists_goodData (prop_2_7 Unit) h213 γ hs h0 hmono hlt
    obtain ⟨U', ho, hz, hU, hi, hD, hR⟩ := exists_isPathTight P D₀
    generalize D₀.restrict U' ho hz hU hi = D at hD hR
    obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := Neck.isCutoff_stdCutoff) (hT := hT)
    obtain ⟨V', -, -, hE⟩ := exists_subset_hasPathEstimates V hD hR V.zero_mem (by rw [map_zero]; rfl)
      fun g => congrArg Subtype.val (GoodData.smul_zeroPar (o := o) (hβ := Neck.isCutoff_stdCutoff) g)
    exact ⟨⟨γ, D, fun t => (hD.tight t).short, hR, o, _, Neck.isCutoff_stdCutoff, hT, V'⟩, centrePt V', hE, ⟨GoodData.isoZero hT⟩⟩
  · choose R ε hR h1 using fun (L : LocalAddition E Q) (g : RiemMetric E Q) => P.exists_tightRadius_path L g
    obtain ⟨v, h, D, t, -, h2, htU, he, hinv, htan, haut⟩ := exists_goodData_near_short h213 R γ h0 hmono hlt hA
    obtain ⟨hD, hRa⟩ := isPathTight_of_lt (P := P) (hR _ _) (h1 _ _) h2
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
    obtain ⟨V', -, hV', hE⟩ := exists_subset_hasPathEstimates V hD hRa hV rfl
      fun g => congrArg Subtype.val (GoodData.smul_sectionPar htU g (hinv' g))
    have e1 : ∀ p, expMap D.L (replaceMap γ v h).u (D.sec w) p = γ.u p := fun p => congrFun he' p
    have e2 : γ.dom = (replaceMap γ v h).dom := rfl
    have F := GoodData.sectionStableIso (D := D) (w := w) o Neck.isCutoff_stdCutoff hT htU γ e2 e1
    exact ⟨⟨replaceMap γ v h, D, fun t => (hD.tight t).short, hRa, o, _, Neck.isCutoff_stdCutoff, hT, V'⟩,
      ULift.up ⟨_, (D.sectionPar o Neck.isCutoff_stdCutoff w htU).2, hV'⟩, hE, ⟨F⟩⟩

/-- **Families for the path centred at a given stable map** `γ` with a smooth map: with the estimates of Chapter 4 for all `J_t`, with a
complex deformation, and with the set `O` in a given neighbourhood `S` of the centre. -/
theorem exists_pathChart_centre_pathEstimates [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (P : CayleyPath om)
    {γ : StableMap om m 3 (δ 0)} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u) (S : ∀ D : GoodData γ, Set (D.ParSp 0))
    (hS : ∀ D : GoodData γ, D.IsPathTight P → D.family.𝔡.IsComplex → IsOpen (S D) ∧ 0 ∈ S D) :
    ∃ (D : GoodData γ) (hD : D.IsPathTight P) (hR : D.IsWithinExpRadius) (o : NodeOrder γ.dom)
      (hT : SmallDiskStructure.TorusConstituents γ.dom) (V : D.UniformizingDomain o Neck.isCutoff_stdCutoff hT),
      D.family.𝔡.IsComplex ∧ V.W ⊆ S D ∧
        (⟨γ, D, fun t => (hD.tight t).short, hR, o, _, Neck.isCutoff_stdCutoff, hT, V⟩ : PathChart m δ P).HasPathEstimates ∧
        Nonempty (StableMap.Iso γ (fam hT (par (centrePt V)))) := by
  have hT := SmallDiskStructure.torusConstituents γ.dom
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  obtain ⟨A, hA⟩ := exists_isStabilization le_rfl γ
  obtain ⟨G₀, -⟩ := exists_goodDiscs_of_stab (prop_2_7 Unit) h213 γ hA
  obtain ⟨G, hG⟩ := G₀.exists_isComplex h213
  obtain ⟨D₀, rfl⟩ := G.exists_goodData hs h0 hmono hlt
  obtain ⟨U', ho, hz, hU, hi, hD, hR⟩ := exists_isPathTight P D₀
  have hcx : (D₀.restrict U' ho hz hU hi).family.𝔡.IsComplex := hG
  generalize D₀.restrict U' ho hz hU hi = D at hD hR hcx
  obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := Neck.isCutoff_stdCutoff) (hT := hT)
  have hfix : ∀ g : StableMap.Iso γ γ, D.act g 0 = 0 := fun g =>
    congrArg Subtype.val (GoodData.smul_zeroPar (o := o) (hβ := Neck.isCutoff_stdCutoff) g)
  obtain ⟨V₁, h1, h2⟩ := V.exists_subset_of_fixed (hS D hD hcx).1 (hS D hD hcx).2 V.zero_mem (hS D hD hcx).2 hfix
  obtain ⟨V₂, h3, -, h4⟩ := exists_subset_hasPathEstimates V₁ hD hR h2 (by rw [map_zero]; rfl) hfix
  exact ⟨D, hD, hR, o, hT, V₂, hcx, h3.trans (h1.trans inter_subset_right), h4, ⟨GoodData.isoZero hT⟩⟩

/-! ## 2. Countable coverings -/

/-- **A countable covering by families for the path, with the estimates for all `t`.**  Let `S(D)` be a neighbourhood of the centre in the
parameters of the good data `D`, for all good data at maps on surfaces without nodes with short sections and a complex
deformation.  Countably many families for the path, with the estimates of Chapter 4 for all `J_t` and for the filled section of
the path, contain all stable maps, and every stable map with a smooth map on a surface without nodes is isomorphic to a member of a
family centred at such a map, with a complex deformation and with `O ⊆ S(D)`. -/
theorem exists_countable_pathCharts_pathEstimates [CompactSpace Q] {CS : CSPred (goodUniformizers om m δ)}
    (D : PolyfoldData (goodUniformizers om m δ) CS)
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (P : CayleyPath om) (S : ∀ {α : StableMap om m 3 (δ 0)} (D : GoodData α), Set (D.ParSp 0))
    (hS : ∀ {α : StableMap om m 3 (δ 0)} (D : GoodData α), IsEmpty α.dom.nodes → D.IsPathTight P →
      D.family.𝔡.IsComplex → IsOpen (S D) ∧ 0 ∈ S D) :
    ∃ (κ : Type) (_ : Countable κ) (B : κ → PathChart m δ P), (∀ i, (B i).HasPathEstimates) ∧
      (∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space),
        Nonempty (StableMap.Iso γ (fam (B i).hT (par x)))) ∧
      ∀ γ : StableMap om m 3 (δ 0), IsEmpty γ.dom.nodes → ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u →
        ∃ (i : κ) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x))) ∧
          IsEmpty (B i).α.dom.nodes ∧ (B i).D.family.𝔡.IsComplex ∧ (B i).V.W ⊆ S (B i).D := by
  choose B x hR hx using exists_pathChart_pathEstimates (om := om) (m := m) h213 h0 hmono hlt P
  let ι : Type 1 := {γ : StableMap om m 3 (δ 0) // IsEmpty γ.dom.nodes ∧ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u}
  have hc : ∀ γ : ι, ∃ (B : PathChart m δ P) (x : B.V.Space), Nonempty (StableMap.Iso γ.1 (fam B.hT (par x))) ∧
      B.HasPathEstimates ∧ IsEmpty B.α.dom.nodes ∧ B.D.family.𝔡.IsComplex ∧ B.V.W ⊆ S B.D := fun γ => by
    obtain ⟨D', hD, hR, o, hT, V, h1, h2, h3, h4⟩ := exists_pathChart_centre_pathEstimates h213 h0 hmono hlt P γ.2.2
      (fun D => S D) fun D a b => hS D γ.2.1 a b
    exact ⟨⟨γ.1, D', fun t => (hD.tight t).short, hR, o, _, Neck.isCutoff_stdCutoff, hT, V⟩, centrePt V, h4, h3, γ.2.1, h1, h2⟩
  choose C y hy using hc
  obtain ⟨T, hTc, hT⟩ := exists_countable_subfamily D fun i => (B i).at 0
  obtain ⟨T', hTc', hT'⟩ := exists_countable_subfamily D fun i => (C i).at 0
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

/-! ## 3. One family for both ends -/

variable {P : CayleyPath om}

/-- **A covering which is adapted to the maps on surfaces without nodes for `J_0` and `J_1` at once**: every stable map with a smooth
map on a surface without nodes is isomorphic to a member of a family `B_i` centred at a map on a surface without nodes, with a complex
deformation and with its parameters in the open sets of `exists_constraintFamily` for `J_0` and for `J_1`. -/
def CoversOrientedPart (hJ₀ : IsTame om (P.J 0)) (hJ₁ : IsTame om (P.J 1)) {κ : Type} (B : κ → PathChart m δ P) : Prop :=
  ∀ γ : StableMap om m 3 (δ 0), IsEmpty γ.dom.nodes → ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u →
    ∃ (i : κ) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x))) ∧
      IsEmpty (B i).α.dom.nodes ∧ (B i).D.family.𝔡.IsComplex ∧ (B i).V.W ⊆ (B i).D.orientedSet hJ₀ ∩ (B i).D.orientedSet hJ₁

section Oriented

variable {hJ₀ : IsTame om (P.J 0)} {hJ₁ : IsTame om (P.J 1)} {κ : Type} {B : κ → PathChart m δ P}

/-- The property `CoversSmoothPart` for `J_0`. -/
theorem CoversOrientedPart.zero (h : CoversOrientedPart hJ₀ hJ₁ B) : CoversSmoothPart hJ₀ (pathCharts B 0) := fun C x hx hx' => by
  obtain ⟨i, y, a, b, c, d⟩ := h _ (GoodData.isEmpty_nodes_fam (hT := C.hT) (par x) hx') (C.V.contMDiff_fam hx hx')
  exact ⟨i, y, a, b, c, d.trans inter_subset_left⟩

/-- The property `CoversSmoothPart` for `J_1`. -/
theorem CoversOrientedPart.one (h : CoversOrientedPart hJ₀ hJ₁ B) : CoversSmoothPart hJ₁ (pathCharts B 1) := fun C x hx hx' => by
  obtain ⟨i, y, a, b, c, d⟩ := h _ (GoodData.isEmpty_nodes_fam (hT := C.hT) (par x) hx') (C.V.contMDiff_fam hx hx')
  exact ⟨i, y, a, b, c, d.trans inter_subset_right⟩

end Oriented

/-- **Countable coverings for the path**, with the estimates of Chapter 4 for all `t`, in which every smooth map on a surface without
nodes lies in one family for both `J_0` and `J_1`. -/
theorem exists_countable_pathCharts_coversOrientedPart [CompactSpace Q] {CS : CSPred (goodUniformizers om m δ)}
    (D : PolyfoldData (goodUniformizers om m δ) CS)
    (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (P : CayleyPath om) (hJ₀ : IsTame om (P.J 0)) (hJ₁ : IsTame om (P.J 1)) :
    ∃ (κ : Type) (_ : Countable κ) (B : κ → PathChart m δ P), (∀ i, (B i).HasPathEstimates) ∧
      (∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space),
        Nonempty (StableMap.Iso γ (fam (B i).hT (par x)))) ∧ CoversOrientedPart hJ₀ hJ₁ B :=
  exists_countable_pathCharts_pathEstimates D h213 h0 hmono hlt P (fun D => D.orientedSet hJ₀ ∩ D.orientedSet hJ₁) fun D _ _ _ =>
    ⟨(D.isOpen_orientedSet hJ₀).inter (D.isOpen_orientedSet hJ₁), D.zero_mem_orientedSet hJ₀, D.zero_mem_orientedSet hJ₁⟩

/-! ## 4. The model for `J_0` -/

variable (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (B : κ → PathChart m δ P)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space),
    Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))
  (hs : ∀ t, LiftedTransitionsSmooth TD (pathCharts B t))

/-- **Every smooth object without nodes is the target of a morphism from a family for both ends**: the source `z` lies in a chart
centred at a map on a surface without nodes, with a complex deformation, and its parameter lies in the open sets for `J_0` and `J_1`. -/
theorem exists_mor_of_coversOrientedPart {hJ₀ : IsTame om (P.J 0)} {hJ₁ : IsTame om (P.J 1)} (hA : CoversOrientedPart hJ₀ hJ₁ B)
    {x : (pathModel h0 h1 g c hm B hcov hs 0).Obj} (hx : x ∈ typeSmoothPart h0 h1 g c hm (pathCharts B 0) hcov (hs 0))
    (hxs : x ∈ (pathModel h0 h1 g c hm B hcov hs 0).X.PObj.smoothSet) :
    ∃ (i : TypeIndex h0 h1 g c hm (pathCharts B 0)) (_ : IsEmpty (B i.1).α.dom.nodes) (_ : (B i.1).D.family.𝔡.IsComplex)
      (z : (pathModel h0 h1 g c hm B hcov hs 0).Obj) (σ : (pathModel h0 h1 g c hm B hcov hs 0).Mor),
      (pathModel h0 h1 g c hm B hcov hs 0).X.src σ = z ∧ (pathModel h0 h1 g c hm B hcov hs 0).X.tgt σ = x ∧
      z ∈ (typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i).φ.source ∧
      (typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i).φ z ∈ (B i.1).D.orientedSet hJ₀ ∧
      (typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i).φ z ∈ (B i.1).D.orientedSet hJ₁ := by
  obtain ⟨⟨j⟩, q⟩ := x
  have hq : (show (B j.1).V.Space from q) ∈ (B j.1).V.polyfold.smoothSet := (MPolyfold.mem_smoothSet_sigma_iff
    (fun i => ((typeCover h0 h1 g c hm (pathCharts B 0) hcov (hs 0)).Ψ i).1.base.P) q).1 hxs
  obtain ⟨i, y, ⟨f⟩, h2, h3, h4⟩ := hA (fam (B j.1).hT (par (show (B j.1).V.Space from q)))
    (GoodData.isEmpty_nodes_fam (hT := (B j.1).hT) (par (show (B j.1).V.Space from q)) hx) ((B j.1).V.contMDiff_fam hq hx)
  have hi : ∀ p : (B i).V.Space, HasInvariants h0 h1 g c (fam (B i).hT (par p)) := fun p =>
    (hasInvariants_of_family (B i).hT (par p)).2 ((hasInvariants_of_iso_family (B i).hT (par y) f).1 (j.2 q))
  let i' : TypeIndex h0 h1 g c hm (pathCharts B 0) := ⟨i, hi⟩
  obtain ⟨σ, h5, h6⟩ := exists_mor_typeModel h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i' j y q f.symm
  have e := typeModelChart_apply h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i' y
  have hy : y.down.1 ∈ (B i).D.orientedSet hJ₀ ∩ (B i).D.orientedSet hJ₁ := h4 (y.down.2.2)
  exact ⟨i', h2, h3, _, σ, h5, h6, mem_source_typeModelChart h0 h1 g c hm (pathCharts B 0) hcov (hs 0) i' y,
    (congrArg (· ∈ (B i).D.orientedSet hJ₀) e).mpr hy.1, (congrArg (· ∈ (B i).D.orientedSet hJ₁) e).mpr hy.2⟩

end GWMemoir.General
