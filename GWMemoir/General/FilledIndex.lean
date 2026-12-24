import GWMemoir.General.FilledIndexDensity
import GWMemoir.General.FilledIndexTransport
import GWMemoir.General.Theorem112Section

/-!
# The index of the Cauchy–Riemann section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11, Theorem 4.6, §4.4.

On the maps of arithmetic genus `g` and class `A` with `m` marked points the section `∂̄_J` has the index
`2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` at every smooth point.

The index of `∂̄_J` at a smooth point `e` of a good uniformizing family is the index of the linearization `D f̂(e)` of the
filled section: the filled section is the section on the splicing core plus the map `η ↦ (1 - π_a) η` read in the
complement of the core, and the latter is an isomorphism of the complements, of index `0`.

1. At the centre of a family the index is the number above (`GoodData.fredholmIndex_fill_eq`).
2. The index of `D f̂(e')` is the same for the smooth points `e'` near `e` (Proposition 4.23 (1)).
3. Among these there are points `e'` whose map is smooth on `S`, also at the nodal points.  There is a good uniformizing
   family centred at such a map, and the transitions identify the indices of the two families at `e'` and at the centre.

The parameter set `O` of a family need not be connected; no path from `e` to the centre is used.

* `fillerIndex_unique`: the index at a point is well-defined;
* `exists_nhds_fredholmIndex`: it is locally constant;
* **`fillerIndex_of_hasInvariants`**: Theorem 4.6, the index at every smooth point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

namespace GoodData.UniformizingDomain

variable {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} {V : D.UniformizingDomain o hβ hT} {hU : D.IsShort J}

variable (V) in
/-- The parameter set `O` has sc-smooth bump functions. -/
theorem admitsBumpFunctions_polyfold : V.polyfold.AdmitsBumpFunctions :=
  p1on_bump_of_good (p1_chartGood_retract V.isScRetract univ_prod_univ
    (quadDominated_parDom _ (QuadDominated.prod (quadDominated_of_finiteDimensional _)
      (quadDominated_ofSubspace (quadDominated_holBlocks D.A D.centre.pos.le D.centre.mono) D.constr_dense))) _)

variable (hE : V.CRSectionEstimates hU)

include hE in
/-- **The index at a smooth point is well-defined.** -/
theorem fillerIndex_unique {x : V.Space} (hx : x ∈ V.polyfold.smoothSet) {i j : ℤ}
    (hi : Index46FFillerIndex (V.bundleData J).B (fun q => (V.bundleData J).lift q (V.crVal hU q)) x i)
    (hj : Index46FFillerIndex (V.bundleData J).B (fun q => (V.bundleData J).lift q (V.crVal hU q)) x j) : i = j := by
  have hf := (isScFredholmSection_of_chartProps (prop_4_7_section hE) fun y hy => chartProps hE hy).1
  have hsec : (V.bundleData J).B.HasScPlusSectionsThrough :=
    MPolyfold.AdmitsBumpFunctions.hasScPlusSectionsThrough V.admitsBumpFunctions_polyfold
  exact (index46F_isIndexAt_iff hf hsec hx hj i).1 ((index46F_isIndexAt_iff hf hsec hx hi i).2 rfl)

include hE in
/-- **Proposition 4.23 (1)**: near a smooth point `e` the linearizations `D f̂(e')` at the smooth points are Fredholm, all
of the same index. -/
theorem exists_nhds_fredholmIndex {e : D.ParSp 0} (he : e ∈ D.ParSp.smooth) (heV : e ∈ V.dom) :
    ∃ N : Set (D.ParSp 0), IsOpen N ∧ e ∈ N ∧ ∃ i : ℤ, ∀ (e' : D.ParSp 0) (he' : e' ∈ D.ParSp.smooth), e' ∈ N →
      (scDeriv D.fillDom (fill hβ hU) (ncMap_lift he' 1)).IsFredholm ∧
        fredholmIndex (scDeriv D.fillDom (fill hβ hU) (ncMap_lift he' 1)) = i := by
  obtain ⟨N, hN, heN, hNs, hf, hest⟩ := hE.estimates e he heV
  have hmem : ∀ (e' : D.ParSp 0) (he' : e' ∈ D.ParSp.smooth), e' ∈ N → ncMap_lift he' 1 ∈ D.ParSp.lvlSet N 1 :=
    fun e' he' h => by rw [ScBanach.mem_lvlSet, ncMap_toBase_lift]; exact h
  have hsm : ∀ (e' : D.ParSp 0) (he' : e' ∈ D.ParSp.smooth), ncMap_lift he' 1 ∈ D.ParSp.smoothLvl 1 := fun e' he' => by
    change D.ParSp.toBase 1 _ ∈ D.ParSp.smooth
    rw [ncMap_toBase_lift]; exact he'
  have hd : ∀ (e' : D.ParSp 0) (he' : e' ∈ D.ParSp.smooth) (h : e' ∈ N),
      derivOpAt hf (hmem e' he' h) (hsm e' he') 0 = scDeriv D.fillDom (fill hβ hU) (ncMap_lift he' 1) := fun e' he' h =>
    (derivOpAt_zero hf _ _).trans (p1hm_scDeriv (relOpen_of_isOpen hN)
      ((hNs.trans inter_subset_left).trans (fillOpen_subset o hβ)) (isScSmooth_fill hβ hU) hf (hmem e' he' h))
  refine ⟨N, hN, heN, scIndex (derivOpAt hf (hmem e he heN) (hsm e he)), fun e' he' h => ⟨?_, ?_⟩⟩
  · rw [← hd e' he' h]
    exact (isScFredholm_iff.1 (hest.isScFredholm _ _ _)).1
  · rw [← hd e' he' h, ← scIndex_eq_fredholmIndex]
    exact hest.scIndex_eq _ _ _ _ _ _

end GoodData.UniformizingDomain

section Transport

variable {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  (hs : ∀ A : Bool → LiftedChart om m δ J, LiftedTransitionsSmooth TD A)

include hm hs in
/-- The index is invariant under a transition of two lifted families. -/
theorem fillerIndex_of_iso {B B' : LiftedChart om m δ J} {x : B.V.Space} {x' : B'.V.Space}
    (f : StableMap.Iso (fam B.hT (par x)) (fam B'.hT (par x'))) {d : ℤ}
    (hd : Index46FFillerIndex B'.data.B (fun q => B'.data.lift q (B'.crVal q)) x' d) :
    Index46FFillerIndex B.data.B (fun q => B.data.lift q (B.crVal q)) x d := by
  let A : Bool → LiftedChart om m δ J := fun b => Bool.rec B' B b
  let h : (A true).unif.Trans (A false).unif :=
    ⟨x, namedMor le_rfl f (B.unif.obj x).2 (B'.unif.obj x').2, x', rfl, rfl⟩
  exact fillerIndex_of_trans hm A (hs A) (i := true) (j := false) h hd

end Transport

variable [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential) (hmono : StrictMono δ)
  (hlt : ∀ n, δ n < 2 * Real.pi)

/-- **The index at the centre** of a lifted family. -/
theorem fillerIndex_centre {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)} {d : ℤ}
    (hd : IsExpectedIndex m J g c d) (B : LiftedChart om m δ J) (hB : HasInvariants h0 h1 g c B.α) :
    Index46FFillerIndex B.data.B (fun q => B.data.lift q (B.crVal q)) (centrePt B.V) d := by
  have hl : ncMap_lift (B.D.ParSp.smooth.zero_mem) 1 = 0 := lift_zero 1
  refine B.V.fillerIndex B.short B.V.zero_mem_dom B.D.ParSp.smooth.zero_mem ?_ ?_
  · have h := (isScFredholm_iff.1 (B.D.fillLin_isScFredholm B.hβ B.short)).1
    rw [fillLin_zero] at h
    rw [hl]; exact h
  · rw [hl]; exact B.D.fredholmIndex_fill_eq B.hβ B.short hB hd

include h213 hmono hlt in
/-- **Theorem 4.6, the index** (Theorem 1.11): on the stable maps of arithmetic genus `g` and class `A` the section
`∂̄_J` has at every smooth point the index `2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`. -/
theorem fillerIndex_of_hasInvariants {TD : (goodUniformizers om m δ).TransitionData}
    {hB : (goodUniformizers om m δ).HasClassUniformizers}
    (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace ((basicOf (goodUniformizers om m δ) TD).natTop hB))
    (hs : ∀ A : Bool → LiftedChart om m δ J, LiftedTransitionsSmooth TD A)
    {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)} {d : ℤ}
    (hd : IsExpectedIndex m J g c d) (B : LiftedChart om m δ J) (hα : HasInvariants h0 h1 g c B.α)
    (hE : B.V.CRSectionEstimates B.short) {x : B.V.Space} (hx : x ∈ B.V.polyfold.smoothSet) :
    Index46FFillerIndex B.data.B (fun q => B.data.lift q (B.crVal q)) x d := by
  obtain ⟨⟨e, heV⟩⟩ := x
  have he : e ∈ B.D.ParSp.smooth := (mem_smoothSet_iff_smooth _).1 hx
  obtain ⟨N, hN, heN, i, hi⟩ := exists_nhds_fredholmIndex hE he heV
  have hc : Continuous fun q : B.V.Space => q.down.1 := continuous_subtype_val.comp continuous_uliftDown
  obtain ⟨y, hyN, hys, γ, hγ, ⟨f⟩⟩ := exists_smooth_map_near h213 h0 hmono hlt TD B (ULift.up ⟨e, heV⟩)
    ((hN.preimage hc).mem_nhds heN)
  obtain ⟨B', ⟨f1⟩, ⟨f2⟩⟩ := exists_liftedChart_centre h213 h0 hmono hlt J hγ
  have hα' : HasInvariants h0 h1 g c B'.α :=
    (hasInvariants_iso f1).1 ((hasInvariants_iso f).2 ((hasInvariants_of_family B.hT (par y)).2 hα))
  have h2 : Index46FFillerIndex B.data.B (fun q => B.data.lift q (B.crVal q)) y d :=
    fillerIndex_of_iso hm hs (f.symm.trans f2) (fillerIndex_centre hd B' hα')
  obtain ⟨⟨e', heV'⟩⟩ := y
  have he' : e' ∈ B.D.ParSp.smooth := (mem_smoothSet_iff_smooth _).1 hys
  obtain ⟨h3, h4⟩ := hi e' he' hyN
  have h5 : i = d := fillerIndex_unique hE hys (B.V.fillerIndex B.short heV' he' h3 h4) h2
  obtain ⟨h6, h7⟩ := hi e he heN
  exact B.V.fillerIndex B.short heV he h6 (h7.trans h5)

end GWMemoir.General
