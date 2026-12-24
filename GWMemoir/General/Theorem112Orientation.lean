import GWMemoir.General.Theorem112Section
import GWMemoir.General.OrientationCRSection

/-!
# The index and the orientation of the Cauchy–Riemann section over `Z_{g,m,A}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6, Theorem 1.12, Appendix 5.11.

* `typeModel`, `typeSmoothPart`: the model of `W → Z_{g,m,A}` over the lifted families, and the maps on surfaces without
  nodes; `isThin_typeSmoothPart`: the noded maps are thin.
* **`exists_orientationRep_typeCR`**: the complex orientations at the maps on surfaces without nodes extend to an
  orientation of `∂̄_J` over `Z_{g,m,A}`.
* **`type_index`**: the index of `∂̄_J` from the indices of the filled sections of the lifted families.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- The model `W_Ψ̄ → X_Ψ` over the disjoint union of the lifted families of type `(g, A)`. -/
abbrev typeModel := (ofProposition_3_39 (typeBundleUniformizers h0 h1 g c hm A hcov hs)
  (type_proposition_3_39 h0 h1 g c hm A hcov hs)).modelSEP (typeCover h0 h1 g c hm A hcov hs).Ψ

/-- **The objects whose surface has no nodes**: all gluing parameters `a_x` are different from `0`. -/
def typeSmoothPart : Set (typeModel h0 h1 g c hm A hcov hs).Obj :=
  {x | (show (A x.1.down.1).V.Space from x.2) ∈ (A x.1.down.1).V.smoothPart}

/-- **The noded maps are thin.** -/
theorem isThin_typeSmoothPart : P1ohThin (typeSmoothPart h0 h1 g c hm A hcov hs) :=
  P1ohThin.sigma fun i => (A i.down.1).V.isThin_smooth

/-- The representative `F` of `∂̄_J` on the model. -/
abbrev typeDbar : (typeModel h0 h1 g c hm A hcov hs).Obj → (typeModel h0 h1 g c hm A hcov hs).W :=
  g2cDbar (typeBundleUniformizers h0 h1 g c hm A hcov hs) (type_proposition_3_39 h0 h1 g c hm A hcov hs)
    (typeRep h0 h1 g c hm A hcov hs) (typeRep_dbarInDom h0 h1 g c hm A hcov hs) (typeCover h0 h1 g c hm A hcov hs)

variable (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) [Nontrivial E]

/-- **The orientation of the Cauchy–Riemann section over `Z_{g,m,A}`** (Theorem 1.12, Appendix 5.11), from complex
structures of the tangent spaces and the fibres at the maps on surfaces without nodes, and complex linear
operators in charts with full fibres near these maps. -/
theorem exists_orientationRep_typeCR
    (I : ComplexData (typeModel h0 h1 g c hm A hcov hs).E (typeDbar h0 h1 g c hm A hcov hs)
      (typeSmoothPart h0 h1 g c hm A hcov hs))
    (hI : ∀ x ∈ typeSmoothPart h0 h1 g c hm A hcov hs,
      x ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet → I.HasBallAt x) :
    ∃ O : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest),
      O.a = typeCRRep h0 h1 g c hm A hcov hs hest :=
  I.exists_orientationRep_of_ball (typeCRRep h0 h1 g c hm A hcov hs hest) rfl
    ((typeModel h0 h1 g c hm A hcov hs).X.isTame_of_degIndex_eq_zero
      (degIndex_eq_zero_of_boundary_eq_empty (type_boundary h0 h1 g c hm A hcov hs)
        (S := g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ _) rfl))
    (((typePolyfoldBundle h0 h1 g c hm A hcov hs).polyfold.definition_16_1_5_one).1
      (type_bump h0 h1 g c hm A hcov hs)
      (g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ _).toPolyfoldStructure (toPolyfoldStructure_mem rfl))
    (g2cCR_theorem_1_11 (isZhou_type hm) (isEffective_type hm) _ _ _ _ _
      (type_crProps h0 h1 g c hm A hcov hs hest)).1
    (g2cDbar_mem_fredholm (type_crProps h0 h1 g c hm A hcov hs hest))
    (isThin_typeSmoothPart h0 h1 g c hm A hcov hs) hI

/-- **Theorem 4.6, the index** on `Z_{g,m,A}`: it is `d` if the index of the filled section of every lifted family of type
`(g, A)` is `d` at every smooth point. -/
theorem type_index {d : ℤ}
    (hfi : ∀ i, HasInvariants h0 h1 g c (A i).α → ∀ x ∈ (A i).unif.P.smoothSet,
      Index46FFillerIndex (A i).data.B (fun q => (A i).data.lift q ((A i).crVal q)) x d)
    (o : OrientationRep (typeCRSection h0 h1 g c hm A hcov hs hest))
    (ho : o.a = typeCRRep h0 h1 g c hm A hcov hs hest) :
    ∀ x ∈ o.a.S.A.X.PObj.smoothSet, o.a.S.A.B.IsIndexAt o.a.F x d := by
  have hfi' : ∀ i : TypeIndex h0 h1 g c hm A, ∀ x ∈ (A i.1).unif.P.smoothSet,
      Index46FFillerIndex (A i.1).data.B (fun q => (A i.1).data.lift q ((A i.1).crVal q)) x d := fun i =>
    hfi i.1 ((hasInvariants_of_family (A i.1).hT (par (centrePt (A i.1).V))).1 (i.2 (centrePt (A i.1).V)))
  suffices H : ∀ x ∈ o.a.S.A.X.PObj.smoothSet, Index46FFillerIndex o.a.S.A.B o.a.F x d from
    fun x hx => (index46F_isIndexAt_iff o.hF.2 o.hsec hx (H x hx) d).2 rfl
  rw [ho]
  change ∀ x₀ ∈ (typeModel h0 h1 g c hm A hcov hs).X.PObj.smoothSet,
    Index46FFillerIndex (typeModel h0 h1 g c hm A hcov hs).B (typeDbar h0 h1 g c hm A hcov hs) x₀ d
  rw [typeDbar, g2cDbar_eq_pieces]
  rintro ⟨i, x⟩ hx
  refine fillerIndex_sigmaSection (B := fun i => ((typeCover h0 h1 g c hm A hcov hs).Ψ i).1.B) _ ?_
  rw [g2cPiece_eq (type_cov hm A hcov) (typeT hm A) (typeConstruction hm h0 h1 g c) (typeLU_mem hm A)
    (type_trans hm A hs) (typeSec hm A) 2 (δ 0) i]
  exact hfi' i.down x ((MPolyfold.mem_smoothSet_sigma_iff
    (fun i => ((typeCover h0 h1 g c hm A hcov hs).Ψ i).1.base.P) x).1 hx)

end GWMemoir.General
