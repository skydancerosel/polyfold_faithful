import SFT.MarkedInvariance.UnionCoords
import SFT.MarkedInvariance.BlockEmpty
import SFT.Marked.JoinFormula

/-!
# The local union formula: statements

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

* `UnionGermFormula`, `ValueSwap`: the formulas for the integrals over the sheets near one object.
* `UnionLocal`: the local union formula for the measures of the blocks.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option maxSynthPendingDepth 3
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation
noncomputable section
namespace SFT
open NodedSurface Building
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

variable {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} (h : PerturbationOver R 𝒰 Λ) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hN : H.IsNondegenerate) {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

/-- The order of the ends: the sign between the chosen lists of `b` and the lists `N_{β'} N_a`, `P_{β'} P_a`, times `(-1)^{|N_{β'}||P_a|}`. -/
def unionListSign (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) (L : Multiset (OrbitsStar H) → List (Good H)) (a b' b : BClass H) : ℚ :=
  Weyl.χ (((L b'.1.2.2.1).map fun g => par g.1).sum * ((L a.1.2.2.2).map fun g => par g.1).sum) *
    (ClassIntegrals.endSign (vars hN par) (L b.1.2.2.1) (L b.1.2.2.2) * ClassIntegrals.endSign (vars hN par) (L b'.1.2.2.1 ++ L a.1.2.2.1) (L b'.1.2.2.2 ++ L a.1.2.2.2))

open Classical in
/-- The number of the components `i` of `z` with `[x_i ⊔ c]° ∈ K`, `[(x ∖ x_i) ⊔ c]° ∈ K'`, for `q(z) ∈ V`. -/
def pairCount (classPairs : BldSpace δ → Multiset (BldSpace δ × BldSpace δ)) (q₀ : Q) (V : Set Q) (K K' : Set (BldSpace δ)) (z : BldSpace δ) : ℕ :=
  if z ∈ valueSet δ V then (classPairs z).countP fun p => setSphereClass p.1 q₀ ∈ K ∧ setSphereClass p.2 q₀ ∈ K' else 0

/-- **The local union formula** at a solution `γ` with one floor and a component `V₁ ∖ c`. -/
def UnionLocal (classPairs : BldSpace δ → Multiset (BldSpace δ × BldSpace δ)) (q₀ : Q) : Prop :=
  ∀ (γ : Building H 3 (δ.δ 0).δ) (hm : γ.IsMarked) (V₁ V₂ : Set γ.dom.S) (hV : γ.IsSplit hm V₁ V₂), γ.data.top = 0 → IsSolutionFor 𝒰 Λ γ → ∀ q, γ.HasMarkValue q →
    (∃ i, i ∉ {i | γ.connInv i = sphereInv} ∧ V₁ = γ.dom.pieceOf ⁻¹' insert i {i | γ.connInv i = sphereInv} ∧ V₂ = γ.dom.pieceOf ⁻¹' {i}ᶜ) → γ.cls.EndsOK 𝔉.orbPar →
    ∃ A ∈ 𝓝 q, ∃ K₀ ∈ 𝓝 (setSphereClass (buildingClass δ (Building.part hV.left)) q₀), ∃ K₁ ∈ 𝓝 (setSphereClass (buildingClass δ (Building.part hV.right)) q₀),
      ∀ V ⊆ A, ∀ K ⊆ K₀, ∀ K' ⊆ K₁, @MeasurableSet Q (borel Q) V → @MeasurableSet _ (borel (BldSpace δ)) K → @MeasurableSet _ (borel (BldSpace δ)) K' → ∀ w : List τ,
        blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ ^ 2 * ∑ᶠ r : ℕ, blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη γ.cls w {z | r < pairCount classPairs q₀ V K K' z} =
          blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] (valueSet δ V) * (unionListSign hN 𝔉.orbPar L (Building.part hV.left).cls (Building.part hV.right).cls γ.cls : ℝ) *
            ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (Building.part hV.left).cls (Weyl.restrictWord w S) (normalSet q₀ K) *
              blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (Building.part hV.right).cls (Weyl.restrictWord w Sᶜ) (normalSet q₀ K'))
/-- The local integral of `τ ∧ Ω_w` over the sheets of `C` with `q(y) ∈ V`, `y° ∈ K`, near `x₀`. -/
def localInteg {a : BClass H} {m : ℕ} {x₀ : R.S.A.X.PObj.Level 1} (C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀)) (α : R.S.A.baseEP.X.epForms m) (D : Set R.S.A.Obj) : ℝ :=
  letI := C.fintype
  ∑ i, (C.σ i : ℝ) * partInteg (A := R.S.A.baseEP) (C.M i) (C.orient i) α x₀ D

/-- **The formula near one object over a union**, with a second value of the sphere: `C₂` is the local structure at the constant sphere `c`. -/
def UnionGermFormula (q₀ : Q) : Prop :=
  ∀ (α : Building H 3 (δ.δ 0).δ) (hm : α.IsMarked) (W₁ W₂ : Set α.dom.S) (hW : α.IsSplit hm W₁ W₂), α.data.top = 0 → IsSolutionFor 𝒰 Λ α → α.cls.EndsOK 𝔉.orbPar → ∀ q, α.HasMarkValue q →
    ∀ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet → R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α → ∀ f : UnionCuts R hW x, ∀ (w : List τ) (p p' : ℕ), p' + p = wordDeg d w →
    ∀ (C : R.S.A.X.OrientedTameStructure (k + wordDeg d w) ((indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x)) (_ : C.Represents (extT (indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o α.cls (k + wordDeg d w))))) (_ : 0 < k + wordDeg d w → ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + wordDeg d w)).msheets)
      (C₀ : R.S.A.X.OrientedTameStructure (k + p) ((indexClassPart R 𝒰 (Building.part hW.left).cls (k + p : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 (f.xb 0))) (_ : C₀.Represents (extT (indexClassPart R 𝒰 (Building.part hW.left).cls (k + p : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o (Building.part hW.left).cls (k + p))))) (_ : 0 < k + p → ∀ i, C₀.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + p)).msheets)
      (C₁ : R.S.A.X.OrientedTameStructure (k + p') ((indexClassPart R 𝒰 (Building.part hW.right).cls (k + p' : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 (f.xb 1))) (_ : C₁.Represents (extT (indexClassPart R 𝒰 (Building.part hW.right).cls (k + p' : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o (Building.part hW.right).cls (k + p'))))) (_ : 0 < k + p' → ∀ i, C₁.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + p')).msheets)
      (C₂ : R.S.A.X.OrientedTameStructure (k + wordDeg d []) ((indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + wordDeg d [] : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 f.xc)) (_ : C₂.Represents (extT (indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + wordDeg d [] : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o (blockSphereCls (H := H)) (k + wordDeg d []))))) (_ : 0 < k + wordDeg d [] → ∀ i, C₂.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + wordDeg d [])).msheets),
    R.S.A.X.PObj.levelVal 1 (f.xb 0) ∈ indexClassPart R 𝒰 (Building.part hW.left).cls (k + p : ℕ) → R.S.A.X.PObj.levelVal 1 (f.xb 1) ∈ indexClassPart R 𝒰 (Building.part hW.right).cls (k + p' : ℕ) →
    ∃ Vx ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∃ Y₀ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (f.xb 0)), ∃ Y₁ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (f.xb 1)), ∃ Y₂ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 f.xc), ∃ A ∈ 𝓝 q, ∃ K₀ ∈ 𝓝 (setSphereClass (R.g (R.S.A.X.PObj.levelVal 1 (f.xb 0))) q₀), ∃ K₁ ∈ 𝓝 (setSphereClass (R.g (R.S.A.X.PObj.levelVal 1 (f.xb 1))) q₀),
      IsOpen Vx ∧ IsOpen Y₀ ∧ IsOpen Y₁ ∧ IsOpen Y₂ ∧ ∀ V ⊆ A, ∀ V' ⊆ A, ∀ K ⊆ K₀, ∀ K' ⊆ K₁, @MeasurableSet Q (borel Q) V → @MeasurableSet Q (borel Q) V' → @MeasurableSet _ (borel (BldSpace δ)) K → @MeasurableSet _ (borel (BldSpace δ)) K' →
        localInteg C₂ ⟨sphereBlockForm R hρ Θ β η [], sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη []⟩ {a ∈ Y₂ | R.g a ∈ valueSet δ V'} * localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ {a ∈ Vx | R.g a ∈ valueSet δ V ∧ R.g (f.cutAt 0 a) ∈ normalSet q₀ K ∧ R.g (f.cutAt 1 a) ∈ normalSet q₀ K'} =
          (unionListSign hN 𝔉.orbPar L (Building.part hW.left).cls (Building.part hW.right).cls α.cls : ℝ) * ∑ S : Finset (Fin w.length), if hS : wordDeg d (Weyl.restrictWord w S) = p ∧ wordDeg d (Weyl.restrictWord w Sᶜ) = p' then (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
            (localInteg C₀ (castForm (congrArg (k + ·) hS.1) ⟨sphereBlockForm R hρ Θ β η (Weyl.restrictWord w S), sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη _⟩) {a ∈ Y₀ | R.g a ∈ valueSet δ V' ∧ R.g a ∈ normalSet q₀ K} *
              localInteg C₁ (castForm (congrArg (k + ·) hS.2) ⟨sphereBlockForm R hρ Θ β η (Weyl.restrictWord w Sᶜ), sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη _⟩) {a ∈ Y₁ | R.g a ∈ valueSet δ V ∧ R.g a ∈ normalSet q₀ K'}) else 0

/-- **The exchange of the value**, near one object over a solution with one floor. -/
def ValueSwap (q₀ : Q) : Prop :=
  ∀ (α : Building H 3 (δ.δ 0).δ), α.data.top = 0 → IsSolutionFor 𝒰 Λ α → ∀ q, α.HasMarkValue q → ∀ x₀ : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x₀ ∈ R.S.A.X.PObj.smoothSet → R.g (R.S.A.X.PObj.levelVal 1 x₀) = buildingClass δ α → ∀ (w : List τ)
    (C : R.S.A.X.OrientedTameStructure (k + wordDeg d w) ((indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀)) (_ : C.Represents (extT (indexClassPart R 𝒰 α.cls (k + wordDeg d w : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o α.cls (k + wordDeg d w))))) (_ : 0 < k + wordDeg d w → ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + wordDeg d w)).msheets)
    (γ : Building H 3 (δ.δ 0).δ), γ.cls = blockSphereCls → γ.data.top = 0 → IsSolutionFor 𝒰 Λ γ → γ.HasMarkValue q → ∀ x₂ : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x₂ ∈ R.S.A.X.PObj.smoothSet → R.g (R.S.A.X.PObj.levelVal 1 x₂) = buildingClass δ γ →
    ∀ (C₂ : R.S.A.X.OrientedTameStructure (k + wordDeg d []) ((indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + wordDeg d [] : ℕ)).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₂)) (_ : C₂.Represents (extT (indexClassPart R 𝒰 (blockSphereCls (H := H)) (k + wordDeg d [] : ℕ)) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) (𝒪.o (blockSphereCls (H := H)) (k + wordDeg d []))))) (_ : 0 < k + wordDeg d [] → ∀ i, C₂.M i ∈ (R.S.A.baseEP.epFormsInftyEval (k + wordDeg d [])).msheets),
    ∃ Y ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x₀), ∃ Y₂ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x₂), IsOpen Y ∧ IsOpen Y₂ ∧ ∃ A ∈ 𝓝 q, ∃ K₀ ∈ 𝓝 (setSphereClass (R.g (R.S.A.X.PObj.levelVal 1 x₀)) q₀), ∀ V ⊆ A, ∀ V' ⊆ A, ∀ K ⊆ K₀, @MeasurableSet Q (borel Q) V → @MeasurableSet Q (borel Q) V' → @MeasurableSet _ (borel (BldSpace δ)) K →
      localInteg C₂ ⟨sphereBlockForm R hρ Θ β η [], sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη []⟩ {a ∈ Y₂ | R.g a ∈ valueSet δ V'} * localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ {a ∈ Y | R.g a ∈ valueSet δ V ∧ R.g a ∈ normalSet q₀ K} =
        localInteg C₂ ⟨sphereBlockForm R hρ Θ β η [], sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη []⟩ {a ∈ Y₂ | R.g a ∈ valueSet δ V} * localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ {a ∈ Y | R.g a ∈ valueSet δ V' ∧ R.g a ∈ normalSet q₀ K}
end SFT
