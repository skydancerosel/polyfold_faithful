import SFT.Orientation.CurveCentreVar
import SFT.Orientation.FloorCurveOf

/-!
# A floor of a building and an object over this floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

**`ChartData.hasFactor_curve`**: let `y` be an object over a building with one floor whose curves are the curves of a floor of the building at the centre of a chart `X`. The operator of this floor of `X` is, up to a compact operator, `T₀ ⊕ C_u` with `T₀ ∈ Lin (∂̄_J̃, y)` and an isomorphism `C_u` over the trivial cylinders, and its orientation is `(-1)^κ o (y, d) ⊕ unitOr`, with
the Koszul exponent `κ` of the change of the order of the punctures to the word in which the pairs of ends of the trivial cylinders are split off. The isomorphisms take a vector of the floor to the vector at `y` with the same variation and the same values along the curves (`CentreSetup.IsReadT`, `CentreSetup.IsReadK`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

attribute [local instance] Classical.propDecidable
attribute [local instance] ChartData.finEnds ChartData.nonempty_srf

namespace ChartData

variable {X : ChartData δ} {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} {y₀ : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 y₀ ∈ R.S.A.X.PObj.smoothSet}

set_option maxHeartbeats 8000000 in
/-- **A floor of the building is the curve at the object `y` plus an isomorphism over the trivial cylinders**: `hasFactor_part`, with the operator `T₀ ∈ Lin (∂̄_J̃, y)` and the orientation `o (y, d)` of the choices `S`. `S₀`, `o₀` are the operator of the floor and its orientation, `ε` is the isomorphism of the curves of the floor with the surface of the chart of `S`; it
respects the special points, and the building of `S` has no trivial cylinder (`special_of_over`). A vector `x` of the floor and `t ∈ T_yX` are related if there is an element `w` of the curves which describes the same variation as `x` and is `t`, read in the chart of `S`; the same for the forms. -/
theorem hasFactor_curve (𝒜 : Ambient J (SFT.Filler.emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) [∀ i, Fintype (X.floorPart.sys i).Γ] (i : Bool) [Unique {k // X.isUpper k = i}] [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
    {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hU : 𝒪.Uses 𝔉 0) {ray : X.Srf.S → E2} (hm : 𝒪.Marked ray) (hO : ∀ y : (endSystem δ X.hB).Γ, X.B.orbit y.1 = some (𝒪.at_ y)) (ho : ∀ q p, X.B.IsCylPair q p → X.B.IsOrbitCyl p q) (hr : ∀ q p, X.B.IsCylPair q p → (ray q, ray p) ∈ X.Srf.cylAngle q p) (ht0 : 0 < X.B.top)
    -- the variations and the constraints of the part
    {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] (𝒱₁ : DomainVar (X.floorPart.surf i).j (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) V₁) (hW₁ : (X.floorPart.sys i).pts ⊆ (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}))
    (ht : (X.partCon 𝒜 i).IsTransversal (SFT.Filler.emC X.L) (fun y => X.B.a (X.floorPart.val i y)) (fun y => X.B.u (X.floorPart.val i y))) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.partCon 𝒜 i).conV 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 V₁) X₁)
    {τ : Orientation.Or (Orientation.zK ({k // X.isUpper k = i} → ℝ))} (hτ : conjOr (ContinuousLinearEquiv.funUnique {k // X.isUpper k = i} ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ = lineK) {l₀ : List (X.floorPart.sys i).Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀)
    -- the operator of the part and the word
    {S₀ : FredholmOp (LinearMap.ker (cutLevel c ((X.partLev i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) : X₁ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ)) ((mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2) 0)}
    (k : ∀ y, S₀.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).op.1 y))
    {o₀ : Orientation.Or S₀} (ho₀ : conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ ht c τ (hU.part i) hl hl') = o₀)
    -- the choices at an object over the floor, and the curves of the floor as the surface of the chart
    (S : CentreSetup R 𝔉 bp hys) [Nonempty ((X.partLev i).cylPart.surf true).S] {ε : ((X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf} (hc : CompatOn ε ((X.partLev i).cylPart.sys true) (endSystem δ S.T.i.X.hB)) {r : ℝ}
    (ha : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.a (ε.φ z) + (fun _ => r) z)
    (hu : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.u (ε.φ z))
    (hsp : ∀ z, ε.φ z ∈ S.T.i.X.B.special ↔ X.floorPart.val i ((X.partLev i).cylPart.val true z) ∈ X.B.special) (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl (ε.φ z))
    {lA : List ((X.partLev i).cylPart.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA) (e₁ : S.l = lA.map (along_map hc 𝒜 (IsLocallyConstant.const r) ha hu ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) S.h).pt)
    (hϑ : ∀ x, Angle (((X.partLev i).cylPart.orbits (X.floorPart.orbits 𝒪 i) true).φ x) (ε.chart (S.𝒪.φ ((along_map hc 𝒜 (IsLocallyConstant.const r) ha hu ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) S.h).pt x))) 0)
    {Λ : Type} {ψ : X.Srf.S → Λ} {w : List Λ} (hw : X.IsSplitWord ψ i (fun x : ((X.partLev i).cylPart.sys true).Γ => X.floorPart.val i ((X.partLev i).cylPart.val true x.1)) lA w)
    -- an operator at the object
    (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀)) {T₀ : ↥p.T →L[ℝ] ↥p.K} (hT : T₀ ∈ p.linSet R.F) :
    ∃ l₁ : List (X.floorPart.sys i).Γ, l₁.map (fun x => ψ (X.floorPart.val i x.1)) = w ∧ l₁.Perm l₀ ∧
      Orientation.HasFactor S₀ (ptOpr hF.2 p hT) o₀ (readOr hF.2 hys (S.or hd hF hsec) hT) (Weyl.koszulExp (ptPr (X.floorPart.orbits 𝒪 i) 𝔉) l₀ l₁)
        (fun x t => ∃ w, IsRelatedOnPart 𝒜 (X.floorPart.restr_map h i) (X.partLev i).cylPart true (X.floorPart.choice D₀ i) (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (le_refl 2) 0 (X.floorPart.val i ⁻¹' X.B.special) 𝒱₁ (S.T.i.X.𝓕.domainVar.pull ε) (X.partLev i) (c.incl ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).incl x)) w ∧
          S.IsReadT 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) hc (IsLocallyConstant.const r) ha hu p t w)
        (fun f k => ∃ g, (∀ y ∉ ((X.partLev i).cylPart.sys true).pts, ∀ v, (mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).ev (le_refl 2) 0 y g v = (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 ((X.partLev i).cylPart.val true y) f v) ∧
          S.IsReadK 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) ε p k g) (IsHolAmb ((X.partLev i).cylPart.sys false) 𝒜 (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val false y)))) := by
  refine hasFactor_curve_of 𝒜 h D₀ i hU hm hO ho hr ht0 𝒱₁ hW₁ ht c hτ hl hl' k ho₀ S hc ha hu hsp hcy hA hA' hw ?_
  intro X₄ _ _ _ c'
  exact S.exists_glue_curve_var 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) hc (IsLocallyConstant.const r) ha hu {k // X.isUpper k = i} hd hF hsec (p := p) hT c' ((hU.part i).part true) hA hA' e₁ hϑ

end ChartData

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/

run_cmd
  for n in ["hasFactor_curve"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
