import SFT.Orientation.ChartCurveFactor
import SFT.Orientation.FloorCurveRel

/-!
# A floor of a building is its curves, read at another surface, and its trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

**`ChartData.hasFactor_curve_of`**: let `X` be a chart with a building at its centre, `i` one of the two parts of the building, `S` the choices at an object over a building with one floor, and `ε` the isomorphism of the curves of the part with the surface of the chart of `S`. The operator of the part, possibly with another splitting of the shifts, is up to a compact operator
`T' ⊕ C_u` with an isomorphism `C_u` over the trivial cylinders, for every operator `T'` which is isomorphic to the operator of the curves with the points and variations of the chart of `S`. The orientation is `(-1)^κ o' ⊕ unitOr`, with the Koszul exponent `κ` of the change of the order of the punctures to the word in which the pairs of ends of the trivial cylinders are split off.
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
/-- **A floor of the building is its curves, read at another surface, plus an isomorphism over the trivial cylinders**: `hasFactor_part` with the points and the variations of the chart of `S` on the curves. `S₀`, `o₀` are the operator of the floor and its orientation; `ε` is the isomorphism of the curves of the floor with the surface of the chart of `S`, which respects the
special points, and the building of `S` has no trivial cylinder (`special_of_over`). `T'` is any operator with an orientation `o'` which is isomorphic to the operator of the curves, for every description `c'` of the conditions, and `PT`, `PK` are any relations which the isomorphisms respect. In the conclusion a vector `x` of the floor and `t` are related if there is an
element `w` of the curves which describes the same variation as `x` on the curves and with `PT t w`; the same for the forms. -/
theorem hasFactor_curve_of (𝒜 : Ambient J (SFT.Filler.emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) [∀ i, Fintype (X.floorPart.sys i).Γ] (i : Bool) [Unique {k // X.isUpper k = i}] [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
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
    {lA : List ((X.partLev i).cylPart.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA)
    {Λ : Type} {ψ : X.Srf.S → Λ} {w : List Λ} (hw : X.IsSplitWord ψ i (fun x : ((X.partLev i).cylPart.sys true).Γ => X.floorPart.val i ((X.partLev i).cylPart.val true x.1)) lA w)
    -- the operator, its orientation, and the relations with the curves
    {E₂ F₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] {T' : FredholmOp E₂ F₂} {o' : Orientation.Or T'}
    {PT : E₂ → S.T.i.X.𝓕.DefPar × Dom (((X.partLev i).cylPart.sys true).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)) (le_refl 2) → Prop} {PK : F₂ → ((mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).sp 2 (le_refl 2)) 0 → Prop}
    (hG : ∀ {X₄ : Type} [NormedAddCommGroup X₄] [NormedSpace ℝ X₄] [CompleteSpace X₄] (c' : ConstraintCut ((S.curveCon 𝒜 hc {k // X.isUpper k = i}).conV 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (le_refl 2) 0 S.T.i.X.𝓕.DefPar) X₄),
      ∃ (α : LinearMap.ker (cutLevel c' ((S.curveLev hc {k // X.isUpper k = i}).lev 0 (isMatched_mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)) ((S.D₀.pullL hc (IsLocallyConstant.const r) ha hu).fields 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)) (le_refl 2)) : X₄ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ) ≃L[ℝ] E₂) (γ : ((mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).sp 2 (le_refl 2)) 0 ≃L[ℝ] F₂)
        (nc : Orientation.Near α γ (floorSplit 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) ((X.partLev i).cylPart.orbits (X.floorPart.orbits 𝒪 i) true).hasOrbitEnds (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull ε) (S.curveCon 𝒜 hc {k // X.isUpper k = i}) (S.pts_subset_curveZ hc) c').op T'),
        (∀ t, PT t (c'.incl ((floorSplit 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) ((X.partLev i).cylPart.orbits (X.floorPart.orbits 𝒪 i) true).hasOrbitEnds (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull ε) (S.curveCon 𝒜 hc {k // X.isUpper k = i}) (S.pts_subset_curveZ hc) c').incl (α.symm t)))) ∧ (∀ k, PK k (γ.symm k)) ∧
          glue nc (floorSurfOr 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull ε) (S.curveCon 𝒜 hc {k // X.isUpper k = i}) (S.pts_subset_curveZ hc) (S.curveCon_isTransversal 𝒜 hc (IsLocallyConstant.const r) ha hu {k // X.isUpper k = i}) c' (oneNameOr {k // X.isUpper k = i}) ((hU.part i).part true) hA hA') = o') :
    ∃ l₁ : List (X.floorPart.sys i).Γ, l₁.map (fun x => ψ (X.floorPart.val i x.1)) = w ∧ l₁.Perm l₀ ∧
      Orientation.HasFactor S₀ T' o₀ o' (Weyl.koszulExp (ptPr (X.floorPart.orbits 𝒪 i) 𝔉) l₀ l₁)
        (fun x t => ∃ w, IsRelatedOnPart 𝒜 (X.floorPart.restr_map h i) (X.partLev i).cylPart true (X.floorPart.choice D₀ i) (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (le_refl 2) 0 (X.floorPart.val i ⁻¹' X.B.special) 𝒱₁ (S.T.i.X.𝓕.domainVar.pull ε) (X.partLev i) (c.incl ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).incl x)) w ∧
          PT t w)
        (fun f k => ∃ g, (∀ y ∉ ((X.partLev i).cylPart.sys true).pts, ∀ v, (mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).ev (le_refl 2) 0 y g v = (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 ((X.partLev i).cylPart.val true y) f v) ∧
          PK k g) (IsHolAmb ((X.partLev i).cylPart.sys false) 𝒜 (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val false y)))) := by
  obtain rfl : τ = oneNameOr {k // X.isUpper k = i} := conjOr_injective _ _ _ (hτ.trans (conjOr_oneNameOr _).symm)
  have n1 : Nonempty S.T.i.X.Srf.S := S.T.i.X.nonempty_srf
  have ht' := S.curveCon_isTransversal 𝒜 hc (IsLocallyConstant.const r) ha hu {k // X.isUpper k = i}
  obtain ⟨X₄, _, _, _, ⟨c'⟩⟩ := exists_cut ((S.curveCon 𝒜 hc {k // X.isUpper k = i}).conV 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (le_refl 2) 0 S.T.i.X.𝓕.DefPar) ((S.curveCon 𝒜 hc {k // X.isUpper k = i}).conV_surjective 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (le_refl 2) 0 ht')
  have hs : S.curveZ ε = (X.partLev i).cylPart.val true ⁻¹' (X.floorPart.val i ⁻¹' X.B.special) ∪ range (S.curveCon 𝒜 hc {k // X.isUpper k = i}).pt :=
    (S.curveZ_eq 𝒜 hc _).trans (congrArg (· ∪ range (S.curveCon 𝒜 hc {k // X.isUpper k = i}).pt) (Set.ext hsp))
  have hn : ∀ q, (S.curveCon 𝒜 hc {k // X.isUpper k = i}).pt q ∉ (X.partLev i).cylPart.val true ⁻¹' (X.floorPart.val i ⁻¹' X.B.special) := fun q h => S.curveCon_notMem 𝒜 hc _ q ((hsp _).2 h)
  have hcl : (S.curveLev hc {k // X.isUpper k = i}).cyl = ((X.partLev i).onPart (X.partLev i).anchor_cylPart).cyl := Set.ext fun z => ⟨fun h => (hcy z h).elim, fun h => (((X.partLev i).mem_cylPart_true.1 z.2) h).elim⟩
  refine Exists.elim (hG c') fun α hG => Exists.elim hG fun γ hG => Exists.elim hG fun nc hG => ?_
  have H := hasFactor_part 𝒜 h D₀ i hU hm hO ho hr ht0 𝒱₁ hW₁ ht c (oneNameOr {k // X.isUpper k = i}) (S.curveLev_fl hc _) hcl (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (S.T.i.X.𝓕.domainVar.pull ε) (S.pts_subset_curveZ hc) ht' c' hs hn S.holFields_curveZ nc hl hl' hA hA' k ho₀ hw
  refine H.imp fun l₁ H => ⟨H.1, H.2.1, H.2.2.imp (fun x t hx => ⟨_, hx, hG.1 t⟩) (fun f g hf => ⟨_, hf, hG.2.1 g⟩) hG.2.2⟩

end ChartData

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/

run_cmd
  for n in ["hasFactor_curve_of"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
