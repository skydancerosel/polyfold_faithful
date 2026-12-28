import SFT.Orientation.FloorCurveOr
import SFT.Orientation.CentreIsoOf
import SFT.Orientation.CentreFloorIso
import SFT.Orientation.JoinFactors

/-!
# The operators of the two floors of a joined building and the inputs of the sign rule

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `X` be a chart whose centre is isomorphic, by `f`, to the building which is joined from `v` and `u`, let `e₀` be the decoration joined from `d` and `d'`, and `φ` the map of the letters of the words to the punctures of `X`.

* `CentreSetup.FloorReadT`, `CentreSetup.FloorReadK`: the relations of the elements and forms on a floor with the tangent vectors and the vectors of the fibre at an object over the floor.
* **`Building.IsJoinDeco.exists_factor_curve`**: the operator of one floor with its orientation, as the operator at an object over the floor plus an isomorphism over the trivial cylinders. All conditions on `X` follow from the joined decoration.
* **`Building.IsJoinDeco.exists_inputs`**: the coordinates of both floors, the two equations for the orientations, and the equation `(-1)^(m + (k_u + k_v)) = faceSign`, for one `f`, one `φ` and one `e₀`. No condition on the number of the matched or of the free ends is needed.
* `CentreSetup.HasCurveIsoOf.nonempty`: a floor with an object over it has curves.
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

/-! ## 1. The curves of one floor -/

attribute [local instance] Classical.propDecidable
attribute [local instance] ChartData.finEnds ChartData.nonempty_srf

section Curve

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
  {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : Building.PMatching v u} {d : Building.Deco bp v} {d' : Building.Deco bp u}

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {X : ChartData δ} {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} {y₀ : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 y₀ ∈ R.S.A.X.PObj.smoothSet}
  {f : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (bld X.hB)} {e₀ : Building.Deco bp (bld X.hB)}

/-- **The relation of the elements of the part `i` with the tangent vectors at the object**: the element `x` of the operator of the part has the values of an element `w` along the curves of the part, and `w` is read as the tangent vector `t` in the chart of `S`. -/
abbrev CentreSetup.FloorReadT (S : CentreSetup R 𝔉 bp hys) (𝒜 : Ambient J (SFT.Filler.emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) [∀ i, Fintype (X.floorPart.sys i).Γ] (i : Bool) [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
    {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] (𝒱₁ : DomainVar (X.floorPart.surf i).j (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) V₁) (hW₁ : (X.floorPart.sys i).pts ⊆ (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}))
    {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.partCon 𝒜 i).conV 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 V₁) X₁) [Nonempty ((X.partLev i).cylPart.surf true).S]
    {ε : ((X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf} (hc : CompatOn ε ((X.partLev i).cylPart.sys true) (endSystem δ S.T.i.X.hB)) {r : ℝ}
    (ha : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.a (ε.φ z) + (fun _ => r) z) (hu : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.u (ε.φ z))
    (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀)) (x : LinearMap.ker (cutLevel c ((X.partLev i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) : X₁ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ)) (t : ↥p.T) : Prop :=
  ∃ w, IsRelatedOnPart 𝒜 (X.floorPart.restr_map h i) (X.partLev i).cylPart true (X.floorPart.choice D₀ i) (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (le_refl 2) 0 (X.floorPart.val i ⁻¹' X.B.special) 𝒱₁ (S.T.i.X.𝓕.domainVar.pull ε) (X.partLev i) (c.incl ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).incl x)) w ∧
          S.IsReadT 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) hc (IsLocallyConstant.const r) ha hu p t w

/-- **The relation of the forms on the part `i` with the vectors of the fibre at the object**: the values of the form `f` along the curves of the part are read as the vector `k` in the chart of `S`. -/
abbrev CentreSetup.FloorReadK (S : CentreSetup R 𝔉 bp hys) (𝒜 : Ambient J (SFT.Filler.emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) [∀ i, Fintype (X.floorPart.sys i).Γ] (i : Bool) [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
    (ε : ((X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf) (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀)) (f : ((mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2)) 0) (k : ↥p.K) : Prop :=
  ∃ g, (∀ y ∉ ((X.partLev i).cylPart.sys true).pts, ∀ v, (mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).ev (le_refl 2) 0 y g v = (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 ((X.partLev i).cylPart.val true y) f v) ∧
          S.IsReadK 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) ε p k g

set_option maxHeartbeats 8000000 in
/-- **The operator of one floor of a joined building, and the orientation at an object over this floor.** `f` is an isomorphism of the building joined from `v` and `u` with the centre of the chart `X`, `e₀` the decoration which is joined from `d` and `d'`, and `w₀` is `v` or `u`, with its place `ι` in the joined building. The operator `S₀` of the part `i`, with the orientation `o₀` for the order `l₀` of the punctures, is, up to a compact operator, the operator `T₀` at the object plus an isomorphism over the trivial cylinders, with the sign of the change of the order from `l₀` to a list `l₁` with the word `w`. Here `ε` is over the given isomorphism `f_S` of `w₀` with the centre of the chart of `S`. -/
theorem Building.IsJoinDeco.exists_factor_curve (he : Building.IsJoinDeco f d d' e₀) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) (hB : ∀ m, (bld X.hB).IsLevel δ m)
    (𝒜 : Ambient J (SFT.Filler.emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) [∀ i, Fintype (X.floorPart.sys i).Γ] (i : Bool) [Unique {k // X.isUpper k = i}] [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
    (hU : 𝒪.Uses 𝔉 0) (hm : 𝒪.Marked e₀.ray)
    -- the variations and the constraints of the part
    {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] (𝒱₁ : DomainVar (X.floorPart.surf i).j (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) V₁) (hW₁ : (X.floorPart.sys i).pts ⊆ (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}))
    (ht : (X.partCon 𝒜 i).IsTransversal (SFT.Filler.emC X.L) (fun y => X.B.a (X.floorPart.val i y)) (fun y => X.B.u (X.floorPart.val i y))) {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.partCon 𝒜 i).conV 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 V₁) X₁)
    {τ : Orientation.Or (Orientation.zK ({k // X.isUpper k = i} → ℝ))} (hτ : conjOr (ContinuousLinearEquiv.funUnique {k // X.isUpper k = i} ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ = lineK) {l₀ : List (X.floorPart.sys i).Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀)
    -- the operator of the part
    {S₀ : FredholmOp (LinearMap.ker (cutLevel c ((X.partLev i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) : X₁ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ)) ((mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2) 0)}
    (k : ∀ y, S₀.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).op.1 y))
    {o₀ : Orientation.Or S₀} (ho₀ : conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ ht c τ (hU.part i) hl hl') = o₀)
    [Nonempty ((X.partLev i).cylPart.surf true).S]
    -- the floor `w₀` with its place in the joined building, and the choices at an object over it
    {w₀ : Building H 3 (δ.δ 0).δ} {ι : w₀.dom.S → (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S} {s : ℕ} (hι : BuildingData.Agree ι w₀.data (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data s) (nw : ∀ y, ¬ w₀.data.IsTrivialCyl y) {d₀ : Building.NumDeco bp w₀}
    (S : CentreSetup R 𝔉 bp hys) {fS : Building.Iso w₀ S.T.i.X.centreBuilding} (hS : S.HasCurveIsoOf X i fS (Building.Iso.refl (bld X.hB)) (fun y => f.φ.φ (ι y)) d₀ e₀.ray)
    {w : List X.Srf.S} (hw : X.IsCurveWord i (fun y => f.φ.φ (ι y)) d₀.toDeco w)
    -- an operator at the object
    (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀)) {T₀ : ↥p.T →L[ℝ] ↥p.K} (hT : T₀ ∈ p.linSet R.F) :
    ∃ (ε : ((X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf) (hc : CompatOn ε ((X.partLev i).cylPart.sys true) (endSystem δ S.T.i.X.hB)) (r : ℝ)
      (ha : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.a (ε.φ z) + (fun _ => r) z)
      (hu : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.u (ε.φ z)) (l₁ : List (X.floorPart.sys i).Γ),
      (∀ y, ∀ z, ε.φ z = fS.φ.φ y → f.φ.φ (ι y) = X.floorPart.val i ((X.partLev i).cylPart.val true z)) ∧ l₁.map (fun x => X.floorPart.val i x.1) = w ∧ l₁.Perm l₀ ∧
      Orientation.HasFactor S₀ (ptOpr hF.2 p hT) o₀ (readOr hF.2 hys (S.or hd hF hsec) hT) (Weyl.koszulExp (ptPr (X.floorPart.orbits 𝒪 i) 𝔉) l₀ l₁)
        (S.FloorReadT (𝒪 := 𝒪) 𝒜 h D₀ i 𝒱₁ hW₁ c hc ha hu p)
        (S.FloorReadK 𝒜 h i ε p) (IsHolAmb ((X.partLev i).cylPart.sys false) 𝒜 (fun y => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val false y)))) := by
  have ht0 : X.B.top = 1 := f.top
  have hO : ∀ y : (endSystem δ X.hB).Γ, X.B.orbit y.1 = some (𝒪.at_ y) := orbit_at hB 𝔉 𝒪
  have ho : ∀ q p, X.B.IsCylPair q p → X.B.IsOrbitCyl p q := fun q p hc =>
    Building.isOrbitCyl_of_iso f.symm hc (Building.isOrbitCyl_join nv nu ((f.symm.isCylPair_iff _ _).2 hc))
  have hr : ∀ q p, X.B.IsCylPair q p → (e₀.ray q, e₀.ray p) ∈ X.Srf.cylAngle q p := fun q p hc => he.cylAngle nv nu hc
  refine Exists.elim hS fun ε H => Exists.elim H fun hc H => Exists.elim H fun r H => Exists.elim H fun ha H => Exists.elim H fun hu' H => Exists.elim H fun lA H => ?_
  obtain ⟨H1, H2, H3, H4, H5⟩ := H
  have h₀ := (X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true
  have hs := special_of_over hι nw (Building.Iso.refl (bld X.hB)) f fS H1
  obtain ⟨G1, G2⟩ := H5 𝒜 h₀
  have hϑ := G2 (𝒪 := (X.partLev i).cylPart.orbits (X.floorPart.orbits 𝒪 i) true) ((hm.part X.floorPart i).part (X.partLev i).cylPart true)
  have K := hasFactor_curve 𝒜 h D₀ i hU hm hO ho hr (by omega) 𝒱₁ hW₁ ht c hτ hl hl' k ho₀ S hc ha hu' (fun z => (hs z).1) (fun z => (hs z).2) H2 H3 G1 hϑ (hw H4) hd hF hsec p hT
  exact Exists.elim K fun l₁ K => ⟨ε, hc, r, ha, hu', l₁, H1, K⟩

end Curve

/-! ## 2. The two floors -/

section Both

open SFT.Weyl

variable [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ} {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp}
  {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : Building.PMatching v u} {d : Building.Deco bp v} {d' : Building.Deco bp u}
  {X : ChartData δ} {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} {f : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (bld X.hB)} {e₀ : Building.Deco bp (bld X.hB)} {φ : CylLetter (v.dom.S ⊕ u.dom.S) → X.Srf.S}

/-- The ray of `e₀` at a puncture is adapted to the identity of the building at the centre. -/
theorem ChartData.ray_refl {ρ : X.Srf.S → E2} (x : X.Srf.S) (_ : x ∈ X.B.punct) : ∃ r : ℝ, 0 < r ∧ ρ ((Building.Iso.refl (bld X.hB)).φ.φ x) = r • (Building.Iso.refl (bld X.hB)).φ.D x (ρ x) :=
  ⟨1, one_pos, by rw [one_smul]; exact (congrArg (fun L : E2 →L[ℝ] E2 => L (ρ x)) (NodedSurface.Iso.D_refl x)).symm⟩

set_option maxHeartbeats 8000000 in
/-- **The inputs of the sign rule from the two floors of a chart.** `f` is an isomorphism of the building joined from `v` and `u` with the centre of `X`, `φ` the map of the letters, `e₀` the joined decoration, and `l i` are the words of the punctures of the floors. `S₀ i` are the operators of the floors with the orientations `o₀ i` for the orders `l i`. `x_u`, `x_v` are objects over the floors, with the isomorphisms `f_u`, `f_v` and the orientations of `limDeco` for the decorations `f_u d'`, `f_v d`.

Then there are coordinates `A_u`, `G_u`, `A_v`, `G_v` with isomorphisms `C_u`, `C_v` over the trivial cylinders and exponents `k_u`, `k_v`, such that the two equations for the orientations hold, and `(-1)^(m + (k_u + k_v)) = faceSign` for every `m` with the property which the reading at the necks gives for `f` and `φ`. The relations of the coordinates with the curves of the floors hold for the isomorphisms `ε_u`, `ε_v` over `f_u`, `f_v`. -/
theorem Building.IsJoinDeco.exists_inputs (hC : CentreContinuous hd hX hF hft hsec hn hb) (he : Building.IsJoinDeco f d d' e₀) (hφ : Building.IsLetters f d d' φ) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) (hB : ∀ m, (bld X.hB).IsLevel δ m)
    (𝒜 : Ambient J (SFT.Filler.emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) [∀ i, Fintype (X.floorPart.sys i).Γ] [∀ i, Unique {k // X.isUpper k = i}] [∀ i j, Fintype ((X.partLev i).cylPart.sys j).Γ] [∀ i, Nonempty ((X.partLev i).cylPart.surf true).S]
    (hU : 𝒪.Uses 𝔉 0) (hm : 𝒪.Marked e₀.ray)
    -- the variations, the constraints and the orders on the floors
    {V₁ : Bool → Type} [∀ i, NormedAddCommGroup (V₁ i)] [∀ i, NormedSpace ℝ (V₁ i)] [∀ i, FiniteDimensional ℝ (V₁ i)] [∀ i, CompleteSpace (V₁ i)] (𝒱₁ : ∀ i, DomainVar (X.floorPart.surf i).j (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) (V₁ i)) (hW₁ : ∀ i, (X.floorPart.sys i).pts ⊆ (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}))
    (ht : ∀ i, (X.partCon 𝒜 i).IsTransversal (SFT.Filler.emC X.L) (fun y => X.B.a (X.floorPart.val i y)) (fun y => X.B.u (X.floorPart.val i y))) {X₁ : Bool → Type} [∀ i, NormedAddCommGroup (X₁ i)] [∀ i, NormedSpace ℝ (X₁ i)] [∀ i, CompleteSpace (X₁ i)] (c : ∀ i, ConstraintCut ((X.partCon 𝒜 i).conV 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (V₁ i)) (X₁ i))
    {τ : ∀ i, Orientation.Or (Orientation.zK ({k // X.isUpper k = i} → ℝ))} (hτ : ∀ i, conjOr (ContinuousLinearEquiv.funUnique {k // X.isUpper k = i} ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (τ i) = lineK) {l : ∀ i, List (X.floorPart.sys i).Γ} (hl : ∀ i, (l i).Nodup) (hl' : ∀ i x, x ∈ l i)
    (hlu : (l true).map (fun y => X.floorPart.val true y.1) = (Building.uppWord M d d').map φ) (hll : (l false).map (fun y => X.floorPart.val false y.1) = (Building.lowWord M d d').map φ)
    -- the operators of the floors
    {S₀ : ∀ i, FredholmOp (LinearMap.ker (cutLevel (c i) ((X.partLev i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) : X₁ i →ₗ[ℝ] {k // X.isUpper k = i} → ℝ)) ((mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2) 0)}
    (k : ∀ i, ∀ y, (S₀ i).1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 (𝒱₁ i) (X.partCon 𝒜 i) (hW₁ i) (c i)).op.1 y))
    {o₀ : ∀ i, Orientation.Or (S₀ i)} (ho₀ : ∀ i, conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) (k i) (floorSurfOr 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (𝒱₁ i) (X.partCon 𝒜 i) (hW₁ i) (ht i) (c i) (τ i) (hU.part i) (hl i) (hl' i)) = o₀ i)
    -- the objects over the floors
    {xu xv : R.S.A.X.PObj.Level 1} {hyu : R.S.A.X.PObj.levelVal 1 xu ∈ R.S.A.X.PObj.smoothSet} {hyv : R.S.A.X.PObj.levelVal 1 xv ∈ R.S.A.X.PObj.smoothSet} (hsu : R.S.A.X.PObj.levelVal 1 xu ∈ floorSet R) (hsv : R.S.A.X.PObj.levelVal 1 xv ∈ floorSet R)
    (Su : CentreSetup R 𝔉 bp hyu) (Sv : CentreSetup R 𝔉 bp hyv) {Tu : ChartTriv R (R.S.A.X.PObj.levelVal 1 xu)} {Tv : ChartTriv R (R.S.A.X.PObj.levelVal 1 xv)} (fu : Building.Iso u (Tu.bld (R.S.A.X.PObj.levelVal 1 xu))) (fv : Building.Iso v (Tv.bld (R.S.A.X.PObj.levelVal 1 xv)))
    (hSu : Su.deco = (ModelDeco.inTriv Tu Tu.mem).symm (Building.DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fu d'.num.cls)) (hSv : Sv.deco = (ModelDeco.inTriv Tv Tv.mem).symm (Building.DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls))
    {Iu : Building.Iso (bld Su.T.i.X.hB) (Tu.bld (R.S.A.X.PObj.levelVal 1 xu))} {Iv : Building.Iso (bld Sv.T.i.X.hB) (Tv.bld (R.S.A.X.PObj.levelVal 1 xv))} (hIu : Su.IsCentreIso Tu Tu.mem Iu) (hIv : Sv.IsCentreIso Tv Tv.mem Iv)
    -- the operators at the objects
    (pu : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 xu)) (pv : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 xv)) {T₂ : ↥pu.T →L[ℝ] ↥pu.K} (hT₂ : T₂ ∈ pu.linSet R.F) {T₁ : ↥pv.T →L[ℝ] ↥pv.K} (hT₁ : T₁ ∈ pv.linSet R.F) :
    ∃ (εu : ((X.partLev true).cylPart.surf true).Iso Su.T.i.X.Srf) (hcu : CompatOn εu ((X.partLev true).cylPart.sys true) (endSystem δ Su.T.i.X.hB)) (ru : ℝ)
      (hau : ∀ z ∉ ((X.partLev true).cylPart.sys true).pts, X.B.a (X.floorPart.val true ((X.partLev true).cylPart.val true z)) = Su.T.i.X.B.a (εu.φ z) + (fun _ => ru) z)
      (huu : ∀ z ∉ ((X.partLev true).cylPart.sys true).pts, X.B.u (X.floorPart.val true ((X.partLev true).cylPart.val true z)) = Su.T.i.X.B.u (εu.φ z))
      (εv : ((X.partLev false).cylPart.surf true).Iso Sv.T.i.X.Srf) (hcv : CompatOn εv ((X.partLev false).cylPart.sys true) (endSystem δ Sv.T.i.X.hB)) (rv : ℝ)
      (hav : ∀ z ∉ ((X.partLev false).cylPart.sys true).pts, X.B.a (X.floorPart.val false ((X.partLev false).cylPart.val true z)) = Sv.T.i.X.B.a (εv.φ z) + (fun _ => rv) z)
      (huv : ∀ z ∉ ((X.partLev false).cylPart.sys true).pts, X.B.u (X.floorPart.val false ((X.partLev false).cylPart.val true z)) = Sv.T.i.X.B.u (εv.φ z)),
      (∀ y z, εu.φ z = (fu.trans Iu.symm).φ.φ y → f.φ.φ (Building.joinUpp hv hu M y) = X.floorPart.val true ((X.partLev true).cylPart.val true z)) ∧ (∀ y z, εv.φ z = (fv.trans Iv.symm).φ.φ y → f.φ.φ (Building.joinLow hv hu M y) = X.floorPart.val false ((X.partLev false).cylPart.val true z)) ∧
    ∃ (C D C' D' : Type) (_ : NormedAddCommGroup C) (_ : NormedSpace ℝ C) (_ : CompleteSpace C) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : CompleteSpace D) (_ : NormedAddCommGroup C') (_ : NormedSpace ℝ C') (_ : CompleteSpace C') (_ : NormedAddCommGroup D') (_ : NormedSpace ℝ D') (_ : CompleteSpace D')
      (Cu : FredholmOp C D) (Cv : FredholmOp C' D') (Au : _ ≃L[ℝ] (↥pu.T × C)) (Gu : _ ≃L[ℝ] (↥pu.K × D)) (Av : _ ≃L[ℝ] (↥pv.T × C')) (Gv : _ ≃L[ℝ] (↥pv.K × D'))
      (nu : Orientation.Near Au Gu (S₀ true) (Orientation.prodOp (ptOpr hF.2 pu hT₂) Cu)) (nv : Orientation.Near Av Gv (S₀ false) (Orientation.prodOp (ptOpr hF.2 pv hT₁) Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) (ku kv : ℕ),
      Orientation.glue nu (o₀ true) = Orientation.sgn ku (Orientation.sumRay (readOr hF.2 hyu (limDeco hd hX hF hft hsec hn hb xu Tu (d'.map fu) hyu) hT₂) (Orientation.unitOr iu)) ∧
      Orientation.glue nv (o₀ false) = Orientation.sgn kv (Orientation.sumRay (readOr hF.2 hyv (limDeco hd hX hF hft hsec hn hb xv Tv (d.map fv) hyv) hT₁) (Orientation.unitOr iv)) ∧
      (∀ x, Su.FloorReadT (𝒪 := 𝒪) 𝒜 h D₀ true (𝒱₁ true) (hW₁ true) (c true) hcu hau huu pu x (Au x).1) ∧ (∀ g, Su.FloorReadK 𝒜 h true εu pu g (Gu g).1) ∧
      (IsHolAmb ((X.partLev true).cylPart.sys false) 𝒜 (fun y => X.B.a (X.floorPart.val true ((X.partLev true).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val true ((X.partLev true).cylPart.val false y))) → ∀ x, (Gu ((S₀ true).1 x)).2 = Cu.1 (Au x).2) ∧
      (∀ x, Sv.FloorReadT (𝒪 := 𝒪) 𝒜 h D₀ false (𝒱₁ false) (hW₁ false) (c false) hcv hav huv pv x (Av x).1) ∧ (∀ g, Sv.FloorReadK 𝒜 h false εv pv g (Gv g).1) ∧
      (IsHolAmb ((X.partLev false).cylPart.sys false) 𝒜 (fun y => X.B.a (X.floorPart.val false ((X.partLev false).cylPart.val false y))) (fun y => X.B.u (X.floorPart.val false ((X.partLev false).cylPart.val false y))) → ∀ x, (Gv ((S₀ false).1 x)).2 = Cv.1 (Av x).2) ∧
      ∀ m : ℕ, (∀ {Γ₂ Γ₁ : Type} {pt₂ : Γ₂ → (bld X.hB).dom.S} {pt₁ : Γ₁ → (bld X.hB).dom.S} (_ : Injective pt₂) (_ : Injective pt₁) {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (_ : ∀ y, ϖ₂ y = Building.ptPar 𝔉.orbPar (bld X.hB) (pt₂ y)) (_ : ∀ y, ϖ₁ y = Building.ptPar 𝔉.orbPar (bld X.hB) (pt₁ y))
          {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (_ : l₂.map pt₂ = (Building.uppWord M d d').map φ) (_ : l₂'.map pt₂ = (Building.uppSplit M d d').map φ) (_ : l₁.map pt₁ = (Building.lowWord M d d').map φ) (_ : l₁'.map pt₁ = (Building.lowSplit M d d').map φ)
          {ku kv : ℕ} (_ : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (_ : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁'), (-1 : ℚ) ^ (m + (ku + kv)) = Building.faceSign M d d' 𝔉.orbPar) →
        (-1 : ℚ) ^ (m + (ku + kv)) = Building.faceSign M d d' 𝔉.orbPar := by
  have w := hφ.isCurveWord nv nu
  have Hu := hIu.hasCurveIso_upp (X := X) (Building.Iso.refl (bld X.hB)) X.ray_refl he nu fu hSu
  have Hv := hIv.hasCurveIso_low (X := X) (Building.Iso.refl (bld X.hB)) X.ray_refl he nv fv hSv
  have Ku := he.exists_factor_curve nv nu hB 𝒜 h D₀ true hU hm (𝒱₁ true) (hW₁ true) (ht true) (c true) (hτ true) (hl true) (hl' true) (k true) (ho₀ true) (Building.agree_joinUpp hv hu M) nu Su Hu w.1 hd hF hsec pu hT₂
  have Kv := he.exists_factor_curve nv nu hB 𝒜 h D₀ false hU hm (𝒱₁ false) (hW₁ false) (ht false) (c false) (hτ false) (hl false) (hl' false) (k false) (ho₀ false) (Building.agree_joinLow hv hu M) nv Sv Hv w.2 hd hF hsec pv hT₁
  rw [Su.or_eq_limDeco hC hsu Tu fu d'.num hSu] at Ku
  rw [Sv.or_eq_limDeco hC hsv Tv fv d.num hSv] at Kv
  refine Exists.elim Ku fun εu Ku => Exists.elim Ku fun hcu Ku => Exists.elim Ku fun ru Ku => Exists.elim Ku fun hau Ku => Exists.elim Ku fun huu Ku => Exists.elim Ku fun l₂ Ku => ?_
  refine Exists.elim Kv fun εv Kv => Exists.elim Kv fun hcv Kv => Exists.elim Kv fun rv Kv => Exists.elim Kv fun hav Kv => Exists.elim Kv fun huv Kv => Exists.elim Kv fun l₁ Kv => ?_
  exact ⟨εu, hcu, ru, hau, huu, εv, hcv, rv, hav, huv, Ku.1, Kv.1, Building.IsLetters.exists_block_factors hB 𝔉 𝒪 hlu Ku.2.1 hll Kv.2.1 Ku.2.2.2 Kv.2.2.2⟩

end Both

/-- The curves of a part are not empty, if there is an isomorphism with the surface of a chart. -/
theorem CentreSetup.HasCurveIsoOf.nonempty {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
    {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hx} {X : ChartData δ} {i : Bool} {v β : Building H 3 (δ.δ 0).δ} {fS : Building.Iso v S.T.i.X.centreBuilding} {g : Building.Iso X.centreBuilding β} {φ₀ : v.dom.S → β.dom.S} {d : Building.NumDeco bp v} {ρ : X.Srf.S → E2}
    (hS : S.HasCurveIsoOf X i fS g φ₀ d ρ) : Nonempty ((X.partLev i).cylPart.surf true).S :=
  Exists.elim hS fun ε _ => S.T.i.X.nonempty_srf.map ε.φ.symm

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["FloorReadT", "FloorReadK", "exists_factor_curve", "exists_inputs"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
