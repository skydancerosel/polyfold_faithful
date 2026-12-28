import SFT.Orientation.DeltaOrientation
import SFT.Orientation.MatchClose
import SFT.Orientation.VariationsFaceReal
import SFT.Orientation.VariationsFaceSort
import SFT.Orientation.GluedConstraintOr

/-!
# Coordinates at an object near a building with two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `y` be an object whose building has one floor, near a building with two floors, and let `S` be the chart centred at `y`. The linearized operator at `y` is described with the constraint points of the chart `X'` at the building with two floors.

* `CentreSetup.yFloor`, `CentreSetup.yCut`: the operator on one floor with the constraints which are kept, and the cut with all constraint points.
* `CentreSetup.IsCoord`: a map `Θ` which gives up the points on the trivial cylinders, and an isomorphism `aL` of the tangent space at `y` onto the elements of level `0`.
* `CentreSetup.RealOr`, `CentreSetup.ThetaOr`: `aL` and `Θ` carry the orientations.
* **`CentreSetup.NearFaceCon.exists_isCoord`**: such coordinates exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy₀}
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} {C : Perturbation.Change S.T.i.X X' hp' Φ₀}
  {hc : S.T.i.X.floorLev.cyl = ∅} {j : Fin (X'.B.top + 1)} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S]

variable (S C) (hc) (j)

-- the chart centred at `y`, with the constraints which are kept, and the glued surface with all constraints
variable {R R' X₁ X₂ V : Type}  [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]  [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V)
  (hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) (hW' : (endSystem δ S.T.i.X.hB).pts ⊆ C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z})
  (c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁) (c' : ConstraintCut (conFree (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂) (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p]
  {p₁ : ChartPoint a.S.A.B y₀} {α : ↥p₁.T ≃L[ℝ] R} {β : ↥p₁.K ≃L[ℝ] R'} {Df : FredholmOp R R'}

/-- The operator at `y` on one floor, in the chart centred at `y`, with the constraints which are kept. -/
abbrev CentreSetup.yFloor := ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) hW c).reindex (oneFloorE S.T.i.X.B.top))

/-- The cut at `y` with all constraint points, the constants at the ends with `¬ p` next to the variations. -/
abbrev CentreSetup.yCut := (cutSort S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset) p c')

variable {S C hc j} (α) (Kc : NeckVars X'.𝓕 p₀' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)) (Θ : X₂ ≃L[ℝ] X₁) (N : S.Src 0 →L[ℝ] S.Src 0) 
  (aL : R ≃L[ℝ] LinearMap.ker (cutLevel c ((S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2)) : X₁ →ₗ[ℝ] Fin (S.T.i.X.B.top + 1) → ℝ))

/-- **The coordinates at `y`**: the map `Θ` which gives up the constraint points on the cylinders, and the isomorphism `aL` of the tangent space onto the elements of level `0`. -/
structure CentreSetup.IsCoord : Prop where
  elt : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 C.glVar (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1)
  lev : ∀ (ju : Fin (X'.B.top + 1)) x, (S.glLevels C hc ju).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl (Θ x)).2 = (S.glLevels C hc ju).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c'.incl x).2
  con : ∀ v (Y : S.T.i.X.Srf.S → E2), SmoothVectorField Y → (∀ x ∈ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt, Y x = 0) → IsDbar S.T.i.X.Srf.j Y (C.glVar.A v - 𝒱.A (DomainVar.proj 𝒱 C.glVar v)).val →
    ∀ p, (S.glFree C X'.cylF X'.cylF_subset).con S.𝒜 S.h S.D₀ (le_refl 2) 0 (Kc v) p = (S.glFree C X'.cylF X'.cylF_subset).tan (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u p ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J ((S.glFree C X'.cylF X'.cylF_subset).pt p) (Y ((S.glFree C X'.cylF X'.cylF_subset).pt p)))
  isVar : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)
  rel : ∀ e, S.RelDir C hc j N 𝒱 c (Reads.tanChange (p := p₁) (p' := S.T.centrePt S.T.mem hy₀) α S.M.tan e) ((S.yFloor C hc j 𝒱 hW c).incl (aL e))
  shift : S.RelDir C hc j N 𝒱 c 0 ((S.yFloor C hc j 𝒱 hW c).shift 1)


/-- `aL` takes the orientation `S.or` of the object, read by `Df`, to the one of the elements with level. -/
def CentreSetup.RealOr (h : S.NearFaceCon C hc j) {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : Reads p₁ hF.2 α β Df) : Prop :=
  ∃ n : Orientation.Near aL (S.brkG β) Df (S.yFloor C hc j 𝒱 hW c).op, Orientation.glue n (hR.ofOrx hy₀ hsec (S.or ha hF hsec)) = Orientation.levelOr (S.yFloor C hc j 𝒱 hW c) Orientation.lineK (floorOr S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) hW h.trans c (floorConstOr S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all)))

/-- `Θ` takes the orientation with all constraint points to the one with the points which are kept, for the orientations `κ₀` of the variations and `ν₀` of the constraints. -/
def CentreSetup.ThetaOr (h : S.NearFaceCon C hc j) (κ₀ : Orientation.Or (Orientation.zK (NeckVars X'.𝓕 p₀' × ({x // ¬p x} → ℝ × ℝ)))) (ν₀ : Orientation.Or (Orientation.zK ((∀ z : X'.cylF, RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)) × (∀ z : X'.keptF, RN (X'.K.type z).d × (Fin (levN X' z) → ℝ))))) : Prop :=
  ∃ hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) ((S.yCut C hc j c' p).op (endVar S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p C.glVar hW') (floorExt S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p)) (c.op (varCol S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 hW) (floorMapOp S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0)),
    Orientation.glue hΘ (Orientation.constrOr (S.yCut C hc j c' p) (endVar S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p C.glVar hW') κ₀ ν₀ (Orientation.extOr (isExt_floorExt S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p) (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all) (vcx (partRot_sq S.𝒪.hasOrbitEnds S.D₀ p)))) =
      floorOr S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) hW h.trans c (floorConstOr S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all))

include hW' in
/-- **The coordinates at `y` exist, and they carry the orientations.** -/
theorem CentreSetup.NearFaceCon.exists_isCoord (h : S.NearFaceCon C hc j) {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : Reads p₁ hF.2 α β Df) :
    ∃ Kc Θ N aL, S.IsCoord 𝒱 hW c c' α Kc Θ N aL ∧ S.RealOr 𝒱 hW c α aL h (ha := ha) (hF := hF) hsec hR ∧ S.ThetaOr 𝒱 hW hW' c c' p Θ h (Orientation.sumK (vcx C.glVar.rot_rot) (vcx (partRot_sq S.𝒪.hasOrbitEnds S.D₀ fun x => ¬p x))) (Orientation.sumK ((S.glFree C X'.cylF X'.cylF_subset).conOr h.transFree) ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conOr h.trans)) := by
  obtain ⟨N, hN, aL, na, ho3, rel1, rel2⟩ := h.exists_faceReal (𝒱 := 𝒱) (c := c) (ha := ha) (hF := hF) hW hsec hR
  obtain ⟨Kc, Θ, hΘ, b1, b2, b3, ho4⟩ := S.exists_glueTheta_sort C 𝒱 hW hW' c c' p h
  exact ⟨Kc, Θ, N, aL, ⟨b1, b2, b3, hN, rel1, rel2⟩, ⟨na, ho3⟩, hΘ, ho4⟩

end All

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "exists_isCoord"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "IsCoord"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "RealOr"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "ThetaOr"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "yFloor"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "yCut"
