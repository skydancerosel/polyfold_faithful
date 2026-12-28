import SFT.Orientation.DeltaOrientation
import SFT.Orientation.MatchClose
import SFT.Orientation.FaceCoord
import SFT.Orientation.VariationsFaceSort
import SFT.Orientation.GluedConstraintOr

/-!
# The data for the orientation at an object near a building with two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* `CentreSetup.VarInput`: for all coordinates at `y`, the elements of the two floors are glued to elements at `y`, compatibly with variations, constraints and levels.
* `CentreSetup.NeckInput`: for all coordinates at `y`, the paths which are compatible with these glued elements take the orientation of the two matched floors to the one at `y`, with the sign `(-1) ^ m`.
* **`CentreSetup.NearFaceCon.exists_data`**: from `VarInput`, one choice of coordinates at `y`, with the orientations of the object, of the variations and of the constraints, and with the glued elements.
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

-- the chart centred at `y`, with the constraints which are kept, and the glued surface with all constraints
variable {R R' X₁ X₂ V : Type}  [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]  [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V}
  {hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt} (hW' : (endSystem δ S.T.i.X.hB).pts ⊆ C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z})
  {c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂} {p : (endSystem δ S.T.i.X.hB).Γ → Prop} [DecidablePred p]
  {p₁ : ChartPoint a.S.A.B y₀} {α : ↥p₁.T ≃L[ℝ] R} {β : ↥p₁.K ≃L[ℝ] R'} {Df : FredholmOp R R'}
-- the two floors, `2` the upper and `1` the lowest one; `K` constants at the interface
variable [IsEmpty (FloorNode X'.B)] [∀ i, Fintype (X'.floorPart.sys i).Γ] {pF : ∀ i, (X'.floorPart.sys i).Γ → Prop} (hpF : ∀ i (y : (X'.floorPart.sys i).Γ), pF i y ↔ X'.floorPart.val i y.1 ∉ X'.B.neg ∪ X'.B.pos)
  {𝒲 : DomainVar X'.Srf.j {x : X'.Srf.S | x.2 ∈ (markedPieces X'.B X'.P x.1).Z} X'.𝓕.DefPar} (hs : 𝒲.IsDivided X'.floorPart)
variable {U₂ U₁ P₂ P₁ : Type} [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [FiniteDimensional ℝ U₂] [CompleteSpace U₂] [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [FiniteDimensional ℝ U₁] [CompleteSpace U₁]
  [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] [FiniteDimensional ℝ P₂] [CompleteSpace P₂] [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [FiniteDimensional ℝ P₁] [CompleteSpace P₁]
  {J₂ : U₂ →L[ℝ] U₂} {J₁ : U₁ →L[ℝ] U₁} {I₂ : P₂ →L[ℝ] P₂} {I₁ : P₁ →L[ℝ] P₁} (j₂ : ∀ v, J₂ (J₂ v) = -v) (j₁ : ∀ v, J₁ (J₁ v) = -v) (i₂ : ∀ v, I₂ (I₂ v) = -v) (i₁ : ∀ v, I₁ (I₁ v) = -v)
variable {E₂ E₁ K F₂ F₁ Y₂ Y₁ L₂ L₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₁ : (U₁ × P₁) →L[ℝ] F₁} {B₂ : (U₂ × P₂) →L[ℝ] F₂}
  {e₂ : ((U₂ × P₂) × (E₂ × K)) →L[ℝ] (∀ z : {z : X'.K.pts // X'.isUpper (X'.floorLev.fl z.1) = true}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ))}
  {e₁ : ((U₁ × P₁) × (E₁ × K)) →L[ℝ] (∀ z : {z : X'.K.pts // X'.isUpper (X'.floorLev.fl z.1) = false}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ))} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁}

variable (pt : ∀ i, (X'.floorPart.surf i).S) (D : PunctChoice (endSystem δ X'.hB) J X'.B.a X'.B.u) (hD : ∀ z : FreePunct X'.B, (D ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A ≠ 0) (hp0 : ∀ x, ¬p x)
  (u₂ : U₂ ≃L[ℝ] 𝒲.partV X'.floorPart true) (u₁ : U₁ ≃L[ℝ] 𝒲.partV X'.floorPart false) (f₂ : P₂ ≃L[ℝ] ({y : (X'.floorPart.sys true).Γ // ¬pF true y} → ℝ × ℝ)) (f₁ : P₁ ≃L[ℝ] ({y : (X'.floorPart.sys false).Γ // ¬pF false y} → ℝ × ℝ))
  (ζK : K ≃L[ℝ] (IfacePair X'.B → ℝ × ℝ))

section Inputs

variable (𝒱 c c' α s₂ s₁) {EE G₀ : Type} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] (s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))) (A : EE ≃L[ℝ] (R × G₀))

/-- **The input for variations, constraints and levels**: for all coordinates at `y` there are a level and a positive factor such that, for every part `g₀` in the parameters, the elements of the two floors are glued to elements at `y`. -/
def CentreSetup.VarInput : Prop :=
  ∀ Kc Θ N aL, S.IsCoord 𝒱 hW c c' α Kc Θ N aL →
    ∃ (lev : X₁ →L[ℝ] ℝ) (κ : ℝ), 0 < κ ∧ ∀ g₀ : G₀, ∃ (γ : ((𝒲.partV X'.floorPart true × 𝒲.partV X'.floorPart false) × (IfacePair X'.B → ℝ × ℝ)) ≃L[ℝ] NeckVars X'.𝓕 p₀') (_ : ∀ v w x, γ (((ChartData.partVar pt hs true).rot v, (ChartData.partVar pt hs false).rot w), rotK _ x) = C.glVar.rot (γ ((v, w), x)))
      (Ra : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀') (_ : ∀ t : unitInterval, ∀ v, v + (t : ℝ) • Ra v = 0 → v = 0) (hi' : ∀ v, v + Ra v = 0 → v = 0) (τ : NeckVars X'.𝓕 p₀' →L[ℝ] ({x // ¬p x} → ℝ × ℝ)),
      Orientation.IsFloorGluing s₂ s₁ (S.yFloor C hc j 𝒱 hW c) s (S.yCut C hc j c' p) A Θ aL (S.deltaFloors C hpF D hD hp0 u₂ u₁ f₂ f₁ ζK γ Ra hi' τ) lev (κ • ((S.yFloor C hc j 𝒱 hW c).incl (aL (A (s.symm (1, 0))).1)), g₀)

variable {A} {FF H₀ : Type} [NormedAddCommGroup FF] [NormedSpace ℝ FF] [CompleteSpace FF] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] {L₀ : FredholmOp EE FF} (sF : FF ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))) {Φ : FredholmOp G₀ H₀} {Γ : FF ≃L[ℝ] (R' × H₀)}

/-- **The input for the necks**: every path which is compatible with the path `M` and the elements glued from the floors takes the orientation of the matched floors to the one at `y`, with the sign `(-1) ^ m`. -/
def CentreSetup.NeckInput (M : Orientation.PathNear A Γ L₀ (Orientation.prodOp Df Φ)) (h₀ : Orientation.IsIso Φ) (κK : Orientation.Or (Orientation.zK K)) (q₂ : Orientation.Or T₂) (q₁ : Orientation.Or T₁) (m : ℕ) : Prop :=
  ∀ Kc Θ N aL, S.IsCoord 𝒱 hW c c' α Kc Θ N aL → ∀ (δv : (((U₂ × P₂) × (U₁ × P₁)) × K) ≃L[ℝ] (NeckVars X'.𝓕 p₀' × ({x // ¬p x} → ℝ × ℝ))) (lev : X₁ →L[ℝ] ℝ) (κ : ℝ), 0 < κ →
    ∀ {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] ((((sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({x // p x} → ℝ × ℝ)) × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 (le_refl 2) 0 × H₀)}
      (Q : Orientation.PathNear A₀ Γ₀ (Orientation.matchOp T₁ T₂) (Orientation.prodOp (floorExt S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p) Φ)),
      Orientation.IsGluing s₂ s₁ (S.yFloor C hc j 𝒱 hW c) s sF (S.yCut C hc j c' p) M Q Θ aL (S.brkG β) δv (X'.glueN fun z => X'.isUpper (X'.floorLev.fl z.1)) lev (κ • ((S.yFloor C hc j 𝒱 hW c).incl (aL (A (s.symm (1, 0))).1)), κ • (A (s.symm (1, 0))).2) → Q.map (Orientation.stackMatchOr κK q₂ q₁) = Orientation.sgn m (Orientation.sumRay (Orientation.extOr (isExt_floorExt S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p) (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all) (vcx (partRot_sq S.𝒪.hasOrbitEnds S.D₀ p))) (Orientation.unitOr h₀))

end Inputs

section Data

variable {EE G₀ : Type} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {A : EE ≃L[ℝ] (R × G₀)}

include hW' in
/-- **The data at a glued building**: coordinates at `y`, with the orientations of the object, of the variations and of the constraints, and the glued elements of the two floors. -/
theorem CentreSetup.NearFaceCon.exists_data {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : Reads p₁ hF.2 α β Df)
    (h : S.NearFaceCon C hc j) (𝒜' : Ambient J (emC X'.L)) (hr0 : ∀ l, p₀'.1.1 l ≠ 0) (hu : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (hp2 : p₀'.2 = 0) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u)
    (ht₂ : (X'.partCon 𝒜' true).IsTransversal (emC X'.L) (fun y => X'.B.a (X'.floorPart.val true y)) fun y => X'.B.u (X'.floorPart.val true y)) (ht₁ : (X'.partCon 𝒜' false).IsTransversal (emC X'.L) (fun y => X'.B.a (X'.floorPart.val false y)) fun y => X'.B.u (X'.floorPart.val false y))
    (hu₂ : ∀ v, u₂ (J₂ v) = (ChartData.partVar pt hs true).rot (u₂ v)) (hu₁ : ∀ v, u₁ (J₁ v) = (ChartData.partVar pt hs false).rot (u₁ v)) (hf₂ : ∀ v, f₂ (I₂ v) = partRot (X'.floorPart.choice D true) (fun y => ¬pF true y) (f₂ v)) (hf₁ : ∀ v, f₁ (I₁ v) = partRot (X'.floorPart.choice D false) (fun y => ¬pF false y) (f₁ v))
    {κK : Orientation.Or (Orientation.zK K)} (hκ : Orientation.conjOr ζK (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv ζK) κK = vcx (rotK_sq (IfacePair X'.B)))
    (h5 : S.VarInput 𝒱 c c' α hpF hs s₂ s₁ pt D hD hp0 u₂ u₁ f₂ f₁ ζK s A (hW := hW)) :
    ∃ Kc Θ N aL, S.IsCoord 𝒱 hW c c' α Kc Θ N aL ∧ S.RealOr 𝒱 hW c α aL h (ha := ha) (hF := hF) hsec hR ∧ ∃ (δv : (((U₂ × P₂) × (U₁ × P₁)) × K) ≃L[ℝ] (NeckVars X'.𝓕 p₀' × ({x // ¬p x} → ℝ × ℝ))) (lev : X₁ →L[ℝ] ℝ) (κ : ℝ), 0 < κ ∧
      S.ThetaOr 𝒱 hW hW' c c' p Θ h (Orientation.conjOr δv (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv δv) (Orientation.sumK (Orientation.sumK (Orientation.sumK (vcx j₂) (vcx i₂)) (Orientation.sumK (vcx j₁) (vcx i₁))) κK))
        (Orientation.conjOr (X'.glueN fun z => X'.isUpper (X'.floorLev.fl z.1)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv (X'.glueN fun z => X'.isUpper (X'.floorLev.fl z.1))) (Orientation.sumK ((X'.partCon 𝒜' true).conOr ht₂) ((X'.partCon 𝒜' false).conOr ht₁))) ∧
      Orientation.IsFloorGluing s₂ s₁ (S.yFloor C hc j 𝒱 hW c) s (S.yCut C hc j c' p) A Θ aL δv lev (κ • ((S.yFloor C hc j 𝒱 hW c).incl (aL (A (s.symm (1, 0))).1)), κ • (A (s.symm (1, 0))).2) := by
  refine (h.exists_isCoord 𝒱 hW hW' c c' p α (ha := ha) (hF := hF) hsec hR).imp fun Kc H => H.imp fun Θ H => H.imp fun N H => H.imp fun aL H => ⟨H.1, H.2.1, ?_⟩
  refine (h5 _ _ _ _ H.1).elim fun lev H5 => H5.elim fun κ H5 => (H5.2 (κ • (A (s.symm (1, 0))).2)).elim fun γ H6 => H6.elim fun hγ H6 => H6.elim fun Ra H6 => H6.elim fun hi H6 => H6.elim fun hi' H6 => H6.elim fun τ hfl => ⟨S.deltaFloors C hpF D hD hp0 u₂ u₁ f₂ f₁ ζK γ Ra hi' τ, lev, κ, H5.1, ?_, hfl⟩
  exact Eq.mpr (congrArg₂ (S.ThetaOr 𝒱 hW hW' c c' p Θ h) (S.conjOr_deltaFloors C hpF hs pt D hD hp0 S.𝒪.hasOrbitEnds j₂ j₁ i₂ i₁ u₂ u₁ f₂ f₁ hu₂ hu₁ hf₂ hf₁ ζK hκ γ hγ Ra hi hi' τ) (S.conjOr_glueN_floors C hc j 𝒜' hr0 hu hp2 h' ht₂ ht₁ h.trans h.transFree)) H.2.2

end Data

end All

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "VarInput"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "NeckInput"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "exists_data"
