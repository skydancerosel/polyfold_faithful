import SFT.Orientation.DeltaOrientation
import SFT.Orientation.MatchClose
import SFT.Orientation.FaceData
import SFT.Orientation.FloorInputs
import SFT.Orientation.VariationsFaceSort
import SFT.Orientation.GluedConstraintOr

/-!
# The inputs of the sign rule at a glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `x` be a building with two floors and `y` a building with one floor near `x`. `BlockInputs` lists what is needed to compare the orientation at `x` with the orientations at the two floors.

* **`blockInputs_of_break`**: `BlockInputs` with the actual operators at `y`, for one choice of all data. The inputs (3) and (4) and the orientations of the variations and constraints are proved in `NearFaceCon.exists_data`. The following are hypotheses here: (1) the operator at `x` is the sum of its floors; (2) the path from `x` to `y`; (5) `VarInput`; (6) `NeckInput`; (7), (8) the decomposition of the floors into curves and trivial cylinders; (9) the sign of the words.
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

-- the block data at `x`; `L₀` is the operator in the chart centred at `x`
variable {EE G₀ H₀ : Type} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
variable {VV EB FB ZZ : Type} {𝒥 : Type} [Fintype 𝒥] {XX WW : 𝒥 → Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [NormedAddCommGroup FB] [NormedSpace ℝ FB] [CompleteSpace FB]
  [∀ b, NormedAddCommGroup (XX b)] [∀ b, NormedSpace ℝ (XX b)] [∀ b, CompleteSpace (XX b)] [∀ b, NormedAddCommGroup (WW b)] [∀ b, NormedSpace ℝ (WW b)] [∀ b, CompleteSpace (WW b)] [AddCommGroup ZZ] [Module ℝ ZZ] [TopologicalSpace ZZ] [T1Space ZZ]
  {bv bu : 𝒥} {𝔅 : BlockData VV EB FB (∀ b, XX b) (∀ b, WW b) ZZ} {T₀ : FredholmOp EB FB} {Tu : FredholmOp (XX bu) (WW bu)} {Tv : FredholmOp (XX bv) (WW bv)} {ox : Orientation.Or T₀} {ou : Orientation.Or Tu} {ov : Orientation.Or Tv} {r : ℚ}
  {FF CC DD CC' DD' : Type} [NormedAddCommGroup FF] [NormedSpace ℝ FF] [CompleteSpace FF]
  [NormedAddCommGroup CC] [NormedSpace ℝ CC] [CompleteSpace CC] [NormedAddCommGroup DD] [NormedSpace ℝ DD] [CompleteSpace DD] [NormedAddCommGroup CC'] [NormedSpace ℝ CC'] [CompleteSpace CC'] [NormedAddCommGroup DD'] [NormedSpace ℝ DD'] [CompleteSpace DD']
  {L₀ : FredholmOp EE FF} {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : FF ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {Φ : FredholmOp G₀ H₀} {A : EE ≃L[ℝ] (R × G₀)} {Γ : FF ≃L[ℝ] (R' × H₀)}


include hW' in
/-- **The inputs at a glued building**, with one choice of all data. -/
theorem blockInputs_of_break
    {t : EB ≃L[ℝ] EE} {k : FB ≃L[ℝ] FF} (n : Orientation.Near t k T₀ L₀)
    -- (1) the operator at `x` is the sum of the two floors
    (nT : Orientation.Near s sF L₀ (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp s₂.op s₁.op))) (hV : Even (finrank ℝ (U₁ × P₁))) (hNe : Even (finrank ℝ (∀ z : {z : X'.K.pts // X'.isUpper (X'.floorLev.fl z.1) = false}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ))))
    -- (2) the path from `x` to `y`, with the orientation `S.or`
    {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : Reads p₁ hF.2 α β Df)
    (M : Orientation.PathNear A Γ L₀ (Orientation.prodOp Df Φ)) (h₀ : Orientation.IsIso Φ) (hw : M.map (Orientation.glue n ox) = Orientation.sumRay (hR.ofOrx hy₀ hsec (S.or ha hF hsec)) (Orientation.unitOr h₀))
    -- (3), (4) the building `y` near the face, the constraints and variations of the floors
    (h : S.NearFaceCon C hc j) (𝒜' : Ambient J (emC X'.L)) (hr0 : ∀ l, p₀'.1.1 l ≠ 0) (hu : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (hp2 : p₀'.2 = 0) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u)
    (ht₂ : (X'.partCon 𝒜' true).IsTransversal (emC X'.L) (fun y => X'.B.a (X'.floorPart.val true y)) fun y => X'.B.u (X'.floorPart.val true y)) (ht₁ : (X'.partCon 𝒜' false).IsTransversal (emC X'.L) (fun y => X'.B.a (X'.floorPart.val false y)) fun y => X'.B.u (X'.floorPart.val false y))
    (hu₂ : ∀ v, u₂ (J₂ v) = (ChartData.partVar pt hs true).rot (u₂ v)) (hu₁ : ∀ v, u₁ (J₁ v) = (ChartData.partVar pt hs false).rot (u₁ v)) (hf₂ : ∀ v, f₂ (I₂ v) = partRot (X'.floorPart.choice D true) (fun y => ¬pF true y) (f₂ v)) (hf₁ : ∀ v, f₁ (I₁ v) = partRot (X'.floorPart.choice D false) (fun y => ¬pF false y) (f₁ v))
    {κK : Orientation.Or (Orientation.zK K)} (hκ : Orientation.conjOr ζK (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (Orientation.zK_equiv ζK) κK = vcx (rotK_sq (IfacePair X'.B)))
    -- (5)
    (h5 : S.VarInput 𝒱 c c' α hpF hs s₂ s₁ pt D hD hp0 u₂ u₁ f₂ f₁ ζK s A (hW := hW))
    -- (6)
    {q₂ : Orientation.Or T₂} {q₁ : Orientation.Or T₁} {m : ℕ} (h6 : S.NeckInput 𝒱 c c' α s₂ s₁ s sF M h₀ κK q₂ q₁ m (β := β) (hW := hW) (p := p))
    -- (7) the floors are the curves and the trivial cylinders
    {Au : L₂ ≃L[ℝ] (XX bu × CC)} {Gu : F₂ ≃L[ℝ] (WW bu × DD)} {Av : L₁ ≃L[ℝ] (XX bv × CC')} {Gv : F₁ ≃L[ℝ] (WW bv × DD')} {Cu : FredholmOp CC DD} {Cv : FredholmOp CC' DD'}
    (nu : Orientation.Near Au Gu s₂.op (Orientation.prodOp Tu Cu)) (nv : Orientation.Near Av Gv s₁.op (Orientation.prodOp Tv Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) {ku kv : ℕ}
    -- (8) their orientations
    (h₂ : Orientation.glue nu (Orientation.levelOr s₂ Orientation.lineK (Orientation.constrOr c₂ B₂ (Orientation.sumK (vcx j₂) (vcx i₂)) ((X'.partCon 𝒜' true).conOr ht₂) q₂)) = Orientation.sgn ku (Orientation.sumRay ou (Orientation.unitOr iu)))
    (h₁ : Orientation.glue nv (Orientation.levelOr s₁ Orientation.lineK (Orientation.constrOr c₁ B₁ (Orientation.sumK (vcx j₁) (vcx i₁)) ((X'.partCon 𝒜' false).conOr ht₁) q₁)) = Orientation.sgn kv (Orientation.sumRay ov (Orientation.unitOr iv)))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hcoord : BlockData.IsFloorCoord (X := XX) (W := WW) (C := CC × CC') (D := DD × DD') 𝔅 bu bv (Orientation.faceE (t.trans s) Au Av) (Orientation.faceF (k.trans sF) Gu Gv) T₀.1 (Orientation.prodOp Cu Cv).1 ρ₀)
    -- (9) the words
    (hr : (-1 : ℚ) ^ (m + (ku + kv)) = r) : BlockInputs 𝔅 bu bv T₀ Tu Tv ox ou ov r := by
  obtain ⟨Kc, Θ, N, aL, hI, hRe, δv, lev, κ, hκ0, hT, hfl⟩ := h.exists_data hW' hpF hs j₂ j₁ i₂ i₁ pt D hD hp0 u₂ u₁ f₂ f₁ ζK (ha := ha) (hF := hF) hsec hR 𝒜' hr0 hu hp2 h' ht₂ ht₁ hu₂ hu₁ hf₂ hf₁ hκ h5
  exact BlockInputs.of_chart_ex n nT hV hNe M h₀ hw hRe hT hfl (h6 _ _ _ _ hI _ lev κ hκ0) nu nv iu iv h₂ h₁ hρ₀ hcoord hr

end All

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "blockInputs_of_break"
