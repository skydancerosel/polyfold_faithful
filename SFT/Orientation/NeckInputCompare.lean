import SFT.Orientation.NeckFaceValue
import SFT.Orientation.FaceData
import SFT.Orientation.NeckFaceCompare

/-!
# The sign of the necks from the comparison at a glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`CentreSetup.neckInput_of_compare`**: if, for all coordinates at `y`, the glued surface is compared with the building with two floors (operator, forms, conditions at points, levels, constraints), then `CentreSetup.NeckInput` holds, with the sign of the reading of the orientation in the chart.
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
variable {R R' X₁ X₂ V : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R'] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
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


-- the glued surface in the chart `X'`, with its map, and the operators of the building
variable {𝒜 : Ambient J (emC X'.L)} {S' : MapOn X'} {e : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2).Iso S.T.i.X.Srf} {r : ℝ} (he : S'.IsoTo S.T.i.X e r) (h' : S'.2.1.IsSmoothCylMap J.Jtilde S'.2.2.1 S'.2.2.2) [Fintype S'.2.1.Γ] [DecidableEq S'.2.1.Γ]
  {EE FF G₀ H₀ : Type} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup FF] [NormedSpace ℝ FF] [CompleteSpace FF] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : FF ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {Φ : FredholmOp G₀ H₀} {A : EE ≃L[ℝ] (R × G₀)} {Γ : FF ≃L[ℝ] (R' × H₀)} {L₀ T₀ : FredholmOp EE FF} {M : Orientation.PathNear A Γ L₀ (SFT.Orientation.prodOp Df Φ)}
  {G M₀ A₀ W : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup M₀] [NormedSpace ℝ M₀] [FiniteDimensional ℝ M₀] [CompleteSpace M₀] [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [CompleteSpace A₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]

omit [IsEmpty (FloorNode X'.B)] [∀ i, Fintype (X'.floorPart.sys i).Γ] in
set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms at the glued surface and at the chart centred at it
/-- **`NeckInput` from the comparison of the glued surface with the building.** `Lq` is the operator at the end of the path `P`, `cE` are the forms of the stabilization `𝒮` at the building and `cond u` its conditions on the common elements. For all coordinates at `y`, `Hc` gives a level and the five relations of `CentreSetup.map_stack`. -/
theorem CentreSetup.neckInput_of_compare (hp0 : ∀ x, ¬p x) (h₀ : IsIso Φ) (𝔰 : SliceSplit s₂ s₁ s G M₀) (hT : ∀ u, IsCommon s₂ s₁ 0 0 u → (matchOp T₁ T₂).1 (twoSec s₂ s₁ 0 0 u) = valE sF (T₀.1 (s.symm (0, u))))
    {P : C(unitInterval, FredholmOp EE FF)} {Lq : EE →L[ℝ] FF} (hP1 : (P 1).1 = Lq) (hM : ∀ t, IsCompactOperator fun x => (P t).1 x - (M.path t).1 x)
    {𝒮 : Stab ((E₁ × E₂) × K) (F₁ × F₂) A₀ (W × ((ℝ × ℝ) × ((∀ z : {z : X'.K.pts // X'.isUpper (X'.floorLev.fl z.1) = true}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ)) × (∀ z : {z : X'.K.pts // X'.isUpper (X'.floorLev.fl z.1) = false}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ)))))} (h𝒮 : 𝒮.Good (matchOp T₁ T₂)) (hB : ∀ m, (𝒮.π m).2 = (𝔰.e' m).2)
    {cE : A₀ → FF} (hcE : ∀ x, (valE sF).symm (𝒮.c x) = cE x) {cond : L₂ × L₁ → W × ((ℝ × ℝ) × ((∀ z : {z : X'.K.pts // X'.isUpper (X'.floorLev.fl z.1) = true}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ)) × (∀ z : {z : X'.K.pts // X'.isUpper (X'.floorLev.fl z.1) = false}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ))))} (hcond : ∀ u, IsCommon s₂ s₁ 0 0 u → 𝒮.π (twoSec s₂ s₁ 0 0 u) = cond u)
    {ϖ : G →L[ℝ] W} (h₁ : (𝒮.addK 𝔰.e' ϖ).Good (matchOp T₁ T₂)) (hϖ : ∀ o, Stab.read h₁ o = Stab.read h𝒮 o) {k : (((𝒮.addK 𝔰.e' ϖ).cutK 𝔰.e' (valE sF)).extK 𝔰.e).Good T₀} (hP : GoodAlong T₀ P (((𝒮.addK 𝔰.e' ϖ).cutK 𝔰.e' (valE sF)).extK 𝔰.e) k)
    {l' : List S'.2.1.Γ} (hn : l'.Nodup) (hn' : ∀ x, x ∈ l') (hl : S.l.map Subtype.val = l'.map fun x => e.φ x.1)
    {𝒮₀ : Stab ((sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 h').sp 2 le_rfl) 0) A₀ (W × ((ℝ × ℝ) × ((∀ z : {z : X'.K.pts // X'.isUpper (X'.floorLev.fl z.1) = true}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ)) × (∀ z : {z : X'.K.pts // X'.isUpper (X'.floorLev.fl z.1) = false}, RN (X'.K.type z.1).d × (Fin (levN X' z.1) → ℝ)))))} {κK : Or (zK K)} {q₂ : Or T₂} {q₁ : Or T₁} {Pm : ℕ → Prop}
    (hr : ∃ m, Pm m ∧ ∀ h'' : 𝒮₀.Good (floorSec 𝒜 h' (he.pull 𝒜 h' S.h S.𝒪).hasOrbitEnds (le_refl 2) 0), Stab.read h'' (Orientation.sgn m (mapOr 𝒜 h' (le_refl 2) (he.uses 𝒜 h' S.h S.uses) hn hn')) = Stab.read h𝒮 (stackMatchOr κK q₂ q₁))
    (Hc : ∀ Kc Θ N aL, S.IsCoord 𝒱 hW c c' α Kc Θ N aL → ∃ lev' : X₁ →L[ℝ] ℝ,
      ((∀ u, IsCommon s₂ s₁ 0 0 u → ((S.yCut C hc j c' p).incl (Θ.symm (sliceGlue (S.yFloor C hc j 𝒱 hW c) s A aL u).1)).1 = 0) →
        ∀ {g : (MultiDisks.glued X'.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2).S → ℝ × (Fin X'.N → ℝ) →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)} {𝔤 : ((mapBundle 𝒜 h').sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0} {𝔞 : (sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0} {𝔞' : (sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] (((sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({x // p x} → ℝ × ℝ))}
          (_ : ∀ z ∉ S'.2.1.pts, ∀ s v, g z (s, tanMap E (emC X'.L) (S'.2.2.2 z) v) = (s, tanMap E (emC S.T.i.X.L) (S'.2.2.2 z) v)) (_ : ∀ ξ z w, (mapBundle S.𝒜 S.h).ev le_rfl 0 (e.φ z) (𝔤 ξ) (e.D z w) = g z ((mapBundle 𝒜 h').ev le_rfl 0 z ξ w))
          (_ : ∀ v z, sev (isMatched_mapBundle S.𝒜 S.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 (e.φ z) (𝔞 v) = g z (sev (isMatched_mapBundle 𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0 z v)) (_ : ∀ v, 𝔞' v = (𝔞 v, 0)),
          (∀ u, IsCommon s₂ s₁ 0 0 u → ∀ z, 𝔞' z = gluedSec (S.yFloor C hc j 𝒱 hW c) s (S.yCut C hc j c' p) A Θ aL u →
            𝔤 ((floorSec 𝒜 h' (he.pull 𝒜 h' S.h S.𝒪).hasOrbitEnds (le_refl 2) 0).1 z) = S.brkG β (Γ (Lq (s.symm (0, u)))).1 ∧ Φ.1 (A (s.symm (0, u))).2 = (Γ (Lq (s.symm (0, u)))).2) ∧
          (∀ x, S.brkG β (Γ (cE x)).1 = 𝔤 (𝒮₀.c x) ∧ (Γ (cE x)).2 = 0) ∧
          (∀ x z, 𝔞' z = gluedSec (S.yFloor C hc j 𝒱 hW c) s (S.yCut C hc j c' p) A Θ aL (𝔰.y x) → (𝒮₀.π z).1 = (cond (𝔰.y x)).1 + ϖ x) ∧
          (∀ x, ((S.yCut C hc j c' p).incl (Θ.symm x)).1 = 0 → ∀ z, 𝔞' z = ((S.yCut C hc j c' p).incl (Θ.symm x)).2 → (𝒮₀.π z).2.1 = (((S.yFloor C hc j 𝒱 hW c).toE x).1 + lev' x, ((S.yFloor C hc j 𝒱 hW c).toE x).1)) ∧
          ∀ z, (X'.glueN fun z => X'.isUpper (X'.floorLev.fl z.1)) (𝒮₀.π z).2.2 = S.endFree C S.D₀ hc j (NeckVars X'.𝓕 p₀') p (0, 𝔞' z)) ∧
      (∀ u : L₂ × L₁, lev' (sliceGlue (S.yFloor C hc j 𝒱 hW c) s A aL u).1 = 0) ∧ lev' ((S.yFloor C hc j 𝒱 hW c).shift 1) = 0 ∧ 0 < lev' ((S.yFloor C hc j 𝒱 hW c).incl (aL (A (s.symm (1, 0))).1))) :
    ∃ m, Pm m ∧ S.NeckInput 𝒱 c c' α s₂ s₁ s sF M h₀ κK q₂ q₁ m (β := β) (hW := hW) (p := p) := by
  subst hP1
  obtain ⟨m, hm, hr⟩ := hr
  refine ⟨m, hm, fun Kc Θ N aL hco δv lev κ hκ A₁ Γ₁ Q hG => ?_⟩
  refine (Hc Kc Θ N aL hco).elim fun lev' H1 => ?_
  have H0 := S.map_stack (A₀ := A₀) (W := W) (c' := (S.yCut C hc j c' p)) (d := (S.yFloor C hc j 𝒱 hW c)) (Θ := Θ) (b := aL) (g₁ := S.brkG β) (δN := X'.glueN fun z => X'.isUpper (X'.floorLev.fl z.1)) he h' p hp0 h₀ 𝔰 hT hM h𝒮 hB h₁ hϖ hP hn hn' hl (κK := κK) (q₂ := q₂) (q₁ := q₁) (𝒮₀ := 𝒮₀) (Pm := fun m' => m' = m)
  refine (H0 ⟨m, rfl, hr⟩).elim fun m' H3 => ?_
  have H := H3.2
  rw [← H3.1]
  refine H lev' (fun hvar g 𝔤 𝔞 𝔞' hg h𝔤 h𝔞 h𝔞' => ?_) H1.2.1 H1.2.2.1 H1.2.2.2 hκ Q hG
  have a := H1.1 hvar hg h𝔤 h𝔞 h𝔞'
  refine ⟨a.1, fun x => ?_, fun x z hz => ?_, a.2.2.2.1, a.2.2.2.2⟩
  · rw [hcE]; exact a.2.1 x
  · rw [hcond _ (𝔰.common x)]; exact a.2.2.1 x z hz

end All

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "neckInput_of_compare"
