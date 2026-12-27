import SFT.Orientation.VariationsFaceGamma
import SFT.Orientation.VariationsFaceSigma

/-!
# The variations, the constants and the levels of the glued elements near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

* `CentreSetup.NearFaceCon.isFloorGluing_of`: the relations `IsFloorGluing` from a linear family `G` of glued elements, with the isomorphisms `γ`, `σ` for its variations and its constants.
* **`CentreSetup.NearFaceCon.isFloorGluing`**: the family `G` is the one of `exists_linear_glued`, `γ` is the isomorphism of `exists_gammaFloors` and `σ` is `sigmaFloors`; what is left are relations between the elements of the two floors and the directions at the centre.

The constants at the interface are compared in the coordinate `ζ = b + i A λ` of `cstRead`, by the isomorphism `ζK`.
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
-- the two floors, `2` the upper and `1` the lowest one; `Uᵢ` variations of the domain, `Pᵢ` constants at the free ends, `K` constants at the interface
variable {E₂ E₁ K F₂ F₁ U₂ P₂ U₁ P₁ N₂ N₁ Y₂ Y₁ L₂ L₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [FiniteDimensional ℝ U₂] [CompleteSpace U₂] [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] [FiniteDimensional ℝ P₂] [CompleteSpace P₂]
  [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [FiniteDimensional ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [FiniteDimensional ℝ P₁] [CompleteSpace P₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₁ : (U₁ × P₁) →L[ℝ] F₁} {B₂ : (U₂ × P₂) →L[ℝ] F₂} {e₂ : ((U₂ × P₂) × (E₂ × K)) →L[ℝ] N₂} {e₁ : ((U₁ × P₁) × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁}
-- the chart centred at `y`, with the constraints which are kept, and the glued surface with all constraints
variable {EE R G₀ G' H' N' X₁ X₂ L V : Type} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
  [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V} {D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u}
  {Dg : FredholmOp X₁ H'} {d : ShiftSplit Dg ℝ L} {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {A : EE ≃L[ℝ] (R × G₀)} {Θ : X₂ ≃L[ℝ] X₁} {aL : R ≃L[ℝ] L} {lev : X₁ →L[ℝ] ℝ} {v₀ : X₁ × G₀}
  {p : (endSystem δ S.T.i.X.hB).Γ → Prop} [DecidablePred p] {e' : ((NeckVars X'.𝓕 p₀' × ({x // ¬p x} → ℝ × ℝ)) × G') →L[ℝ] N'}
  {κ : Type} [Fintype κ] {per cov : κ → ℝ} (hper : ∀ z, 0 < per z) (hcov : ∀ z, 0 < cov z)

/-- **The isomorphism `δ`** for the constants `K` at the interface, read in the coordinates `ζ` by `ζK`. -/
def glueDeltaK (ζK : K ≃L[ℝ] (κ → ℝ × ℝ)) {V' C' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] (γ : ((U₂ × U₁) × (κ → ℝ × ℝ)) ≃L[ℝ] V') (σ : (P₂ × P₁) ≃L[ℝ] C') (τ : V' →L[ℝ] C') :
    (((U₂ × P₂) × (U₁ × P₁)) × K) ≃L[ℝ] (V' × C') := ((ContinuousLinearEquiv.refl ℝ ((U₂ × P₂) × (U₁ × P₁))).prodCongr ζK).trans (glueDelta hper hcov γ σ τ)

/-- **The relations of the variations from a linear family of glued elements.** `G x` are elements of the glued family which satisfy the constraints at all points of `X'` and are related to the glued elements `floorGlueFam … x` of the chart at `y`. Their variations are `γ` of the variations of the floors and the difference of the constants
at the interface, their constants are `σ` of the constants of the floors at the free ends. Then the first three relations of `IsFloorGluing` hold with the isomorphism `glueDeltaK` for `(1 + R) ∘ γ` and `σ`. -/
theorem CentreSetup.NearFaceCon.isFloorGluing_of (h : S.NearFaceCon C hc j) (G : (Y₂ × Y₁) →ₗ[ℝ] NeckVars X'.𝓕 p₀' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2))
    {c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h D₀' (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h D₀' (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂}
    {c'' : ConstraintCut e' X₂} (hc'' : ∀ x, (c''.incl x).1 = (endSort S.𝒜 S.h (le_refl 2) 0 p (NeckVars X'.𝓕 p₀') (c'.incl x)).1)
    (hr : ∀ x, IsRelated S.𝒜 S.h D₀' D₀' (le_refl 2) 0 S.T.i.X.B.special C.glVar 𝒱 (S.glLevels C hc j) (G x) (c.incl (floorGlueFam s₂ s₁ d s A aL v₀.1 x)) 1)
    (hl : ∀ x, (G x).1 = 0 → (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (c.incl (floorGlueFam s₂ s₁ d s A aL v₀.1 x)).2 = (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (G x).2)
    (h₁ : ∀ x, (S.glCon C hc X'.keptF_subset X'.lev_keptF j).con 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (G x).2 = 0) (h₁' : ∀ x, (S.glFree C X'.cylF X'.cylF_subset).con S.𝒜 S.h D₀' (le_refl 2) 0 (G x).2 = 0)
    {Kc : NeckVars X'.𝓕 p₀' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 C.glVar (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1))
    (hK : ∀ v (Y : S.T.i.X.Srf.S → E2), SmoothVectorField Y → (∀ x ∈ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt, Y x = 0) → IsDbar S.T.i.X.Srf.j Y (C.glVar.A v - 𝒱.A (DomainVar.proj 𝒱 C.glVar v)).val →
      ∀ p, (S.glFree C X'.cylF X'.cylF_subset).con S.𝒜 S.h D₀' (le_refl 2) 0 (Kc v) p = (S.glFree C X'.cylF X'.cylF_subset).tan (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u p ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J ((S.glFree C X'.cylF X'.cylF_subset).pt p) (Y ((S.glFree C X'.cylF X'.cylF_subset).pt p))))
    (ζK : K ≃L[ℝ] (κ → ℝ × ℝ)) (γ : ((U₂ × U₁) × (κ → ℝ × ℝ)) ≃L[ℝ] NeckVars X'.𝓕 p₀') (σ : (P₂ × P₁) ≃L[ℝ] ({x // ¬p x} → ℝ × ℝ))
    (hγ : ∀ x, (G x).1 = γ (((c₂.incl x.1).1.1, (c₁.incl x.2).1.1), neckScale per cov hper hcov (ζK ((c₂.incl x.1).2.2 - (c₁.incl x.2).2.2)))) (hσ : ∀ x, (endSplit p (G x).2.1).1 = σ ((c₂.incl x.1).1.2, (c₁.incl x.2).1.2))
    (onto : ∀ (n₂ : N₂) (n₁ : N₁), ∃ m : (E₁ × E₂) × K, e₂ (0, (m.1.2, m.2)) = n₂ ∧ e₁ (0, (m.1.1, m.2)) = n₁) (l1 : ∀ y : L₂ × L₁, lev (sliceGlue d s A aL y).1 = 0) (l2 : lev (d.shift 1) = 0) (l3 : 0 < lev v₀.1) (l4 : 0 < lev (d.incl (aL (A (s.symm (1, 0))).1))) :
    ∃ Ra : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀', IsAnchorMap 𝒱 C.glVar (S.glFree C X'.cylF X'.cylF_subset) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u Ra ∧ ∃ (_ : ∀ t : unitInterval, ∀ v, v + (t : ℝ) • Ra v = 0 → v = 0) (hi : ∀ v, v + Ra v = 0 → v = 0) (τ : NeckVars X'.𝓕 p₀' →L[ℝ] ({x // ¬p x} → ℝ × ℝ)),
      IsFloorGluing s₂ s₁ d s c'' A Θ aL (glueDeltaK hper hcov ζK (γ.trans (addOne Ra hi)) σ τ) lev v₀ := by
  obtain ⟨Ra, hR, ht, hi, τ, hτ⟩ := CentreSetup.NearFaceCon.exists_glueDelta hper hcov h G (floorGlueFam s₂ s₁ d s A aL v₀.1) hr hl h₁ h₁' hΘ hK p
    (fun x => (((c₂.incl x.1).1, (c₁.incl x.2).1), ζK ((c₂.incl x.1).2.2 - (c₁.incl x.2).2.2))) γ σ hγ hσ
  exact ⟨Ra, hR, ht, hi, τ, isFloorGluing_of_floorGlueFam (fun x => (hc'' _).trans (hτ x)) onto l1 l2 l3 l4⟩

/-! ## 2. The family of the glued elements in the directions at `y` -/

section Directions

/-- The constants at all ends as a family over the ends with `¬ p`, if no end has `p`. -/
def allFree {Γ : Type} [Finite Γ] {p : Γ → Prop} (hp0 : ∀ x, ¬p x) : (Γ → ℝ × ℝ) ≃L[ℝ] ({x // ¬p x} → ℝ × ℝ) := (LinearEquiv.funCongrLeft ℝ (ℝ × ℝ) (Equiv.subtypeUnivEquiv hp0)).toContinuousLinearEquiv

theorem allFree_eq {Γ : Type} [Fintype Γ] {p : Γ → Prop} [DecidablePred p] (hp0 : ∀ x, ¬p x) (c : Γ → ℝ × ℝ) : allFree hp0 c = (endSplit p c).1 := rfl

variable [IsEmpty (FloorNode X'.B)] [∀ i, Fintype (X'.floorPart.sys i).Γ] {pF : ∀ i, (X'.floorPart.sys i).Γ → Prop} (hpF : ∀ i (y : (X'.floorPart.sys i).Γ), pF i y ↔ X'.floorPart.val i y.1 ∉ X'.B.neg ∪ X'.B.pos)
  {𝒲 : DomainVar X'.Srf.j {x : X'.Srf.S | x.2 ∈ (markedPieces X'.B X'.P x.1).Z} X'.𝓕.DefPar} (hs : 𝒲.IsDivided X'.floorPart)

/-- The constants of the direction `t` at the free ends of the part `i`, with the shift of the floor relative to the floor `j`. -/
def freeCst (j : Fin (X'.B.top + 1)) (p₀' t : X'.Sp 0) (i : Bool) (y : {y : (X'.floorPart.sys i).Γ // ¬pF i y}) : ℝ × ℝ :=
  let z := ChartData.freeParts hpF ⟨i, y⟩
  ((endConst (ZSp.par t.1.2.2) (.inr (.inr z))).1 + (X'.shDer p₀'.1.1 (flo X'.hB z.1) t.1.1 - X'.shDer p₀'.1.1 j t.1.1), (endConst (ZSp.par t.1.2.2) (.inr (.inr z))).2)

set_option maxHeartbeats 1600000 in
/-- **The relations of `IsFloorGluing` for the glued elements near a face**, in the form of the elements of the two floors. `Dir x` is a direction at `y` whose variables are related to `floorGlueFam … x`, that is, they are equal up to the choices and a shift of the whole surface, and `t = Df(Dir x)` the direction at the centre `x` of `X'`. The hypotheses compare `t` with the elements of the floors:
`hv` for the variations of the domain, `u₂`, `u₁` and `f₂`, `f₁` name the spaces of the floors, `hz` for the constants at the interface in the coordinates `ζ`, `hf₂`, `hf₁` for the constants at the free ends. The isomorphism `γ` is complex linear, and `σ` is `sigmaFloors`, for the choice `D` at the ends of `X'` and `S.D₀` at `y`. At the free ends the level of `floorGlueFam … x` at the anchor of the floor `j` is added, so for the common shift of both floors, where `t = 0`, both sides are `(1, 0)`.
The relations of the levels (`l1`–`l4`) and the surjectivity `onto` are hypotheses. The set of the necks may be empty. -/
theorem CentreSetup.NearFaceCon.isFloorGluing (h : S.NearFaceCon C hc j) (hr0 : ∀ l, 0 < p₀'.1.1 l) (pt : ∀ i, (X'.floorPart.surf i).S) (hcl : ∀ v, General.H1.mk X'.Srf.j {x : X'.Srf.S | x.2 ∈ (markedPieces X'.B X'.P x.1).Z} (𝒲.A v) = General.H1.mk X'.Srf.j {x : X'.Srf.S | x.2 ∈ (markedPieces X'.B X'.P x.1).Z} (X'.𝓕.domainVar.A v))
    (hB : ∀ m, X'.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (D : PunctChoice (endSystem δ X'.hB) J X'.B.a X'.B.u) (hD : ∀ z : FreePunct X'.B, (D ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A ≠ 0) (hp0 : ∀ x, ¬p x)
    {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q))
    (u₂ : U₂ ≃L[ℝ] 𝒲.partV X'.floorPart true) (u₁ : U₁ ≃L[ℝ] 𝒲.partV X'.floorPart false) (f₂ : P₂ ≃L[ℝ] ({y : (X'.floorPart.sys true).Γ // ¬pF true y} → ℝ × ℝ)) (f₁ : P₁ ≃L[ℝ] ({y : (X'.floorPart.sys false).Γ // ¬pF false y} → ℝ × ℝ))
    {c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂}
    {c'' : ConstraintCut e' X₂} (hc'' : ∀ x, (c''.incl x).1 = (endSort S.𝒜 S.h (le_refl 2) 0 p (NeckVars X'.𝓕 p₀') (c'.incl x)).1)
    {Kc : NeckVars X'.𝓕 p₀' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 C.glVar (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1))
    (hK : ∀ v (Y : S.T.i.X.Srf.S → E2), SmoothVectorField Y → (∀ x ∈ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt, Y x = 0) → IsDbar S.T.i.X.Srf.j Y (C.glVar.A v - 𝒱.A (DomainVar.proj 𝒱 C.glVar v)).val →
      ∀ p, (S.glFree C X'.cylF X'.cylF_subset).con S.𝒜 S.h S.D₀ (le_refl 2) 0 (Kc v) p = (S.glFree C X'.cylF X'.cylF_subset).tan (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u p ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J ((S.glFree C X'.cylF X'.cylF_subset).pt p) (Y ((S.glFree C X'.cylF X'.cylF_subset).pt p))))
    (ζK : K ≃L[ℝ] (IfacePair X'.B → ℝ × ℝ)) (Dir : (Y₂ × Y₁) →ₗ[ℝ] S.Src 0) (hDir : ∀ x, IsRelated S.𝒜 S.h S.D₀ S.D₀ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 (S.glLevels C hc j) (S.var N (Dir x)) (c.incl (floorGlueFam s₂ s₁ d s A aL v₀.1 x)) 1)
    (v : (Y₂ × Y₁) → ∀ i, 𝒲.partV X'.floorPart i) (hv : ∀ x, DomainVar.partE hs (v x) = (S.dtrG C (S.Dgc (Dir x))).2) (hv₂ : ∀ x, u₂ (c₂.incl x.1).1.1 = v x true) (hv₁ : ∀ x, u₁ (c₁.incl x.2).1.1 = v x false)
    (hz : ∀ x z, ζK ((c₂.incl x.1).2.2 - (c₁.incl x.2).2.2) z = (deriv Neck.expProfile (p₀'.1.1 (ifaceIdx X'.hB z)) * (S.dtrG C (S.Dgc (Dir x))).1.1 (ifaceIdx X'.hB z) + ((ifPar X'.hB z (S.dtrG C (S.Dgc (Dir x))).1.2.2).2.1 - (ifPar X'.hB z (S.dtrG C (S.Dgc (Dir x))).1.2.2).1), perOf X'.B z.1.1 * (ifPar X'.hB z (S.dtrG C (S.Dgc (Dir x))).1.2.2).2.2.2))
    (hf₂ : ∀ x y, f₂ (c₂.incl x.1).1.2 y = freeCst hpF j p₀' (S.dtrG C (S.Dgc (Dir x))) true y + ((S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl (floorGlueFam s₂ s₁ d s A aL v₀.1 x)).2 0, 0))
    (hf₁ : ∀ x y, f₁ (c₁.incl x.2).1.2 y = freeCst hpF j p₀' (S.dtrG C (S.Dgc (Dir x))) false y + ((S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl (floorGlueFam s₂ s₁ d s A aL v₀.1 x)).2 0, 0))
    (onto : ∀ (n₂ : N₂) (n₁ : N₁), ∃ m : (E₁ × E₂) × K, e₂ (0, (m.1.2, m.2)) = n₂ ∧ e₁ (0, (m.1.1, m.2)) = n₁) (l1 : ∀ y : L₂ × L₁, lev (sliceGlue d s A aL y).1 = 0) (l2 : lev (d.shift 1) = 0) (l3 : 0 < lev v₀.1) (l4 : 0 < lev (d.incl (aL (A (s.symm (1, 0))).1))) :
    ∃ γ : ((𝒲.partV X'.floorPart true × 𝒲.partV X'.floorPart false) × (IfacePair X'.B → ℝ × ℝ)) ≃L[ℝ] NeckVars X'.𝓕 p₀', (∀ v w x, γ (((ChartData.partVar pt hs true).rot v, (ChartData.partVar pt hs false).rot w), rotK _ x) = C.glVar.rot (γ ((v, w), x))) ∧
      ∃ Ra : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀', IsAnchorMap 𝒱 C.glVar (S.glFree C X'.cylF X'.cylF_subset) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u Ra ∧ ∃ (_ : ∀ t : unitInterval, ∀ v, v + (t : ℝ) • Ra v = 0 → v = 0) (hi : ∀ v, v + Ra v = 0 → v = 0) (τ : NeckVars X'.𝓕 p₀' →L[ℝ] ({x // ¬p x} → ℝ × ℝ)),
        IsFloorGluing s₂ s₁ d s c'' A Θ aL (glueDeltaK (per := fun z : IfacePair X'.B => perOf X'.B z.1.1) (cov := fun z : IfacePair X'.B => perOf X'.B z.1.1) (fun z : IfacePair X'.B => perOf_pos (B := X'.B) z.1.1) (fun z : IfacePair X'.B => perOf_pos (B := X'.B) z.1.1) ζK ((((u₂.prodCongr u₁).prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans γ).trans (addOne Ra hi)) (((f₂.prodCongr f₁).trans (S.sigmaFloors C hpF D hD S.D₀)).trans (allFree hp0)) τ) lev v₀ := by
  have hr1 : ∀ l, p₀'.1.1 l ≠ 0 := fun l => (hr0 l).ne'
  obtain ⟨γ, hγ1, hγ2⟩ := ChartData.exists_gammaFloors C hr0 pt hs hcl
  obtain ⟨G, hG⟩ := h.exists_linear_glued hr1 S.D₀ hN
  have hsub := S.subsingleton_floor
  have hno := S.notMem_glLevels_cyl C hc j
  let _ : Unique (Fin (S.T.i.X.B.top + 1)) := ⟨⟨0⟩, fun _ => hsub.elim _ _⟩
  -- the elements of the glued family with the levels of the elements of the chart
  let μ : (Y₂ × Y₁) →ₗ[ℝ] (Fin (S.T.i.X.B.top + 1) → ℝ) := ((S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2)).toLinearMap ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ c.incl.toLinearMap ∘ₗ floorGlueFam s₂ s₁ d s A aL v₀.1
  let sh := floorShiftMap S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glLevels C hc j)
  let G' : (Y₂ × Y₁) →ₗ[ℝ] NeckVars X'.𝓕 p₀' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2) := G ∘ₗ Dir + LinearMap.inr ℝ _ _ ∘ₗ sh.toLinearMap ∘ₗ μ
  have g1 : ∀ x, (G' x).1 = (G (Dir x)).1 := fun x => add_zero _
  have g2 : ∀ x, (G' x).2 = (G (Dir x)).2 + sh (μ x) := fun x => rfl
  have g3 : ∀ x, IsRelated S.𝒜 S.h S.D₀ S.D₀ (le_refl 2) 0 S.T.i.X.B.special C.glVar C.glVar (S.glLevels C hc j) (G' x) (G (Dir x)) 1 := fun x => by
    refine ⟨-μ x, isRelatedBy_of_values (congrArg C.glVar.A (g1 x)) fun y hy => ?_⟩
    rw [g2, map_add, reps_floorShift S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glLevels C hc j) (μ x) y hy, FloorLevels.cylF_notMem _ _ (hno y), smul_zero, sub_zero, map_neg, Pi.neg_apply, add_neg_cancel_right]
  refine ⟨γ, hγ1, CentreSetup.NearFaceCon.isFloorGluing_of _ _ h G' hc'' (fun x => ((g3 x).trans (hG (Dir x)).2.1).trans (hDir x)) (fun x _ => ?_) (fun x => ?_) (fun x => ?_) hΘ hK ζK (((u₂.prodCongr u₁).prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans γ)
    (((f₂.prodCongr f₁).trans (S.sigmaFloors C hpF D hD S.D₀)).trans (allFree hp0)) (fun x => ?_) (fun x => ?_) onto l1 l2 l3 l4⟩
  · rw [g2, map_add, (hG (Dir x)).2.2.2.2.1, zero_add]
    exact (lev_floorShift S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glLevels C hc j) (μ x)).symm
  · rw [g2, map_add, (hG (Dir x)).2.2.1, zero_add]
    exact conV_shift S.𝒜 S.h S.D₀ (le_refl 2) 0 (V := V) (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (μ x)
  · rw [g2, map_add, (hG (Dir x)).2.2.2.1, zero_add]
    exact freeCon_shift S.𝒜 S.h S.D₀ (le_refl 2) 0 (𝓁 := S.glLevels C hc j) (S.glFree C X'.cylF X'.cylF_subset) (μ x)
  · refine (g1 x).trans ((hG (Dir x)).1.trans ((hγ2 _ (v x) (hv x)).trans ?_))
    refine Eq.trans ?_ (congrArg₂ (fun a b => γ ((a, b), _)) (hv₂ x) (hv₁ x)).symm
    exact congrArg (fun k => γ ((v x true, v x false), neckScale _ _ _ _ k)) (funext fun z => (hz x z).symm)
  · have hw : ∀ p : S.Corr C, S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) p.1.2 (G' x).2) = X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc (Dir x))) + (-X'.shDer p₀'.1.1 j (S.dtrG C (S.Dgc (Dir x))).1.1 + μ x 0, 0) := fun p => by
      rw [g2, map_add, reps_floorShift S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glLevels C hc j) (μ x) _ (Corr.notMem_pts S C p), map_add, (hG (Dir x)).2.2.2.2.2.1 p]
      have e1 : (S.glLevels C hc j).shiftF (Fin S.T.i.X.N) (μ x) p.1.2 = (μ x 0, 0) := Prod.ext (congrArg (μ x) (hsub.elim _ _)) rfl
      rw [e1, CentreSetup.cvG_shift, add_assoc]
      have e3 : ∀ b m : ℝ, ((b, 0) : ℝ × RN X'.N) + (m, 0) = (b + m, 0) := fun b m => Prod.ext rfl (add_zero _)
      rw [e3]
    have e := CentreSetup.glued_const_eq hr1 S.D₀ (S.dtrG C (S.Dgc (Dir x))) _ hw (fun z => (D ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A) hD fun z => ChartData.slope_eq_period X' hB D (.inr (.inr z))
    refine (congrArg (allFree hp0) e).trans (congrArg (fun c => allFree hp0 (S.sigmaGl C S.D₀ _ hD c)) ?_)
    refine (ChartData.sigmaParts hpF).symm.injective (Eq.trans ?_ ((ChartData.sigmaParts hpF).symm_apply_apply _).symm)
    refine Eq.trans ?_ (congrArg₂ Prod.mk (funext (hf₂ x)) (funext (hf₁ x))).symm
    have e2 : ∀ a b s m : ℝ, a + (s + (-b + m)) = a + (s - b) + m := fun _ _ _ _ => by ring
    exact Prod.ext (funext fun y => Prod.ext (e2 _ _ _ _) (add_zero _).symm) (funext fun y => Prod.ext (e2 _ _ _ _) (add_zero _).symm)

end Directions

end All

end SFT
