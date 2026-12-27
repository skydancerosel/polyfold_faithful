import SFT.Orientation.VariationsFaceCon

/-!
# The variations and the constants of the glued elements near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

**`CentreSetup.NearFaceCon.exists_glueDelta`**: under the conditions of `NearFaceCon`, which hold near a face (`eventually_nearFaceCon`), the variations and the constants of the glued elements are `glueDelta ((1 + R) ∘ γ) σ τ` of the variations and the constants of the floors.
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
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)



variable {S C} {hc : S.T.i.X.floorLev.cyl = ∅} {j : Fin (X'.B.top + 1)} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V}
  {D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u} {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {U₁ U₂ C₁ C₂ : Type} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [FiniteDimensional ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [FiniteDimensional ℝ U₂] [CompleteSpace U₂]
  [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [FiniteDimensional ℝ C₁] [CompleteSpace C₁] [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [FiniteDimensional ℝ C₂] [CompleteSpace C₂]
  {κ : Type} [Fintype κ] {per cov : κ → ℝ} (hper : ∀ z, 0 < per z) (hcov : ∀ z, 0 < cov z)

/-- **The variations and the constants of the glued elements at a building near the face are given by `δ`.** `G` is a linear family of elements of the glued family which satisfy the constraints at all points of `X'`, `ξ` the related elements of the chart with the constraints which are kept, and `Θ` the isomorphism which gives up the other constraints. If the variations and the constants of `G` are `γ` and `σ` of those of the floors, then the variations and the constants of `Θ⁻¹ ξ` are `glueDelta ((1 + R) ∘ γ) σ τ`, with `1 + t R` injective for `0 ≤ t ≤ 1`; so `conjOr_glueDelta_anchor` applies. The set of matched ends `κ` may be empty. -/
theorem CentreSetup.NearFaceCon.exists_glueDelta (h : S.NearFaceCon C hc j) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (G : Y →ₗ[ℝ] NeckVars X'.𝓕 p₀' × Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2))
    {c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h D₀' (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h D₀' (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂} (ξ : Y →ₗ[ℝ] X₁)
    (hr : ∀ y, IsRelated S.𝒜 S.h D₀' D₀' (le_refl 2) 0 S.T.i.X.B.special C.glVar 𝒱 (S.glLevels C hc j) (G y) (c.incl (ξ y)) 1)
    (hl : ∀ y, (G y).1 = 0 → (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (c.incl (ξ y)).2 = (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (G y).2)
    (h₁ : ∀ y, (S.glCon C hc X'.keptF_subset X'.lev_keptF j).con 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) (G y).2 = 0) (h₁' : ∀ y, (S.glFree C X'.cylF X'.cylF_subset).con S.𝒜 S.h D₀' (le_refl 2) 0 (G y).2 = 0)
    {K : NeckVars X'.𝓕 p₀' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} {Θ : X₂ ≃L[ℝ] X₁} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 C.glVar (c'.incl x).1, (c'.incl x).2 + K (c'.incl x).1))
    (hK : ∀ v (Y : S.T.i.X.Srf.S → E2), SmoothVectorField Y → (∀ x ∈ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt, Y x = 0) → IsDbar S.T.i.X.Srf.j Y (C.glVar.A v - 𝒱.A (DomainVar.proj 𝒱 C.glVar v)).val →
      ∀ p, (S.glFree C X'.cylF X'.cylF_subset).con S.𝒜 S.h D₀' (le_refl 2) 0 (K v) p = (S.glFree C X'.cylF X'.cylF_subset).tan (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u p ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J ((S.glFree C X'.cylF X'.cylF_subset).pt p) (Y ((S.glFree C X'.cylF X'.cylF_subset).pt p))))
    (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p] (q : Y → ((U₁ × C₁) × (U₂ × C₂)) × (κ → ℝ × ℝ)) (γ : ((U₁ × U₂) × (κ → ℝ × ℝ)) ≃L[ℝ] NeckVars X'.𝓕 p₀') (σ : (C₁ × C₂) ≃L[ℝ] ({x // ¬p x} → ℝ × ℝ))
    (hγ : ∀ y, (G y).1 = γ (((q y).1.1.1, (q y).1.2.1), neckScale per cov hper hcov (q y).2)) (hσ : ∀ y, (endSplit p (G y).2.1).1 = σ ((q y).1.1.2, (q y).1.2.2)) :
    ∃ R : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀', IsAnchorMap 𝒱 C.glVar (S.glFree C X'.cylF X'.cylF_subset) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u R ∧ ∃ (_ : ∀ t : unitInterval, ∀ v, v + (t : ℝ) • R v = 0 → v = 0) (hi : ∀ v, v + R v = 0 → v = 0) (τ : NeckVars X'.𝓕 p₀' →L[ℝ] ({x // ¬p x} → ℝ × ℝ)),
      ∀ y, (endSort S.𝒜 S.h (le_refl 2) 0 p (NeckVars X'.𝓕 p₀') (c'.incl (Θ.symm (ξ y)))).1 = glueDelta hper hcov (γ.trans (addOne R hi)) σ τ (q y) := by
  obtain ⟨R, hR, hi⟩ := h.anchor 𝒱
  have hi' : ∀ v, v + R v = 0 → v = 0 := fun v hv => hi 1 zero_le_one le_rfl v (by rwa [one_smul])
  obtain ⟨τ, hτ⟩ := IsRelated.exists_glueDelta_anchor hper hcov S.𝒪.hasOrbitEnds G ξ hr rfl h.finite h.marked h.notMem h.hol h.trans h.transFree h.keptCyl hl h₁ h₁' h.freeCyl h.freeAnchor hΘ hK hR hi' p q γ σ hγ hσ
  exact ⟨R, hR, fun t => hi t t.2.1 t.2.2, hi', τ, hτ⟩

end All

end SFT
