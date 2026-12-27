import SFT.Orientation.VariationsFaceTheta
import SFT.Orientation.GlueLevelsAnchor
import SFT.Orientation.VariationsOnto
import SFT.Orientation.GluedConstraintOr
import SFT.Orientation.BreakCorr

/-!
# The levels of the glued elements near a face, and the constraints of the two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `y` be a building with one floor near a building with several floors, read in a chart `X'` centred there. For a direction at `y` let `t` be the direction at the centre `x` of `X'`, and `ṙ_l` its component in the parameter of the interface `l`.

* **`CentreSetup.NearFaceCon.levAnchor_related`**: the function `levAnchor` on the variables of the chart at `y` has the value `ds_{j_u}(ṙ) - ds_{j_v}(ṙ)` at every element which is related to the direction; `levAnchor_iface`: for the floors above and below the interface `l` this is `φ'(r_l) ṙ_l`, and `φ' < 0`.
* **`CentreSetup.NearFaceCon.levels_floorGlueFam`**: the four relations of the levels in `IsFloorGluing`: `levAnchor` is `0` on the glued slices and on the common shift, and positive on the glued shift of the upper floor and on the parameter which points to the face.
* **`ChartData.onto_floors`**: the condition `onto` of `IsFloorGluing` for the upper floors and the lowest floor of `X'`.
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

section Levels

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy₀}
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} {C : Perturbation.Change S.T.i.X X' hp' Φ₀}
  {hc : S.T.i.X.floorLev.cyl = ∅} {j : Fin (X'.B.top + 1)} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂}
  {Θ : X₂ ≃L[ℝ] X₁} {Kc : NeckVars X'.𝓕 p₀' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} {R : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀'} {μ : NeckVars X'.𝓕 p₀' →L[ℝ] (Fin (S.T.i.X.B.top + 1) → ℝ)}

/-- `ξ` is related to the variables of the direction `q` at `y`: they are equal up to the choices and a shift of the whole surface. -/
def CentreSetup.RelDir (S : CentreSetup a 𝔉 bp hy₀) {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀) (hc : S.T.i.X.floorLev.cyl = ∅) (j : Fin (X'.B.top + 1)) (N : S.Src 0 →L[ℝ] S.Src 0)
    (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V) (c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁) (q : S.Src 0) (ξ : X₁) : Prop :=
  IsRelated S.𝒜 S.h S.D₀ S.D₀ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 (S.glLevels C hc j) (S.var N q) (c.incl ξ) 1

variable (h : S.NearFaceCon C hc j) (hr : ∀ l, p₀'.1.1 l ≠ 0) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q))
  (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 C.glVar (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1))
  (hK : ∀ v (Y : S.T.i.X.Srf.S → E2), SmoothVectorField Y → (∀ x ∈ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt, Y x = 0) → IsDbar S.T.i.X.Srf.j Y (C.glVar.A v - 𝒱.A (DomainVar.proj 𝒱 C.glVar v)).val →
    ∀ p, (S.glFree C X'.cylF X'.cylF_subset).con S.𝒜 S.h S.D₀ (le_refl 2) 0 (Kc v) p = (S.glFree C X'.cylF X'.cylF_subset).tan (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u p ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J ((S.glFree C X'.cylF X'.cylF_subset).pt p) (Y ((S.glFree C X'.cylF X'.cylF_subset).pt p))))
  (hR : IsAnchorMap 𝒱 C.glVar (S.glFree C X'.cylF X'.cylF_subset) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u R) (hi : ∀ v, v + R v = 0 → v = 0) (i : Fin (S.T.i.X.B.top + 1))

include h hr hN hΘ hK hR

/-- **The difference of the levels at an element which is related to a direction** `q` at `y` is `ds_{j_u}(ṙ) - ds_{j_v}(ṙ)`, `ṙ` the component of the direction at `x` in the parameters of the interfaces. -/
theorem CentreSetup.NearFaceCon.levAnchor_related {ju jv : Fin (X'.B.top + 1)} (hμ : IsLevelMap 𝒱 C.glVar (S.glLevels C hc ju) (S.glLevels C hc jv) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u μ) {q : S.Src 0} {ξ : X₁} (hq : S.RelDir C hc j N 𝒱 c q ξ) :
    levAnchor c c' Θ (S.glLevels C hc ju) (S.glLevels C hc jv) R hi μ i ξ = X'.shDer p₀'.1.1 ju (S.dtrG C (S.Dgc q)).1.1 - X'.shDer p₀'.1.1 jv (S.dtrG C (S.Dgc q)).1.1 := by
  obtain ⟨G, hG⟩ := h.exists_linear_glued hr S.D₀ hN
  obtain ⟨-, g2, g3, g4, -, -, g7⟩ := hG q
  exact ((g2.trans hq).levAnchor_eq (𝒦 := S.glCon C hc X'.keptF_subset X'.lev_keptF j) (𝒦' := S.glFree C X'.cylF X'.cylF_subset) hi i rfl h.finite h.marked h.notMem h.hol h.trans h.transFree (Or.inl h.keptCyl) g3 g4 h.freeCyl h.freeAnchor hΘ hK hR hμ rfl rfl rfl rfl).trans (g7 ju jv i)

variable {l : Fin X'.B.top} (hμ : IsLevelMap 𝒱 C.glVar (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u μ)

include hμ

/-- For the floors above and below the interface `l` the difference is `φ'(r_l) ṙ_l`, `φ` the gluing profile. -/
theorem CentreSetup.NearFaceCon.levAnchor_iface {q : S.Src 0} {ξ : X₁} (hq : S.RelDir C hc j N 𝒱 c q ξ) :
    levAnchor c c' Θ (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) R hi μ i ξ = deriv Neck.expProfile (p₀'.1.1 l) * (S.dtrG C (S.Dgc q)).1.1 l :=
  (h.levAnchor_related hr hN hΘ hK hR hi i hμ hq).trans (X'.shDer_succ hr l _)

/-- The difference is positive exactly for the directions with `ṙ_l < 0`, which point to the face. -/
theorem CentreSetup.NearFaceCon.levAnchor_pos_iff {q : S.Src 0} {ξ : X₁} (hq : S.RelDir C hc j N 𝒱 c q ξ) :
    0 < levAnchor c c' Θ (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) R hi μ i ξ ↔ (S.dtrG C (S.Dgc q)).1.1 l < 0 := by
  rw [h.levAnchor_iface hr hN hΘ hK hR hi i hμ hq]
  exact ⟨fun h1 => by_contra fun h2 => absurd h1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (deriv_expProfile_neg (hr l)).le (not_lt.1 h2))), mul_pos_of_neg_of_neg (deriv_expProfile_neg (hr l))⟩

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ Y₂ Y₁ L₂ L₁ EE P G₀ F L : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁] [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {Dg : FredholmOp X₁ F} {d : ShiftSplit Dg ℝ L} {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {A : EE ≃L[ℝ] (P × G₀)} {aL : P ≃L[ℝ] L} {v₀ : X₁ × G₀}

/-- **The relations of the levels in `IsFloorGluing`** for the anchors above and below the interface `l`. `Dir x` is a direction at `y` which is related to `floorGlueFam … x`, and `q₁` one which is related to the image of the parameter `1 ∈ ℝ`. The hypotheses are on the component `ṙ_l` of these directions: it is `0` on the slices of the floors (`r1`)
and for the common shift (`r2`), and negative for the shift of the upper floor (`r3`) and for the parameter (`r4`), which therefore is the one that points to the face. -/
theorem CentreSetup.NearFaceCon.levels_floorGlueFam {Dir : (Y₂ × Y₁) → S.Src 0} (hDir : ∀ x, S.RelDir C hc j N 𝒱 c (Dir x) (floorGlueFam s₂ s₁ d s A aL v₀.1 x)) {q₁ : S.Src 0} (hq₁ : S.RelDir C hc j N 𝒱 c q₁ (d.incl (aL (A (s.symm (1, 0))).1)))
    (r1 : ∀ y : L₂ × L₁, (S.dtrG C (S.Dgc (Dir (s₂.incl y.1, s₁.incl y.2)))).1.1 l = 0) (r2 : (S.dtrG C (S.Dgc (Dir (s₂.shift 1, s₁.shift 1)))).1.1 l = 0) (r3 : (S.dtrG C (S.Dgc (Dir (s₂.shift 1, 0)))).1.1 l < 0) (r4 : (S.dtrG C (S.Dgc q₁)).1.1 l < 0) :
    (∀ y : L₂ × L₁, levAnchor c c' Θ (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) R hi μ i (sliceGlue d s A aL y).1 = 0) ∧ levAnchor c c' Θ (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) R hi μ i (d.shift 1) = 0 ∧
      0 < levAnchor c c' Θ (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) R hi μ i v₀.1 ∧ 0 < levAnchor c c' Θ (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) R hi μ i (d.incl (aL (A (s.symm (1, 0))).1)) := by
  refine ⟨fun y => ?_, ?_, ?_, (h.levAnchor_pos_iff hr hN hΘ hK hR hi i hμ hq₁).2 r4⟩
  · rw [← floorGlueFam_slice (s₂ := s₂) (s₁ := s₁) v₀.1 y, h.levAnchor_iface hr hN hΘ hK hR hi i hμ (hDir _), r1, mul_zero]
  · rw [← floorGlueFam_shift (s₂ := s₂) (s₁ := s₁) (d := d) (s := s) (A := A) (a := aL) v₀.1, h.levAnchor_iface hr hN hΘ hK hR hi i hμ (hDir _), r2, mul_zero]
  · rw [← floorGlueFam_upper (s₂ := s₂) (s₁ := s₁) (d := d) (s := s) (A := A) (a := aL) v₀.1]
    exact (h.levAnchor_pos_iff hr hN hΘ hK hR hi i hμ (hDir _)).2 r3

end Levels

/-! ## 2. The constraints of the two floors -/

/-- **The condition `onto` of `IsFloorGluing` for the upper floors and the lowest floor of `X'`**, in the variables of `endCon`, with the constants `K` at the interface read by `θ₂` and `θ₁`: with zero variations and equal constants the constraints of both parts take all values. -/
theorem ChartData.onto_floors {X' : ChartData δ} (𝒜 : Ambient J (emC X'.L)) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) (D₀ : PunctChoice (endSystem δ X'.hB) J X'.B.a X'.B.u) [∀ i, Fintype (X'.floorPart.sys i).Γ]
    {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)] (pF : ∀ i, (X'.floorPart.sys i).Γ → Prop) [∀ i, DecidablePred (pF i)] {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (θ : ∀ i, K ≃L[ℝ] ({y // pF i y} → ℝ × ℝ)) (n₂ n₁) :
    ∃ q : (((sec (isMatched_mapBundle 𝒜 (X'.floorPart.restr_map h' false)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ((sec (isMatched_mapBundle 𝒜 (X'.floorPart.restr_map h' true)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0)) × K,
      endCon (V := V' true) 𝒜 (X'.floorPart.restr_map h' true) (X'.floorPart.choice D₀ true) (le_refl 2) 0 (pF true) (X'.partCon 𝒜 true) (0, (q.1.2, θ true q.2)) = n₂ ∧
      endCon (V := V' false) 𝒜 (X'.floorPart.restr_map h' false) (X'.floorPart.choice D₀ false) (le_refl 2) 0 (pF false) (X'.partCon 𝒜 false) (0, (q.1.1, θ false q.2)) = n₁ :=
  endCon_onto 𝒜 (X'.floorPart.restr_map h' true) (X'.floorPart.choice D₀ true) (le_refl 2) 0 (X'.partCon 𝒜 true) (X'.floorPart.restr_map h' false) (X'.floorPart.choice D₀ false) (X'.partCon 𝒜 false) (pF true) (pF false)
    ((X'.pointCon 𝒜).isTransversal_restr 𝒜 h' X'.floorPart X'.mem_floorPart (X'.pointCon_isTransversal 𝒜 h') true) ((X'.pointCon 𝒜).isTransversal_restr 𝒜 h' X'.floorPart X'.mem_floorPart (X'.pointCon_isTransversal 𝒜 h') false) (θ true) (θ false) n₂ n₁

end All

end SFT
