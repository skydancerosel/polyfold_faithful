import SFT.Orientation.CentreStab
import SFT.Orientation.FaceConditions
import SFT.Orientation.MatchCloseVary
import SFT.Orientation.StackRead

/-!
# The conditions for the gluing map of the two floors at a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15, §18.3.

* `IsFloorGluing.var_common`, `SliceSplit.dir`: the variation of the glued sections and the directions of the common subspace.
* **`CentreSetup.face_gluing_conditions`**: for a gluing map with the relations `IsGluing` at a building with two floors, given by the derivative of the filler at an object near the face, the stabilization `centreStab α 𝒮` of the centre and its form `glStab` on the glued surface satisfy the hypotheses `hc`, `hπK`, `hπL`, `hπN` of
  `IsGluing.map_stack_near_addK` together, with the change `ϖ = condDiff …` of the conditions at points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap SumV sumCS)

noncomputable section

namespace SFT.Orientation

section Abstract

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {E F G H G₀ H₀ V' N' X' X L R R' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {T : FredholmOp E F} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {B' : V' →L[ℝ] H} {D : FredholmOp X H} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v : X × G₀}

variable {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L}

/-- The variation of the glued section of a pair of sections with equal constants is `0`; as `IsGluing.var_common`, for the relations in which `Q` does not occur. -/
theorem IsFloorGluing.var_common (h : IsFloorGluing s₂ s₁ d s c' A Θ a δ lev v) {y : L₂ × L₁} (hy : IsCommon s₂ s₁ 0 0 y) : (c'.incl (Θ.symm (sliceGlue d s A a y).1)).1 = 0 := by
  have h1 := hy.up
  have h2 := hy.lo
  have h3 := hy.cst
  rw [upE_zero] at h1 h3
  rw [loE_zero] at h2 h3
  rw [h.var_slice, h1, h2, h3, sub_self]
  exact map_zero δ

/-- **The directions of the common subspace**: the part `𝒢` of the variables at the building. -/
def SliceSplit.dir {𝒢 N₀ : Type*} [NormedAddCommGroup 𝒢] [NormedSpace ℝ 𝒢] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] (𝔰 : SliceSplit s₂ s₁ s 𝒢 N₀) : 𝒢 →L[ℝ] E := (𝔰.e.symm : (𝒢 × N₀) →L[ℝ] E) ∘L .inl ℝ 𝒢 N₀

theorem SliceSplit.dir_apply {𝒢 N₀ : Type*} [NormedAddCommGroup 𝒢] [NormedSpace ℝ 𝒢] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] (𝔰 : SliceSplit s₂ s₁ s 𝒢 N₀) (x : 𝒢) : 𝔰.dir x = s.symm (0, 𝔰.y x) := 𝔰.e_eq x

end Abstract

end SFT.Orientation

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

/-- The points of the constraints on the upper floor. -/
abbrev ChartData.upperPt (X : ChartData δ) (z : X.K.pts) : Bool := X.isUpper (X.floorLev.fl z.1)

section Face

open BuildingFamily

set_option maxHeartbeats 1600000

variable [HasProperEmbedding E Q] {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x₀ y₀ : a.S.A.Obj} {hy : y₀ ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x₀} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y₀ ∈ T.V) (hyN : (T.pt y₀).1 ∈ Fch.N) {v : (KSrc T.i.X 𝒜 h) 1} (hv : projK (C₁.inv (T.pt y₀).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v)
  {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y₀).1 (T.pt y₀).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y₀).2 Φ₀) (hI : S.IsIdOf hyT Φ₀)
  -- the derivative of the filler at `y₀`
  {L : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData L) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr) (hq : d.q = (ChartTriv.faceData Fch hV hyT hy hyN).param.dq)
  -- the gluing of the necks
  {F₀ : ∀ j, PairFrameAt 𝒜 h j} {M : ℕ} {e : Fin M ≃ Pr T.i.X.B} (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}
  {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) ((fun i => ((framePairs_nbF e F₀ 0).pos i).le) i) →L[ℝ] SFT.Fredholm.kerLoops (sumCS (stdCS (n - 1))) (F₀ (e i)).S.1}
  {b₀ : (NodedSurface.sigma T.i.X.Y).S → NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) →ₗ[ℝ] ℝ × (Fin T.i.X.N → ℝ)} {c₀ : NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)}
  {κ : Type} {𝒢 : GluedMaps (agrees_cen T.i.X) κ} {ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr}
  -- the stabilization of the centre
  {A₀ W : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ι : Type} [Fintype ι] {ju j : Fin (T.i.X.B.top + 1)}
  {𝒮 : Stab (NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ (W × ((ℝ × ℝ) × (T.i.X.PartN T.i.X.upperPt true × T.i.X.PartN T.i.X.upperPt false)))}
  {r₀ : ℝ} {z₀ : ι → (NodedSurface.sigma T.i.X.Y).S} {gc gc' : ι → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] W × ((ℝ × ℝ) × (T.i.X.PartN T.i.X.upperPt true × T.i.X.PartN T.i.X.upperPt false))} {t : κ}
  (hz₀ : ∀ i, z₀ i ∉ (endSystem δ T.i.X.hB).free.pts ∧ ∀ b k, z₀ i ∉ cap (nbF e F₀ b k) r₀)
  (hgc : ∀ η : (NodedSurface.sigma T.i.X.Y).S → ℝ × (Fin T.i.X.N → ℝ), (∑ i, gc i (η (z₀ i))).2 = T.i.X.centCond 𝒜 ju j T.i.X.upperPt η)
  (hr : IsRead Fch (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) b₀ 𝒮 r₀ z₀ v t (glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc'))
  (hal : (al t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e F₀) (𝒢.R e t) ∧ ∀ y, (al t).τ.symm y = 𝒢.pr t y) (hR : ∀ i, |r₀| + 2 ≤ 𝒢.R e t i)
  (hS : 𝒢.mapOn t = chartMap (T.pt y₀).2) (hx : ∀ j, pairGl (T.pt y₀).1.1 j = pairGl (𝒢.x t) j)
  -- the glued centre
  (hr0 : ∀ l, (T.pt y₀).1.1.1 l ≠ 0) (hu : ∀ z, Perturbation.Change.OffDiscs T.i.X z → z ∉ T.i.X.B.punct → uOf (T.pt y₀).1 z = uOf T.i.X.center z)
  (hcen : ∀ {z}, z ∉ (endSystem δ T.i.X.hB).pts → IsLow T.i.X (Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 v)) z → ∀ {w}, IsEq w →
    gVel T.i.X (Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 v)) (velL Fch v w) (ChartData.pr (Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 v)) z) = dTot C₁ (Fch.r (kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v)) z (retL Fch v w))
  -- the isomorphism with the surface of `y₀`
  {eI : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2).Iso S.T.i.X.Srf} {rI : ℝ} (hiso : (𝒢.mapOn t).IsoTo S.T.i.X eI rI)
  (hl : ∀ (x : S.T.i.X.Srf.S) (z : T.i.X.Srf.S), eI.φ (MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2 z) = x ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center x) = ChartData.pr (T.pt y₀).1 z)
  {g : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2).S → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)}
  (hg : ∀ z ∉ (𝒢.mapOn t).2.1.pts, ∀ s v, g z (s, tanMap E (emC T.i.X.L) ((𝒢.mapOn t).2.2.2 z) v) = (s, tanMap E (emC S.T.i.X.L) ((𝒢.mapOn t).2.2.2 z) v))
  {𝔤 : ((mapBundle 𝒜 (𝒢.smooth t)).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0} (h𝔤 : ∀ ξ z w, (mapBundle S.𝒜 S.h).ev le_rfl 0 (eI.φ z) (𝔤 ξ) (eI.D z w) = g z ((mapBundle 𝒜 (𝒢.smooth t)).ev le_rfl 0 z ξ w))
  {𝔞 : (sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0}
  (h𝔞 : ∀ v z, sev (isMatched_mapBundle S.𝒜 S.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 (eI.φ z) (𝔞 v) = g z (sev (isMatched_mapBundle 𝒜 (𝒢.smooth t)) ((le_refl 2).trans (Nat.le_succ 2)) 0 z v))
  {p : (endSystem δ S.T.i.X.hB).Γ → Prop} [DecidablePred p] {𝔞' : (sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] ((sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({x // p x} → ℝ × ℝ)} (h𝔞' : ∀ v, 𝔞' v = (𝔞 v, 0))
  -- the variables at `y₀` near the face
  {hc : S.T.i.X.floorLev.cyl = ∅} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y₀).1)).S] (hF : S.NearFaceCon C hc j) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q))
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt) V}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁}
  {c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt y₀).1) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j) (S.glFree C T.i.X.cylF T.i.X.cylF_subset)) X₂}
  {c'' : ConstraintCut (S.endFree C S.D₀ hc j (NeckVars T.i.X.𝓕 (T.pt y₀).1) p) X₂} (hc'' : ∀ x, c''.incl x = endSort S.𝒜 S.h (le_refl 2) 0 p (NeckVars T.i.X.𝓕 (T.pt y₀).1) (c'.incl x))
  {Θ : X₂ ≃L[ℝ] X₁} {Kc : NeckVars T.i.X.𝓕 (T.pt y₀).1 →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 C.glVar (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1))
  {Ra : NeckVars T.i.X.𝓕 (T.pt y₀).1 →L[ℝ] NeckVars T.i.X.𝓕 (T.pt y₀).1} (hi : ∀ v, v + Ra v = 0 → v = 0) (μ : NeckVars T.i.X.𝓕 (T.pt y₀).1 →L[ℝ] (Fin (S.T.i.X.B.top + 1) → ℝ))
  {L' : Type*} [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] {Dg : FredholmOp X₁ (((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0)} {dS : ShiftSplit Dg ℝ L'} (i₀ : Fin (S.T.i.X.B.top + 1))
  (hd : ∀ x, (dS.toE x).1 = (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl x).2 i₀)


-- the two floors
variable [∀ i, Fintype (T.i.X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u} {hoB : HasOrbitEnds (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u} {pB : ∀ i, (T.i.X.floorPart.surf i).S}
  {𝒱B : DomainVar T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} T.i.X.𝓕.DefPar} {hs : 𝒱B.IsDivided T.i.X.floorPart}
  {Y₀ : Type} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀] {cB : ConstraintCut ((T.i.X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 T.i.X.𝓕.DefPar) Y₀}
  {Y₂ Y₁ : Type} [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] {c₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒱B true) Y₂} {c₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒱B false) Y₁}
  {pF : ∀ i, (T.i.X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] [∀ i, Unique {k // T.i.X.isUpper k = i}] [IsEmpty (FloorNode T.i.X.B)]
  {TK : ∀ i, (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S))}
  {R : ∀ i, FredholmOp (PartSec 𝒜 h i × NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S)) (PartForm 𝒜 h i)}
  {B₂ : (𝒱B.partV T.i.X.floorPart true × ({x // ¬pF true x} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h true} {B₁ : (𝒱B.partV T.i.X.floorPart false × ({x // ¬pF false x} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h false}
  {s₂ : ShiftSplit ((partCut TK true c₂).op B₂ (R true)) ℝ (PartKer D₀ 𝒱B true c₂)} {s₁ : ShiftSplit ((partCut TK false c₁).op B₁ (R false)) ℝ (PartKer D₀ 𝒱B false c₁)}
  (hs₂ : ∀ x, s₂.toE x = (((partSplit hoB pB hs true c₂).toE x).1 default, ((partSplit hoB pB hs true c₂).toE x).2)) (hs₁ : ∀ x, s₁.toE x = (((partSplit hoB pB hs false c₁).toE x).1 default, ((partSplit hoB pB hs false c₁).toE x).2))
  {hD : CutVanishes D₀ T.i.X.condPts} {ht : T.i.X.B.top = 1} {NB : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] (KSrc T.i.X 𝒜 h) 0} {hNB : ∀ q, NB (NB q) = 0} (hNp : ∀ q, (NB q).1.1 = 0 ∧ (NB q).2 = 0 ∧ SecSp.par (secO (NB q)) = 0)
  (hNd : ∀ q, ∀ y ∉ (endSystem δ T.i.X.hB).pts, dTot C₁ (kcen T.i.X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (T.i.X.lamOp 𝒜 h (q + NB q)).2)
  (hpF : ∀ i (y : (T.i.X.floorPart.sys i).Γ), pF i y ↔ T.i.X.floorPart.val i y.1 ∉ T.i.X.B.neg ∪ T.i.X.B.pos) (ζK : NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) ≃L[ℝ] (IfacePair T.i.X.B → ℝ × ℝ))
  (hζ₂ : ∀ v z (y : {y // pF true y}), T.i.X.floorPart.val true y.1.1 = z.1.2 → ζK v.2 z = ((((TK true).symm v).2 y).1, (((TK true).symm v).2 y).2 * (T.i.X.floorPart.choice D₀ true y.1).A))
  (hζ₁ : ∀ v z (y : {y // pF false y}), T.i.X.floorPart.val false y.1.1 = z.1.1 → ζK v.2 z = ((((TK false).symm v).2 y).1, (((TK false).symm v).2 y).2 * (T.i.X.floorPart.choice D₀ false y.1).A))
  -- the constants of the two floors are given by the field `b₀` of the centre
  (hRep : ∀ i v, Reps 0 (isMatched_mapBundle 𝒜 (T.i.X.floorPart.restr_map h i)) ((T.i.X.floorPart.choice D₀ i).fields 𝒜 (T.i.X.floorPart.restr_map h i)) (le_refl 2) ((endSplit (pF i)).symm (0, ((TK i).symm v).2), ((TK i).symm v).1)
    fun z => sev (isMatched_mapBundle 𝒜 (T.i.X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z v.1 + b₀ (T.i.X.floorPart.val i z) v.2)
  {α : (PartSec 𝒜 h true × PartSec 𝒜 h false) ≃L[ℝ] FreeSec 𝒜 h}
  (hα : ∀ (w : ∀ i, PartSec 𝒜 h i) i z, sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (T.i.X.floorPart.val i z) (α (w true, w false)) = sev (isMatched_mapBundle 𝒜 (T.i.X.floorPart.restr_map h i)) (Nat.le_succ 2) 0 z (w i))
  -- the coordinates of the tangent space at `y₀`
  (hπ𝒮 : ∀ k ξ, 𝒮.π (k, ξ) = ∑ i, gc i (sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (z₀ i) ξ + b₀ (z₀ i) k))
  {aL : ↥(rangeS d.p) ≃L[ℝ] L'} (haL : ∀ q, S.RelDir C hc j N 𝒱 c (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (CentreSetup.faceTan Fch hV hyT hyN d hp) S.M.tan q) (dS.incl (aL q)))
  {𝒢c Nc : Type} [NormedAddCommGroup 𝒢c] [NormedSpace ℝ 𝒢c] [NormedAddCommGroup Nc] [NormedSpace ℝ Nc]

include haL in
/-- The isomorphism `aL` relates the direction of `w` to the element which it gives for the first component of `d.totA w`. -/
theorem CentreSetup.relDir_slice {w w' : (KSrc T.i.X 𝒜 h) 0} (hw : w = w') : S.RelDir C hc j N 𝒱 c (CentreSetup.sliceDir (S := S) Fch hV hyT hyN d hp w) (dS.incl (aL (d.totA w').1)) := by
  subst hw
  exact haL (d.totA w).1

set_option maxHeartbeats 3200000 in
include hv hI hp hq hz₀ hgc hπ𝒮 hr hal hR hS hx hr0 hu hcen hiso hl hg h𝔤 h𝔞 h𝔞' hF hN hc'' hΘ hd hs₂ hs₁ hNp hNd hpF hζ₂ hζ₁ hRep hα haL in
/-- **The hypotheses `hc`, `hπK`, `hπL`, `hπN` of `IsGluing.map_stack_near_addK` together.** At an object near a face of a building with two floors let the gluing maps satisfy the relations `IsFloorGluing` (`IsGluing.toFloorGluing`), and let `𝔰` be the splitting by the common subspace (`exists_neckSplit`). Then for the
stabilization `centreStab α 𝒮` of the two floors and the stabilization `glStab` on the glued surface with the same forms, points and coefficients the four conditions hold, for the same coordinates; `ϖ` is `condDiff`. -/
theorem CentreSetup.face_gluing_conditions {δA v₀}
    (hG : IsFloorGluing s₂ s₁ dS ((unip NB hNB).trans (twoFloorsE hoB pB hs cB c₂ c₁ hD ht)) c'' d.totA Θ aL δA (levAnchor c c' Θ (S.glLevels C hc ju) (S.glLevels C hc j) Ra hi μ i₀) v₀)
    (𝔰 : SliceSplit s₂ s₁ ((unip NB hNB).trans (twoFloorsE hoB pB hs cB c₂ c₁ hD ht)) 𝒢c Nc) {𝒮₀} (h𝒮₀ : 𝒮₀ = glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc) :
    (∀ x, S.brkG ((ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq)) (d.totG ((valE (twoFloorsF 𝒜 h)).symm ((centreStab α 𝒮).c x))).1 = 𝔤 (𝒮₀.c x) ∧ (d.totG ((valE (twoFloorsF 𝒜 h)).symm ((centreStab α 𝒮).c x))).2 = 0) ∧
    (∀ x z, 𝔞' z = gluedSec dS ((unip NB hNB).trans (twoFloorsE hoB pB hs cB c₂ c₁ hD ht)) c'' d.totA Θ aL (𝔰.y x) →
      (𝒮₀.π z).1 = ((centreStab α 𝒮).π (twoSec s₂ s₁ 0 0 (𝔰.y x))).1 + condDiff Fch z₀ (fun i => .fst ℝ W _ ∘L gc i) 𝔰.dir v x) ∧
    (∀ x, (c''.incl (Θ.symm x)).1 = 0 → ∀ z, 𝔞' z = (c''.incl (Θ.symm x)).2 → (𝒮₀.π z).2.1 = ((dS.toE x).1 + levAnchor c c' Θ (S.glLevels C hc ju) (S.glLevels C hc j) Ra hi μ i₀ x, (dS.toE x).1)) ∧
    ∀ z, T.i.X.glueN T.i.X.upperPt (𝒮₀.π z).2.2 = S.endFree C S.D₀ hc j (NeckVars T.i.X.𝓕 (T.pt y₀).1) p (0, 𝔞' z) := by
  have hE : ∀ x, IsEq (𝔰.dir x) := fun x => (𝔰.dir_apply x).symm ▸ isEq_common s₂ s₁ hs₂ hs₁ hNp hpF ζK hζ₂ hζ₁ (𝔰.common x)
  have hrel := fun x => CentreSetup.relDir_slice Fch hV hyT hyN C d hp haL (𝔰.dir_apply x)
  have hv0 : ∀ x, (c''.incl (Θ.symm (sliceGlue dS ((unip NB hNB).trans (twoFloorsE hoB pB hs cB c₂ c₁ hD ht)) d.totA aL (𝔰.y x)).1)).1 = 0 := fun x => hG.var_common (𝔰.common x)
  have hyp : ∀ i, z₀ i ∉ (endSystem δ T.i.X.hB).pts := fun i => by rw [← EndSystem.free_pts]; exact (hz₀ i).1
  have hcm : ∀ x, (centreStab α 𝒮).π (twoSec s₂ s₁ 0 0 (𝔰.y x)) = ∑ i, gc i (dTot C₁ (kcen T.i.X 𝒜 h) (z₀ i) (𝔰.dir x)) := fun x =>
    (centreStab_common s₂ s₁ hs₂ hs₁ hNp hNd hRep hα hyp hπ𝒮 (𝔰.common x)).trans (congrArg (fun q => ∑ i, gc i (dTot C₁ (kcen T.i.X 𝒜 h) (z₀ i) q)) (𝔰.dir_apply x).symm)
  have K := CentreSetup.face_conditions Fch hV hyT hyN hv C hI d hp hq hB hz₀ hgc hr hal hR hS hx hr0 hu hcen hiso hl hg h𝔤 h𝔞 h𝔞' hF hN hc'' hΘ hi μ i₀ hd hE hv0 (fun x => congrArg Prod.fst (dS.toE_incl _)) hrel h𝒮₀
  exact ⟨fun x => (valE_symm_centreStab α 𝒮 x).symm ▸ K.1 x, fun x z hz => (K.2.1 x z hz).trans (congrArg (fun q => q.1 + _) (hcm x).symm), K.2.2⟩

end Face

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["var_common", "dir", "dir_apply", "upperPt", "relDir_slice", "face_gluing_conditions"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
