import SFT.Orientation.NeckFaceCompare
import SFT.Orientation.NeckInputCompare
import SFT.Orientation.FloorElements

/-!
# The sign of the necks at an object near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`CentreSetup.NearFaceCon.neckInput_at`**: `CentreSetup.NeckInput` at one object `y₀` near a building with two floors, from data at the building (the splitting of the slices, the path of operators and the change of the conditions at points) and the reading of the orientation of the glued map in the chart.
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

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

/-! ## 1. The relations at an object near the face -/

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
  {f₀ : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hf : IsScSmooth (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f₀ (kcen T.i.X 𝒜 h + q)) (hfs : ∀ p ∈ Fch.r.retract, f₀ p = Fc.A (C₁.fwd (inclK p)) (T.i.D.s (C₁.fwd (inclK p)))) (D₁ : T.i.X.FormData)
  (d : FillData (dShift f₀ Fch.r Fch.𝓜 v)) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr) (hq : d.q = (ChartTriv.faceData Fch hV hyT hy hyN).param.dq)
  -- the gluing of the necks
  {F₀ : ∀ j, PairFrameAt 𝒜 h j} {M : ℕ} {e : Fin M ≃ Pr T.i.X.B} (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}
  {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) ((fun i => ((framePairs_nbF e F₀ 0).pos i).le) i) →L[ℝ] SFT.Fredholm.kerLoops (sumCS (stdCS (n - 1))) (F₀ (e i)).S.1}
  {b₀ : (NodedSurface.sigma T.i.X.Y).S → NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) →ₗ[ℝ] ℝ × (Fin T.i.X.N → ℝ)} {c₀ : NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)}
  {κ : Type} {𝒢 : GluedMaps (agrees_cen T.i.X) κ} {ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr}
  -- the stabilization of the centre
  {A₀ W : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ι : Type} [Fintype ι] {l : Fin T.i.X.B.top}
  {𝒮 : Stab (NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ (W × ((ℝ × ℝ) × (T.i.X.PartN (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) true × T.i.X.PartN (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) false)))}
  {r₀ : ℝ} {z₀ : ι → (NodedSurface.sigma T.i.X.Y).S} {gc gc' : ι → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] W × ((ℝ × ℝ) × (T.i.X.PartN (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) true × T.i.X.PartN (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) false))} {t : κ}
  (hz₀ : ∀ i, z₀ i ∉ (endSystem δ T.i.X.hB).free.pts ∧ ∀ b k, z₀ i ∉ cap (nbF e F₀ b k) r₀)
  (hgc : ∀ η : (NodedSurface.sigma T.i.X.Y).S → ℝ × (Fin T.i.X.N → ℝ), (∑ i, gc i (η (z₀ i))).2 = T.i.X.centCond 𝒜 l.succ l.castSucc (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) η)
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
  {p : (endSystem δ S.T.i.X.hB).Γ → Prop} [DecidablePred p]
  -- the variables at `y₀` near the face
  {hc : S.T.i.X.floorLev.cyl = ∅} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y₀).1)).S] (hF : S.NearFaceCon C hc l.castSucc)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF l.castSucc).pt) V}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF l.castSucc).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁}
  {c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt y₀).1) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF l.castSucc) (S.glFree C T.i.X.cylF T.i.X.cylF_subset)) X₂}



variable {E₂ E₁ K F₂ F₁ U₂ U₁ P₂ P₁ Y₂ Y₁ L₂ L₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [FiniteDimensional ℝ U₂] [CompleteSpace U₂] [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [FiniteDimensional ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] [FiniteDimensional ℝ P₂] [CompleteSpace P₂] [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [FiniteDimensional ℝ P₁] [CompleteSpace P₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  {R₂ : FredholmOp (E₂ × K) F₂} {R₁ : FredholmOp (E₁ × K) F₁} {B₂ : (U₂ × P₂) →L[ℝ] F₂} {B₁ : (U₁ × P₁) →L[ℝ] F₁} {e₂ : ((U₂ × P₂) × (E₂ × K)) →L[ℝ] (T.i.X.PartN (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) true)} {e₁ : ((U₁ × P₁) × (E₁ × K)) →L[ℝ] (T.i.X.PartN (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) false)} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
  {s₂ : ShiftSplit (c₂.op B₂ R₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ R₁) ℝ L₁} {s : (KSrc T.i.X 𝒜 h) 0 ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))}
  {G M₀ : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup M₀] [NormedSpace ℝ M₀] [FiniteDimensional ℝ M₀] [CompleteSpace M₀] [CompleteSpace A₀] [CompleteSpace W]
  {hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF l.castSucc).pt}

set_option maxHeartbeats 12800000 in
-- the statement contains the spaces of sections and forms at the building, at the glued surface and at the chart centred at it
include hv hI hf hfs hp hq hz₀ hgc hr hal hR hS hx hr0 hu hcen hiso hl hF in
/-- **The sign of the necks at one object near the face.** `𝒮` is the stabilization of the centre and `𝒮'` the same in the coordinates of the two floors (`hcF`, `hcom`). `hread` is the reading of the orientation of the glued map in the chart. -/
theorem CentreSetup.NearFaceCon.neckInput_at [Fintype (𝒢.mapOn t).2.1.Γ] [DecidableEq (𝒢.mapOn t).2.1.Γ] (hp0 : ∀ x, ¬p x) (h₀ : IsIso d.isoOp)
    -- the slices of the two floors in the chart
    (hE : ∀ u, IsCommon s₂ s₁ 0 0 u → IsEq (s.symm (0, u))) (hs0 : ∀ u, (s.symm (0, u)).1.1 l = 0) (hs1 : (s.symm (1, 0)).1.1 l < 0)
    (𝔰 : SliceSplit s₂ s₁ s G M₀) {T₀ L₀ : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : ∀ u, IsCommon s₂ s₁ 0 0 u → (matchOp R₁ R₂).1 (twoSec s₂ s₁ 0 0 u) = valE sF (T₀.1 (s.symm (0, u))))
    -- the path near the building
    {Df : FredholmOp (rangeS d.p) (rangeS d.q)} {M : PathNear d.totA d.totG L₀ (SFT.Orientation.prodOp Df d.isoOp)} {P : C(unitInterval, FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0))} (hP1 : (P 1).1 = Fch.floorOp (cxData D₁ 𝒜) f₀ v) (hPM : ∀ t, IsCompactOperator fun x => (P t).1 x - (M.path t).1 x)
    -- the stabilization in the coordinates of the two floors
    {𝒮' : Stab ((E₁ × E₂) × K) (F₁ × F₂) A₀ (W × ((ℝ × ℝ) × ((T.i.X.PartN (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) true) × (T.i.X.PartN (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) false))))} (h𝒮 : 𝒮'.Good (matchOp R₁ R₂)) (hB' : ∀ m, (𝒮'.π m).2 = (𝔰.e' m).2)
    (hcF : ∀ x, (valE sF).symm (𝒮'.c x) = frI 𝒜 h (𝒮.c x)) (hcom : ∀ u, IsCommon s₂ s₁ 0 0 u → 𝒮'.π (twoSec s₂ s₁ 0 0 u) = ∑ i, gc i (dTot C₁ (kcen T.i.X 𝒜 h) (z₀ i) (s.symm (0, u))))
    {ϖ : G →L[ℝ] W} (hϖ0 : ϖ = condDiff Fch z₀ (fun i => .fst ℝ W _ ∘L gc i) ((s.symm : (ℝ × (L₂ × L₁)) →L[ℝ] (KSrc T.i.X 𝒜 h) 0) ∘L (.inr ℝ ℝ (L₂ × L₁)) ∘L 𝔰.y) v)
    (g₁ : (𝒮'.addK 𝔰.e' ϖ).Good (matchOp R₁ R₂)) (hϖ : ∀ o, Stab.read g₁ o = Stab.read h𝒮 o) {k : (((𝒮'.addK 𝔰.e' ϖ).cutK 𝔰.e' (valE sF)).extK 𝔰.e).Good T₀} (hP : GoodAlong T₀ P (((𝒮'.addK 𝔰.e' ϖ).cutK 𝔰.e' (valE sF)).extK 𝔰.e) k)
    -- the reading of the orientation
    (hsm : (𝒢.mapOn t).2.1.IsSmoothCylMap J.Jtilde (𝒢.mapOn t).2.2.1 (𝒢.mapOn t).2.2.2) {l' : List (𝒢.mapOn t).2.1.Γ} (hn : l'.Nodup) (hn' : ∀ x, x ∈ l') (hlist : S.l.map Subtype.val = l'.map fun x => eI.φ x.1) {κK : Or (zK K)} {q₂ : Or R₂} {q₁ : Or R₁} {Pm : ℕ → Prop}
    {𝒮₀ : Stab ((sec (isMatched_mapBundle 𝒜 hsm) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 hsm).sp 2 le_rfl) 0) A₀ (W × ((ℝ × ℝ) × ((T.i.X.PartN (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) true) × (T.i.X.PartN (fun z => T.i.X.isUpper (T.i.X.floorLev.fl z.1)) false))))} (h𝒮₀ : 𝒮₀ = (glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc))
    (hread : ∃ m, Pm m ∧ ∀ h'' : 𝒮₀.Good (floorSec 𝒜 hsm (hiso.pull 𝒜 hsm S.h S.𝒪).hasOrbitEnds (le_refl 2) 0), Stab.read h'' (Orientation.sgn m (mapOr 𝒜 hsm (le_refl 2) (hiso.uses 𝒜 hsm S.h S.uses) hn hn')) = Stab.read h𝒮 (stackMatchOr κK q₂ q₁)) :
    ∃ m, Pm m ∧ S.NeckInput 𝒱 c c' (faceTan Fch hV hyT hyN d hp) s₂ s₁ s sF M h₀ κK q₂ q₁ m (β := (ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq)) (hW := hW) (p := p) := by
  have : Fintype (𝒢.W' t).Γ := ‹Fintype (𝒢.mapOn t).2.1.Γ›
  refine S.neckInput_of_compare (C := C) (hc := hc) (j := l.castSucc) (𝒱 := 𝒱) (c := c) (c' := c') (hW := hW) (𝒜 := 𝒜) (α := CentreSetup.faceTan Fch hV hyT hyN d hp) (β := (ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq)) hiso hsm hp0 h₀ 𝔰 hT hP1 hPM h𝒮 hB' hcF hcom g₁ hϖ hP hn hn' hlist hread fun Kc Θ N aL hco => ?_
  refine (hF.anchor 𝒱).elim fun Ra hRa => (hF.level 𝒱 l.succ l.castSucc).elim fun μ hμ => ?_
  have hi1 : ∀ v, v + Ra v = 0 → v = 0 := fun v hv => hRa.2 1 zero_le_one le_rfl v (by rwa [one_smul])
  have hrel : ∀ w, S.RelDir C hc l.castSucc N 𝒱 c (CentreSetup.sliceDir (S := S) Fch hV hyT hyN d hp w) ((S.yFloor C hc l.castSucc 𝒱 hW c).incl (aL (d.totA w).1)) := fun w => hco.rel (d.totA w).1
  have hrd : ∀ w, (S.dtrG C (S.Dgc (CentreSetup.sliceDir (S := S) Fch hV hyT hyN d hp w))).1.1 l = w.1.1 l := fun w =>
    congrFun (dtrG_face_read Fch hV hyT hyN d hp C hI w rfl).1 l
  have hlv := fun {q ξ} (hq : S.RelDir C hc l.castSucc N 𝒱 c q ξ) => hF.levAnchor_iface hr0 hco.isVar hco.elt hco.con hRa.1 hi1 0 hμ hq
  refine ⟨levAnchor c c' Θ (S.glLevels C hc l.succ) (S.glLevels C hc l.castSucc) Ra hi1 μ 0, fun hvar g 𝔤 𝔞 𝔞' hg h𝔤 h𝔞 h𝔞' => ?_, fun u => ?_, ?_, ?_⟩
  · subst hϖ0 h𝒮₀
    exact CentreSetup.face_compare Fch hV hyT hyN hv C hI hf hfs D₁ d hp hq hB hz₀ hgc hr hal hR hS hx hr0 hu hcen hiso hl hg h𝔤 h𝔞 h𝔞' hF hco.isVar (c'' := S.yCut C hc l.castSucc c' p) (fun _ => rfl) hco.elt hi1 μ 0 (dS := S.yFloor C hc l.castSucc 𝒱 hW c) (fun x => rfl) s aL hrel hE hvar 𝔰.y 𝔰.common
  · exact (hlv (hrel _)).trans (by rw [hrd, hs0, mul_zero])
  · exact (hlv hco.shift).trans (by simp)
  · refine lt_of_lt_of_eq ?_ (hlv (hrel _)).symm
    rw [hrd]
    exact mul_pos_of_neg_of_neg (deriv_expProfile_neg (hr0 l)) hs1

end Face

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "neckInput_at"
