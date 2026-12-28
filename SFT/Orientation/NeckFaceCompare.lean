import SFT.Orientation.FaceConditions
import SFT.Orientation.BreakSliceOperator

/-!
# The glued surface near a face, compared with the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6.

* **`CentreSetup.face_compare`**: the operator on the glued elements (`NearFaceCon.floorOp_gluedSec`) and the forms and conditions of the stabilization of the glued maps (`CentreSetup.face_conditions`), for the family of the necks of a chart. These are the relations which `CentreSetup.map_stack` compares.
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
  {A₀ W : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ι : Type} [Fintype ι] {ju j : Fin (T.i.X.B.top + 1)} {f : T.i.X.K.pts → Bool}
  {𝒮 : Stab (NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ (W × ((ℝ × ℝ) × (T.i.X.PartN f true × T.i.X.PartN f false)))}
  {r₀ : ℝ} {z₀ : ι → (NodedSurface.sigma T.i.X.Y).S} {gc gc' : ι → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] W × ((ℝ × ℝ) × (T.i.X.PartN f true × T.i.X.PartN f false))} {t : κ}
  (hz₀ : ∀ i, z₀ i ∉ (endSystem δ T.i.X.hB).free.pts ∧ ∀ b k, z₀ i ∉ cap (nbF e F₀ b k) r₀)
  (hgc : ∀ η : (NodedSurface.sigma T.i.X.Y).S → ℝ × (Fin T.i.X.N → ℝ), (∑ i, gc i (η (z₀ i))).2 = T.i.X.centCond 𝒜 ju j f η)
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
  {F' L' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] {Dg : FredholmOp X₁ F'} {dS : ShiftSplit Dg ℝ L'} (i₀ : Fin (S.T.i.X.B.top + 1))
  (hd : ∀ x, (dS.toE x).1 = (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl x).2 i₀)


set_option maxHeartbeats 6400000 in
-- the statement contains the spaces of sections and forms at the building, at the glued surface and at the chart centred at it
include hv hI hf hfs hp hq hz₀ hgc hr hal hR hS hx hr0 hu hcen hiso hl hg h𝔤 h𝔞 h𝔞' hF hN hc'' hΘ hd in
/-- **The glued surface and the building, compared.** The five relations of `CentreSetup.map_stack` for the stabilization `glStab` of the glued maps and the operator `L_q` of the chart at `y₀`. `Com` are the common elements of the slices of the two floors and `ys` a family of them. -/
theorem CentreSetup.face_compare [Fintype (𝒢.W' t).Γ] {L₂ L₁ : Type} [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] (s : (KSrc T.i.X 𝒜 h) 0 ≃L[ℝ] (ℝ × (L₂ × L₁))) (b : rangeS d.p ≃L[ℝ] L')
    (hrel : ∀ w, S.RelDir C hc j N 𝒱 c (CentreSetup.sliceDir (S := S) Fch hV hyT hyN d hp w) (dS.incl (b (d.totA w).1)))
    {Com : L₂ × L₁ → Prop} (hE : ∀ u, Com u → IsEq (s.symm (0, u))) (hvar : ∀ u, Com u → (c''.incl (Θ.symm (sliceGlue dS s d.totA b u).1)).1 = 0)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (ys : G →L[ℝ] L₂ × L₁) (hys : ∀ x, Com (ys x)) :
    (∀ u, Com u → ∀ z, 𝔞' z = gluedSec dS s c'' d.totA Θ b u →
      𝔤 ((floorSec 𝒜 (𝒢.smooth t) (hiso.pull 𝒜 (𝒢.smooth t) S.h S.𝒪).hasOrbitEnds (le_refl 2) 0).1 z) = (S.brkG ((ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq))) (d.totG (Fch.floorOp (cxData D₁ 𝒜) f₀ v (s.symm (0, u)))).1 ∧ d.isoOp.1 (d.totA (s.symm (0, u))).2 = (d.totG (Fch.floorOp (cxData D₁ 𝒜) f₀ v (s.symm (0, u)))).2) ∧
    (∀ x, (S.brkG ((ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq))) (d.totG (frI 𝒜 h (𝒮.c x))).1 = 𝔤 ((glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc).c x) ∧ (d.totG (frI 𝒜 h (𝒮.c x))).2 = 0) ∧
    (∀ x z, 𝔞' z = gluedSec dS s c'' d.totA Θ b (ys x) → ((glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc).π z).1 = (∑ i, gc i (dTot C₁ (kcen T.i.X 𝒜 h) (z₀ i) (s.symm (0, ys x)))).1 +
      condDiff Fch z₀ (fun i => .fst ℝ W _ ∘L gc i) ((s.symm : (ℝ × (L₂ × L₁)) →L[ℝ] (KSrc T.i.X 𝒜 h) 0) ∘L (.inr ℝ ℝ (L₂ × L₁)) ∘L ys) v x) ∧
    (∀ x, (c''.incl (Θ.symm x)).1 = 0 → ∀ z, 𝔞' z = (c''.incl (Θ.symm x)).2 → ((glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc).π z).2.1 = ((dS.toE x).1 + levAnchor c c' Θ (S.glLevels C hc ju) (S.glLevels C hc j) Ra hi μ i₀ x, (dS.toE x).1)) ∧
    ∀ z, T.i.X.glueN f ((glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc).π z).2.2 = S.endFree C S.D₀ hc j (NeckVars T.i.X.𝓕 (T.pt y₀).1) p (0, 𝔞' z) := by
  have : Fintype (𝒢.mapOn t).2.1.Γ := ‹Fintype (𝒢.W' t).Γ›
  have hsub := S.subsingleton_floor
  have hlev : ∀ u : L', (dS.toE (dS.incl u)).1 = 0 := fun u => congrArg Prod.fst (dS.toE_incl u)
  refine ⟨hF.floorOp_gluedSec Fch hV hyT hyN C hI hf hfs D₁ hv d hp hq hΘ hc'' hS hiso hl (𝒢.smooth t) (hiso.pull 𝒜 (𝒢.smooth t) S.h S.𝒪).hasOrbitEnds hg h𝔞 h𝔤 h𝔞' hr0 hN dS s b (fun w _ => ⟨hrel w, funext fun i => ?_⟩) hE hvar, ?_⟩
  · obtain rfl := hsub.elim i₀ i
    exact (hd _).symm.trans (hlev _)
  · exact CentreSetup.face_conditions Fch hV hyT hyN hv C hI d hp hq hB hz₀ hgc hr hal hR hS hx hr0 hu hcen hiso hl hg h𝔤 h𝔞 h𝔞' hF hN hc'' hΘ hi μ i₀ hd (j₀ := (s.symm : (ℝ × (L₂ × L₁)) →L[ℝ] (KSrc T.i.X 𝒜 h) 0) ∘L (.inr ℝ ℝ (L₂ × L₁)) ∘L ys) (fun x => hE _ (hys x))
      (ξ := fun x => (sliceGlue dS s d.totA b (ys x)).1) (fun x => hvar _ (hys x)) (fun x => hlev _) (fun x => hrel _) rfl

end Face

end SFT
