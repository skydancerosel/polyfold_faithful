import SFT.Orientation.GlueValuesRead
import SFT.Orientation.BreakSliceValues

/-!
# The conditions of the stabilizations at an object near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15, §18.3.

`T` is a chart at a building with several floors, `y₀` an object near the face, whose glued building is isomorphic to the centre of the chart of `S`. The stabilization `𝒮` of the centre of `T` has the levels of two floors and the constraints among its conditions, and `𝒮₀` is the stabilization on the glued surface with the same forms, points and
coefficients. The results `IsRead.embed_form`, `cond_points`, `cond_levels`, `cond_con` are put together here for one set of data.

* `glStab_snd`: the second conditions of `glStab`.
* `CentreSetup.face_levels`, `face_con`, `face_points`: the levels, the constraints, and the conditions at points.
* **`CentreSetup.face_conditions`**: the four conditions of `IsGluing.map_stack_near_addK` together.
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

/-! ## 1. The levels and constraints of `glStab` -/

namespace SFT.Orientation

open EndSystem EndBundle BuildingDisks NodedSurface ChartData SFT.Filler SecCoord Building SFT.Glue NeckSurf
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (SumV sumCS)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX
attribute [-instance] fintypePr

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {T : ∀ j, PairFrameAt 𝒜 h j} {M : ℕ} {e : Fin M ≃ Pr X.B} {J' : ∀ _ : Fin M, ComplexStr (SumV (GWMemoir.StdE (n - 1)))} {δ' : Fin M → ℝ}
  {hBn : (mapBundle 𝒜 h.free).IsMatched} {S : ∀ _ : Fin M, SFT.Fredholm.SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ i, FiniteDimensional ℝ (SFT.Fredholm.kerLoops (J' i) (S i).1)]
  {H' : FramePairs (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T true) (nbF e T false) 0 J' (fun i => (S i).1) δ'} {hA : (mapBundle 𝒜 h.free).IsZeroOrder (mapTerm 𝒜 X.B.a X.B.u)}
  {hE : ∀ x ∈ (endSystem δ X.hB).free.pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) U}
  {eδ : ∀ b i, (endSystem δ X.hB).free.w 0 (nbF e T b i).x = δ' i} {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) (H'.pos i).le →L[ℝ] SFT.Fredholm.kerLoops (J' i) (S i).1}
  {c₀ : NeckSurf.Csts J' S →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0} {K : Type} (𝒟 : Glued H' hA hE hBn le_rfl eδ hM lam c₀ K)
  {A₀ W N₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] {ι : Type} [Fintype ι]

/-- **The second conditions of `glStab`**: if the second components of `g` are a function `Ψ` of the values at the points `y`, then the second conditions are `Ψ` of the values of the section at the points `π x`. -/
theorem glStab_snd (c : A₀ →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (y : ι → X.Srf.S) (t : K) (g : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] W × N₀) {π : X.Srf.S → _} (hπ : ∀ z, (𝒟.a t).τ.symm z = π z)
    {Ψ : (X.Srf.S → ℝ × (Fin X.N → ℝ)) → N₀} (hg : ∀ ξ, (∑ j, g j (ξ (y j))).2 = Ψ ξ) (η) : ((glStab 𝒟 c y t g).π η).2 = Ψ fun x => sev (𝒟.hB' t) (le_rfl.trans (Nat.le_succ 2)) 0 (π x) η := by
  rw [glStab_π, ← hg]
  exact congrArg Prod.snd (Finset.sum_congr rfl fun j _ => by rw [hπ])

end SFT.Orientation

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

/-! ## 2. The conditions at an object near the face -/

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
  {F' L' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup L'] [NormedSpace ℝ L'] {Dg : FredholmOp X₁ F'} {dS : ShiftSplit Dg ℝ L'} (i₀ : Fin (S.T.i.X.B.top + 1))
  (hd : ∀ x, (dS.toE x).1 = (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl x).2 i₀)

set_option maxHeartbeats 3200000 in
include hr0 hu hiso hl hg h𝔞 h𝔞' hc'' hΘ hd in
/-- **The levels**, for every stabilization on the glued surface whose second conditions are the levels and constraints at the points `π x`. -/
theorem CentreSetup.face_levels {𝒮₁ : Stab ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 (𝒢.smooth t)).sp 2 le_rfl) 0) A₀ (W × ((ℝ × ℝ) × (T.i.X.PartN f true × T.i.X.PartN f false)))}
    (h2 : ∀ η, (𝒮₁.π η).2 = T.i.X.centCond 𝒜 ju j f (fun x => sev (isMatched_mapBundle 𝒜 (𝒢.smooth t)) ((le_refl 2).trans (Nat.le_succ 2)) 0 (𝒢.pr t x) η)) (x) (hx : (c''.incl (Θ.symm x)).1 = 0) (z) (hz : 𝔞' z = (c''.incl (Θ.symm x)).2) :
    (𝒮₁.π z).2.1 = ((dS.toE x).1 + levAnchor c c' Θ (S.glLevels C hc ju) (S.glLevels C hc j) Ra hi μ i₀ x, (dS.toE x).1) :=
  S.cond_levels C hiso (S.isoTo_glPoint C hl) hg h𝔞 hr0 hu S.D₀ hc j ju j i₀ f h𝔞' h2 hc'' hΘ hi μ hd x hx z hz

set_option maxHeartbeats 3200000 in
include hr0 hu hiso hl hg h𝔞 h𝔞' in
/-- **The constraints**, for every such stabilization. -/
theorem CentreSetup.face_con {𝒮₁ : Stab ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 (𝒢.smooth t)).sp 2 le_rfl) 0) A₀ (W × ((ℝ × ℝ) × (T.i.X.PartN f true × T.i.X.PartN f false)))}
    (h2 : ∀ η, (𝒮₁.π η).2 = T.i.X.centCond 𝒜 ju j f (fun x => sev (isMatched_mapBundle 𝒜 (𝒢.smooth t)) ((le_refl 2).trans (Nat.le_succ 2)) 0 (𝒢.pr t x) η)) (z) : T.i.X.glueN f (𝒮₁.π z).2.2 = S.endFree C S.D₀ hc j (NeckVars T.i.X.𝓕 (T.pt y₀).1) p (0, 𝔞' z) :=
  S.cond_con C hiso (S.isoTo_glPoint C hl) hg h𝔞 hr0 hu S.D₀ hc j ju j f h𝔞' h2 z

set_option maxHeartbeats 3200000 in
include hv hI hp hz₀ hal hR hS hx hr0 hcen hiso hl hg h𝔞 h𝔞' hF hN hc'' hΘ hd in
/-- **The conditions at points at an object near the face.** `𝒮` is the stabilization of the centre with the levels and constraints among its conditions (`exists_good_centre_levels`), `𝒮₀` its form `glStab` on the glued surface with the same forms and coefficients. `ξ x` are elements of level `0`
which are related to the directions `j₀ x` of the chart at the building, without a change of the domain. -/
theorem CentreSetup.face_points {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {j₀ : G →L[ℝ] (KSrc T.i.X 𝒜 h) 0} (hE : ∀ x, IsEq (j₀ x)) {ξ : G → X₁} (hξ : ∀ x, (c''.incl (Θ.symm (ξ x))).1 = 0) (hξ0 : ∀ x, (dS.toE (ξ x)).1 = 0)
    (hrel : ∀ x, S.RelDir C hc j N 𝒱 c (CentreSetup.sliceDir (S := S) Fch hV hyT hyN d hp (j₀ x)) (ξ x)) (x : G) (z) (hz : 𝔞' z = (c''.incl (Θ.symm (ξ x))).2) :
    ((glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc).π z).1 = (∑ i, gc i (dTot C₁ (kcen T.i.X 𝒜 h) (z₀ i) (j₀ x))).1 + condDiff Fch z₀ (fun i => .fst ℝ W _ ∘L gc i) j₀ v x := by
  have hsub := S.subsingleton_floor
  obtain rfl := ChartTriv.faceData_z Fch hV hyT hy hyN hv
  have hpar := CentreSetup.par_faceData (hy := hy) Fch hV hyT hyN
  have hπ : ∀ z, eI.φ (𝒢.pr t z) = S.glPoint C z := S.isoTo_glPoint C hl
  have hπal : ∀ z, ((𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr).a t).τ.symm z = 𝒢.pr t z := hal.2
  -- the points of the conditions
  have hyp : ∀ i, z₀ i ∉ (endSystem δ T.i.X.hB).pts := fun i => by rw [← EndSystem.free_pts]; exact (hz₀ i).1
  have hyl : ∀ i, IsLow T.i.X (T.pt y₀).1 (z₀ i) := fun i => OffNecks.isLow (r := max r₀ 0) (fun k _ => by
    rw [hatPar_eq_pairGl, hx]
    have h1 := hR (e.symm (pairOf T.i.X k))
    rw [GluedMaps.R, e.apply_symm_apply] at h1
    have h2 : max r₀ 0 ≤ |r₀| := max_le (le_abs_self _) (abs_nonneg _)
    linarith) (offNecks_of_cap (hz₀ i).2)
  have hyd : ∀ i, z₀ i ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y₀).1.1) := fun i => mem_dom_of_mid (T.pt y₀).2 (IsLow.mid (hyp i) (hyl i))
  have hyS : ∀ i, 𝒢.pr t (z₀ i) ∉ (𝒢.mapOn t).2.1.pts := fun i h1 => by
    have h2 := (hiso.compat.pts _).1 h1
    rw [hπ] at h2
    rcases (mem_pts_iff S.T.i.X.hB).1 h2 with h3 | h3
    · exact hyp i ((mem_pts_iff T.i.X.hB).2 (Or.inl ((CentreSetup.punct_of_dom C (hyd i) (S.glIso_glPoint C (z₀ i))).2 h3)))
    · rw [S.T.i.X.nodalPts_eq_empty] at h3; exact h3
  have hlev : ∀ x, (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl (ξ x)).2 = 0 := fun x => funext fun i => by
    rw [Subsingleton.elim i i₀, ← hd, hξ0]; rfl
  let 𝒮' : Stab G ℝ A₀ (W × ℝ) := ⟨0, .inl ℝ W ℝ ∘L ((∑ i, (.fst ℝ W _ ∘L gc i) ∘L dTot C₁ (kcen T.i.X 𝒜 h) (z₀ i)) ∘L j₀)⟩
  have h𝒮' : ∀ x, (𝒮'.π x).1 = ∑ i, (.fst ℝ W _ ∘L gc i) (dTot C₁ (kcen T.i.X 𝒜 h) (z₀ i) (j₀ x)) := fun x => by
    change (∑ i, (.fst ℝ W _ ∘L gc i) ∘L dTot C₁ (kcen T.i.X 𝒜 h) (z₀ i)) (j₀ x) = _
    rw [_root_.sum_apply]; rfl
  have key := S.cond_points C hiso hg h𝔞 Fch hpar hπ h𝔞' hc'' hΘ (f := fun i => .fst ℝ W _ ∘L gc i) hyp hyd hyl hyS hE hξ
    (fun x => (hF.value_fix Fch hV hyT hyN C hI d hp hr0 hN (hE x) (hrel x) (hlev x)).2) hcen (𝒮₀ := glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc)
    (fun η => glStab_fst _ 𝒮.c z₀ t gc hπal η) (𝒮 := 𝒮') (m := fun x => x) h𝒮' x z hz
  refine key.trans (congrArg (· + _) ((h𝒮' x).trans ?_))
  rw [Prod.fst_sum]; rfl

set_option maxHeartbeats 3200000 in
include hal hgc in
/-- The second conditions of `glStab` with the coefficients of the centre are the levels and constraints at the points `π x`. -/
theorem CentreSetup.face_snd (η : (sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) :
    ((glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc).π η).2 = T.i.X.centCond 𝒜 ju j f (fun x => sev (isMatched_mapBundle 𝒜 (𝒢.smooth t)) ((le_refl 2).trans (Nat.le_succ 2)) 0 (𝒢.pr t x) η) :=
  glStab_snd (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc (π := 𝒢.pr t) hal.2 (Ψ := T.i.X.centCond 𝒜 ju j f) hgc η

set_option maxHeartbeats 3200000 in
include hv hI hp hq hz₀ hgc hr hal hR hS hx hr0 hu hcen hiso hl hg h𝔤 h𝔞 h𝔞' hF hN hc'' hΘ hd in
/-- **The four conditions of `IsGluing.map_stack_near_addK` for the data at an object near the face.** `𝒮` is the stabilization of the centre with the levels and constraints among its conditions (`exists_good_centre_levels`), `𝒮₀` its form `glStab` on the glued surface with the same forms and coefficients. `ξ x` are elements of level `0`
which are related to the directions `j₀ x` of the chart at the building, without a change of the domain. -/
theorem CentreSetup.face_conditions {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {j₀ : G →L[ℝ] (KSrc T.i.X 𝒜 h) 0} (hE : ∀ x, IsEq (j₀ x)) {ξ : G → X₁} (hξ : ∀ x, (c''.incl (Θ.symm (ξ x))).1 = 0) (hξ0 : ∀ x, (dS.toE (ξ x)).1 = 0)
    (hrel : ∀ x, S.RelDir C hc j N 𝒱 c (CentreSetup.sliceDir (S := S) Fch hV hyT hyN d hp (j₀ x)) (ξ x)) {𝒮₀} (h𝒮₀ : 𝒮₀ = glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc) :
    (∀ x, S.brkG ((ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq)) (d.totG (frI 𝒜 h (𝒮.c x))).1 = 𝔤 (𝒮₀.c x) ∧ (d.totG (frI 𝒜 h (𝒮.c x))).2 = 0) ∧
    (∀ x z, 𝔞' z = (c''.incl (Θ.symm (ξ x))).2 → (𝒮₀.π z).1 = (∑ i, gc i (dTot C₁ (kcen T.i.X 𝒜 h) (z₀ i) (j₀ x))).1 + condDiff Fch z₀ (fun i => .fst ℝ W _ ∘L gc i) j₀ v x) ∧
    (∀ x, (c''.incl (Θ.symm x)).1 = 0 → ∀ z, 𝔞' z = (c''.incl (Θ.symm x)).2 → (𝒮₀.π z).2.1 = ((dS.toE x).1 + levAnchor c c' Θ (S.glLevels C hc ju) (S.glLevels C hc j) Ra hi μ i₀ x, (dS.toE x).1)) ∧
    ∀ z, T.i.X.glueN f (𝒮₀.π z).2.2 = S.endFree C S.D₀ hc j (NeckVars T.i.X.𝓕 (T.pt y₀).1) p (0, 𝔞' z) := by
  subst h𝒮₀
  have h2 := CentreSetup.face_snd (hM := hM) (lam := lam) (c₀ := c₀) (ho := ho) (N₀ := N₀) (β' := β') (hβ := hβ) (T₁ := T₁) (T₂ := T₂) (h₁ := h₁) (h₂ := h₂) (nr := nr) (𝒮 := 𝒮) hB hgc hal
  exact ⟨fun x => hr.embed_form Fch hV hyT hy hyN hv S hB hal (fun i => by linarith [hR i, le_abs_self r₀]) hS hx d hq hI hl hg h𝔤 x,
    fun x z hz => CentreSetup.face_points Fch hV hyT hyN hv C hI d hp hB hz₀ hal hR hS hx hr0 hcen hiso hl hg h𝔞 h𝔞' hF hN hc'' hΘ i₀ hd hE hξ hξ0 hrel x z hz,
    CentreSetup.face_levels C (𝒜 := 𝒜) (ju := ju) (f := f) (𝒮₁ := glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc) hr0 hu hiso hl hg h𝔞 h𝔞' hc'' hΘ hi μ i₀ hd h2,
    CentreSetup.face_con C (𝒜 := 𝒜) (ju := ju) (f := f) (𝒮₁ := glStab (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N₀ β' hβ T₁ T₂ h₁ h₂ nr) 𝒮.c z₀ t gc) hr0 hu hiso hl hg h𝔞 h𝔞' h2⟩

end Face

end SFT
