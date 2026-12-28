import SFT.Orientation.GermPoint

/-!
# The coordinates of the points with positive gluing parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

* `GermFace.IsCenCoord`: `yv` are the coordinates of the points `P(w, v₀)` in the chart at the face. **`GermFace.exists_isCenCoord`**: they exist.
* `GermFace.IsCenCoord.tendsto_comp`, `eventually_smooth`, `eventually_rayPts`: along a family of positive parameters these coordinates tend to `0`, and finally they are smooth points with positive gluing parameters. These are the hypotheses on the points of `eventually_centreData`.
* **`GermFace.IsCenCoord.exists_point`**: `GermFace.exists_point` with these coordinates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient)
open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x} {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}

variable {𝔣 : GermFace 𝔠 hx hF} {yv : GlPar T.i.X → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 2}

/-- **The coordinates of the points `P(w, v₀)`** in the chart at the face, for the small parameters `w = (r, a)` with `r ≥ 0`: the conclusion of `FaceChart.exists_cenCoord`. -/
structure GermFace.IsCenCoord (𝔣 : GermFace 𝔠 hx hF) (yv : GlPar T.i.X → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 2) : Prop where
  tendsto : Tendsto yv (𝓝[{w | ∀ m, 0 ≤ w.1 m}] 0) (𝓝 0)
  center : Tendsto (fun w => T.i.X.retr.toFun (cenP T.i.X w)) (𝓝[{w | ∀ m, 0 ≤ w.1 m}] 0) (𝓝 T.i.X.center)
  near : ∀ᶠ w in 𝓝[{w | ∀ m, 0 ≤ w.1 m}] (0 : GlPar T.i.X), cenP T.i.X w ∈ T.i.X.retr.U ∧ T.i.X.retr.toFun (cenP T.i.X w) ∈ T.i.X.O ∩ 𝔣.Fch.N ∧ projK (𝔣.C.inv (T.i.X.retr.toFun (cenP T.i.X w))) = kcen T.i.X 𝔣.𝒜 𝔠.map + (KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 2 (yv w) ∧
    (KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 2 (yv w) ∈ (KSrc T.i.X 𝔣.𝒜 𝔠.map).smooth ∧ kcen T.i.X 𝔣.𝒜 𝔠.map + (KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 2 (yv w) ∈ 𝔣.Fch.r.retract ∧ 𝔣.Fch.par ((KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 2 (yv w)) = T.i.X.retr.toFun (cenP T.i.X w) ∧
    (w.Pos → (KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (yv w) ∈ rayPts (trU 𝔣.Fch.r))

/-- **These coordinates exist.** -/
theorem GermFace.exists_isCenCoord (𝔣 : GermFace 𝔠 hx hF) : ∃ yv, 𝔣.IsCenCoord yv := by
  obtain ⟨y, h1, h2, h3⟩ := 𝔣.Fch.exists_cenCoord 𝔠.level (trRetr 𝔣.Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝔣.𝒜) (h := 𝔠.map)) kcen_add_mem).relOpen (zero_mem_trU 𝔣.Fch)
  exact ⟨y, h1, h2, h3⟩

namespace GermFace.IsCenCoord

variable (hy : 𝔣.IsCenCoord yv) {κ : Type} {w : κ → GlPar T.i.X}

/-- A family of positive parameters which tends to `0` tends to `0` in the parameters with `r ≥ 0`. -/
theorem tendsto_par (hw : ∀ k, (w k).Pos) : Tendsto w (comap w (𝓝 0)) (𝓝[{w | ∀ m, 0 ≤ w.1 m}] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_comap, Eventually.of_forall fun k m => ((hw k).1 m).le⟩

include hy

theorem tendsto_comp (hw : ∀ k, (w k).Pos) : Tendsto (fun k => yv (w k)) (comap w (𝓝 0)) (𝓝 0) := hy.tendsto.comp (tendsto_par hw)

theorem eventually_smooth (hw : ∀ k, (w k).Pos) : ∀ᶠ k in comap w (𝓝 0), (KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 2 (yv (w k)) ∈ (KSrc T.i.X 𝔣.𝒜 𝔠.map).smooth :=
  ((tendsto_par hw).eventually hy.near).mono fun _ h => h.2.2.2.1

theorem eventually_rayPts (hw : ∀ k, (w k).Pos) : ∀ᶠ k in comap w (𝓝 0), (KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (yv (w k)) ∈ rayPts (trU 𝔣.Fch.r) :=
  ((tendsto_par hw).eventually hy.near).mono fun k h => h.2.2.2.2.2.2 (hw k)

/-- The points in the form of the hypotheses of `exists_glued_chart_read`. -/
theorem eventually_par (hw : ∀ k, (w k).Pos) : ∀ᶠ k in comap w (𝓝 0), kcen T.i.X 𝔣.𝒜 𝔠.map + (KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 1 ((KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (yv (w k))) ∈ 𝔣.Fch.r.retract ∧
    𝔣.Fch.par ((KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 1 ((KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (yv (w k)))) = T.i.X.retr.toFun (cenP T.i.X (w k)) :=
  ((tendsto_par hw).eventually hy.near).mono fun _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩

variable [DecidableEq (Pr T.i.X.B)] (hX : a.S.A.X.PObj.IsTame) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good 𝔣.L)
  {𝒢 : GluedMaps (agrees_cen T.i.X) κ} {N : Set a.S.A.Obj}

/-- **One point for all conditions**, with these coordinates: for each condition `R` which holds for all small members of the family there is a member `k` with `R k` and all data of `GermPoint`. -/
theorem exists_point (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hN : IsOpen N) (hxN : x ∈ N) (cover : ∀ᶠ w' in 𝓝 (0 : GlPar T.i.X), w'.Pos → w' ∈ range w) (pos : ∀ k, (w k).Pos) (param : ∀ k, 𝒢.x k = cenX T.i.X (w k))
    (chart : ∀ k, ∃ hp : T.i.X.retr.toFun (cenP T.i.X (w k)) ∈ T.i.X.O, 𝒢.mapOn k = chartMap hp ∧ ∀ m, (glued _ hp).IsLevel δ m) {R : κ → Prop} (hR : ∀ᶠ k in comap w (𝓝 0), R k) : ∃ k, R k ∧ Nonempty (GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 w 𝒢 yv N k) :=
  𝔣.exists_point hX hft hsec 𝒮 h𝒮 ha hn hb hN hxN cover (fun k => ⟨pos k, param k, chart k⟩) hy.tendsto (hy.near.mono fun _ h => ⟨h.2.2.1, h.2.2.2.2.2.2⟩) hR

end GermFace.IsCenCoord

end SFT
