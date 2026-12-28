import SFT.Orientation.BreakCuts
import SFT.Orientation.GermFloors
import SFT.Orientation.NeckJoinMarkers

/-!
# One point near a face with all data

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The sign rule at a joined building `x` compares the orientation at `x` with the orientation at one building `y` with one floor near `x`. Every step of the comparison holds "for all small gluing parameters", for its own bound. Here all of them are met at once.

* **`GermPoint`**: a path `γ` from `x`, a time `t > 0` and a member `k` of the family of glued maps with `y = γ(t)` the building at `P(w_k, v₀)`; the transport along `γ`; the operator at `y` with the data of the filler; choices `S` in a chart centred at `y`, whose decoration comes from the decoration `e₀` at the centre; the isomorphism of the glued surface with the surface of `S`; the change `C` of the charts; the conditions `NearFaceCon`, the variations and the constraints.
* **`GermFace.exists_point`**: for every condition `R` which holds for all small gluing parameters there is such a point with `R k`. So all other conditions, for example the input for the variations and constraints, the length of the necks and the sign of the necks, are put into `R`.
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

variable (𝔣 : GermFace 𝔠 hx hF) [DecidableEq (Pr T.i.X.B)] (hX : a.S.A.X.PObj.IsTame) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good 𝔣.L)
  {κ : Type} (w : κ → GlPar T.i.X) (𝒢 : GluedMaps (agrees_cen T.i.X) κ) (yv : GlPar T.i.X → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 2) (N : Set a.S.A.Obj)

/-- **A point near the face with all data**, over the chart `𝔣` at the face, for the member `k` of the family `𝒢` of glued maps with the parameters `w`; `𝒮` is a stabilization at the centre and `yv` are the coordinates of the points `P(w, v₀)`. -/
structure GermPoint (k : κ) where
  /-- the path from `x`, its coordinates, and the time -/
  γ : (Fin 1 → ℝ) → a.S.A.Obj
  z : (Fin 1 → ℝ) → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 1
  t : ℝ
  path : 𝔣.Fch.IsFloorPath (x := x) N γ z
  t_pos : 0 < t
  /-- the building at the time `t` -/
  pos : (w k).Pos
  point : (T.pt (γ (pt1 t))).1 = T.i.X.retr.toFun (cenP T.i.X (w k))
  coord : (KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (yv (w k)) = z (pt1 t)
  smooth : γ (pt1 t) ∈ a.S.A.X.PObj.smoothSet
  hyT : γ (pt1 t) ∈ T.V
  hyN : (T.pt (γ (pt1 t))).1 ∈ 𝔣.Fch.N
  floor : γ (pt1 t) ∈ floorSet a
  def_zero : (T.pt (γ (pt1 t))).1.2 = 0
  par_ne : ∀ l, (T.pt (γ (pt1 t))).1.1.1 l ≠ 0
  off : ∀ y, Perturbation.Change.OffDiscs T.i.X y → y ∉ T.i.X.B.punct → uOf (T.pt (γ (pt1 t))).1 y = uOf T.i.X.center y
  /-- the transport along the path, and the operator at `y` -/
  transport : TransportAt 𝔣.Fch 𝔣.hV hX hF hft hsec 𝔣.necks 𝔣.d₀ 𝒮 h𝒮 γ z t
  fredholm : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (z (pt1 t))).IsFredholm
  fd : FillData (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (z (pt1 t)))
  fd_p : fd.p = (faceData 𝔣.Fch 𝔣.hV hyT smooth hyN).param.dr
  fd_q : fd.q = (faceData 𝔣.Fch 𝔣.hV hyT smooth hyN).param.dq
  /-- the choices in a chart centred at `y`, with the decoration from `e₀`, and the glued surface -/
  S : CentreSetup a 𝔉 bp smooth
  Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt (γ (pt1 t))).1 (T.pt (γ (pt1 t))).2)
  isId : S.IsIdOf hyT Φ₀
  deco : S.deco = (ModelDeco.inTriv T hyT).symm (ChartData.transport bp (T.pt (γ (pt1 t))).2 𝔠.e₀.num.cls)
  mapOn : 𝒢.mapOn k = chartMap (T.pt (γ (pt1 t))).2
  g : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn k).1.1.1 (𝒢.mapOn k).1.2).Iso S.T.i.X.Srf
  r : ℝ
  isoTo : (𝒢.mapOn k).IsoTo S.T.i.X g r
  g_pr : ∀ (y : S.T.i.X.Srf.S) (z' : (NodedSurface.sigma T.i.X.Y).S), g.φ (𝒢.pr k z') = y ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center y) = ChartData.pr (T.pt (γ (pt1 t))).1 z'
  /-- the change of the charts, the constraints and the variations -/
  C : Perturbation.Change S.T.i.X T.i.X (T.pt (γ (pt1 t))).2 Φ₀
  cyl : S.T.i.X.floorLev.cyl = ∅
  [ne₁ : Nonempty S.T.i.X.Srf.S]
  [ne₂ : Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt (γ (pt1 t))).1)).S]
  near : ∀ j, S.NearFaceCon C cyl j
  cuts : ∀ j, S.HasCuts C cyl j

attribute [instance] GermPoint.ne₁ GermPoint.ne₂

variable {w 𝒢 yv N}

set_option maxHeartbeats 3200000 in
/-- **One point for all conditions.** Let `w`, `𝒢` be the family of glued maps of the chart (`exists_glued_chart_read`), `yv` the coordinates of the points `P(w, v₀)` (`FaceChart.exists_cenCoord`), `𝒮` a stabilization which is good at the centre, `N` a neighbourhood of `x`, and let `R` hold for all small gluing parameters. Then there are a member `k` of the family with `R k` and all data of `GermPoint`. -/
theorem GermFace.exists_point (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hN : IsOpen N) (hxN : x ∈ N) (hw : ∀ᶠ w' in 𝓝 (0 : GlPar T.i.X), w'.Pos → w' ∈ range w)
    (h𝒢 : ∀ k, (w k).Pos ∧ 𝒢.x k = cenX T.i.X (w k) ∧ ∃ hp : T.i.X.retr.toFun (cenP T.i.X (w k)) ∈ T.i.X.O, 𝒢.mapOn k = chartMap hp ∧ ∀ m, (glued _ hp).IsLevel δ m) (hy0 : Tendsto yv (𝓝[{w' | ∀ m, 0 ≤ w'.1 m}] 0) (𝓝 0))
    (hy : ∀ᶠ w' in 𝓝[{w' | ∀ m, 0 ≤ w'.1 m}] (0 : GlPar T.i.X), projK (𝔣.C.inv (T.i.X.retr.toFun (cenP T.i.X w'))) = kcen T.i.X 𝔣.𝒜 𝔠.map + (KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 2 (yv w') ∧ (w'.Pos → (KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (yv w') ∈ rayPts (trU 𝔣.Fch.r)))
    {R : κ → Prop} (hR : ∀ᶠ k in comap w (𝓝 0), R k) : ∃ k, R k ∧ Nonempty (GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 w 𝒢 yv N k) := by
  have := 𝔠.noNode
  have hw0 : Tendsto w (comap w (𝓝 0)) (𝓝[{w' | ∀ m, 0 ≤ w'.1 m}] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_comap, Eventually.of_forall fun k m => ((h𝒢 k).1.1 m).le⟩
  have hz0 : Tendsto (fun k => (KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (yv (w k))) (comap w (𝓝 0)) (𝓝[rayPts (trU 𝔣.Fch.r)] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (hw0.eventually hy).mono fun k hk => hk.2 (h𝒢 k).1⟩
    have h1 := (((KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1).continuous.tendsto 0).comp (hy0.comp hw0)
    rwa [map_zero] at h1
  obtain ⟨γ, z, t, k, p1, p2, -, p3, p4, p5, ⟨p6, p6'⟩, p7, p8, p9, -, p10, -, -, p11, -, p12⟩ := exists_commonPoint_transport 𝔣.Fch 𝔣.hV hX hF hft hsec 𝔣.necks ha 𝔣.filled 𝔣.sub 𝔣.L_eq T.mem hx 𝔣.hxN 𝔣.d₀ 𝔣.hp₀ 𝔣.hq₀ 𝔣.reads 𝒮 h𝒮 𝔠.level 𝔠.centred hN hxN hw
    (hy.mono fun _ h => h.1) (hR.and (hz0.eventually 𝔣.fill)) (𝔠.eventually_cuts) univ_mem (univ_mem : univ ∈ 𝓝 T.i.X.center)
  have c2 := p1.2.1 (pt1 t)
  have c3 := p1.2.2.1 (pt1 t)
  have c4 := p1.2.2.2.1 (pt1 t)
  have c5 := p1.2.2.2.2.1 (pt1 t)
  have c6 := p1.2.2.2.2.2.2.2.2.2.2 t p2
  rw [← p4] at p7 p10 p11 p12
  rw [p5] at p6'
  obtain ⟨hA, fd, f1, f2⟩ := p6' c2 c4 c3 c5
  have hm : 𝒢.mapOn k = chartMap (T.pt (γ (pt1 t))).2 := by
    obtain ⟨-, -, hp, h1, -⟩ := h𝒢 k
    have key : ∀ (p : T.i.X.Sp 0) (hp' : p ∈ T.i.X.O), p = T.i.X.retr.toFun (cenP T.i.X (w k)) → 𝒢.mapOn k = chartMap hp' := by
      rintro p hp' rfl; exact h1
    exact key _ _ p4
  obtain ⟨S, Φ₀, hI, hS, g, r, hg, hgp⟩ := exists_centreSetup_glued hn hb c4 c2 c6 hm 𝔠.e₀.num
  obtain ⟨C⟩ := Perturbation.Change.nonempty (T.pt (γ (pt1 t))).2 Φ₀
  obtain ⟨hc, i1, i2, h1⟩ := p7 p12 p10 p11 S C
  exact ⟨k, p6, ⟨{ γ := γ, z := z, t := t, path := p1, t_pos := p2, pos := p3, point := p4, coord := p5, smooth := c4, hyT := c2, hyN := c3, floor := c6, def_zero := p10, par_ne := p11, off := p12, transport := p8, fredholm := hA, fd := fd, fd_p := f1, fd_q := f2, S := S, Φ₀ := Φ₀, isId := hI, deco := hS, mapOn := hm, g := g, r := r, isoTo := hg, g_pr := hgp, C := C, cyl := hc, ne₁ := i1, ne₂ := i2, near := fun j => (h1 j).1, cuts := fun j => (h1 j).2 }⟩⟩

end SFT
