import SFT.Orientation.FaceCentreRead
import SFT.Orientation.DecoTransport
import SFT.Orientation.TransportRead
import SFT.Orientation.ReadChange
import SFT.Orientation.FaceCommonTransport
import SFT.Orientation.KernelTerm

/-!
# The path from a building to a nearby object, with the orientations

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.6 and §12.5.

* **`ChartTriv.TransportAt.exists_path`**: let `x` be the building at the centre of a chart, `y = γ(t)` an object with one floor and no nodes, and let the transport from `x` to `y` be the one of `TransportAt`. Then there is a path from the linearization at `x`, in the chart centred at `x`, to the operator at `y`, stabilized by an isomorphism, which takes the orientation at `x` for a decoration `e` to `S.or`, for all choices `S` at `y` with the transported decoration. The orientation at `x` is read in an arbitrary chart point.
* **`ChartTriv.TransportAt.exists_path_of_eq`**: the same for an operator `L` which is given with an equation `L = D(f)` in the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section


namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

namespace ChartTriv

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hc : (T.pt (a.S.A.X.PObj.levelVal 1 x)).1 = T.i.X.center) (hxs : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet)


variable [IsEmpty (FloorNode T.i.X.B)] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hX : a.S.A.X.PObj.IsTame} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp} (hC : CentreContinuous hd hX hF hft hsec hn hb)
  {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W) (hA₀ : (dShift f Fch.r Fch.𝓜 0).IsFredholm) [DecidableEq (Pr T.i.X.B)] {𝔅 : BuildingNecks C f (trU Fch.r)}

include hC hf hW in
set_option maxHeartbeats 1000000 in
/-- The path from `x` to `y`, with the orientation at `x` read in the chart centred at `x`. -/
theorem TransportAt.exists_path_centre {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {d₀ : FillData (dShift f Fch.r Fch.𝓜 0)}
    {𝒮 : Stab ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀} {h𝒮 : 𝒮.Good ⟨dShift f Fch.r Fch.𝓜 0, hA₀⟩} {γ : (Fin 1 → ℝ) → a.S.A.Obj} {v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1} {t : ℝ}
    (H : TransportAt Fch hV hX hF hft hsec 𝔅 (L := ⟨dShift f Fch.r Fch.𝓜 0, hA₀⟩) d₀ 𝒮 h𝒮 γ v t) (hγx : γ (pt1 0) = a.S.A.X.PObj.levelVal 1 x) (hγt : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj fun q => γ (pt1 (q 0 * t))) (hfl : γ (pt1 t) ∈ floorSet a)
    (hγV : γ (pt1 t) ∈ T.V) (hγs : γ (pt1 t) ∈ a.S.A.X.PObj.smoothSet) (hγN : (T.pt (γ (pt1 t))).1 ∈ Fch.N)
    (d : FillData (dShift f Fch.r Fch.𝓜 (v (pt1 t)))) (hp : d.p = (faceData Fch hV hγV hγs hγN).param.dr) (hq : d.q = (faceData Fch hV hγV hγs hγN).param.dq)
    {e₀ : NumDeco bp (SFT.bld T.i.X.hB)} {e : NumDeco bp (T.bld (a.S.A.X.PObj.levelVal 1 x))} (he : (decoMap bp (T.pt (a.S.A.X.PObj.levelVal 1 x)).2).Rel e₀ e)
    (S : CentreSetup a 𝔉 bp hγs) (hS : S.deco = (ModelDeco.inTriv T hγV).symm (transport bp (T.pt (γ (pt1 t))).2 e₀.cls)) :
    ∃ (hA : (dShift f Fch.r Fch.𝓜 (v (pt1 t))).IsFredholm) (hR : FaceReads Fch hV hγV hγs hγN hF hA d hp hq) (M : PathNear d.totA d.totG ⟨dShift f Fch.r Fch.𝓜 0, hA₀⟩ (SFT.Orientation.prodOp (d.resOp hA) d.isoOp)),
      (∀ s : unitInterval, (M.path s).1 = 𝔅.path (dShift f Fch.r Fch.𝓜 0) (v (pt1 t)) (dShift f Fch.r Fch.𝓜 (v (pt1 t))) s) ∧
      M.map ((reads_centre Fch hV hc hxs hd hF hf hW hA₀).ofOrx hxs hsec (decoOrx hd hX hF hft hsec hn hb T T.mem hxs e)) = sumRay (Reads.ofOrx hR hγs hsec (S.or hd hF hsec)) (unitOr d.isIso_isoOp) := by
  delta TransportAt at H
  ex_intro H with g1 g2 g3 hp₀ hq₀ hR₀ hP H'
  kernel_have H3 := H'.2 d hp hq
  ex_intro H3 with hA hR h' M H4
  have h₀ : γ (pt1 (pt1 0 0 * t)) = γ (pt1 0) := congrArg γ (by simp [pt1])
  have h₁ : γ (pt1 (pt1 1 0 * t)) = γ (pt1 t) := congrArg γ (by simp [pt1])
  have key := eq_ofOrx_of_transport Fch hV hc hxs hC hf hW hA₀ g1 g2 g3 hγx d₀ hp₀ hq₀ hR₀ d hp hq hR hγt h₀ h₁ hfl he S hS (w := d.orn hA (Stab.move h𝒮 h' ((reads_centre Fch hV hc hxs hd hF hf hW hA₀).ofOrx hxs hsec (decoOrx hd hX hF hft hsec hn hb T T.mem hxs e))))
  kernel_have h6 := H4.2.2 hγt h₀ h₁ ((reads_centre Fch hV hc hxs hd hF hf hW hA₀).ofOrx hxs hsec (decoOrx hd hX hF hft hsec hn hb T T.mem hxs e))
  kernel_have h7 := key h6
  kernel_have h5 := H4.2.1 ((reads_centre Fch hV hc hxs hd hF hf hW hA₀).ofOrx hxs hsec (decoOrx hd hX hF hft hsec hn hb T T.mem hxs e))
  have h8 := congrArg (fun w => sumRay w (unitOr d.isIso_isoOp)) h7
  kernel_trans h9 := h5 h8
  ex_use hA hR M
  constructor
  · kernel_app (H4.1)
  · kernel_app h9

include hC hf hW in
/-- **The path from `x` to `y`, with the orientations.** -/
theorem TransportAt.exists_path {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {d₀ : FillData (dShift f Fch.r Fch.𝓜 0)}
    {𝒮 : Stab ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀} {h𝒮 : 𝒮.Good ⟨dShift f Fch.r Fch.𝓜 0, hA₀⟩} {γ : (Fin 1 → ℝ) → a.S.A.Obj} {v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1} {t : ℝ}
    (H : TransportAt Fch hV hX hF hft hsec 𝔅 (L := ⟨dShift f Fch.r Fch.𝓜 0, hA₀⟩) d₀ 𝒮 h𝒮 γ v t) (hγx : γ (pt1 0) = a.S.A.X.PObj.levelVal 1 x) (hγt : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj fun q => γ (pt1 (q 0 * t))) (hfl : γ (pt1 t) ∈ floorSet a)
    (hγV : γ (pt1 t) ∈ T.V) (hγs : γ (pt1 t) ∈ a.S.A.X.PObj.smoothSet) (hγN : (T.pt (γ (pt1 t))).1 ∈ Fch.N)
    (d : FillData (dShift f Fch.r Fch.𝓜 (v (pt1 t)))) (hp : d.p = (faceData Fch hV hγV hγs hγN).param.dr) (hq : d.q = (faceData Fch hV hγV hγs hγN).param.dq)
    {e₀ : NumDeco bp (SFT.bld T.i.X.hB)} {e : NumDeco bp (T.bld (a.S.A.X.PObj.levelVal 1 x))} (he : (decoMap bp (T.pt (a.S.A.X.PObj.levelVal 1 x)).2).Rel e₀ e)
    (S : CentreSetup a 𝔉 bp hγs) (hS : S.deco = (ModelDeco.inTriv T hγV).symm (transport bp (T.pt (γ (pt1 t))).2 e₀.cls))
    (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) {S₀ : ↥p.T →L[ℝ] ↥p.K} (hS₀ : S₀ ∈ p.linSet a.F) :
    ∃ (n : Orientation.Near ((p.transferT (T.centrePt T.mem hxs)).trans (tanX Fch hV hc hxs)) ((p.transferK (T.centrePt T.mem hxs)).trans (fibX Fch hV hc hxs)) (ptOpr hF.2 p hS₀) ⟨dShift f Fch.r Fch.𝓜 0, hA₀⟩)
      (hA : (dShift f Fch.r Fch.𝓜 (v (pt1 t))).IsFredholm) (hR : FaceReads Fch hV hγV hγs hγN hF hA d hp hq) (M : PathNear d.totA d.totG ⟨dShift f Fch.r Fch.𝓜 0, hA₀⟩ (SFT.Orientation.prodOp (d.resOp hA) d.isoOp)),
      (∀ s : unitInterval, (M.path s).1 = 𝔅.path (dShift f Fch.r Fch.𝓜 0) (v (pt1 t)) (dShift f Fch.r Fch.𝓜 (v (pt1 t))) s) ∧
      M.map (Orientation.glue n (Polyfold.SBLocalization.readOr hF.2 hxs (decoOrx hd hX hF hft hsec hn hb T T.mem hxs e) hS₀)) = sumRay (Reads.ofOrx hR hγs hsec (S.or hd hF hsec)) (unitOr d.isIso_isoOp) := by
  refine Exists.elim (H.exists_path_centre Fch hV hc hxs hC hf hW hA₀ hγx hγt hfl hγV hγs hγN d hp hq he S hS) fun hA H => Exists.elim H fun hR H => Exists.elim H fun M H => ?_
  exact Exists.elim ((reads_centre Fch hV hc hxs hd hF hf hW hA₀).exists_glue_readOr hF.2 hxs hsec hS₀ (r := decoOrx hd hX hF hft hsec hn hb T T.mem hxs e) (Reads.toOrx_ofOrx _ hxs hsec _)) fun n hn' => ⟨n, hA, hR, M, H.1, (congrArg M.map hn').trans H.2⟩

include hC hf hW in
/-- `TransportAt.exists_path` for an operator `L` at the centre which is given with an equation `L = D(f)` in the chart. -/
theorem TransportAt.exists_path_of_eq {L : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hL : L.1 = dShift f Fch.r Fch.𝓜 0) {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {d₀ : FillData L.1}
    {𝒮 : Stab ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀} {h𝒮 : 𝒮.Good L} {γ : (Fin 1 → ℝ) → a.S.A.Obj} {v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1} {t : ℝ}
    (H : TransportAt Fch hV hX hF hft hsec 𝔅 d₀ 𝒮 h𝒮 γ v t) (hγx : γ (pt1 0) = a.S.A.X.PObj.levelVal 1 x) (hγt : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj fun q => γ (pt1 (q 0 * t))) (hfl : γ (pt1 t) ∈ floorSet a)
    (hγV : γ (pt1 t) ∈ T.V) (hγs : γ (pt1 t) ∈ a.S.A.X.PObj.smoothSet) (hγN : (T.pt (γ (pt1 t))).1 ∈ Fch.N)
    (d : FillData (dShift f Fch.r Fch.𝓜 (v (pt1 t)))) (hp : d.p = (faceData Fch hV hγV hγs hγN).param.dr) (hq : d.q = (faceData Fch hV hγV hγs hγN).param.dq)
    {e₀ : NumDeco bp (SFT.bld T.i.X.hB)} {e : NumDeco bp (T.bld (a.S.A.X.PObj.levelVal 1 x))} (he : (decoMap bp (T.pt (a.S.A.X.PObj.levelVal 1 x)).2).Rel e₀ e)
    (S : CentreSetup a 𝔉 bp hγs) (hS : S.deco = (ModelDeco.inTriv T hγV).symm (transport bp (T.pt (γ (pt1 t))).2 e₀.cls))
    (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) {S₀ : ↥p.T →L[ℝ] ↥p.K} (hS₀ : S₀ ∈ p.linSet a.F) :
    ∃ (n : Orientation.Near ((p.transferT (T.centrePt T.mem hxs)).trans (tanX Fch hV hc hxs)) ((p.transferK (T.centrePt T.mem hxs)).trans (fibX Fch hV hc hxs)) (ptOpr hF.2 p hS₀) L)
      (hA : (dShift f Fch.r Fch.𝓜 (v (pt1 t))).IsFredholm) (hR : FaceReads Fch hV hγV hγs hγN hF hA d hp hq) (M : PathNear d.totA d.totG L (SFT.Orientation.prodOp (d.resOp hA) d.isoOp)),
      (∀ s : unitInterval, (M.path s).1 = 𝔅.path L.1 (v (pt1 t)) (dShift f Fch.r Fch.𝓜 (v (pt1 t))) s) ∧
      M.map (Orientation.glue n (Polyfold.SBLocalization.readOr hF.2 hxs (decoOrx hd hX hF hft hsec hn hb T T.mem hxs e) hS₀)) = sumRay (Reads.ofOrx hR hγs hsec (S.or hd hF hsec)) (unitOr d.isIso_isoOp) := by
  obtain ⟨A, hA₀⟩ := L
  change A = _ at hL
  subst hL
  have k := H.exists_path Fch hV hc hxs hC hf hW hA₀ hγx hγt hfl hγV hγs hγN d hp hq he S hS p hS₀
  kernel_app k

end ChartTriv

end SFT


/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_path_centre", "exists_path", "exists_path_of_eq"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
