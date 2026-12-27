import SFT.Orientation.RetrPathFace
import SFT.Orientation.FaceTransport

/-!
# One building near the face for the transport and all readings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* `ChartTriv.TransportAt`: the conclusion of `ChartTriv.eventually_transport_eq` at one time `t` of a path `γ`, for one stabilization `𝒮`, the data `d₀` of the filler at the building, and all data `d` at `γ(t)`.
* **`ChartTriv.exists_commonPoint_transport`**: `FaceChart.exists_commonPoint_face` with this statement. For one stabilization `𝒮` which is good at the building there are a path `γ`, a time `t > 0` and a member `k` of the family of gluing parameters such that `γ(t)` is the building at `P(w_k, v₀)`, the transport along `γ` and the gluing map `M` are both the move by `𝒮`, and the
properties `R` of the family and `S` of the points near the centre hold.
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
open Perturbation


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX


namespace ChartTriv

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')

section Final

variable [DecidableEq (Pr T.i.X.B)] (hX : a.S.A.X.PObj.IsTame) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
  {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (𝔅 : BuildingNecks C f (trU Fch.r))

/-- **The transport from the building to `γ(t)`, and the gluing map**: the conclusion of `ChartTriv.eventually_transport_eq` at the time `t`. -/
def TransportAt {L : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (d₀ : FillData L.1) {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good L)
    (γ : (Fin 1 → ℝ) → a.S.A.Obj) (v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1) (t : ℝ) : Prop :=
  ∃ (hγV : ∀ q, γ q ∈ T.V) (hγN : ∀ q, (T.pt (γ q)).1 ∈ Fch.N) (hγs : ∀ q, γ q ∈ a.S.A.X.PObj.smoothSet) (hp₀ : d₀.p = (faceData Fch hV (hγV (pt1 0)) (hγs _) (hγN _)).param.dr) (hq₀ : d₀.q = (faceData Fch hV (hγV (pt1 0)) (hγs _) (hγN _)).param.dq) (hR₀ : FaceReads Fch hV (hγV _) (hγs _) (hγN _) hF L.2 d₀ hp₀ hq₀),
    ∃ hP : ∀ s : unitInterval, (𝔅.path L.1 (v (pt1 t)) (dShift f Fch.r Fch.𝓜 (v (pt1 t))) s).IsFredholm, GoodAlong L (toPath _ (𝔅.continuous_path _ _ _) hP) 𝒮 h𝒮 ∧
      ∀ (d : FillData (dShift f Fch.r Fch.𝓜 (v (pt1 t)))) (hp : d.p = (faceData Fch hV (hγV (pt1 t)) (hγs _) (hγN _)).param.dr) (hq : d.q = (faceData Fch hV (hγV (pt1 t)) (hγs _) (hγN _)).param.dq),
      ∃ (hA : (dShift f Fch.r Fch.𝓜 (v (pt1 t))).IsFredholm) (hR : FaceReads Fch hV (hγV _) (hγs _) (hγN _) hF hA d hp hq) (h' : 𝒮.Good ⟨dShift f Fch.r Fch.𝓜 (v (pt1 t)), hA⟩) (M : PathNear d.totA d.totG L (SFT.Orientation.prodOp (d.resOp hA) d.isoOp)),
        (∀ s : unitInterval, (M.path s).1 = 𝔅.path L.1 (v (pt1 t)) (dShift f Fch.r Fch.𝓜 (v (pt1 t))) s) ∧ (∀ o : Orientation.Or L, M.map o = sumRay (d.orn hA (Stab.move h𝒮 h' o)) (unitOr d.isIso_isoOp)) ∧
        ∀ (hγt : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj fun q => γ (pt1 (q 0 * t))) (h₀ : γ (pt1 (pt1 0 0 * t)) = γ (pt1 0)) (h₁ : γ (pt1 (pt1 1 0 * t)) = γ (pt1 t)) (o : Orientation.Or L),
          (orLocalTransportLoc hX hft).transport (fun q => γ (pt1 (q 0 * t))) hγt h₀ h₁ (hγs _) (hγs _) (orxLocEquiv hft hsec _ (hγs _) (Reads.toOrx hR₀ (hγs _) hsec (d₀.orn L.2 o))) =
            orxLocEquiv hft hsec _ (hγs _) (Reads.toOrx hR (hγs _) hsec (d.orn hA (Stab.move h𝒮 h' o)))

set_option maxHeartbeats 1600000 in
/-- **One building for the transport and all readings.** Let `𝒮` be good at `L = D(f̂ - s_0)(0)`, and let `d₀` be data of the filler at `L` which read the orientations at the building `x`. Then the path `γ`, the time `t` and the member `k` of `FaceChart.exists_commonPoint_face` can be chosen such that the conclusion of `ChartTriv.eventually_transport_eq` holds at `t` for this `𝒮`. -/
theorem exists_commonPoint_transport (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W)
    {L : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hL : L.1 = dShift f Fch.r Fch.𝓜 0) (hxV : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (hxN : (T.pt x).1 ∈ Fch.N)
    (d₀ : FillData L.1) (hp₀ : d₀.p = (faceData Fch hV hxV hxs hxN).param.dr) (hq₀ : d₀.q = (faceData Fch hV hxV hxs hxN).param.dq) (hR₀ : FaceReads Fch hV hxV hxs hxN hF L.2 d₀ hp₀ hq₀)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good L)
    (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hc : (T.pt x).1 = T.i.X.center) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N)
    {κ : Type*} {w : κ → GlPar T.i.X} (hw : ∀ᶠ u in 𝓝 (0 : GlPar T.i.X), u.Pos → u ∈ range w)
    {y : GlPar T.i.X → (KSrc T.i.X 𝒜 h) 2} (hy : ∀ᶠ u in 𝓝[{u | ∀ m, 0 ≤ u.1 m}] (0 : GlPar T.i.X), projK (C.inv (T.i.X.retr.toFun (cenP T.i.X u))) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 2 (y u))
    {R : κ → Prop} (hR : ∀ᶠ k in comap w (𝓝 0), R k) {S : T.i.X.Sp 0 → Prop} (hS : ∀ᶠ p in 𝓝 T.i.X.center, S p)
    {U : Set (GlPar T.i.X)} (hU : U ∈ 𝓝 0) {𝒱₁ : Set (T.i.X.Sp 0)} (h𝒱₁ : 𝒱₁ ∈ 𝓝 T.i.X.center) :
    ∃ (γ : (Fin 1 → ℝ) → a.S.A.Obj) (v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1) (t : ℝ) (k : κ), Fch.IsFloorPath (x := x) N γ v ∧ 0 < t ∧ w k ∈ U ∧ (w k).Pos ∧ (T.pt (γ (pt1 t))).1 = T.i.X.retr.toFun (cenP T.i.X (w k)) ∧
      (KSrc T.i.X 𝒜 h).incl 1 (y (w k)) = v (pt1 t) ∧ R k ∧ S (T.i.X.retr.toFun (cenP T.i.X (w k))) ∧ TransportAt Fch hV hX hF hft hsec 𝔅 d₀ 𝒮 h𝒮 γ v t ∧
      T.i.X.retr.toFun (cenP T.i.X (w k)) ∈ T.i.X.O ∧ T.i.X.retr.toFun (cenP T.i.X (w k)) ∈ 𝒱₁ ∧ (T.i.X.retr.toFun (cenP T.i.X (w k))).2 = 0 ∧ (T.i.X.retr.toFun (cenP T.i.X (w k))).1.1 = (w k).1 ∧ (T.i.X.retr.toFun (cenP T.i.X (w k))).1.2.1 = (w k).2 ∧
      (∀ l, (T.i.X.retr.toFun (cenP T.i.X (w k))).1.1 l ≠ 0) ∧ (∀ l, (T.i.X.retr.toFun (cenP T.i.X (w k))).1.2.1 l ≠ 0) ∧
      ∀ z, Change.OffDiscs T.i.X z → z ∉ T.i.X.B.punct → uOf (T.i.X.retr.toFun (cenP T.i.X (w k))) z = uOf T.i.X.center z := by
  have key : ∀ γ v, Fch.IsFloorPath (x := x) N γ v → ∀ᶠ t in 𝓝[>] (0 : ℝ), TransportAt Fch hV hX hF hft hsec 𝔅 d₀ 𝒮 h𝒮 γ v t := by
    rintro γ v ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -, -⟩
    have e : ∀ z (_ : z = x) (z1 : z ∈ T.V) (z2 : z ∈ a.S.A.X.PObj.smoothSet) (z3 : (T.pt z).1 ∈ Fch.N), ∃ (q1 : d₀.p = (faceData Fch hV z1 z2 z3).param.dr) (q2 : d₀.q = (faceData Fch hV z1 z2 z3).param.dq), FaceReads Fch hV z1 z2 z3 hF L.2 d₀ q1 q2 := by
      rintro z rfl z1 z2 z3
      exact ⟨hp₀, hq₀, hR₀⟩
    obtain ⟨q1, q2, q3⟩ := e _ c9 (c2 (pt1 0)) (c4 _) (c3 _)
    exact (eventually_transport_eq Fch hV ha hX hF hft hsec hf hW 𝔅 c1 c2 c3 c4 c5 c6 c7 c8 hL d₀ q1 q2 q3 𝒮 h𝒮).mono fun t ht => ⟨c2, c3, c4, q1, q2, q3, ht⟩
  exact Fch.exists_commonPoint_face hB hV hc hN hx hw hy hR hS key hU h𝒱₁

end Final

end ChartTriv

end SFT
