import SFT.Orientation.FaceCentreRead
import SFT.Orientation.DecoTransport

/-!
# The orientation at an object near a building, read by the operator there

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.6 and §12.5.

Let `x` be a building at the centre of a chart, `γ` a path from `x`, and let the building of `γ(t)` have one floor and no nodes. `ChartTriv.eventually_transport_eq` compares the transport of the orientations along `γ` with the continuation of the orientations of the linearization `L` at `x` to the operator at `γ(t)`.

* **`ChartTriv.eq_ofOrx_of_transport`**: the continuation takes the orientation of `L` which reads the orientation at `x` for a decoration to the orientation which reads `S.or` at `γ(t)` for the transported decoration.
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
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hc : (T.pt x).1 = T.i.X.center) (hxs : x ∈ a.S.A.X.PObj.smoothSet)


variable [IsEmpty (FloorNode T.i.X.B)] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hX : a.S.A.X.PObj.IsTame} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp} (hC : CentreContinuous hd hX hF hft hsec hn hb)
  {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W) (hA₀ : (dShift f Fch.r Fch.𝓜 0).IsFredholm)
  {γ : (Fin 1 → ℝ) → a.S.A.Obj} (hγV : ∀ q, γ q ∈ T.V) (hγN : ∀ q, (T.pt (γ q)).1 ∈ Fch.N) (hγs : ∀ q, γ q ∈ a.S.A.X.PObj.smoothSet)

include hC in
/-- **The orientation at `y = γ(t)`.** Let `o` be the orientation of the linearization `L` at the centre which reads the orientation at `x` for the decoration `e`, and let `w` be the orientation of the operator at `γ(t)` to which the transport along `γ` takes `o`, as in `eventually_transport_eq`. Then `w` reads the orientation `S.or` at `γ(t)`,
for all choices `S` with the transported decoration. -/
theorem eq_ofOrx_of_transport (hγx : γ (pt1 0) = x) {t : ℝ} {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0}
    (d₀ : FillData (dShift f Fch.r Fch.𝓜 0)) (hp₀ : d₀.p = (faceData Fch hV (hγV (pt1 0)) (hγs _) (hγN _)).param.dr) (hq₀ : d₀.q = (faceData Fch hV (hγV (pt1 0)) (hγs _) (hγN _)).param.dq) (hR₀ : FaceReads Fch hV (hγV _) (hγs _) (hγN _) hF hA₀ d₀ hp₀ hq₀)
    (d : FillData A) (hp : d.p = (faceData Fch hV (hγV (pt1 t)) (hγs _) (hγN _)).param.dr) (hq : d.q = (faceData Fch hV (hγV (pt1 t)) (hγs _) (hγN _)).param.dq) {hA : A.IsFredholm} (hR : FaceReads Fch hV (hγV _) (hγs _) (hγN _) hF hA d hp hq)
    (hγt : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj fun q => γ (pt1 (q 0 * t))) (h₀ : γ (pt1 (pt1 0 0 * t)) = γ (pt1 0)) (h₁ : γ (pt1 (pt1 1 0 * t)) = γ (pt1 t)) (hfl : γ (pt1 t) ∈ floorSet a)
    {e₀ : NumDeco bp (SFT.bld T.i.X.hB)} {e : NumDeco bp (T.bld x)} (he : (decoMap bp (T.pt x).2).Rel e₀ e)
    (S : CentreSetup a 𝔉 bp (hγs (pt1 t))) (hS : S.deco = (ModelDeco.inTriv T (hγV (pt1 t))).symm (transport bp (T.pt (γ (pt1 t))).2 e₀.cls))
    {w : Orientation.Or (d.resOp hA)}
    (hw : (orLocalTransportLoc hX hft).transport (fun q => γ (pt1 (q 0 * t))) hγt h₀ h₁ (hγs _) (hγs _) (orxLocEquiv hft hsec _ (hγs _) (Reads.toOrx hR₀ (hγs _) hsec (d₀.orn hA₀ ((reads_centre Fch hV hc hxs hd hF hf hW hA₀).ofOrx hxs hsec (decoOrx hd hX hF hft hsec hn hb T T.mem hxs e))))) =
      orxLocEquiv hft hsec _ (hγs _) (Reads.toOrx hR (hγs _) hsec w)) :
    w = Reads.ofOrx hR (hγs _) hsec (S.or hd hF hsec) := by
  subst hγx
  have e1 := (toOrx_centre Fch hV hc hxs hd hF hf hW hA₀ d₀ hp₀ hq₀ hR₀ hsec ((reads_centre Fch hV hc hxs hd hF hf hW hA₀).ofOrx hxs hsec (decoOrx hd hX hF hft hsec hn hb T T.mem hxs e))).trans (Reads.toOrx_ofOrx _ hxs hsec _)
  have key := @or_eq_of_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC _ _ T T.mem hxs _ (hγV (pt1 t)) (hγs _) hfl _ _ he _ hγt (fun _ _ => hγV _) h₀ h₁ S hS
  have k1 := key (r := Reads.toOrx hR (hγs _) hsec w) e1
  have k2 : Reads.toOrx hR (hγs _) hsec w = S.or hd hF hsec := by with_reducible exact k1 hw
  exact (Reads.ofOrx_toOrx hR (hγs _) hsec w).symm.trans (congrArg (Reads.ofOrx hR (hγs _) hsec) k2)

end ChartTriv

end SFT
