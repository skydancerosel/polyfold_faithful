import SFT.Orientation.LimitDeco

/-!
# The transport of the orientations for a decoration

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §12.5.

Let `x` be a smooth object in a chart and `γ` a path in the chart from `x` to an object `p` whose building has one floor and no nodes, and let the decorations at `x` and at `p` be images of one decoration at the centre of the chart.

* **`transport_decoOrx`**: the transport along `γ` takes the orientation at `x` to the orientation `S.or` at `p`, for all choices `S` in a chart centred at `p` with this decoration. It is the converse of `decoOrx_eq_of_transport`. `or_eq_of_transport` is the same statement for the value at `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hX : a.S.A.X.PObj.IsTame} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp} (hC : CentreContinuous hd hX hF hft hsec hn hb) {x₀ x : a.S.A.Obj} {T : ChartTriv a x₀}

include hC

/-- **The transport of the orientation at `x`** along a path in the chart to an object `p` with one floor and no nodes is the orientation at `p` for the transported decoration. -/
theorem transport_decoOrx (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {p : a.S.A.Obj} (hpT : p ∈ T.V) (hps : p ∈ a.S.A.X.PObj.smoothSet) (hp : p ∈ floorSet a) {e₀ : NumDeco bp (bld T.i.X.hB)}
    {e : NumDeco bp (T.bld x)} (he : (decoMap bp (T.pt x).2).Rel e₀ e) {γ : (Fin 1 → ℝ) → a.S.A.Obj}
    (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ) (hγT : ∀ t ∈ Icc (0 : ℝ) 1, γ (pt1 t) ∈ T.V) (h₀ : γ (pt1 0) = x) (h₁ : γ (pt1 1) = p)
    (S : CentreSetup a 𝔉 bp hps) (hS : S.deco = (ModelDeco.inTriv T hpT).symm (transport bp (T.pt p).2 e₀.cls)) :
    (orLocalTransportLoc hX hft).transport γ hγ h₀ h₁ hxs hps (orxLocEquiv hft hsec x hxs (decoOrx hd hX hF hft hsec hn hb T hx hxs e)) = orxLocEquiv hft hsec p hps (S.or hd hF hsec) := by
  obtain ⟨ep, hep⟩ := (decoMap bp (T.pt p).2).exists_rel e₀
  have h2 : transport bp (T.pt p).2 e₀.cls = ep.cls := (DecoMap.map_mk_iff _).2 hep
  let c := ((orLocalTransportLoc hX hft).transport γ hγ h₀ h₁ hxs hps).symm (orxLocEquiv hft hsec p hps (S.or hd hF hsec))
  have h3 : (orxLocEquiv hft hsec x hxs).symm c = decoOrx hd hX hF hft hsec hn hb T hx hxs e := by
    refine decoOrx_eq_of_transport hC hx hxs hpT hps hp he hep hγ hγT h₀ h₁ ?_
    have e1 : S.or hd hF hsec = centreOrx hd hF hsec hps hn hb hp ((ModelDeco.inTriv T hpT).symm ep.cls) := by rw [CentreSetup.or_eq_centreOrx hn hb hp S, hS, h2]
    rw [Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply _ _).trans (congrArg _ e1)
  rw [← h3, Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ _

/-- The same for an orientation `r` at `p` to which the transport takes the orientation at `x`. -/
theorem or_eq_of_transport (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {p : a.S.A.Obj} (hpT : p ∈ T.V) (hps : p ∈ a.S.A.X.PObj.smoothSet) (hp : p ∈ floorSet a) {e₀ : NumDeco bp (bld T.i.X.hB)}
    {e : NumDeco bp (T.bld x)} (he : (decoMap bp (T.pt x).2).Rel e₀ e) {γ : (Fin 1 → ℝ) → a.S.A.Obj}
    (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ) (hγT : ∀ t ∈ Icc (0 : ℝ) 1, γ (pt1 t) ∈ T.V) (h₀ : γ (pt1 0) = x) (h₁ : γ (pt1 1) = p)
    (S : CentreSetup a 𝔉 bp hps) (hS : S.deco = (ModelDeco.inTriv T hpT).symm (transport bp (T.pt p).2 e₀.cls))
    {c : Orx a.F hF.2 x hxs} (hc : c = decoOrx hd hX hF hft hsec hn hb T hx hxs e) {r : Orx a.F hF.2 p hps} (hr : (orLocalTransportLoc hX hft).transport γ hγ h₀ h₁ hxs hps (orxLocEquiv hft hsec x hxs c) = orxLocEquiv hft hsec p hps r) : r = S.or hd hF hsec := by
  subst hc
  exact (orxLocEquiv hft hsec p hps).injective (hr.symm.trans (transport_decoOrx hC hx hxs hpT hps hp he hγ hγT h₀ h₁ S hS))

end SFT

