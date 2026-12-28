import SFT.Orientation.LimitDeco
import SFT.Invariance.FacePathDeco

/-!
# The transport of the orientations between two objects of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §12.5.

Let `γ` be a path in a chart between two smooth objects, and let the decorations at its ends be images of one decoration at the centre of the chart (`ChartTriv.Par`). The buildings over both ends may have several floors and nodes.

* **`transport_decoOrx_of_rel`**: the transport along `γ` takes the orientation at the first object to the one at the second object.
* **`transport_limDeco`**: the same for `limDeco` and the transport `orLocalTransport`.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

section General

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}
  {hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hX : a.S.A.X.PObj.IsTame} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp} (hC : CentreContinuous hd hX hF hft hsec hn hb) {x₀ x : a.S.A.Obj} {T : ChartTriv a x₀}

theorem form_move_eq (hx : x ∈ T.V) (z : a.S.A.Obj) : (T.move hx).form z = T.form z := by
  dsimp only [ChartTriv.form, ChartTriv.move]

theorem existsUnique_choose_congr {ι : Type*} {P P' : ι → Prop} (e : P = P') (h : ∃! f, P f) (h' : ∃! f, P' f) : h.choose = h'.choose := by
  subst e; rfl

theorem isMorIso_move {x₁ : a.S.A.Obj} (T₁ : ChartTriv a x₁) (hx : x ∈ T.V) (φ : a.S.A.Mor) (y y' : a.S.A.Obj) (f : (T₁.bld y).Iso (T.bld y')) : T₁.IsMorIso (T.move hx) φ f ↔ T₁.IsMorIso T φ f := by
  have h : ∀ (l : a.S.A.P ⁻¹' {y'} → (T.bld y').mu δ 0), l = T.form y' → ((∀ (w : a.S.A.W) (h : a.S.A.P w = a.S.A.X.src φ) (h1 : a.S.A.P w = y) (h2 : a.S.A.P (a.S.A.E.μ ⟨(φ, w), h⟩) = y'), f.act 0 (T₁.form y ⟨w, h1⟩) = l ⟨a.S.A.E.μ ⟨(φ, w), h⟩, h2⟩) ↔ T₁.IsMorIso T φ f) := by
    rintro _ rfl; exact Iff.rfl
  exact h _ (congrArg DFunLike.coe (form_move_eq (T := T) hx y'))

theorem inTriv_move (hx : x ∈ T.V) {z : a.S.A.Obj} (hz : z ∈ T.V) : ModelDeco.inTriv (bp := bp) (T.move hx) hz = ModelDeco.inTriv (bp := bp) T hz := by
  have h : ChartTriv.morIso (T := modelTriv a z) (T' := T.move hx) (a.S.A.X.unit z) (a.S.A.X.src_unit z) (a.S.A.X.tgt_unit z) (modelTriv a z).mem hz = ChartTriv.morIso (T := modelTriv a z) (T' := T) (a.S.A.X.unit z) (a.S.A.X.src_unit z) (a.S.A.X.tgt_unit z) (modelTriv a z).mem hz :=
    existsUnique_choose_congr (funext fun f => propext (isMorIso_move (modelTriv a z) hx (a.S.A.X.unit z) z z f)) _ _
  exact congrArg (DecoClass.mapIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt) h

/-- The orientation depends on the trivialization only by its chart, not by the object at which it is centred. -/
theorem decoOrx_move (hx : x ∈ T.V) {z : a.S.A.Obj} (hz : z ∈ T.V) (hzs : z ∈ a.S.A.X.PObj.smoothSet) (e : NumDeco bp (T.bld z)) :
    decoOrx hd hX hF hft hsec hn hb (T.move hx) hz hzs e = decoOrx hd hX hF hft hsec hn hb T hz hzs e := by
  unfold decoOrx
  exact congrArg (limOrx hX hF hft hsec (floorOrx hd hF hft hsec hn hb) z hzs) (congrArg (fun f : ModelDeco a bp z ≃ DecoClass bp (T.bld z) => f.symm e.cls) (inTriv_move hx hz))

include hC

/-- **The transport along a path in a chart** takes the orientation at `x` to the one at `p`, if the decorations are images of one decoration at the centre. -/
theorem transport_decoOrx_of_rel (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {p : a.S.A.Obj} (hpT : p ∈ T.V) (hps : p ∈ a.S.A.X.PObj.smoothSet) {e₀ : NumDeco bp (bld T.i.X.hB)}
    {e : NumDeco bp (T.bld x)} {ep : NumDeco bp (T.bld p)} (he : (decoMap bp (T.pt x).2).Rel e₀ e) (hep : (decoMap bp (T.pt p).2).Rel e₀ ep) {γ : (Fin 1 → ℝ) → a.S.A.Obj}
    (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ) (hγT : ∀ t ∈ Icc (0 : ℝ) 1, γ (pt1 t) ∈ T.V) (h₀ : γ (pt1 0) = x) (h₁ : γ (pt1 1) = p) :
    (orLocalTransportLoc hX hft).transport γ hγ h₀ h₁ hxs hps (orxLocEquiv hft hsec x hxs (decoOrx hd hX hF hft hsec hn hb T hx hxs e)) =
      orxLocEquiv hft hsec p hps (decoOrx hd hX hF hft hsec hn hb T hpT hps ep) := by
  have h := ((isFloorOrientation_floorOrx hC).isLimitOn_limOrx T hx ((ModelDeco.inTriv T hx).symm e.cls)).cont.2 γ hγ hγT h₀ h₁ hxs hps
  rw [triSec_of_mem _ hx, triSec_of_mem _ hpT, ModelDeco.loc_self, loc_symm_cls hx hpT he hep] at h
  exact h

/-- The same for the transport `orLocalTransport`. -/
theorem orTransport_decoOrx_of_rel [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × a.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj))]
    [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj))]
    [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj) → (Fin n → ℝ) × a.S.A.Obj))]
    (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {p : a.S.A.Obj} (hpT : p ∈ T.V) (hps : p ∈ a.S.A.X.PObj.smoothSet) {e₀ : NumDeco bp (bld T.i.X.hB)}
    {e : NumDeco bp (T.bld x)} {ep : NumDeco bp (T.bld p)} (he : (decoMap bp (T.pt x).2).Rel e₀ e) (hep : (decoMap bp (T.pt p).2).Rel e₀ ep) {γ : (Fin 1 → ℝ) → a.S.A.Obj}
    (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ) (hγT : ∀ t ∈ Icc (0 : ℝ) 1, γ (pt1 t) ∈ T.V) (h₀ : γ (pt1 0) = x) (h₁ : γ (pt1 1) = p) :
    (orLocalTransport hX hbump hft hsec).transport γ hγ h₀ h₁ hxs hps (decoOrx hd hX hF hft hsec hn hb T hx hxs e) = decoOrx hd hX hF hft hsec hn hb T hpT hps ep :=
  (orxLocEquiv hft hsec p hps).injective ((intertwines_orxLocEquiv hX hbump hft hsec γ hγ h₀ h₁ hxs hps _).trans (transport_decoOrx_of_rel hC hx hxs hpT hps he hep hγ hγT h₀ h₁))

end General

section Rep

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]
  {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp} (hC : CentreContinuous hd hX hF hft hsec hn hb) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions)
include hC

/-- **The transport of `limDeco`** along a path in the chart of `T`, for decorations which belong together. -/
theorem transport_limDeco {x₀ : R.S.A.Obj} (T : ChartTriv R x₀) {y y' : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y ∈ T.V) (hy' : R.S.A.X.PObj.levelVal 1 y' ∈ T.V)
    (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hs' : R.S.A.X.PObj.levelVal 1 y' ∈ R.S.A.X.PObj.smoothSet)
    {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 y))} {d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 y'))} (h : T.Par d d') {γ : (Fin 1 → ℝ) → R.S.A.Obj}
    (hγ : (rnPolyfold 1).IsScSmoothMap R.S.A.X.PObj γ) (hγT : ∀ t ∈ Icc (0 : ℝ) 1, γ (pt1 t) ∈ T.V) (h₀ : γ (pt1 0) = R.S.A.X.PObj.levelVal 1 y) (h₁ : γ (pt1 1) = R.S.A.X.PObj.levelVal 1 y') :
    (orLocalTransport hX hbump hft hsec).transport γ hγ h₀ h₁ hs hs' (limDeco hd hX hF hft hsec hn hb y (T.move hy) d hs) = limDeco hd hX hF hft hsec hn hb y' (T.move hy') d' hs' := by
  obtain ⟨e₀, e, e', rfl, rfl, h3, h4⟩ := h
  have k := orTransport_decoOrx_of_rel hC hbump hy hs hy' hs' h3 h4 hγ hγT h₀ h₁
  have k1 := (limDeco_eq_decoOrx hC (T.move hy) e hs).trans (decoOrx_move (T := T) hy hy hs e)
  have k2 := (limDeco_eq_decoOrx hC (T.move hy') e' hs').trans (decoOrx_move (T := T) hy' hy' hs' e')
  exact (congrArg _ k1).trans (k.trans k2.symm)

end Rep

end SFT
