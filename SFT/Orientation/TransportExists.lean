import SFT.Orientation.FaceCommonTransport
import SFT.Orientation.PointContinuous
import SFT.SectionIndex.CentreIndex

/-!
# The transport from a building to the objects near it: existence of the data

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11.

* **`IsFilledSection.exists_isFredholm_kcen`**: the linearization of a filled section at the centre of the chart is a Fredholm operator, at every building of all classes, with interfaces and nodes.
* **`exists_transportAt`**: at every smooth object `x` of the space of stable buildings over a closed manifold there are all data of `ChartTriv.eventually_transport_eq`, and paths from `x` for which its conclusion holds for all small times.
* **`exists_transportAt_ellipsoid`**: an example with two floors and an interface pair.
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

/-! ## 1. The linearization at the centre -/

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

set_option maxHeartbeats 1600000 in
/-- **The linearization of a filled section at the centre is a Fredholm operator**, on every sufficiently small neighbourhood in the partial quadrant. -/
theorem IsFilledSection.exists_isFredholm_kcen (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsFilledSection Fc D f W s₂) :
    ∃ W' ⊆ W, IsOpen W' ∧ kcen X 𝒜 h ∈ W' ∧ ∀ U : Set ((KSrc X 𝒜 h) 0), IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U → 0 ∈ U → (∀ v ∈ U, kcen X 𝒜 h + v ∈ W') →
      (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) 0).IsFredholm := by
  obtain ⟨G⟩ := nonempty_gaugeOps Fc
  obtain ⟨W₀, a1, a2, a3, a4⟩ := exists_isConjugateToBasicGerm_tgtInv hB hf G
  obtain ⟨W₁, b1, b2, b3⟩ := exists_gaugeDom C (Fc.s₀ + 3)
  have hW₃ := a1.inter b1
  refine ⟨W₀ ∩ W₁, inter_subset_left.trans a3, hW₃, ⟨a2, b2⟩, fun U hU h0 hUW => ?_⟩
  obtain ⟨q1, q2⟩ := GaugeOps.isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) a1
  have hz : (0 : (KSrc X 𝒜 h) 0) ∈ {v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h := ⟨(congrArg (· ∈ _) (add_zero (kcen X 𝒜 h))).mpr a2, fun _ => le_rfl⟩
  have hquad : ∀ v ∈ U, v ∈ kquad X 𝒜 h := fun v hv => by
    obtain ⟨-, O, -, e⟩ := id hU
    exact (e.subset hv).2
  have hm : MapsTo (fun v => kcen X 𝒜 h + v) U ((W₀ ∩ W₁) ∩ kquad X 𝒜 h) := fun v hv => ⟨hUW v hv, (kcen_add_mem v).2 (hquad v hv)⟩
  have hd : ∀ p ∈ (W₀ ∩ W₁) ∩ kquad X 𝒜 h, GaugeDom C (Fc.s₀ + 3) p := fun p hp => b3 p ⟨hp.1.2, hp.2⟩
  have hfs : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => f (kcen X 𝒜 h + v) :=
    IsScSmooth.comp hU.isScDomain (isRelOpen_kquad hf.isOpen).isScDomain hf.smooth (GaugeOps.isScSmooth_trans hU kcen_mem_smooth) fun v hv => ⟨a3 (hm hv).1.1, (hm hv).2⟩
  -- the value at the centre
  have hsm : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := mem_smooth_kcen hf.smooth hf.cen_mem
  obtain ⟨w, hw⟩ := ((mapBundle 𝒜 h).sp 2 le_rfl).mem_smooth_iff.1 hsm 1
  have hws : (w : ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).shift.smooth := by
    refine (ScScale.mem_smooth_iff _).2 fun m => ?_
    obtain ⟨z, hz⟩ := ((mapBundle 𝒜 h).sp 2 le_rfl).mem_smooth_iff.1 hsm (m + 1)
    refine ⟨z, ((mapBundle 𝒜 h).sp 2 le_rfl).toBase_injective 1 ?_⟩
    exact (((mapBundle 𝒜 h).sp 2 le_rfl).shift_toBase m z).symm.trans (hz.trans hw.symm)
  -- the conjugation, after the change of the target
  obtain ⟨d⟩ := isConjugateToBasicGerm_iff_nonempty.1 a4
  obtain ⟨i, g0⟩ : ∃ i, HasConjIndex (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h)
      (fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h))) i := ⟨_, d, rfl⟩
  have e0 : G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h)) = f (kcen X 𝒜 h) := (G.tgt_kcen 0 _).2
  rw [e0] at g0
  have g1 := g0.of_subset q1 hz hU (fun v hv => ⟨(hUW v hv).1, hquad v hv⟩) h0
  have g2 := G.hasConjIndex hW₃ le_rfl hd hU h0 kcen_mem_smooth hm g1
  -- the sc⁺-section
  have hs₁ := G.isScSmooth_tgt_one (c := kcen X 𝒜 h) hW₃ (fun p hp => (hd p hp).1) hU kcen_mem_smooth hm (isScSmooth_const_of_mem_smooth (G := KSrc X 𝒜 h) hU.isScDomain hws)
  have hsp : IsScPlus (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => G.tgt (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h)) :=
    (IsScPlus.iff_exists hU.isScDomain).2 ⟨_, hs₁, fun v _ => ((G.tgt _).toBase_comm 1 w).trans (congrArg _ hw)⟩
  have hneg : IsScPlus (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => -G.tgt (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h)) := by
    obtain ⟨g, k1, k2⟩ := (IsScPlus.iff_exists hU.isScDomain).1 hsp
    exact (IsScPlus.iff_exists hU.isScDomain).2 ⟨fun v => -g v, k1.neg hU.isScDomain, fun v hv => (map_neg _ _).trans (congrArg Neg.neg (k2 v hv))⟩
  have hgs := hfs.sub hU.isScDomain (hsp.isScSmooth hU.isScDomain)
  have k0 : f (kcen X 𝒜 h + 0) - G.tgt (kcen X 𝒜 h + 0) 0 (f (kcen X 𝒜 h)) = 0 := by rw [add_zero, (G.tgt_kcen 0 _).1, sub_self]
  have hF := (g2.fredholmIndex_eq hU h0 hgs k0).1
  have h1 := isFredholm_scDeriv_sub hU.isScDomain hgs hneg (z := 0) (by rw [map_zero]; exact h0) (by rw [map_zero]; exact Submodule.zero_mem _) hF
  have e1 : (fun v => f (kcen X 𝒜 h + v) - G.tgt (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h)) - -G.tgt (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h))) = fun v => f (kcen X 𝒜 h + v) := funext fun v => by rw [sub_neg_eq_add, sub_add_cancel]
  exact e1 ▸ h1

end SFT.Filler

/-! ## 2. The data at every smooth object -/

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation
open Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

namespace ChartTriv

section General

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} {T : ChartTriv a x}

/-- The building at the centre of the chart is the one of `x`. -/
theorem nonempty_iso_centre (hc : (T.pt x).1 = T.i.X.center) : Nonempty (Building.Iso (T.bld x) (SFT.bld T.i.X.hB)) := by
  have key : ∀ (p : T.i.X.Sp 0) (hp : p ∈ T.i.X.O), p = T.i.X.center → Nonempty (Building.Iso (glued p hp) (SFT.bld T.i.X.hB)) := by
    rintro p hp rfl
    obtain ⟨Φ, -⟩ := T.i.X.exists_isoCenter
    exact ⟨Φ.symm⟩
  exact key _ (T.pt x).2 hc

/-- The building at the centre is of all classes, if `x` is a smooth object. -/
theorem isBuilding_centre (hc : (T.pt x).1 = T.i.X.center) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (m : ℕ) : T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ := by
  obtain ⟨g⟩ := nonempty_iso_centre hc
  exact g.isLevel_near (T.isLevel_of_smooth T.mem hxs m)

variable {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C}

set_option maxHeartbeats 3200000 in
/-- **The face chart, the necks and the operator at the building**, for a filled section `f` in a chart centred at a smooth object `x`: the operator `D(f̂ - s₀)(0)` is a Fredholm operator, there are data of the filler, and they read the orientations of `(∂̄_J̃, x)`. -/
theorem exists_faceChart_necks (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (hc : (T.pt x).1 = T.i.X.center) (hL : LinkNear C)
    {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) :
    ∃ (𝒱₀ : Set (T.i.X.Sp 0)) (𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)) (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (hxN : (T.pt x).1 ∈ Fch.N), 𝒰 ⊆ W ∧ Nonempty (BuildingNecks C f (trU Fch.r)) ∧
      ∃ (L : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)) (_ : L.1 = dShift f Fch.r Fch.𝓜 0) (d₀ : FillData L.1) (hp₀ : d₀.p = (faceData Fch hV T.mem hxs hxN).param.dr) (hq₀ : d₀.q = (faceData Fch hV T.mem hxs hxN).param.dq),
        FaceReads Fch hV T.mem hxs hxN hF L.2 d₀ hp₀ hq₀ := by
  have hB := isBuilding_centre hc hxs
  obtain ⟨𝒱₀, h𝒱, hV⟩ := T.exists_nhds_domain hc
  obtain ⟨W₁, w1, w2, w3, w4⟩ := hf.exists_isFredholm_kcen hB
  obtain ⟨W₂, v1, v2, v3, v4⟩ := exists_buildingNecks hB hf
  obtain ⟨W₃, u1, u2, u3, u4⟩ := exists_fillData_face hf hL
  obtain ⟨Fch⟩ := nonempty_faceChart C Fc T.i.D h𝒱 (((w2.inter v2).inter u2).mem_nhds ⟨⟨w3, v3⟩, u3⟩)
  have hxN : (T.pt x).1 ∈ Fch.N := by rw [hc]; exact Fch.center_mem
  have hz : SFT.Filler.SecCoord.projK (C.inv (T.pt x).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 0 := by
    refine (congrArg SFT.Filler.SecCoord.projK ((congrArg C.inv hc).trans C.inv_cen)).trans ?_
    rw [map_zero]
    exact (add_zero _).symm
  have ez : (faceData Fch hV T.mem hxs hxN).z = 0 := faceData_z Fch hV T.mem hxs hxN hz
  have hrel := (trRetr Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  have hUW : ∀ v ∈ trU Fch.r, kcen T.i.X 𝒜 h + v ∈ (W₁ ∩ W₂) ∩ W₃ := fun v hv => Fch.dom_sub hv
  have h1 := w4 (trU Fch.r) hrel (zero_mem_trU Fch) fun v hv => (hUW v hv).1.1
  obtain ⟨-, h3, d, hp, hq⟩ := u4 Fch hV inter_subset_right T.mem hxs hxN (by rw [ez]; exact h1)
  have e1 := dShift_eq Fch hV T.mem hxs hxN hz f
  have key : ∀ A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0,
      scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV T.mem hxs hxN).rc.U ((faceData Fch hV T.mem hxs hxN).fillSec f) (faceData Fch hV T.mem hxs hxN).z = A →
      A.IsFredholm ∧ ∃ d : FillData A, d.p = (faceData Fch hV T.mem hxs hxN).param.dr ∧ d.q = (faceData Fch hV T.mem hxs hxN).param.dq := by
    rintro _ rfl
    exact ⟨h3, d, hp, hq⟩
  obtain ⟨hA, d₀, hp₀, hq₀⟩ := key _ e1
  exact ⟨𝒱₀, _, Fch, hV, hxN, fun q hq => w1 hq.1.1, v4 (trU Fch.r) hrel (zero_mem_trU Fch) fun v hv => (hUW v hv).1.2, ⟨_, hA⟩, rfl, d₀, hp₀, hq₀,
    faceReads_dShift Fch hV T.mem hxs hxN hz ha hF hf (fun q hq => w1 hq.1.1) hA d₀ hp₀ hq₀⟩

set_option maxHeartbeats 3200000 in
/-- The conclusion of `eventually_transport_eq` along a path from the centre, for data `d₀` which read the orientations at the centre `x`. -/
theorem eventually_transportAt {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') [DecidableEq (Pr T.i.X.B)]
    (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hX : a.S.A.X.PObj.IsTame) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
    {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W) (𝔅 : BuildingNecks C f (trU Fch.r)) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (hxN : (T.pt x).1 ∈ Fch.N)
    {L : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hL : L.1 = dShift f Fch.r Fch.𝓜 0)
    (d₀ : FillData L.1) (hp₀ : d₀.p = (faceData Fch hV T.mem hxs hxN).param.dr) (hq₀ : d₀.q = (faceData Fch hV T.mem hxs hxN).param.dq) (hR₀ : FaceReads Fch hV T.mem hxs hxN hF L.2 d₀ hp₀ hq₀)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good L)
    {N : Set a.S.A.Obj} {γ : (Fin 1 → ℝ) → a.S.A.Obj} {v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1} (hγ : Fch.IsFloorPath (x := x) N γ v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), TransportAt Fch hV hX hF hft hsec 𝔅 d₀ 𝒮 h𝒮 γ v t := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -, -⟩ := hγ
  have e : ∀ z (_ : z = x) (z1 : z ∈ T.V) (z2 : z ∈ a.S.A.X.PObj.smoothSet) (z3 : (T.pt z).1 ∈ Fch.N), ∃ (q1 : d₀.p = (faceData Fch hV z1 z2 z3).param.dr) (q2 : d₀.q = (faceData Fch hV z1 z2 z3).param.dq), FaceReads Fch hV z1 z2 z3 hF L.2 d₀ q1 q2 := by
    rintro z rfl z1 z2 z3
    exact ⟨hp₀, hq₀, hR₀⟩
  obtain ⟨q1, q2, q3⟩ := e _ c9 (c2 (pt1 0)) (c4 _) (c3 _)
  exact (eventually_transport_eq Fch hV ha hX hF hft hsec hf hW 𝔅 c1 c2 c3 c4 c5 c6 c7 c8 hL d₀ q1 q2 q3 𝒮 h𝒮).mono fun t ht => ⟨c2, c3, c4, q1, q2, q3, ht⟩

/-- **All data of `eventually_transport_eq` at the object `x`**: a chart `T` centred at `x`, a filled section, a face chart, the choices at the necks, the data `d₀` of the filler, a stabilization which is good at the operator of the building, and a path in `N` along which the conclusion holds for all small times. -/
def HasTransportData (hX : a.S.A.X.PObj.IsTame) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (T : ChartTriv a x) (N : Set a.S.A.Obj) : Prop :=
  ∃ (_ : DecidableEq (Pr T.i.X.B)) (𝒜 : Ambient J (emC T.i.X.L)) (h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u) (C : SecCoord T.i.X 𝒜 h) (Fc : FibreChange C)
    (f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc T.i.X 𝒜 h) 0)) (s₂ : ℝ) (_ : IsFilledSection Fc T.i.D f W s₂) (𝒱₀ : Set (T.i.X.Sp 0)) (𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)) (_ : 𝒰 ⊆ W) (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
    (𝔅 : BuildingNecks C f (trU Fch.r)) (L : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)) (_ : L.1 = dShift f Fch.r Fch.𝓜 0) (d₀ : FillData L.1) (k : ℕ) (𝒮 : Stab ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) (Fin k → ℝ) (Ker L)) (h𝒮 : 𝒮.Good L)
    (γ : (Fin 1 → ℝ) → a.S.A.Obj) (v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1), Fch.IsFloorPath (x := x) N γ v ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), TransportAt Fch hV hX hF hft hsec 𝔅 d₀ 𝒮 h𝒮 γ v t

set_option maxHeartbeats 3200000 in
/-- **The data exist at every smooth object `x`**, in every chart centred at `x` and every neighbourhood `N` of `x`. -/
theorem hasTransportData (hn : 2 ≤ n) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hX : a.S.A.X.PObj.IsTame) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
    (hc : (T.pt x).1 = T.i.X.center) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N) : HasTransportData hX hF hft hsec T N := by
  classical
  have hB := isBuilding_centre hc hxs
  have h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u := isSmoothCylMap (α := SFT.bld T.i.X.hB) hB
  refine (SFT.Fredholm.exists_ambient J (SFT.Filler.isProperEmbedding_emC T.i.X.L)).elim fun 𝒜 => ?_
  refine (SFT.Filler.exists_secCoord_near hn T.i.X 𝒜 h hB).elim fun C hL => ?_
  refine (SFT.Filler.exists_fibreChange (C := C) (rest_smooth hB)).elim fun Fc => ?_
  refine (exists_isFilledSection hL Fc T.i.D).elim fun f H => H.elim fun W H => H.elim fun s₂ hf => ?_
  refine (exists_faceChart_necks ha hF hxs hc hL hf).elim fun 𝒱₀ H => H.elim fun 𝒰 H => H.elim fun Fch H => H.elim fun hV H => H.elim fun hxN H => H.elim fun hW H => H.elim fun H𝔅 H => H𝔅.elim fun 𝔅 => H.elim fun L H => H.elim fun hL' H => H.elim fun d₀ H => H.elim fun hp₀ H => H.elim fun hq₀ hR₀ => ?_
  refine (Stab.exists_good L).elim fun k H => H.elim fun 𝒮 h𝒮 => ?_
  refine (exists_floorPath_smooth Fch hV hc hN hx).elim fun γ H => H.elim fun v hγ => ?_
  exact ⟨inferInstance, 𝒜, h, C, Fc, f, W, s₂, hf, 𝒱₀, 𝒰, hW, Fch, hV, 𝔅, L, hL', d₀, k, 𝒮, h𝒮, γ, v, hγ, eventually_transportAt Fch hV ha hX hF hft hsec hf hW 𝔅 hxs hxN hL' d₀ hp₀ hq₀ hR₀ 𝒮 h𝒮 hγ⟩

end General

end ChartTriv

/-- **The transport from a building to the objects near it: the data exist at every smooth object.** Let `R` represent `∂̄_J̃` over the space of stable buildings of a closed manifold of dimension `2 n - 1`, `n ≥ 2`. At every smooth object `x` there is a chart centred at `x` which has the data of `ChartTriv.HasTransportData` in every neighbourhood of `x`. -/
theorem exists_transportAt [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {x : R.S.A.Obj} (hxs : x ∈ R.S.A.X.PObj.smoothSet) :
    ∃ T : ChartTriv R x, (T.pt x).1 = T.i.X.center ∧ ∀ N : Set R.S.A.Obj, IsOpen N → x ∈ N → T.HasTransportData (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) N := by
  obtain ⟨T, hT, -⟩ := exists_triv_area_at R x
  have hc : (T.pt x).1 = T.i.X.center := congrArg (fun q => q.down.1) hT
  exact ⟨T, hc, fun N hN hx => T.hasTransportData hn hR _ _ _ _ hc hxs hN hx⟩

/-! ## 3. An example -/

open Ellipsoid in
set_option maxHeartbeats 1600000 in
-- the statement contains the data of the polyfold bundle over the ellipsoid
/-- **An example with two floors and an interface pair**: over the ellipsoid `S³` with an irrational parameter there are weights, a representative of `∂̄_J̃` and a smooth object `x` whose building has the floors `0`, `1` and an interface pair, and a chart centred at `x` with all data of `ChartTriv.HasTransportData`. -/
theorem exists_transportAt_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (δ : WeightSequence (ellCJ hb)) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (α : Building (ellSH hb) 3 (δ.δ 0).δ) (x : R.S.A.Obj),
    α.data.top = 1 ∧ Nonempty (SFT.Orientation.IfaceAt α 0) ∧ R.g x = buildingClass δ α ∧ ∃ T : ChartTriv R x, (T.pt x).1 = T.i.X.center ∧
      ∀ N : Set R.S.A.Obj, IsOpen N → x ∈ N → T.HasTransportData (isTame_rep R) (isTameFredholm_rep le_rfl hR).1 (isTameFredholm_rep le_rfl hR).2 (hasScPlusSectionsThrough_rep R) N := by
  refine (exists_iface_ellipsoid hb hirr).elim fun δ H => H.elim fun α H => ?_
  have h1 := H.1
  have hl := H.2.1
  have h2 := H.2.2
  refine (Quotient.exists_rep (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)).elim fun R hR => ?_
  refine (surjective_g R (buildingClass δ α)).elim fun x hx => ?_
  exact ⟨δ, R, hR, α, x, h1, h2, hx, exists_transportAt le_rfl hR (mem_smoothSet_of_isLevel hl hx)⟩

end SFT
