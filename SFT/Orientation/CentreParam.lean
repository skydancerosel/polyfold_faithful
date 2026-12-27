import SFT.Orientation.CentreRead
import SFT.SectionIndex.GermIndexCR
import SFT.SectionIndex.CentreIndex
import SFT.Perturbation.ProductPositionTrivChart

/-!
# The parametrization of the space of buildings by sections, at a building of one floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 6.2.1 and 6.6.2.

Let `T` be a trivialization of the bundle over the space of buildings by a chart `X`, and let `y` be an object which `T` maps to the centre of `X`. If the building of the centre has one floor and no nodes, then nothing is glued, and the coordinates
by sections along the map `ũ₀` of the centre are a parametrization of a neighbourhood of `y` without a retraction: the parameters are the variation of the domain and the sections along `ũ₀` with the linear conditions.

* **`ChartTriv.exists_centreParam`**: this parametrization, `p ↦ F(p)` on the base and `Fc.A` on the fibres.
* **`Filler.IsFilledSection.scDeriv_eq_lin`**: the derivative of `∂̄_J̃` in it is the derivative of the filled section at the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

/-! ## 1. Buildings without nodes and interfaces -/

section Free

variable {X : ChartData δ} [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

instance : IsEmpty (Pr X.B) := inferInstanceAs (IsEmpty (IfacePair X.B ⊕ FloorNode X.B))

/-- Without necks the model is the partial quadrant. -/
theorem kcore_eq (C : SecCoord X 𝒜 h) : C.kcore = kquad X 𝒜 h := Set.ext fun _ => ⟨fun hp => hp.1, fun hp => ⟨hp, fun j => isEmptyElim j⟩⟩

end Free

/-! ## 2. The parametrization -/

namespace ChartTriv

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x y : a.S.A.Obj} (T : ChartTriv a x)

/-- The object as a point of the chart given by the trivialization. -/
def centrePt (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) : ChartPoint a.S.A.B y := chartPtOf T.chart T.isChart_chart (T.chart_source.symm.subset hy) hys

variable {T} [IsEmpty (FloorNode T.i.X.B)] [IsEmpty (IfacePair T.i.X.B)] {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}

theorem exists_centreParam (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hc : (T.pt y).1 = T.i.X.center) (C : SecCoord T.i.X 𝒜 h) (Fc : FibreChange C) :
    ∃ M : ChartParam (T.centrePt hy hys) (KSrc T.i.X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad T.i.X 𝒜 h),
      M.g = (fun p => C.fwd (inclK p)) ∧ M.A = (fun p => Fc.A (C.fwd (inclK p))) ∧ (KSrc T.i.X 𝒜 h).toBase 1 M.cen = kcen T.i.X 𝒜 h ∧ M.inv = (fun w => projK (C.inv w)) ∧ M.Bc = Fc.B T.i.X.center := by
  obtain ⟨O', hO', eV⟩ : ∃ O' : Set (T.i.X.Sp 0), IsOpen O' ∧ ∀ p : T.i.X.Space, p ∈ T.V' ↔ p.down.1 ∈ O' := by
    have h1 : IsOpen (ULift.up ⁻¹' T.V' : Set T.i.X.O) := T.iso.base.isOpen_target.preimage continuous_uliftUp
    obtain ⟨O', h2, h3⟩ := isOpen_induced_iff.1 h1
    exact ⟨O', h2, fun p => (Set.ext_iff.1 h3 p.down).symm⟩
  have hcO : T.i.X.center ∈ O' := by rw [← hc]; exact (eV _).1 (T.iso.base.mapsTo hy)
  obtain ⟨R, 𝒱, -, -, r3, r4, v1, v2, v3, f1, f2, v4, f4, f5⟩ := C.exists_chart (hO'.mem_nhds hcO)
  rw [kcore_eq] at r3
  have hR : R.retract = R.U := by
    rw [r3]; refine inter_eq_left.2 fun p hp => ?_
    obtain ⟨-, O, -, e⟩ := R.relOpen
    rw [e] at hp; exact hp.2
  rw [hR] at r4 f4 f5
  -- the fibre at the centre
  obtain ⟨R', _, 𝓑, 𝓜, hO, -, -, -, s4, -, -, -, s8, -, -, s11, -, -, s14, s15, -⟩ := C.exists_bundle_hat Fc T.i.D (Filter.univ_mem)
  let o : R'.retract := ⟨kcen T.i.X 𝒜 h, s4⟩
  obtain ⟨-, -, t1, t2, -⟩ := s15 o
  have hfib : ∀ ξ : T.i.X.Fm 0, ξ ∈ 𝓑.fib o ↔ (T.i.D.model.R (T.i.X.center, ξ)).2 = ξ := fun ξ => by
    rw [s11 o, RetractBundle.mem_fib]
    change (T.i.D.model.R (C.fwd (inclK (kcen T.i.X 𝒜 h)), ξ)).2 = ξ ↔ _
    rw [s8]
  have hall : ∀ η, η ∈ 𝓜.fib o := fun η => (s14 o η).2 fun i hi => absurd ((hatPar_eq_aK i _).trans (aK_kcen _)) hi
  have hz : (T.centrePt hy hys).c.φ.model.E.toBase 1 (T.centrePt hy hys).z = T.i.X.center := (T.centrePt hy hys).toBase_z.trans hc
  have hK : ∀ ξ : T.i.X.Fm 0, ξ ∈ (T.centrePt hy hys).K ↔ ξ ∈ 𝓑.fib o := fun ξ => by
    rw [hfib, ← hz]
    constructor
    · rintro ⟨η, rfl⟩; exact ρ_ρ (T.centrePt hy hys).c.isRetraction (T.centrePt hy hys).mem_O η
    · exact fun e => ⟨ξ, e⟩
  obtain ⟨c₁, hc₁⟩ := ((KSrc T.i.X 𝒜 h).toScScale.mem_smooth_iff.1 (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h))) 1
  have hB1 : ∀ η, Fc.B T.i.X.center η ∈ 𝓑.fib o := fun η => by
    have := (t2 o η (hall η)).1
    rw [← s8]; exact this
  have hB2 : ∀ k ∈ 𝓑.fib o, Fc.B T.i.X.center (Fc.A T.i.X.center k) = k := fun k hk => by
    have := (t1 o k hk).2
    rw [← s8]; exact this
  have hB3 : ∀ η, Fc.A T.i.X.center (Fc.B T.i.X.center η) = η := fun η => by
    have := (t2 o η (hall η)).2
    rw [← s8]; exact this
  have e₁ : C.fwd (inclK ((KSrc T.i.X 𝒜 h).toBase 1 c₁)) = T.i.X.center := by rw [hc₁]; exact v4
  clear t1 t2 s14 s15 hall
  refine ⟨{
    W := R.U
    relOpen := R.relOpen
    cen := c₁
    cen_mem := by rw [hc₁]; exact r4
    g := fun p => C.fwd (inclK p)
    smooth_g := f1
    maps_g := fun p hp => T.mem_chart_O.2 ⟨(f4 p hp).1.2, (eV _).2 (v3 (f4 p hp).1.1)⟩
    g_cen := by rw [hc₁]; exact v4.trans hc.symm
    N := 𝒱
    isOpen_N := v1
    g_mem_N := fun p hp => (f4 p hp).1.1
    inv := fun w => projK (C.inv w)
    smooth_inv := ?_
    inv_g := fun p hp => (f4 p hp).2
    g_inv := fun w hw => f5 w ⟨hw.2, (T.mem_chart_O.1 hw.1).choose⟩
    A := fun p => Fc.A (C.fwd (inclK p))
    smooth_A := ?_
    Bc := Fc.B T.i.X.center
    Bc_mem := fun η => ?_
    Bc_A := fun k hk => ?_
    A_Bc := fun η => ?_ }, rfl, rfl, hc₁, rfl, rfl⟩
  · refine IsScSmooth.comp ((T.centrePt hy hys).c.isRetraction.baseRetraction (T.centrePt hy hys).c.relOpen |>.relOpen_inter_preimage v1).isScDomain (Orbit.isScDomain_of_isOpen v1) f2
      ((r_isScSmooth (T.centrePt hy hys).c.relOpen (T.centrePt hy hys).c.isRetraction).of_subset ((T.centrePt hy hys).c.isRetraction.baseRetraction (T.centrePt hy hys).c.relOpen |>.relOpen_inter_preimage v1).isScDomain inter_subset_left) fun w hw => hw.2
  · exact (ScFibMap.comp R.relOpen relOpen_tgtSet f1 (fun p hp => mem_tgtSet (f4 p hp).1.2) Fc.smooth_A (ScFibMap.const R.relOpen (ScOperator.id T.i.X.Fm))).congr R.relOpen fun _ _ => ContinuousLinearMap.ext fun _ => rfl
  · exact (hK _).2 (hB1 η)
  · exact (congrArg (fun q => Fc.B T.i.X.center (Fc.A q k)) e₁).trans (hB2 k ((hK k).1 hk))
  · exact (congrArg (fun q => Fc.A q (Fc.B T.i.X.center η)) e₁).trans (hB3 η)

end ChartTriv

/-! ## 3. The derivative of the section -/

/-- **The derivative after a translation.** -/
theorem scDeriv_translate {G F' : ScBanach} {Ct W₁ U : Set (G 0)} {O : Set (G 0)} (hO : IsOpen O) (hW₁ : W₁ = Ct ∩ O) {t f : G 0 → F' 0} (ht : IsSc1 (E := G) (F := F') W₁ t) {c : G 1} (hc : G.toBase 1 c ∈ W₁)
    (hU : IsScDomain G U) (h0 : (0 : G 0) ∈ U) (hm : ∀ v ∈ U, G.toBase 1 c + v ∈ Ct) (he : ∀ v ∈ U, G.toBase 1 c + v ∈ W₁ → t (G.toBase 1 c + v) = f (G.toBase 1 c + v)) {b : F' 0}
    (hk : IsSc1 (E := G) (F := F') U fun v => f (G.toBase 1 c + v) - b) : scDeriv (E := G) (F := F') U (fun v => f (G.toBase 1 c + v) - b) 0 = scDeriv (E := G) (F := F') W₁ t c := by
  have h0' : (0 : G 1) ∈ G.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  refine hk.scDeriv_eq_of_hasFDerivWithinAt h0' (hU.uniqueDiffWithinAt 1 0 h0') ?_
  have h1 := ht.isSc1With_scDeriv.hasFDerivWithinAt c hc
  set S : Set (G 1) := {v | G.toBase 1 v ∈ U ∧ G.toBase 1 c + G.toBase 1 v ∈ O} with hS
  have hSn : S ∈ 𝓝[G.lvlSet U 1] (0 : G 1) := by
    have h2 : ∀ᶠ v in 𝓝 (0 : G 1), G.toBase 1 c + G.toBase 1 v ∈ O := by
      refine (continuous_const.add (G.toBase 1).continuous).continuousAt.eventually (hO.mem_nhds ?_)
      change G.toBase 1 c + G.toBase 1 0 ∈ O
      rw [map_zero, add_zero]; exact (hW₁ ▸ hc).2
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with v a1 a2 using ⟨a1, a2⟩
  have hmS : MapsTo (fun v : G 1 => c + v) S (G.lvlSet W₁ 1) := fun v hv => by
    change G.toBase 1 (c + v) ∈ W₁
    rw [map_add, hW₁]; exact ⟨hm _ hv.1, hv.2⟩
  have h3 : HasFDerivWithinAt (fun v : G 1 => c + v) (ContinuousLinearMap.id ℝ (G 1)) S 0 := (hasFDerivWithinAt_id (0 : G 1) S).const_add c
  have h4 : HasFDerivWithinAt (t ∘ G.toBase 1) ((scDeriv (E := G) (F := F') W₁ t c).comp (G.toBase 1)) (G.lvlSet W₁ 1) (c + 0) := by rw [add_zero]; exact h1
  have h5 := (h4.comp (0 : G 1) h3 hmS).sub_const b
  refine (HasFDerivWithinAt.congr h5 (fun v hv => ?_) ?_).mono_of_mem_nhdsWithin hSn
  · change f (G.toBase 1 c + G.toBase 1 v) - b = t (G.toBase 1 (c + v)) - b
    rw [map_add, he _ hv.1 (by have := hmS hv; change G.toBase 1 (c + v) ∈ W₁ at this; rwa [map_add] at this)]
  · change f (G.toBase 1 c + G.toBase 1 0) - b = t (G.toBase 1 (c + 0)) - b
    rw [map_add, map_zero, he _ h0 (by rw [add_zero]; exact hc)]

namespace Filler.IsFilledSection

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x y : a.S.A.Obj} {T : ChartTriv a x} [IsEmpty (FloorNode T.i.X.B)] [IsEmpty (IfacePair T.i.X.B)] {𝒜 : Ambient J (emC T.i.X.L)}
  {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ}

/-- **The derivative of `∂̄_J̃` in the parametrization is the derivative of the filled section** at the centre. -/
theorem scDeriv_eq_lin (hf : IsFilledSection Fc T.i.D f W s₂) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hsm : a.S.A.B.IsScSmoothSection a.F) {hy : y ∈ T.V} {hys : y ∈ a.S.A.X.PObj.smoothSet}
    (M : ChartParam (T.centrePt hy hys) (KSrc T.i.X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad T.i.X 𝒜 h)) (hg : M.g = fun p => C.fwd (inclK p)) (hA : M.A = fun p => Fc.A (C.fwd (inclK p)))
    (hc : (KSrc T.i.X 𝒜 h).toBase 1 M.cen = kcen T.i.X 𝒜 h) :
    scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen T.i.X 𝒜 h + v ∈ W} ∩ kquad T.i.X 𝒜 h) (fun v => f (kcen T.i.X 𝒜 h + v) - f (kcen T.i.X 𝒜 h)) 0 = M.lin a.F := by
  obtain ⟨q1, q2⟩ := GaugeOps.isRelOpen_kcen (X := T.i.X) (𝒜 := 𝒜) (h := h) hf.isOpen
  obtain ⟨-, O, hO, eO⟩ := M.relOpen
  have hb : f (kcen T.i.X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := mem_smooth_kcen hf.smooth hf.cen_mem
  have hks : IsScSmooth (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen T.i.X 𝒜 h + v ∈ W} ∩ kquad T.i.X 𝒜 h) fun v => f (kcen T.i.X 𝒜 h + v) - f (kcen T.i.X 𝒜 h) :=
    (IsScSmooth.comp q1.isScDomain (isRelOpen_kquad hf.isOpen).isScDomain hf.smooth (GaugeOps.isScSmooth_trans q1 kcen_mem_smooth) q2).sub q1.isScDomain (isScSmooth_const_of_mem_smooth q1.isScDomain hb)
  have key : ∀ u ∈ M.W, u ∈ W → M.sect a.F u = f u := fun u hu huW => by
    have h1 := M.maps_g hu
    rw [hg] at h1
    obtain ⟨hp, h2⟩ := T.mem_chart_O.1 h1
    have h3 := T.principal_chart ha hF hp h2
    have h4 : u ∈ C.kcore := by rw [kcore_eq]; exact (eO ▸ hu).elim fun h5 h6 => by first | exact h5 | exact h6
    refine Eq.trans ?_ (hf.eq_sec u ⟨huW, h4⟩).symm
    change M.A u ((T.centrePt hy hys).c.principal a.F (M.g u)) = _
    rw [hA, hg]
    exact congrArg (Fc.A (C.fwd (inclK u))) h3
  have h0 : (0 : (KSrc T.i.X 𝒜 h) 0) ∈ {v | kcen T.i.X 𝒜 h + v ∈ W} ∩ kquad T.i.X 𝒜 h := ⟨by change kcen T.i.X 𝒜 h + 0 ∈ W; rw [add_zero]; exact hf.cen_mem, fun _ => le_rfl⟩
  revert hks q1 q2 h0 hb
  rw [← hc]
  intro q1 q2 hb hks h0
  exact scDeriv_translate hO (eO.trans (by first | rfl | exact inter_comm _ _)) (M.isScSmooth_sect hsm).isSc1 M.cen_mem q1.isScDomain h0 (fun v hv => (q2 hv).2) (fun v hv hv' => key _ hv' (q2 hv).1) hks.isSc1

end Filler.IsFilledSection

end SFT
