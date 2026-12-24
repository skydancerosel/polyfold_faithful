import GWMemoir.General.SmallDifference
import GWMemoir.General.SmoothApproximation
import GWMemoir.General.MapRegularity
import GWMemoir.General.Stabilization
import GWMemoir.General.FiniteAutStableMap

/-!
# Smooth stable maps near a stable map: Theorem 3.8

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 67: for a stable map
`α = (S, j, M, D, u)`, where `u` is only of class `(3, δ₀)`, there is arbitrarily `H^{3,δ₀}`-close a
smooth map `u'` with `u = exp_{u'}(η)`, `η ∈ H^{3,δ₀}_c(S, (u')^*TQ)` arbitrarily small, invariant
under the automorphism group of `α`.

First `u` is approximated in `C⁰` by a smooth invariant `u₀`
(`GWMemoir.General.mem_closure_smooth_invariant`), and `u = exp_{u₀}(ζ₀)` with `ζ₀` of class
`(3, δ₀)`.  The smooth sections are dense in `H^{3,δ₀}_c(S, u₀^*TQ)`
(`GWMemoir.General.HolAtlas.mem_closure_smooth`); a smooth section `ζ` near `ζ₀` is replaced by its
average over the group, a bounded operator which fixes `ζ₀`.  Then `u' = exp_{u₀}(ζ)`, and the
section `η` between `u'` and `u` is small (`GWMemoir.General.HolAtlas.eventually_small_logSec`).

* `HolAtlas.exists_averageOp`: the average over the group on `H^{3,δ₀}_c(S, u₀^*TQ)`.
* **`exists_smooth_centre`**: the smooth map `u'` for a map `u` of class `(3, δ₀)` and a finite
  group of automorphisms of the noded surface which preserve `u`.
* `autGroup α`: the automorphisms of the noded surface of `α` which preserve the map.
* **`exists_smooth_stableMap`**: for a stable map `α = (S, j, M, D, u)` there is a stable map
  `α' = (S, j, M, D, u')`, smooth and of every class `(m + 3, δ_m)`, with `u = exp_{u'}(η)`, `η`
  small and invariant, and every automorphism of `α` is one of `α'`.  This is the analytic part of
  Theorem 3.8; the statement is for the given noded surface and any separated tight atlas.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. Averages of sections -/

section Average

variable {G : Subgroup (X.Iso X)} [Finite G]

variable (E G) in
/-- The average over the group of a section along an invariant map. -/
def averageSec (η : Section E X) : Section E X := average (F := E) G η

lemma averageSec_eq (η : Section E X) : haveI := Fintype.ofFinite G
    averageSec E G η = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, pullSec E g.1.φ η := by
  funext z
  simp only [averageSec, average, Pi.smul_apply, Finset.sum_apply]
  rfl

variable (E G) in
/-- The average as a linear map. -/
def averageLin : Section E X →ₗ[ℝ] Section E X :=
  haveI := Fintype.ofFinite G
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, pullSec E g.1.φ

lemma averageLin_apply (η : Section E X) : averageLin E G η = averageSec E G η := by
  rw [averageSec_eq, averageLin, LinearMap.smul_apply, LinearMap.sum_apply]

lemma averageSec_inv (η : Section E X) {g : X.Iso X} (hg : g ∈ G) (z : X.S) :
    (averageSec E G η (g.φ z) : E) = averageSec E G η z := average_inv (F := E) hg z

lemma averageSec_of_inv {η : Section E X} (h : ∀ g ∈ G, ∀ z, (η (g.φ z) : E) = η z) :
    averageSec E G η = η := funext fun z => average_eq_of (F := E) fun g hg => h g hg z

lemma pullSec_along (hu : ∀ g ∈ G, ∀ z, u (g.φ z) = u z) {g : X.Iso X} (hg : g ∈ G) :
    (fun z => u (g.φ z)) = u := funext (hu g hg)

/-- The average of a section of class `(k, δ)`. -/
theorem secClass_averageSec {k : ℕ} {d : ℝ} (hk : 3 ≤ k) (hd : 0 ≤ d)
    (hcl : MapClass (E := E) k d u) (hu : ∀ g ∈ G, ∀ z, u (g.φ z) = u z) {η : Section E X}
    (h : SecClass k d u η) : SecClass k d u (averageSec E G η) := by
  rw [averageSec_eq]
  refine SecClass.smul (SecClass.sum hk hcl hd _ fun g _ => ?_) _
  have h1 := h.comp_iso g.1
  rwa [pullSec_along hu g.2] at h1

theorem isSmoothSection_averageSec (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hu : ∀ g ∈ G, ∀ z, u (g.φ z) = u z) {η : Section E X} (h : IsSmoothSection u η) :
    IsSmoothSection u (averageSec E G η) := by
  rw [averageSec_eq]
  refine IsSmoothSection.smul (IsSmoothSection.sum hus _ fun g _ => ?_) _
  have h1 := h.comp_iso g.1
  rwa [pullSec_along hu g.2] at h1

lemma isMatching_averageSec {η : Section E X} (h : IsMatchingSection X η) :
    IsMatchingSection X (averageSec E G η) := fun x y hxy => by
  simp only [averageSec, average]
  congr 1
  exact Finset.sum_congr rfl fun g _ => h _ _ (isoMap_mem_nodes g.1 hxy)

/-- The average of a section which is constant near the nodal points. -/
lemma eventually_averageSec_eq {η : Section E X}
    (h : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, (η z : E) = η x) {x : X.S} (hx : x ∈ nodalPts X) :
    ∀ᶠ z in 𝓝 x, (averageSec E G η z : E) = averageSec E G η x := by
  have h1 : ∀ᶠ z in 𝓝 x, ∀ g : G, (η (g.1.φ z) : E) = η (g.1.φ x) := eventually_all.2 fun g =>
    (g.1.φ.continuous.continuousAt (x := x)).eventually
      (h _ ((isoMap_mem_nodalPts_iff g.1).2 hx))
  filter_upwards [h1] with z hz
  simp only [averageSec, average]
  congr 1
  exact Finset.sum_congr rfl fun g _ => hz g

/-- **The average over the group is a bounded operator** on `H^{3,δ₀}_c(S, u^*TQ)`. -/
theorem HolAtlas.exists_averageOp {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} (hA : A.IsSeparated) (hcl : MapClass (E := E) 3 (δ 0) u)
    (hu : ∀ g ∈ G, ∀ z, u (g.φ z) = u z) :
    ∃ T : A.sectionSpace δ h0 hmono → A.sectionSpace δ h0 hmono, Continuous T ∧
      ∀ v, toSec hcl.continuous (T v) = averageSec E G (toSec hcl.continuous v) := by
  have hcl' : ∀ v : A.sectionSpace δ h0 hmono,
      SecClass 3 (δ 0) u (averageSec E G (toSec hcl.continuous v)) := fun v =>
    secClass_averageSec le_rfl h0 hcl hu (secClass_toSec hcl.continuous v)
  obtain ⟨T, hT⟩ := exists_clm (n := 0) (h0 := h0) (hmono := hmono) hA hcl
    ((averageLin E G).comp (toSec (A := A) (δ := δ) (h0 := h0) (hmono := hmono) hcl.continuous))
    (fun y => by
      let _ := Fintype.ofFinite G
      have h1 : Continuous fun v : A.sectionSpace δ h0 hmono => (Fintype.card G : ℝ)⁻¹ •
          ∑ g : G, (toSec hcl.continuous v (g.1.φ y) : E) :=
        continuous_const.smul (continuous_finsetSum _ fun g _ =>
          continuous_toSec hcl.continuous (g.1.φ y))
      refine h1.congr fun v => ?_
      exact (congrFun (averageLin_apply (G := G) (toSec hcl.continuous v)) y).symm)
    (fun v => by
      rw [LinearMap.comp_apply, averageLin_apply]; exact hcl' v)
  have hT' : ∀ v, IsRep (averageSec E G (toSec hcl.continuous v)) (T v) := fun v => by
    have := hT v
    rwa [LinearMap.comp_apply, averageLin_apply] at this
  have hc : ∀ v, IsContSection u (averageSec E G (toSec hcl.continuous v)) := fun v =>
    (hcl' v).isContSection le_rfl hcl.continuous
  have hmem : ∀ v, T v ∈ A.sectionSpace δ h0 hmono := fun v =>
    (mem_sectionSpace hcl.continuous).2 ⟨_, hc v,
      isMatching_averageSec (isMatchingSection_toSec hcl.continuous v), hT' v⟩
  exact ⟨fun v => ⟨T v, hmem v⟩, T.continuous.subtype_mk _, fun v =>
    toSec_eq hcl.continuous (hc v) (hT' v)⟩

end Average

/-! ## 2. The smooth map near a map of class `(3, δ₀)` -/

section Centre

variable {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g)

/-- `u' = exp_{u₀}(ζ)` is invariant if `u₀` and `ζ` are. -/
lemma isInvariant_expMap {G : Subgroup (X.Iso X)} (hu : IsInvariantMap G u) {η : Section E X}
    (h : ∀ g ∈ G, ∀ z, (η (g.φ z) : E) = η z) (hm : IsMatchingSection X η) :
    IsInvariantMap G (expMap L u η) where
  inv g hg z := by
    have h1 : (vecAt u η (g.φ z) : TangentBundle 𝓘(ℝ, E) Q) = vecAt u η z :=
      Bundle.TotalSpace.ext (hu.inv g hg z) (heq_of_eq (h g hg z))
    rw [expMap, expMap, h1]
  matching := expMap_matching hu.matching hm

include ρ in
/-- **A smooth map near a map of class `(3, δ₀)`** (memoir p. 67).  Let `u : S → Q` be of class
`(3, δ₀)`, with equal values at the nodal pairs, `G` a finite group of automorphisms of the noded
surface with `u ∘ g = u`, and `A` a separated atlas which is tight for `u`.  For every `ε > 0` and
every neighbourhood `Ω` of the diagonal of `Q × Q` there are a smooth map `u'`, constant near each
nodal point, with `u' ∘ g = u'` and `(u'(z), u(z)) ∈ Ω`, and an invariant section `η` along `u'` in
`H^{3,δ₀}_c(S, (u')^*TQ)` with `u = exp_{u'}(η)` and `‖η‖ < ε`, the norm being that of the atlas
`A`. -/
theorem exists_smooth_centre [CompactSpace Q] [T2Space Q] {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (hδ : ∀ n, δ n < 2 * Real.pi) (hcl : MapClass (E := E) 3 (δ 0) u)
    {G : Subgroup (X.Iso X)} [Finite G] (hu : IsInvariantMap G u) {A : HolAtlas (E := E) X u}
    (hA : A.IsSeparated) (hT : A.IsTight u) {ε : ℝ} (hε : 0 < ε) {Ω : Set (Q × Q)}
    (hΩ : IsOpen Ω) (hΩd : ∀ q, (q, q) ∈ Ω) :
    ∃ u' : X.S → Q, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u' ∧ IsInvariantMap G u' ∧
      (∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, u' z = u' x) ∧ (∀ z, (u' z, u z) ∈ Ω) ∧
      ∃ η : Section E X, SecClass 3 (δ 0) u' η ∧ InDomain L u' η ∧ expMap L u' η = u ∧
        (∀ g ∈ G, ∀ z, (η (g.φ z) : E) = η z) ∧ IsMatchingSection X η ∧
          ∃ h : A.IsTight u', ∃ t ∈ (A.along h).sectionSpace δ h0 hmono,
            HolAtlas.IsRep (A := A.along h) η t ∧ ‖t‖ < ε := by
  -- a smooth invariant map `u₀`, close to `u` in `C⁰`
  let uc : C(X.S, Q) := ⟨u, hcl.continuous⟩
  have hN : {w : C(X.S, Q) | (∀ z, (w z, u z) ∈ ρ.pair.target) ∧ A.IsTight w} ∈ 𝓝 uc := by
    have h1 : ∀ᶠ w : C(X.S, Q) in 𝓝 uc, ∀ z ∈ (univ : Set X.S), (w z, u z) ∈ ρ.pair.target :=
      isCompact_univ.eventually_forall_of_forall_eventually fun z _ => by
        have h3 : Continuous fun p : C(X.S, Q) × X.S => (p.1 p.2, u p.2) :=
          continuous_eval.prodMk (hcl.continuous.comp continuous_snd)
        exact h3.continuousAt.preimage_mem_nhds
          (ρ.pair.open_target.mem_nhds (ρ.diag_mem (u z)))
    have h2 : ∀ {Y : Set X.S} {ψ : OpenPartialHomeomorph Q E}, IsClosed Y →
        (∀ y ∈ Y, u y ∈ ψ.source) → ∀ᶠ w : C(X.S, Q) in 𝓝 uc, ∀ y ∈ Y, w y ∈ ψ.source :=
      fun {Y ψ} hY h => (ContinuousMap.isOpen_setOfPred_mapsTo hY.isCompact ψ.open_source).mem_nhds
        (show uc ∈ {f : C(X.S, Q) | MapsTo f Y ψ.source} from fun y hy => h y hy)
    filter_upwards [h1, eventually_all.2 fun i => h2 isClosed_closure (hT.disc i),
      eventually_all.2 fun x => h2 isClosed_closure (hT.neck x)] with w k1 k2 k3
    exact ⟨fun z => k1 z (mem_univ z), ⟨k2, k3⟩⟩
  obtain ⟨u₀, ⟨hu₀1, hu₀T⟩, hu₀s, hu₀G, hu₀c⟩ := mem_closure_iff_nhds.1
    (mem_closure_smooth_invariant (E := E) (u := uc) hu) _ hN
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => h0.trans (hmono.monotone (Nat.zero_le n))
  have hreg : IsRegularMap (E := E) δ u₀ :=
    IsRegularMap.of_contMDiff hu₀s hu₀G.matching hδ0 hδ
  have hcl₀ : MapClass (E := E) 3 (δ 0) u₀ := hreg.cls 0
  set B : HolAtlas (E := E) X u₀ := A.along hu₀T
  have hB : B.IsSeparated := hA.along hu₀T
  -- the section `ζ₀` with `u = exp_{u₀}(ζ₀)`
  set ζ₀ : Section E X := logSec ρ u₀ u
  have hζcl : SecClass 3 (δ 0) u₀ ζ₀ := secClass_logSec le_rfl hcl₀ hcl hu₀1
  have hζc : IsContSection u₀ ζ₀ := hζcl.isContSection le_rfl hcl₀.continuous
  obtain ⟨a₀, ha₀⟩ := exists_rep_of_secClass (n := 0) (h0 := h0) (hmono := hmono) hB hcl₀ hζcl
  have ha₀m : a₀ ∈ B.sectionSpace δ h0 hmono := (mem_sectionSpace hcl₀.continuous).2
    ⟨ζ₀, hζc, isMatching_logSec hu₀G.matching hu.matching, ha₀⟩
  set v₀ : B.sectionSpace δ h0 hmono := ⟨a₀, ha₀m⟩
  have hv₀ : toSec hcl₀.continuous v₀ = ζ₀ := toSec_eq hcl₀.continuous hζc ha₀
  have hζG : ∀ g ∈ G, ∀ z, (ζ₀ (g.φ z) : E) = ζ₀ z := fun g hg z => by
    have h1 : (u₀ (g.φ z), u (g.φ z)) = (u₀ z, u z) := by rw [hu₀G.inv g hg, hu.inv g hg]
    exact congrArg (fun q : Q × Q => ((ρ.log q).2 : E)) h1
  have hO : InDomain L u₀ (toSec hcl₀.continuous v₀) := by rw [hv₀]; exact inDomain_logSec hu₀1
  have hexp : expMap L u₀ (toSec hcl₀.continuous v₀) = u := by rw [hv₀]; exact expMap_logSec hu₀1
  -- the sections near `ζ₀`
  have hBT : B.IsTight (expMap L u₀ (toSec hcl₀.continuous v₀)) := by
    rw [hexp]; exact ⟨hT.disc, hT.neck⟩
  have hev := eventually_small_logSec ρ hcl₀.continuous hO hB hcl₀ hBT hε
  have hevΩ : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ (univ : Set X.S),
      (expMap L u₀ (toSec hcl₀.continuous v) y, u y) ∈ Ω := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h1 : ContinuousAt (fun p : B.sectionSpace δ h0 hmono × X.S =>
        (expMap L u₀ (toSec hcl₀.continuous p.1) p.2, u p.2)) (v₀, y) :=
      (continuousAt_expMap hcl₀.continuous hO y).prodMk
        (hcl.continuous.continuousAt.comp continuousAt_snd)
    refine h1.preimage_mem_nhds (hΩ.mem_nhds ?_)
    change (expMap L u₀ (toSec hcl₀.continuous v₀) y, u y) ∈ Ω
    rw [hexp]; exact hΩd _
  -- the average of a smooth section near `ζ₀`
  obtain ⟨T, hTc, hTs⟩ := exists_averageOp (G := G) (h0 := h0) (hmono := hmono) hB hcl₀ hu₀G.inv
  have hTv₀ : T v₀ = v₀ := by
    have h1 : toSec hcl₀.continuous (T v₀) = ζ₀ := by rw [hTs, hv₀, averageSec_of_inv hζG]
    have h2 := isRep_toSec hcl₀.continuous (T v₀)
    rw [h1] at h2
    exact Subtype.ext (h2.unique ha₀)
  have hT0 : Tendsto T (𝓝 v₀) (𝓝 v₀) := by
    have h1 := hTc.tendsto v₀
    rwa [hTv₀] at h1
  obtain ⟨O, hO', hOs⟩ := (mem_nhds_subtype _ v₀ _).1 (hT0.eventually (hev.and hevΩ))
  obtain ⟨w, hwO, ζ, hζm, hζr, hζcl', hζn, hζs⟩ := mem_closure_iff_nhds.1
    (mem_closure_smooth hB hreg hδ 0 (v := a₀) ha₀m) O hO'
  have hζc' : IsContSection u₀ ζ := (hζcl' 0).isContSection le_rfl hcl₀.continuous
  set w' : B.sectionSpace δ h0 hmono :=
    ⟨w, (mem_sectionSpace hcl₀.continuous).2 ⟨ζ, hζc', hζm, hζr⟩⟩
  have hw' : toSec hcl₀.continuous (T w') = averageSec E G ζ := by
    rw [hTs, show toSec hcl₀.continuous w' = ζ from toSec_eq hcl₀.continuous hζc' hζr]
  have hnear := Set.mem_ofPred_eq ▸ hOs (show w' ∈ Subtype.val ⁻¹' O from hwO)
  beta_reduce at hnear
  rw [hw', hexp] at hnear
  obtain ⟨⟨hd', ht', hT', hsm⟩, hΩ'⟩ := hnear
  have hinv : IsInvariantMap G (expMap L u₀ (averageSec E G ζ)) :=
    isInvariant_expMap hu₀G (fun g hg z => averageSec_inv ζ hg z) (isMatching_averageSec hζm)
  have hsmooth := contMDiff_expMap hu₀s (isSmoothSection_averageSec hu₀s hu₀G.inv (hζs hu₀s)) hd'
  have hcl' : MapClass (E := E) 3 (δ 0) (expMap L u₀ (averageSec E G ζ)) :=
    (IsRegularMap.of_contMDiff hsmooth hinv.matching hδ0 hδ).cls 0
  have hηcl := secClass_logSec (ρ := ρ) le_rfl hcl' hcl ht'
  have hηm := isMatching_logSec (ρ := ρ) hinv.matching hu.matching
  -- `ζ` is constant near the nodal points
  have hζconst : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, (ζ z : E) = ζ x := fun x hx => by
    obtain ⟨c, hc⟩ := hζn ⟨x, hx⟩
    filter_upwards [hc, hu₀c x hx] with z h1 h2
    rw [h1, hc.self_of_nhds, h2]
  refine ⟨_, hsmooth, hinv, fun x hx => ?_, fun z => hΩ' z (mem_univ z), _, hηcl,
    inDomain_logSec ht', expMap_logSec ht', fun g hg z => ?_, hηm, ⟨hT'.disc, hT'.neck⟩, ?_⟩
  · filter_upwards [hu₀c x hx, eventually_averageSec_eq (G := G) hζconst hx] with z h1 h2
    have h3 : (vecAt u₀ (averageSec E G ζ) z : TangentBundle 𝓘(ℝ, E) Q) =
        vecAt u₀ (averageSec E G ζ) x := Bundle.TotalSpace.ext h1 (heq_of_eq h2)
    rw [expMap, expMap, h3]
  · exact congrArg (fun q : Q × Q => ((ρ.log q).2 : E))
      (Prod.ext (hinv.inv g hg z) (hu.inv g hg z))
  · have hA' : (A.along ⟨hT'.disc, hT'.neck⟩).IsSeparated := hA.along _
    obtain ⟨t, ht⟩ := exists_rep_of_secClass (n := 0) (h0 := h0) (hmono := hmono) hA' hcl' hηcl
    exact ⟨t, (mem_sectionSpace hcl'.continuous).2
      ⟨_, hηcl.isContSection le_rfl hcl'.continuous, hηm, ht⟩, ht, hsm t ht⟩

end Centre

/-! ## 3. Stable maps -/

section Stable

variable {om : SymplecticForm E Q}

/-- The automorphism group of the stable map `α`, as a subgroup of the automorphism group of its
noded surface. -/
def autGroup {k : ℕ} {d : ℝ} (α : StableMap om m k d) : Subgroup (α.dom.Iso α.dom) where
  carrier := {g | ∀ z, α.u (g.φ z) = α.u z}
  mul_mem' := fun {a b} ha hb z => by
    rw [iso_mul_apply]; exact (ha _).trans (hb z)
  one_mem' := fun z => by rw [iso_one_apply]
  inv_mem' := fun {a} ha z => by
    have h := ha (a⁻¹.φ z)
    rw [iso_apply_inv_self] at h; exact h.symm

lemma mem_autGroup {k : ℕ} {d : ℝ} {α : StableMap om m k d} {g : α.dom.Iso α.dom} :
    g ∈ autGroup α ↔ ∀ z, α.u (g.φ z) = α.u z := Iff.rfl

theorem finite_autGroup [T2Space Q] {k : ℕ} {d : ℝ} (hk : 3 ≤ k) (α : StableMap om m k d) :
    Finite (autGroup α) :=
  haveI := finite_stableMap_automorphisms hk α
  Finite.of_injective (fun g : autGroup α => (⟨g.1, g.2⟩ : StableMap.Iso α α))
    fun _ _ h => Subtype.ext (congrArg StableMap.Iso.φ h)

/-- A map `u'` with `u = exp_{u'}(η)` and the noded surface of `α = (S, j, M, D, u)` form a stable
map `(S, j, M, D, u')`: the integrals of `ω` over the components are the same. -/
def smoothStableMap {d : ℝ} (hd : 0 < d) (hd' : d ≤ 2 * Real.pi) (α : StableMap om m 3 d)
    {L : LocalAddition E Q} {u' : α.dom.S → Q} (hcl : MapClass (E := E) 3 d u')
    (hm : ∀ x y, s(x, y) ∈ α.dom.nodes → u' x = u' y) {η : Section E α.dom}
    (hη : SecClass 3 d u' η) (hO : InDomain L u' η) (he : expMap L u' η = α.u) :
    StableMap om m 3 d where
  dom := α.dom
  u := u'
  continuous := hcl.continuous
  nodal := ((mapClass_iff le_rfl hd.le).1 hcl).2.1
  regular := ((mapClass_iff le_rfl hd.le).1 hcl).2.2
  matching := hm
  area_nonneg x := by
    rw [← area_expMap (om := om) le_rfl hd hd' hcl hη hO x, he]; exact α.area_nonneg x
  stable x hx := by
    rw [← area_expMap (om := om) le_rfl hd hd' hcl hη hO x, he]; exact α.stable x hx

/-- **Smooth stable maps near a stable map** (memoir p. 67, the analytic part of Theorem 3.8).  Let
`α = (S, j, M, D, u)` be a stable map of class `(3, δ₀)`, `0 < δ₀ < δ₁ < … < 2π`, and `A` a
separated atlas which is tight for `u` (it exists by `HolAtlas.exists_tight`).  For every `ε > 0`
and every neighbourhood `Ω` of the diagonal there is a stable map `α' = (S, j, M, D, u')` such that

* `u'` is smooth, of class `(m + 3, δ_m)` for every `m`, and constant near each nodal point;
* `(u'(z), u(z)) ∈ Ω` for all `z`;
* every automorphism of `α` is an automorphism of `α'`;
* `u = exp_{u'}(η)` with an invariant section `η` in `H^{3,δ₀}_c(S, (u')^*TQ)`, `‖η‖ < ε`. -/
theorem exists_smooth_stableMap [CompactSpace Q] [T2Space Q] {L : LocalAddition E Q}
    {g : RiemMetric E Q} (ρ : ExpRadius L g) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hδ : ∀ n, δ n < 2 * Real.pi) (α : StableMap om m 3 (δ 0))
    {A : HolAtlas (E := E) α.dom α.u} (hA : A.IsSeparated) (hT : A.IsTight α.u) {ε : ℝ}
    (hε : 0 < ε) {Ω : Set (Q × Q)} (hΩ : IsOpen Ω) (hΩd : ∀ q, (q, q) ∈ Ω) :
    ∃ (u' : α.dom.S → Q) (hcl : MapClass (E := E) 3 (δ 0) u')
      (hm : ∀ x y, s(x, y) ∈ α.dom.nodes → u' x = u' y) (η : Section E α.dom)
      (hη : SecClass 3 (δ 0) u' η) (hO : InDomain L u' η) (he : expMap L u' η = α.u),
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u' ∧ IsRegularMap (E := E) δ u' ∧
      (∀ x ∈ nodalPts α.dom, ∀ᶠ z in 𝓝 x, u' z = u' x) ∧ (∀ z, (u' z, α.u z) ∈ Ω) ∧
      autGroup α ≤ autGroup (smoothStableMap h0 (hδ 0).le α hcl hm hη hO he) ∧
      (∀ g ∈ autGroup α, ∀ z, (η (g.φ z) : E) = η z) ∧ IsMatchingSection α.dom η ∧
        ∃ h : A.IsTight u', ∃ t ∈ (A.along h).sectionSpace δ h0.le hmono,
          HolAtlas.IsRep (A := A.along h) η t ∧ ‖t‖ < ε := by
  have := finite_autGroup le_rfl α
  obtain ⟨u', h1, h2, h3, h4, η, h5, h6, h7, h8, h9, h10⟩ := exists_smooth_centre ρ h0.le hmono hδ
    (StableMap.mapClass le_rfl h0.le α) (G := autGroup α) ⟨fun g hg => hg, α.matching⟩ hA hT hε
    hΩ hΩd
  have hreg : IsRegularMap (E := E) δ u' := IsRegularMap.of_contMDiff h1 h2.matching
    (fun n => h0.le.trans (hmono.monotone (Nat.zero_le n))) hδ
  exact ⟨u', hreg.cls 0, h2.matching, η, h5, h6, h7, h1, hreg, h3, h4, fun g hg => h2.inv g hg,
    h8, h9, h10⟩

end Stable

end GWMemoir.General
