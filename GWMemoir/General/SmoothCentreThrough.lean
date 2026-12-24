import GWMemoir.General.SmoothCentre
import GWMemoir.General.SmallSections

/-!
# Smooth maps near a map of class `(3, δ₀)` with prescribed values at finitely many points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.8 (p. 67): the map `u` of
a stable map is `exp_{u'}(η)` for a smooth map `u'`, and the conditions on the good data centred at
`u'` hold since they are `C⁰`-smallness conditions, and `C¹`-smallness conditions at the discs around
the points of `Σ`.  Here the `C¹`-closeness of `u'` to `u` on given discs is added to
`exists_smooth_centre`, and `u'` is chosen with the same values as `u` at the points of a finite
invariant set; for `Σ ∪ M ∪ |D|` the charts and the slices at the values are then the same.

* `exists_mem_nhds_eval_eq`: approximation in a dense subspace with prescribed values of finitely
  many functionals.
* `HolAtlas.eventually_close_near_disc`, **`HolAtlas.eventually_close_near_new_disc`**:
  `C¹`-closeness of `exp_u(η)` to `exp_u(η₀)` on discs, for `η` near an arbitrary section `η₀`.
* **`exists_smooth_centre_through`**: the smooth invariant map `u'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Uniformity
open Set Function Filter Module MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas

/-! ## 1. Two lemmas -/

/-- **Approximation with prescribed values.**  If `v₀` lies in the closure of the subspace `S` and `ev` is
a continuous linear map into a finite-dimensional space, there are elements `s ∈ S` near `v₀` with
`ev s = ev v₀`. -/
theorem exists_mem_nhds_eval_eq {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (S : Submodule ℝ V)
    (ev : V →L[ℝ] F) {v₀ : V} (h : v₀ ∈ closure (S : Set V)) {O : Set V} (hO : O ∈ 𝓝 v₀) :
    ∃ s ∈ S, s ∈ O ∧ ev s = ev v₀ := by
  set e : S →ₗ[ℝ] F := (ev : V →ₗ[ℝ] F).comp S.subtype
  set R : Submodule ℝ F := LinearMap.range e
  have hR : ev v₀ ∈ R := by
    have h1 : IsClosed (R : Set F) := R.closed_of_finiteDimensional
    have h2 : ev v₀ ∈ closure (ev '' (S : Set V)) :=
      image_closure_subset_closure_image ev.continuous (mem_image_of_mem _ h)
    refine h1.closure_subset_iff.2 ?_ h2
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := e.rangeRestrict.exists_rightInverse_of_surjective e.range_rangeRestrict
  obtain ⟨π, hπ⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  have hπ' : ∀ x (hx : x ∈ R), π x = ⟨x, hx⟩ := fun x hx => LinearMap.congr_fun hπ ⟨x, hx⟩
  have hσ' : ∀ x : R, ev (σ x : V) = x := fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hσ x)
  let θ : V → V := fun v => v - (σ (π (ev v - ev v₀)) : V)
  have hθ : Continuous θ := by
    have h1 : Continuous (S.subtype.comp (σ.comp π)) := LinearMap.continuous_of_finiteDimensional _
    exact continuous_id.sub (h1.comp (ev.continuous.sub continuous_const))
  have hθ0 : θ v₀ = v₀ := by simp [θ]
  obtain ⟨s, hs, hsS⟩ := mem_closure_iff_nhds.1 h (θ ⁻¹' O)
    (hθ.continuousAt.preimage_mem_nhds (by rwa [hθ0]))
  have hd : ev s - ev v₀ ∈ R := R.sub_mem ⟨⟨s, hsS⟩, rfl⟩ hR
  refine ⟨θ s, S.sub_mem hsS (σ _).2, hs, ?_⟩
  change ev (s - _) = _
  rw [map_sub, hσ', hπ' _ hd]
  exact sub_sub_cancel _ _

/-- A neighbourhood in `C(S, Q)`, `S` and `Q` compact, contains the maps which are close to the centre
with respect to a neighbourhood of the diagonal. -/
theorem exists_diag_of_mem_nhds {S Q : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] {f : C(S, Q)} {N : Set C(S, Q)}
    (hN : N ∈ 𝓝 f) : ∃ Ω : Set (Q × Q), IsOpen Ω ∧ (∀ q, (q, q) ∈ Ω) ∧
      ∀ w : C(S, Q), (∀ z, (w z, f z) ∈ Ω) → w ∈ N := by
  letI : UniformSpace Q := uniformSpaceOfCompactR1
  obtain ⟨V, hV, h⟩ := (nhds_basis_uniformity'
    (ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact (α := S) (β := Q))).mem_iff.1 hN
  refine ⟨Prod.swap ⁻¹' interior V, isOpen_interior.preimage continuous_swap, fun q =>
    show (q, q) ∈ interior V from refl_mem_uniformity (interior_mem_uniformity hV), fun w hw => h fun z => ?_⟩
  exact interior_subset (hw z)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 2. `C¹`-closeness near an arbitrary section -/

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **`C¹`-closeness on a disc of the atlas**, for sections near `η₀`. -/
theorem eventually_close_near_disc (L : LocalAddition E Q) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (i : A.ι)
    {r R : ℝ} (hrR : r < R) (hR : R < √2) {v₀ : (A.blocks δ h0 hmono) 0} {η₀ : Section E X}
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ v₀) (hO : InDomain L u η₀)
    (hs : ∀ z ∈ closedBall (0 : ℂ) R, expMap L u η₀ ((A.disc i).symm z) ∈ ψ.source) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 v₀, ∀ η : Section E X, IsContSection u η → IsRep η v →
      ∀ z ∈ closedBall (0 : ℂ) r, expMap L u η ((A.disc i).symm z) ∈ ψ.source ∧
        ‖ψ (expMap L u η ((A.disc i).symm z)) - ψ (expMap L u η₀ ((A.disc i).symm z))‖ < ε ∧
        ‖fderiv ℝ (fun z => ψ (expMap L u η ((A.disc i).symm z))) z -
          fderiv ℝ (fun z => ψ (expMap L u η₀ ((A.disc i).symm z))) z‖ < ε := by
  set W := exOpen (A := A) (h0 := h0) (hmono := hmono) L ψ i R
  have hW : IsOpen W := isOpen_exOpen L ψ hu i hR
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 (√2) := closedBall_subset_ball hR
  have h3 := fun z (hz' : z ∈ ball (0 : ℂ) (√2)) =>
    readEx_eq (A := A) L ψ hu.continuous i hc₀ hr₀ (z := z) hz'
  have h0W : v₀ ∈ W := fun z hz' => by
    have h4 := (h3 z (hsub hz')).1
    refine ⟨hsub hz', ?_, ?_⟩
    · exact h4 ▸ hO _
    · change L.ex (A.discVec i (z, readDisc i v₀ z)) ∈ _
      rw [h4]
      exact hs z hz'
  set Φ : (A.blocks δ h0 hmono) 0 × ℂ → E := readEx L ψ i
  have hΦ : ContDiffOn ℝ 1 Φ (W ×ˢ ball (0 : ℂ) R) := by
    have h := contDiffOn_readEx (A := A) (h0 := h0) (hmono := hmono) L ψ hu hψ i hR 0
    rw [Nat.cast_zero, zero_add] at h
    exact h
  -- the translated family
  have hW' : IsOpen ((fun v => v + v₀) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  have hΦ' : ContDiffOn ℝ 1 (fun x : (A.blocks δ h0 hmono) 0 × ℂ => Φ (x.1 + v₀, x.2))
      (((fun v => v + v₀) ⁻¹' W) ×ˢ ball (0 : ℂ) R) :=
    hΦ.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      fun x hx => ⟨hx.1, hx.2⟩
  have key₀ := eventually_close_of_contDiffOn hW' (by rw [mem_preimage, zero_add]; exact h0W) hΦ'
    hrR hε
  have ht : Tendsto (fun v : (A.blocks δ h0 hmono) 0 => v - v₀) (𝓝 v₀) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto (f := fun v => v - v₀) v₀
  have key := ht.eventually key₀
  simp only [sub_add_cancel, zero_add] at key
  filter_upwards [hW.mem_nhds h0W, key] with v hv hk η hc hr z hz
  have hzR := closedBall_subset_ball hrR hz
  have h7 := fun z (hz' : z ∈ ball (0 : ℂ) (√2)) =>
    readEx_eq (A := A) L ψ hu.continuous i hc hr (z := z) hz'
  have hz2 := hsub (ball_subset_closedBall hzR)
  have e1 : (fun z => Φ (v, z)) =ᶠ[𝓝 z] fun z => ψ (expMap L u η ((A.disc i).symm z)) := by
    filter_upwards [isOpen_ball.mem_nhds hz2] with y hy using (h7 y hy).2
  have e2 : (fun z => Φ (v₀, z)) =ᶠ[𝓝 z] fun z => ψ (expMap L u η₀ ((A.disc i).symm z)) := by
    filter_upwards [isOpen_ball.mem_nhds hz2] with y hy using (h3 y hy).2
  obtain ⟨h8, h9⟩ := hk z hz
  refine ⟨?_, ?_, ?_⟩
  · have h10 := (hv z (ball_subset_closedBall hzR)).2.2
    change L.ex (A.discVec i (z, readDisc i v z)) ∈ _ at h10
    rw [(h7 z hz2).1] at h10
    exact h10
  · have e3 : Φ (v, z) = ψ (expMap L u η ((A.disc i).symm z)) := e1.self_of_nhds
    have e4 : Φ (v₀, z) = ψ (expMap L u η₀ ((A.disc i).symm z)) := e2.self_of_nhds
    rw [← e3, ← e4]; exact h8
  · rw [← e1.fderiv_eq, ← e2.fderiv_eq]; exact h9

/-- **The same on every coordinate disc without nodal points**, in the norm of any separated atlas. -/
theorem eventually_close_near_new_disc (L : LocalAddition E Q)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hr : IsRegularMap (E := E) δ u) (hA : A.IsSeparated)
    (hδ : ∀ n, δ n < 2 * Real.pi)
    (φ : OpenPartialHomeomorph X.S ℂ) (hφ : P1soHolChart X φ) (ht : closedBall 0 2 ⊆ φ.target)
    (hav : Disjoint φ.source (nodalPts X)) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (him : ∀ y ∈ φ.source, u y ∈ ψ.source)
    {v₀ : A.sectionSpace δ h0 hmono} {η₀ : Section E X}
    (hc₀ : IsContSection u η₀) (hr₀ : IsRep η₀ v₀.1) (hO : InDomain L u η₀)
    (hs : ∀ y ∈ φ.source, expMap L u η₀ y ∈ ψ.source)
    {r : ℝ} (hr2 : r < √2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 v₀, ∀ η : Section E X, IsContSection u η →
      IsRep η v.1 → ∀ z ∈ closedBall (0 : ℂ) r, expMap L u η (φ.symm z) ∈ ψ.source ∧
        ‖ψ (expMap L u η (φ.symm z)) - ψ (expMap L u η₀ (φ.symm z))‖ < ε ∧
        ‖fderiv ℝ (fun z => ψ (expMap L u η (φ.symm z))) z -
          fderiv ℝ (fun z => ψ (expMap L u η₀ (φ.symm z))) z‖ < ε := by
  set B := A.addDisc φ hφ ht hav ψ hψ him
  have hB : B.IsSeparated := hA.addDisc hφ ht hav hψ him
  have hdA := sectionsDense hA hr hδ h0 hmono
  have hdB := sectionsDense hB hr hδ h0 hmono
  let T := atlasIso hA hr hdA hB hdB
  obtain ⟨R, hR1, hR2⟩ := exists_between hr2
  have hs' : ∀ z ∈ closedBall (0 : ℂ) R, expMap L u η₀ ((B.disc none).symm z) ∈ ψ.source :=
    fun z hz => hs _ (φ.map_target (ht (closedBall_subset_closedBall (hR2.le.trans (by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num)) hz)))
  have hT0 : IsRep (A := B) (h0 := h0) (hmono := hmono) η₀ (T 0 v₀).1 :=
    isRep_atlasIso hA hr hdA hB hdB hc₀ hr₀
  have h1 := eventually_close_near_disc (A := B) (h0 := h0) (hmono := hmono) L hu hψ none hR1 hR2
    hc₀ hT0 hO hs' hε
  have hc : Continuous fun v : A.sectionSpace δ h0 hmono => ((T 0 v).1 :
      (B.blocks δ h0 hmono) 0) := continuous_subtype_val.comp (T 0).continuous
  filter_upwards [(hc.tendsto v₀).eventually h1] with v hv η hη hrep
  exact hv η hη (isRep_atlasIso hA hr hdA hB hdB hη hrep)

end HolAtlas

/-! ## 3. The smooth map -/

section Centre

variable {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g)

lemma averageSec_eq_of_invariant_set {G : Subgroup (X.Iso X)} [Finite G] {P : Set X.S}
    (hP : ∀ g ∈ G, ∀ z ∈ P, g.φ z ∈ P) {ζ ζ₀ : Section E X} (h : ∀ z ∈ P, (ζ z : E) = ζ₀ z)
    (h₀ : ∀ g ∈ G, ∀ z, (ζ₀ (g.φ z) : E) = ζ₀ z) {z : X.S} (hz : z ∈ P) :
    (averageSec E G ζ z : E) = ζ₀ z := by
  have h1 : (averageSec E G ζ z : E) = averageSec E G ζ₀ z := by
    simp only [averageSec, average]
    congr 1
    exact Finset.sum_congr rfl fun g _ => h _ (hP g.1 g.2 z hz)
  rw [h1, averageSec_of_inv h₀]

include ρ in
/-- **A smooth map near a map of class `(3, δ₀)`, with prescribed values.**  Let `u : S → Q` be of class
`(3, δ₀)`, with equal values at the nodal pairs, `G` a finite group of automorphisms of the noded
surface with `u ∘ g = u`, `P ⊂ S` a finite `G`-invariant set, and `φ_i`, `ψ_i` finitely many
holomorphic coordinates of `S`, without nodal points, and charts of `Q` with
`u(cl(dom φ_i)) ⊂ dom ψ_i`.  For every `ε > 0` and every neighbourhood `N` of `u` in `C(S, Q)`
there is a smooth map `u' ∈ N` with `u' ∘ g = u'`, `u' = u` on `P`, `ε`-close to `u` in `C¹` on the
discs `{|φ_i| ≤ r}`, `r < √2`, and an invariant section `η` along `u'` of class `(3, δ₀)` with
`u = exp_{u'}(η)`. -/
theorem exists_smooth_centre_through [CompactSpace Q] [T2Space Q] {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (hδ : ∀ n, δ n < 2 * Real.pi) (hcl : MapClass (E := E) 3 (δ 0) u)
    {G : Subgroup (X.Iso X)} [Finite G] (hu : IsInvariantMap G u) {P : Set X.S} (hPf : P.Finite)
    (hP : ∀ g ∈ G, ∀ z ∈ P, g.φ z ∈ P) {I : Type*} [Finite I]
    (φ : I → OpenPartialHomeomorph X.S ℂ) (hφ : ∀ i, P1soHolChart X (φ i))
    (ht : ∀ i, closedBall 0 2 ⊆ (φ i).target) (hav : ∀ i, Disjoint (φ i).source (nodalPts X))
    (ψ : I → OpenPartialHomeomorph Q E) (hψ : ∀ i, ψ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (him : ∀ i, ∀ y ∈ closure (φ i).source, u y ∈ (ψ i).source) {r : ℝ} (hr : r < √2) {ε : ℝ}
    (hε : 0 < ε) {N : Set C(X.S, Q)} (hN : N ∈ 𝓝 (⟨u, hcl.continuous⟩ : C(X.S, Q))) :
    ∃ u' : C(X.S, Q), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u' ∧ IsInvariantMap G u' ∧ u' ∈ N ∧
      (∀ z ∈ P, u' z = u z) ∧
      (∀ i, ∀ z ∈ closedBall (0 : ℂ) r, u' ((φ i).symm z) ∈ (ψ i).source ∧
        ‖ψ i (u' ((φ i).symm z)) - ψ i (u ((φ i).symm z))‖ < ε ∧
        ‖fderiv ℝ (fun z => ψ i (u' ((φ i).symm z))) z -
          fderiv ℝ (fun z => ψ i (u ((φ i).symm z))) z‖ < ε) ∧
      ∃ η : Section E X, SecClass 3 (δ 0) u' η ∧ InDomain L u' η ∧ expMap L u' η = u ∧
        (∀ g ∈ G, ∀ z, (η (g.φ z) : E) = η z) ∧ IsMatchingSection X η := by
  obtain ⟨Ω, hΩ, hΩd, hΩN⟩ := exists_diag_of_mem_nhds hN
  have : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace E Q
  obtain ⟨A, hA, hT⟩ := exists_tight (E := E) hcl.continuous hu.matching
  -- a smooth invariant map `u₀`, close to `u` in `C⁰`
  let uc : C(X.S, Q) := ⟨u, hcl.continuous⟩
  have hN₀ : {w : C(X.S, Q) | (∀ z, (w z, u z) ∈ ρ.pair.target) ∧ A.IsTight w ∧
      ∀ i, ∀ y ∈ closure (φ i).source, w y ∈ (ψ i).source} ∈ 𝓝 uc := by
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
      eventually_all.2 fun x => h2 isClosed_closure (hT.neck x),
      eventually_all.2 fun i => h2 isClosed_closure (him i)] with w k1 k2 k3 k4
    exact ⟨fun z => k1 z (mem_univ z), ⟨k2, k3⟩, k4⟩
  obtain ⟨u₀, ⟨hu₀1, hu₀T, hu₀i⟩, hu₀s, hu₀G, -⟩ := mem_closure_iff_nhds.1
    (mem_closure_smooth_invariant (E := E) (u := uc) hu) _ hN₀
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
  have hev := eventually_small_logSec ρ hcl₀.continuous hO hB hcl₀ hBT one_pos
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
  have hevC : ∀ᶠ v in 𝓝 v₀, ∀ i, ∀ z ∈ closedBall (0 : ℂ) r,
      expMap L u₀ (toSec hcl₀.continuous v) ((φ i).symm z) ∈ (ψ i).source ∧
        ‖ψ i (expMap L u₀ (toSec hcl₀.continuous v) ((φ i).symm z)) -
          ψ i (u ((φ i).symm z))‖ < ε ∧
        ‖fderiv ℝ (fun z => ψ i (expMap L u₀ (toSec hcl₀.continuous v) ((φ i).symm z))) z -
          fderiv ℝ (fun z => ψ i (u ((φ i).symm z))) z‖ < ε := by
    refine eventually_all.2 fun i => ?_
    have h1 := eventually_close_near_new_disc L hu₀s hreg hB hδ (φ i) (hφ i) (ht i) (hav i) (hψ i)
      (fun y hy => hu₀i i y (subset_closure hy)) (isContSection_toSec hcl₀.continuous v₀)
      (isRep_toSec hcl₀.continuous v₀) hO
      (fun y hy => by rw [hexp]; exact him i y (subset_closure hy)) hr hε
    rw [hexp] at h1
    exact h1.mono fun v hv => hv _ (isContSection_toSec _ v) (isRep_toSec _ v)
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
  -- the smooth sections form a dense subspace
  let S : Submodule ℝ (B.sectionSpace δ h0 hmono) :=
    { carrier := {v | IsSmoothSection u₀ (toSec hcl₀.continuous v)}
      add_mem' := fun {a b} ha hb => by
        rw [mem_ofPred_eq, map_add]; exact IsSmoothSection.add hu₀s ha hb
      zero_mem' := by rw [mem_ofPred_eq, map_zero]; exact IsSmoothSection.zero
      smul_mem' := fun c a ha => by
        rw [mem_ofPred_eq, map_smul]; exact IsSmoothSection.smul ha c }
  have hS : v₀ ∈ closure (S : Set (B.sectionSpace δ h0 hmono)) := by
    refine closure_subtype.2 (closure_mono ?_ (mem_closure_smooth hB hreg hδ 0 (v := a₀) ha₀m))
    rintro w ⟨ζ, hζm, hζr, hζcl', -, hζs⟩
    have hζc' : IsContSection u₀ ζ := (hζcl' 0).isContSection le_rfl hcl₀.continuous
    refine ⟨⟨w, (mem_sectionSpace hcl₀.continuous).2 ⟨ζ, hζc', hζm, hζr⟩⟩, ?_, rfl⟩
    change IsSmoothSection u₀ (toSec hcl₀.continuous _)
    rw [toSec_eq hcl₀.continuous hζc' hζr]; exact hζs hu₀s
  have := hPf.fintype
  let ev : B.sectionSpace δ h0 hmono →L[ℝ] (P → E) :=
    { toFun := fun v z => toSec hcl₀.continuous v z.1
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl
      cont := continuous_pi fun z => continuous_toSec hcl₀.continuous z.1 }
  obtain ⟨w', hw'S, hw'O, hw'P⟩ := exists_mem_nhds_eval_eq S ev hS
    (hT0.eventually (hev.and (hevΩ.and hevC)))
  set ζ : Section E X := toSec hcl₀.continuous w'
  have hw' : toSec hcl₀.continuous (T w') = averageSec E G ζ := hTs w'
  have hζP : ∀ z ∈ P, (ζ z : E) = ζ₀ z := fun z hz => by
    have h1 := congrFun hw'P ⟨z, hz⟩
    change (toSec hcl₀.continuous w' z : E) = toSec hcl₀.continuous v₀ z at h1
    rwa [hv₀] at h1
  rw [mem_ofPred_eq] at hw'O
  rw [hw', hexp] at hw'O
  obtain ⟨⟨hd', ht', hT', hsm⟩, hΩ', hC'⟩ := hw'O
  have hinv : IsInvariantMap G (expMap L u₀ (averageSec E G ζ)) :=
    isInvariant_expMap hu₀G (fun g hg z => averageSec_inv ζ hg z)
      (isMatching_averageSec (isMatchingSection_toSec hcl₀.continuous w'))
  have hsmooth := contMDiff_expMap hu₀s (isSmoothSection_averageSec hu₀s hu₀G.inv hw'S) hd'
  have hcl' : MapClass (E := E) 3 (δ 0) (expMap L u₀ (averageSec E G ζ)) :=
    (IsRegularMap.of_contMDiff hsmooth hinv.matching hδ0 hδ).cls 0
  refine ⟨⟨_, hsmooth.continuous⟩, hsmooth, hinv, hΩN _ fun z => hΩ' z (mem_univ z), fun z hz => ?_,
    hC', _, secClass_logSec (ρ := ρ) le_rfl hcl' hcl ht', inDomain_logSec ht', expMap_logSec ht',
    fun g hg z => ?_, isMatching_logSec (ρ := ρ) hinv.matching hu.matching⟩
  · have h1 : (vecAt u₀ (averageSec E G ζ) z : TangentBundle 𝓘(ℝ, E) Q) = vecAt u₀ ζ₀ z :=
      Bundle.TotalSpace.ext rfl (heq_of_eq (averageSec_eq_of_invariant_set hP hζP hζG hz))
    have h2 := congrFun hexp z
    rw [hv₀] at h2
    change expMap L u₀ (averageSec E G ζ) z = u z
    rw [← h2, expMap, expMap, h1]
  · exact congrArg (fun q : Q × Q => ((ρ.log q).2 : E))
      (Prod.ext (hinv.inv g hg z) (hu.inv g hg z))

end Centre

end GWMemoir.General
