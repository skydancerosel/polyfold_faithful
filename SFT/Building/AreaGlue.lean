import SFT.Building.AreaInvariance
import SFT.Building.GluedFloors

/-!
# The area is additive under gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1 and §4.3: the area `A(C) = ∫_C u*ω` of a component of a glued
building is the sum of the areas of the components of the building which are glued to `C`. The maps are glued at nodes and at
interface pairs with long necks; there `u` is near a point, or near a periodic orbit.

* `sum_components`: the integral over an open and closed set is the sum of the integrals over its components.
* `MultiDisks.exists_lift`: the open and closed subsets of the glued surface come from open and closed subsets of `S`.
* `GlueMaps 𝒟 a hk W u v`: `v` is the map `u` on the complement of the closed discs at the glued points; the discs and the necks are
  mapped to `W`.
* **`exists_area_glue`**: finitely many periodic orbits and points have an open neighbourhood `W` such that for all gluing data and all
  maps `u`, `v` with `GlueMaps 𝒟 a hk W u v` and ends at these orbits and points, `∫_{C'} v*ω = ∫_C u*ω` for corresponding open and closed
  sets, and every `A(C')` is the sum of the `A(C)` over the components `C` of `S` which are glued to `C'`.
* **`BuildingData.IsBuilding.exists_area_glue`**: the same for the glued data `BuildingData.glue`: `A(C')` is a sum of areas, so
  `A(C') ≥ 0`, and `A(C') = 0` if and only if `A(C) = 0` for all components `C` which are glued to `C'`. In particular this is so if
  `C'` is a trivial cylinder.
* `BuildingData.IsBuilding.exists_disks_mapsTo`: discs which are mapped to `W` exist.

The two theorems on glued maps are for compact Hausdorff `Q` (without boundary), which is the case of the Lectures; compactness is used
only for a proper embedding into a Euclidean space. By the homotopy invariance (`integral_eq_of_orbit_homotopy`) the formula for the
areas holds for every map homotopic to `v`. The almost complex structure `k` of the glued surface agrees with `j` on the discs and induces the orientation of `j`; the areas on `S` are taken with
respect to `j` (`surfaceIntegral_withK`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. Sums over components -/

section Components

theorem sum_components_nodal {m : ℕ} {X : NodalSurface m} {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (hσ : SurfIntegrable X σ) {W : Set X.S} (hW : IsClopen W) :
    ∃ s : Finset X.S, (∀ y ∈ s, connectedComponent y ⊆ W) ∧ (∀ y ∈ W, ∃! z, z ∈ s ∧ y ∈ connectedComponent z) ∧
      X.surfaceIntegral (W.indicator σ) = ∑ y ∈ s, X.surfaceIntegral ((connectedComponent y).indicator σ) := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have hout : ∀ C : ConnectedComponents X.S, ConnectedComponents.mk (C.out : X.S) = C := fun C => Quotient.out_eq C
  have hcomp : ∀ (C : ConnectedComponents X.S) (y), y ∈ connectedComponent (C.out : X.S) ↔ ConnectedComponents.mk y = C := fun C y => by
    rw [← ConnectedComponents.coe_eq_coe']
    exact ⟨fun h => h.trans (hout C), fun h => h.trans (hout C).symm⟩
  set t : Finset (ConnectedComponents X.S) := Finset.univ.filter fun C => (C.out : X.S) ∈ W with ht
  have hmem : ∀ y ∈ W, ConnectedComponents.mk y ∈ t := fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _,
    hW.connectedComponent_subset hy (by
      have h := connectedComponent_eq ((hcomp _ y).2 rfl)
      exact h ▸ mem_connectedComponent)⟩
  have hinj : InjOn (fun C : ConnectedComponents X.S => (C.out : X.S)) t := fun C _ C' _ h => by
    rw [← hout C, ← hout C']; exact congrArg _ h
  refine ⟨t.image fun C => C.out, fun y hy => ?_, fun y hy => ⟨(ConnectedComponents.mk y).out, ⟨?_, (hcomp _ y).2 rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hy
    exact hW.connectedComponent_subset (Finset.mem_filter.1 hC).2
  · exact Finset.mem_image.2 ⟨_, hmem y hy, rfl⟩
  · rintro z ⟨hz, hyz⟩
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hz
    exact congrArg Quotient.out ((hcomp C y).1 hyz).symm
  · rw [Finset.sum_image hinj]
    have h0 := surfaceIntegral_finsetSum (X := X) t
      (F := fun C : ConnectedComponents X.S => (connectedComponent (C.out : X.S)).indicator σ)
      fun C _ => hσ.indicator ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    refine Eq.trans ?_ h0
    refine congrArg X.surfaceIntegral (funext fun y => ?_)
    by_cases hy : y ∈ W
    · rw [indicator_of_mem hy, Finset.sum_eq_single (ConnectedComponents.mk y), indicator_of_mem ((hcomp _ y).2 rfl)]
      · exact fun C _ hC => indicator_of_notMem (fun h => hC ((hcomp C y).1 h).symm) _
      · exact fun h => absurd (hmem y hy) h
    · rw [indicator_of_notMem hy]
      exact (Finset.sum_eq_zero fun C hC => indicator_of_notMem (fun h => hy
        (hW.connectedComponent_subset (Finset.mem_filter.1 hC).2 h)) _).symm

/-- **The integral over an open and closed set is the sum of the integrals over its components.** -/
theorem sum_components {X : NodedSurface} [Nonempty X.S] {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (hσ : SurfIntegrable X.conn σ) {W : Set X.S}
    (hW : IsClopen W) : ∃ s : Finset X.S, (∀ y ∈ s, connectedComponent y ⊆ W) ∧
      (∀ y ∈ W, ∃! z, z ∈ s ∧ y ∈ connectedComponent z) ∧
      X.surfaceIntegral (W.indicator σ) = ∑ y ∈ s, X.surfaceIntegral ((connectedComponent y).indicator σ) :=
  sum_components_nodal (X := X.conn) hσ hW

end Components

theorem formPull_eq_zero {m : ℕ} {X : NodalSurface m} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : F → F →L[ℝ] F →L[ℝ] ℝ} {v : X.S → F} {y : X.S} (h : τ (v y) = 0) : formPull τ v y = 0 := by
  ext a b
  change τ (v y) _ _ = 0
  rw [h]; rfl

/-! ## 2. The maps on the glued surface -/

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

namespace MultiDisks

/-- **The open and closed subsets of the glued surface** come from open and closed subsets of `S`. -/
theorem exists_lift {C' : Set (𝒟.glued a hk).S} (hC' : IsClopen C') :
    ∃ C : Set (NodedSurface.sigma Y).S, IsClopen C ∧ ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ C' ↔ p ∈ C := by
  choose W h1 h2 using fun c => SmallDiskStructure.exists_lift (𝒟 := 𝒟 c) (c := a c)
    (hC'.preimage (continuous_sigmaMk (σ := fun c => (𝒟 c).Glued (a c)) (i := c)))
  exact ⟨{p | p.2 ∈ W p.1}, ⟨isClosed_sigma_iff.2 fun c => (h1 c).isClosed, isOpen_sigma_iff.2 fun c => (h1 c).isOpen⟩, fun p hp => (h2 p.1 p.2 hp).symm⟩

/-- The projection on the core as a biholomorphic map. -/
def coreBihol [Nonempty (NodedSurface.sigma Y).S] [Nonempty (withK k).S] [Nonempty (𝒟.glued a hk).S] :
    PartialBihol (withK k).conn (𝒟.glued a hk).conn where
  e := 𝒟.coreHomeo a hk
  smooth := fun p hp => (contMDiffAt_proj hk (core_subset_dom hp)).contMDiffWithinAt
  smooth_symm := by
    intro ζ hζ
    have h0 : (𝒟.coreHomeo a hk).symm ζ ∈ 𝒟.core a := (𝒟.coreHomeo a hk).map_target hζ
    have h1 : 𝒟.proj a hk ((𝒟.coreHomeo a hk).symm ζ) = ζ := (𝒟.coreHomeo a hk).right_inv hζ
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_local_inverse hk (core_subset_dom h0)
    rw [h1] at g1 g2 g4
    refine (g2.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have g5 : ∀ᶠ ξ in 𝓝 ζ, g ξ ∈ 𝒟.core a := g2.continuousAt.eventually_mem (by rw [g1]; exact isOpen_core.mem_nhds h0)
    filter_upwards [g4, g5] with ξ h3 h4
    have h5 := (𝒟.coreHomeo a hk).left_inv h4
    rw [coreHomeo_apply, h3.2] at h5
    exact h5
  holo := fun p hp v => D_J hk (core_subset_dom hp) v

end MultiDisks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

/-- `v` is the map `u` on the core; the closed discs at the glued points and the necks are mapped to `W`. The values at the
points of `P` and `P'` have no meaning. -/
structure GlueMaps (𝒟 : MultiDisks Y) (a : MultiPar Y) (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (W : Set Q) (P : Set (NodedSurface.sigma Y).S)
    (P' : Set (𝒟.glued a hk).S) (u : (NodedSurface.sigma Y).S → Q) (v : (𝒟.glued a hk).S → Q) : Prop where
  core : ∀ p ∈ 𝒟.core a, p ∉ P → v (𝒟.proj a hk p) = u p
  disc : ∀ p ∉ 𝒟.core a, p ∉ P → u p ∈ W
  neck : ∀ p ∈ 𝒟.dom a, p ∉ 𝒟.core a → 𝒟.proj a hk p ∉ P' → v (𝒟.proj a hk p) ∈ W

omit [TopologicalSpace Q] in
/-- An example: constant maps, for all discs and gluing parameters. -/
theorem glueMaps_const (𝒟 : MultiDisks Y) (a : MultiPar Y) (hk : ∀ c, (𝒟 c).AgreesOn (k c)) {W : Set Q} {q : Q} (hq : q ∈ W) :
    GlueMaps 𝒟 a hk W ∅ ∅ (fun _ => q) fun _ => q := ⟨fun _ _ _ => rfl, fun _ _ _ => hq, fun _ _ _ _ => hq⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {κ : ℕ}

/-- The values and the ends of `u` at the points of `P` and `N` lie in `K`. -/
def EndsIn {X : NodedSurface} (K : Set Q) (P N : Set X.S) (u : X.S → Q) : Prop :=
  (∀ x ∈ P, ∀ U, IsOpen U → K ⊆ U → ∀ᶠ y in 𝓝[≠] x, u y ∈ U) ∧ ∀ x ∈ N, x ∉ P → u x ∈ K

/-- The reduction over an open and closed set. -/
theorem IsReduction.integral_indicator [T2Space Q] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : Q → V} {K : Set Q} {O U : Set V} {τ : V → V →L[ℝ] V →L[ℝ] ℝ} (hr : IsReduction H.om e K O U τ)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hκ : 3 ≤ κ) {X : NodedSurface} [Nonempty X.S] {P N C : Set X.S} {u : X.S → Q}
    (h : IsEndMap H X κ P N u) (hK : EndsIn K P N u) (hC : IsClopen C) :
    SurfIntegrable X.conn (C.indicator (formPull (X := X.conn) τ fun y => e (u y))) ∧
      X.surfaceIntegral (C.indicator (pullOm H.om u)) =
        X.conn.surfaceIntegral (C.indicator (formPull (X := X.conn) τ fun y => e (u y))) := by
  obtain ⟨x₀⟩ := ‹Nonempty X.S›
  have : Nonempty X.S := ⟨x₀⟩
  have h' := h.cutMap (q₀ := u x₀) hC
  have h1 : (formPull (X := X.conn) τ fun y => e (cutMap C (u x₀) u y)) = C.indicator (formPull (X := X.conn) τ fun y => e (u y)) := by
    refine funext fun y : X.S => ?_
    by_cases hy : y ∈ C
    · exact (formPull_congr (X := X.conn) ((cutMap_eventuallyEq hC hy).fun_comp e)).trans (indicator_of_mem hy _).symm
    · refine Eq.trans ?_ (indicator_of_notMem hy _).symm
      refine (formPull_congr (X := X.conn) ((cutMap_eventuallyEq_const hC hy).fun_comp e)).trans ?_
      have h4 : X.conn.areaMD (fun _ : X.S => e (u x₀)) y = 0 := mfderiv_const
      ext a b
      change τ _ (X.conn.areaMD (fun _ : X.S => e (u x₀)) y a) (X.conn.areaMD (fun _ : X.S => e (u x₀)) y b) = 0
      rw [h4]; simp
  have h2 := hr.integral X.conn (cutMap C (u x₀) u) (h'.finite_P.union h'.finite_N).toFinset (fun p hp => ?_) (fun x hx => ?_)
    (h'.integrable hκ this)
  · rw [h1] at h2
    exact ⟨h2.1, (congrArg X.surfaceIntegral (pullOm_cutMap (H := H) (u := u) (q₀ := u x₀) hC).symm).trans h2.2⟩
  · refine h'.polarEnd hκ he (fun x hx U hU hKU => ?_) (fun x hx hxP => ?_) ((Set.Finite.mem_toFinset _).1 hp)
    · filter_upwards [hK.1 x hx.1 U hU hKU, nhdsWithin_le_nhds (cutMap_eventuallyEq (u := u) (q₀ := u x₀) hC hx.2)] with y a1 a2
      rw [a2]; exact a1
    · rw [(cutMap_eventuallyEq (u := u) (q₀ := u x₀) hC hx.2).eq_of_nhds]
      exact hK.2 x hx.1 fun a => hxP ⟨a, hx.2⟩
  · have hx' : x ∉ P ∩ C ∪ N ∩ C := fun a => hx ((Set.Finite.mem_toFinset _).2 a)
    exact h'.smooth x (fun a => hx' (Or.inl a)) fun a => hx' (Or.inr a)

/-! ## 3. The almost complex structure enters by the orientation -/

section Orientation

theorem areaSgn_sigma {Y : I → NodalSurface 0} [Nonempty (NodedSurface.sigma Y).S] (c : I) (x : (Y c).S) (y : E2) :
    NodalSurface.areaSgn (NodedSurface.sigma Y).conn (⟨c, x⟩ : (NodedSurface.sigma Y).S) y = (Y c).areaSgn x y := by
  have h1 : NodalSurface.areaPt (NodedSurface.sigma Y).conn (⟨c, x⟩ : (NodedSurface.sigma Y).S) y = ⟨c, (Y c).areaPt x y⟩ :=
    congrFun (extChartAt_sigma_symm 𝓘(ℝ, E2) (M := fun c => (Y c).S) c x) y
  have h2 := tangentCoordChange_sigma (J₀ := 𝓘(ℝ, E2)) (M := fun c => (Y c).S) c x ((Y c).areaPt x y) ((Y c).areaPt x y)
  have h3 := tangentCoordChange_sigma (J₀ := 𝓘(ℝ, E2)) (M := fun c => (Y c).S) c ((Y c).areaPt x y) x ((Y c).areaPt x y)
  have h4 : NodalSurface.areaJ (NodedSurface.sigma Y).conn (⟨c, x⟩ : (NodedSurface.sigma Y).S) y = (Y c).areaJ x y := by
    unfold NodalSurface.areaJ NodalSurface.areaT
    rw [h1]
    exact congrArg₂ (fun A B : E2 →L[ℝ] E2 => A.comp (((Y c).j.J ((Y c).areaPt x y)).comp B)) h3 h2
  exact congrArg (fun A : E2 →L[ℝ] E2 => (SignType.sign (A (areaE 0) 1) : ℝ)) h4

variable (ho : ∀ c, PreservesOrientation (Y c) (k c)) [Nonempty (NodedSurface.sigma Y).S] [Nonempty (MultiDisks.withK k).S]

include ho in
theorem areaDens_withK (σ : (NodedSurface.sigma Y).S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (i : (NodedSurface.sigma Y).S) {y : E2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) :
    NodalSurface.areaDens (MultiDisks.withK k).conn i σ y = NodalSurface.areaDens (NodedSurface.sigma Y).conn i σ y := by
  obtain ⟨c, x⟩ := i
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E2) x).target :=
    (extChartAt_sigma_target 𝓘(ℝ, E2) (M := fun c => (Y c).S) c x) ▸ hy
  have h1 : NodalSurface.areaSgn (MultiDisks.withK k).conn (⟨c, x⟩ : (NodedSurface.sigma Y).S) y =
      NodalSurface.areaSgn (NodedSurface.sigma Y).conn (⟨c, x⟩ : (NodedSurface.sigma Y).S) y :=
    ((areaSgn_sigma (Y := fun c => withJ (Y c) (k c)) c x y).trans (ho c x y hy')).trans (areaSgn_sigma c x y).symm
  exact congrArg (fun r : ℝ => r * _) h1

include ho in
theorem surfIntegrable_withK {σ : (NodedSurface.sigma Y).S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (h : SurfIntegrable (NodedSurface.sigma Y).conn σ) :
    SurfIntegrable (MultiDisks.withK k).conn σ := fun i ρ hρ hs =>
  (h i ρ hρ hs).congr_fun (fun _ hy => (areaDens_withK ho (fun x => ρ x • σ x) i hy).symm) (isOpen_extChartAt_target i).measurableSet

include ho in
/-- The integrals with respect to `k` and `j` agree. -/
theorem surfaceIntegral_withK (σ : (NodedSurface.sigma Y).S → E2 →L[ℝ] E2 →L[ℝ] ℝ) :
    (MultiDisks.withK k).conn.surfaceIntegral σ = (NodedSurface.sigma Y).conn.surfaceIntegral σ := by
  unfold NodalSurface.surfaceIntegral
  refine finsum_congr fun i => ?_
  refine (NodalSurface.chartIntegral_eq_areaDens (MultiDisks.withK k).conn i _).trans (Eq.trans ?_
    (NodalSurface.chartIntegral_eq_areaDens (NodedSurface.sigma Y).conn i _).symm)
  exact setIntegral_congr_fun (isOpen_extChartAt_target i).measurableSet fun y hy => areaDens_withK ho _ i hy

end Orientation

/-! ## 4. Additivity -/

/-- **The area is additive under gluing.** `Γ` is a finite set of parametrized periodic orbits, `F` a finite set of points. There is
an open neighbourhood `W` of these orbits and points such that the following holds for all surfaces, discs, gluing parameters and
all maps `u` on `S` and `v` on the glued surface with ends at `Γ` and `F`: if `v` is glued from `u` with necks and discs in `W`, then
the integrals over corresponding open and closed sets agree, and the area of a component of the glued surface is the sum of the areas
of the components of `S` which are glued to it. -/
theorem exists_area_glue [T2Space Q] [CompactSpace Q] [Nonempty Q] {Γ : Set (EmbeddedLoop E Q)} (hΓ : Γ.Finite)
    (hΓr : ∀ γ ∈ Γ, IsReebLoop H γ) {F : Set Q} (hF : F.Finite) :
    ∃ W : Set Q, IsOpen W ∧ loopSet Γ F ⊆ W ∧ ∀ {I : Type} [Finite I] {Y : I → NodalSurface 0} (𝒟 : MultiDisks Y) (a : MultiPar Y)
      {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))
      (_ : ∀ c, PreservesOrientation (Y c) (k c)) {κ : ℕ} (_ : 3 ≤ κ)
      {P N : Set (NodedSurface.sigma Y).S} {P' N' : Set (𝒟.glued a hk).S} {u : (NodedSurface.sigma Y).S → Q}
      {v : (𝒟.glued a hk).S → Q} (_ : IsEndMap H (NodedSurface.sigma Y) κ P N u) (_ : IsEndMap H (𝒟.glued a hk) κ P' N' v)
      (_ : EndsIn (loopSet Γ F) P N u) (_ : EndsIn (loopSet Γ F) P' N' v) (_ : GlueMaps 𝒟 a hk W P P' u v),
      (∀ (C' : Set (𝒟.glued a hk).S) (C : Set (NodedSurface.sigma Y).S), IsClopen C' → IsClopen C →
        (∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ C' ↔ p ∈ C) →
          (𝒟.glued a hk).surfaceIntegral (C'.indicator (pullOm H.om v)) =
            (NodedSurface.sigma Y).surfaceIntegral (C.indicator (pullOm H.om u))) ∧
      ∀ ζ : (𝒟.glued a hk).S, ∃ s : Finset (NodedSurface.sigma Y).S,
        (∀ y ∈ s, ∀ p ∈ connectedComponent y, p ∈ 𝒟.dom a → 𝒟.proj a hk p ∈ connectedComponent ζ) ∧
        (∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ → ∃! y, y ∈ s ∧ p ∈ connectedComponent y) ∧
        (𝒟.glued a hk).surfaceIntegral ((connectedComponent ζ).indicator (pullOm H.om v)) =
          ∑ y ∈ s, (NodedSurface.sigma Y).surfaceIntegral ((connectedComponent y).indicator (pullOm H.om u)) := by
  classical
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  have hE : IsProperEmbedding E e := IsProperEmbedding.of_compactSpace he he'.injective he''
  obtain ⟨O, U, τ, hr⟩ := exists_reduction H.smooth_om H.closed hE hΓ (loopsApart_of_isReebLoop hΓr) hF
  have hKW : loopSet Γ F ⊆ e ⁻¹' U := fun q hq => hr.subset ⟨q, hq, rfl⟩
  have hWo : IsOpen (e ⁻¹' U) := hr.isOpen'.preimage he.continuous
  refine ⟨e ⁻¹' U, hWo, hKW, ?_⟩
  intro I _ Y 𝒟 a k hk ho κ hκ P N P' N' u v hu hv hue hve hg
  have main : ∀ (C' : Set (𝒟.glued a hk).S) (C : Set (NodedSurface.sigma Y).S), IsClopen C' → IsClopen C →
        (∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ C' ↔ p ∈ C) →
          (𝒟.glued a hk).surfaceIntegral (C'.indicator (pullOm H.om v)) =
            (NodedSurface.sigma Y).surfaceIntegral (C.indicator (pullOm H.om u)) := by
    intro C' C hC' hC hCC
    rcases isEmpty_or_nonempty (NodedSurface.sigma Y).S with hS | hS
    · have hX : IsEmpty (𝒟.glued a hk).S := ⟨fun ζ => hS.elim (MultiDisks.exists_rep hk ζ).choose⟩
      exact (NodedSurface.surfaceIntegral_of_isEmpty hX _).trans (NodedSurface.surfaceIntegral_of_isEmpty hS _).symm
    have hX : Nonempty (𝒟.glued a hk).S := hS.map (𝒟.proj a hk)
    have hS' : Nonempty (MultiDisks.withK k).S := hS
    obtain ⟨u1, u2⟩ := hr.integral_indicator he hκ hu hue hC
    replace u1 := surfIntegrable_withK ho u1
    replace u2 := u2.trans (surfaceIntegral_withK ho _).symm
    obtain ⟨v1, v2⟩ := hr.integral_indicator he hκ hv hve hC'
    -- the exceptional points
    set R' : Set (𝒟.glued a hk).S := P' ∪ N' ∪ 𝒟.proj a hk '' (P ∩ 𝒟.core a) with hR'
    set R : Set (NodedSurface.sigma Y).S := P ∪ {p | p ∈ 𝒟.core a ∧ 𝒟.proj a hk p ∈ R'} with hR
    have hR'f : R'.Finite := (hv.finite_P.union hv.finite_N).union ((hu.finite_P.subset inter_subset_left).image _)
    have hRf : R.Finite := by
      refine Set.Finite.union hu.finite_P (Set.Finite.of_finite_image (f := 𝒟.proj a hk) (hR'f.subset ?_) ?_)
      · rintro _ ⟨p, hp, rfl⟩; exact hp.2
      · exact (MultiDisks.injOn_core hk).mono fun p hp => hp.1
    have hRR : ∀ p ∈ 𝒟.core a, p ∈ R ↔ 𝒟.proj a hk p ∈ R' := fun p hp =>
      ⟨fun h => h.elim (fun h => Or.inr ⟨p, ⟨h, hp⟩, rfl⟩) fun h => h.2, fun h => Or.inr ⟨hp, h⟩⟩
    set f' := formPull (X := (𝒟.glued a hk).conn) τ (fun y => e (v y)) with hf'
    set f := formPull (X := (MultiDisks.withK k).conn) τ (fun y => e (u y)) with hf
    set σ' : (𝒟.glued a hk).S → E2 →L[ℝ] E2 →L[ℝ] ℝ := R'ᶜ.indicator (C'.indicator f') with hσ'
    set τ' : (MultiDisks.withK k).S → E2 →L[ℝ] E2 →L[ℝ] ℝ := Rᶜ.indicator (C.indicator f) with hτ'
    have hform : ∀ {m : ℕ} {X : NodalSurface m} (w : X.S → Q) (y : X.S) (b : E2), formPull τ (fun y => e (w y)) y b b = 0 :=
      fun w y b => by
        have h := hr.anti _ (hr.mem (w y)) (NodalSurface.areaMD (fun y => e (w y)) y b) (NodalSurface.areaMD (fun y => e (w y)) y b)
        exact self_eq_neg.1 h
    have a1 : ∀ ζ ∉ R', C'.indicator f' ζ = σ' ζ := fun ζ hζ => (indicator_of_mem (show ζ ∈ R'ᶜ from hζ) _).symm
    have a2 : ∀ p ∉ R, C.indicator f p = τ' p := fun p hp => (indicator_of_mem (show p ∈ Rᶜ from hp) _).symm
    refine (v2.trans (surfaceIntegral_congr_finite (X := (𝒟.glued a hk).conn) hR'f a1)).trans (Eq.trans ?_
      (u2.trans (surfaceIntegral_congr_finite (X := (MultiDisks.withK k).conn) hRf a2)).symm)
    have i1 : ∀ ζ ∈ R', σ' ζ = 0 := fun ζ hζ => indicator_of_notMem (show ζ ∉ R'ᶜ from fun h => h hζ) _
    have i2 : ∀ p ∈ R, τ' p = 0 := fun p hp => indicator_of_notMem (show p ∉ Rᶜ from fun h => h hp) _
    have b1 : ∀ ζ, v ζ ∈ e ⁻¹' U → σ' ζ = 0 := fun ζ h => by
      have h0 : f' ζ = 0 := formPull_eq_zero (hr.zero _ h)
      have h1 : C'.indicator f' ζ = 0 := by simp only [indicator, h0, ite_self]
      simp only [hσ', indicator_apply (R'ᶜ), h1, ite_self]
    have b2 : ∀ p, p ∉ 𝒟.core a → τ' p = 0 := fun p hp => by
      by_cases hpR : p ∈ R
      · exact i2 p hpR
      · have h0 : f p = 0 := formPull_eq_zero (hr.zero _ (hg.disc p hp fun h => hpR (Or.inl h)))
        rw [← a2 p hpR]; simp only [indicator, h0, ite_self]
    refine (PartialBihol.surfaceIntegral_eq (MultiDisks.coreBihol (𝒟 := 𝒟) (a := a) hk) (σ := σ') (τ := τ')
      (fun ζ b => ?_) (v1.congr_finite hR'f a1) (fun p b => ?_) (u1.congr_finite hRf a2) (fun p hp => ?_) b2
      (K := {ζ | ζ ∉ P' ∧ v ζ ∉ e ⁻¹' U}) ?_ ?_ fun ζ hζ => ?_).symm
    · exact indicator_self (fun y a => indicator_self (fun y a => hform v y a) _ y a) _ ζ b
    · exact indicator_self (fun y a => indicator_self (fun y a => hform u y a) _ y a) _ p b
    · -- the pull-back on the core
      have hpc : p ∈ 𝒟.core a := hp
      have hpd : p ∈ 𝒟.dom a := MultiDisks.core_subset_dom hpc
      change τ' p = (σ' (𝒟.proj a hk p)).bilinearComp (𝒟.D a hk p) (𝒟.D a hk p)
      by_cases hpR : p ∈ R
      · rw [i2 p hpR, i1 _ ((hRR p hpc).1 hpR)]; rfl
      · have hpR' : 𝒟.proj a hk p ∉ R' := fun h => hpR ((hRR p hpc).2 h)
        rw [← a2 p hpR, ← a1 _ hpR']
        by_cases hpC : p ∈ C
        · refine (indicator_of_mem hpC f).trans (Eq.trans ?_ (congrArg (fun B : E2 →L[ℝ] E2 →L[ℝ] ℝ =>
            B.bilinearComp (𝒟.D a hk p) (𝒟.D a hk p)) (indicator_of_mem ((hCC p hpd).2 hpC) f').symm))
          have d1 : (fun y => e (u y)) =ᶠ[𝓝 p] (fun ζ => e (v ζ)) ∘ 𝒟.proj a hk := by
            filter_upwards [(MultiDisks.isOpen_core (𝒟 := 𝒟) (a := a)).mem_nhds hpc, hu.finite_P.isClosed.isOpen_compl.mem_nhds fun h => hpR (Or.inl h)]
              with y h1 h2 using congrArg e (hg.core y h1 h2).symm
          have d2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (fun ζ => e (v ζ)) (𝒟.proj a hk p) :=
            ((he _).mdifferentiableAt (by simp)).comp _
              ((hv.smooth _ (fun h => hpR' (Or.inl (Or.inl h))) fun h => hpR' (Or.inl (Or.inr h))).mdifferentiableAt one_ne_zero)
          rw [hf, formPull_congr (X := (MultiDisks.withK k).conn) d1]
          ext b b'
          have d3 := MultiDisks.mfderiv_comp_proj hk hpd d2
          change τ _ ((show E2 →L[ℝ] EuclideanSpace ℝ (Fin m) from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
            ((fun ζ => e (v ζ)) ∘ 𝒟.proj a hk) p) b) ((show E2 →L[ℝ] EuclideanSpace ℝ (Fin m) from
              mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ((fun ζ => e (v ζ)) ∘ 𝒟.proj a hk) p) b') = _
          rw [d3 b, d3 b']
          rfl
        · exact (indicator_of_notMem hpC f).trans (congrArg (fun B : E2 →L[ℝ] E2 →L[ℝ] ℝ =>
            B.bilinearComp (𝒟.D a hk p) (𝒟.D a hk p)) (indicator_of_notMem (fun h => hpC ((hCC p
              hpd).1 h)) f').symm)
    · -- the support is closed
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ζ hζ => ?_)
      by_cases h : ζ ∈ P'
      · filter_upwards [eventually_nhdsWithin_iff.1 (hve.1 ζ h _ hWo hKW)] with ξ hξ h'
        by_cases h1 : ξ = ζ
        · exact h'.1 (h1 ▸ h)
        · exact h'.2 (hξ h1)
      · have h1 : v ζ ∈ e ⁻¹' U := by_contra fun h' => hζ ⟨h, h'⟩
        filter_upwards [(hv.continuousAt h).preimage_mem_nhds (hWo.mem_nhds h1)] with ξ hξ h' using h'.2 hξ
    · rintro ζ ⟨h1, h2⟩
      obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
      by_cases hc : p ∈ 𝒟.core a
      · exact (𝒟.coreHomeo a hk).map_source hc
      · exact absurd (hg.neck p hp hc h1) h2
    · by_cases h : ζ ∈ P'
      · exact i1 ζ (Or.inl (Or.inl h))
      · exact b1 ζ (by_contra fun h' => hζ ⟨h, h'⟩)
  refine ⟨main, fun ζ => ?_⟩
  have : LocallyConnectedSpace (𝒟.glued a hk).S := ChartedSpace.locallyConnectedSpace E2 _
  have hS : Nonempty (NodedSurface.sigma Y).S := ⟨(MultiDisks.exists_rep hk ζ).choose⟩
  obtain ⟨C, hC, hCC⟩ := MultiDisks.exists_lift hk (C' := connectedComponent ζ) isClopen_connectedComponent
  obtain ⟨s, s1, s2, s3⟩ := sum_components (hu.integrable hκ hS) hC
  exact ⟨s, fun y hy p hp hpd => (hCC p hpd).2 (s1 y hy hp), fun p hpd hp => s2 p ((hCC p hpd).1 hp),
    (main _ C isClopen_connectedComponent hC hCC).trans s3⟩

/-! ## 5. The glued data of a building -/

theorem connectedComponent_isLocallyConstant {X : NodedSurface} (y : X.S) : IsLocallyConstant fun p : X.S => p ∈ connectedComponent y := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hC : IsClopen (connectedComponent y) := isClopen_connectedComponent
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_
  by_cases hp : p ∈ connectedComponent y
  · filter_upwards [hC.isOpen.mem_nhds hp] with q hq using propext ⟨fun _ => hp, fun _ => hq⟩
  · filter_upwards [hC.compl.isOpen.mem_nhds hp] with q hq using propext ⟨fun h => absurd h hq, fun h => absurd h hp⟩

/-- The map of data with the shape of a building and with the local classes; stability and the areas play no role. -/
theorem BuildingData.IsShape.isEndMap {X : NodedSurface} {B : BuildingData H X} {δ : OrbitsStar H → ℝ} (hB : B.IsShape) (hκ : 3 ≤ κ)
    (hδ : ∀ o, 0 < δ o) (ha : ContinuousOn B.a B.punctᶜ) (hu : ContinuousOn B.u B.punctᶜ)
    (regular : ∀ x, x ∉ B.punct → x ∉ X.nodalPts → X.IsHlocNear (F := E) κ B.u x)
    (nodal : ∀ x y, B.IsNode x y → X.IsClassNear (F := E) κ (δ none) B.u x)
    (end_pos : ∀ z ∈ B.posAll, ∀ P, B.orbit z = some P → X.HasEnd κ (δ (some P)) 1 P.1 B.a B.u z)
    (end_neg : ∀ z ∈ B.negAll, ∀ P, B.orbit z = some P → X.HasEnd κ (δ (some P)) (-1) P.1 B.a B.u z) :
    IsEndMap H X κ B.punct X.nodalPts B.u := by
  have hP : B.punct.Finite := (((hB.finite_neg.union hB.finite_mark).union hB.finite_pos).union X.finite_nodalPts).subset
    BuildingData.punct_subset_special
  have ho : B.punctᶜ ∈ 𝓝ˢ B.punctᶜ := hP.isClosed.isOpen_compl.mem_nhdsSet.2 Subset.rfl
  have hca : ∀ x ∉ B.punct, ContinuousAt B.a x := fun x hx => ha.continuousAt (hP.isClosed.isOpen_compl.mem_nhds hx)
  have hcu : ∀ x ∉ B.punct, ContinuousAt B.u x := fun x hx => hu.continuousAt (hP.isClosed.isOpen_compl.mem_nhds hx)
  refine ⟨hP, X.finite_nodalPts, fun x hx hn => ?_, fun x hx hn => ⟨hcu x hx, ?_⟩, fun x hx => ?_⟩
  · refine NodedSurface.contMDiffAt_of_isHlocNear hκ ?_ (regular x hx hn)
    filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hx] with y hy using hcu y hy
  · obtain ⟨p, hp, hxp⟩ := hn
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxp
    rcases hB.floor_node x y hp with h1 | h1 | h1
    · exact ⟨_, hδ none, nodal x y ⟨hp, h1⟩⟩
    · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
    · exact absurd (Or.inr (Or.inr ⟨y, h1⟩)) hx
  · have h1 : ∀ᶠ y in 𝓝[≠] x, ContinuousAt B.a y := (eventually_notMem hP x).mono fun y hy => hca y hy
    obtain ⟨R, hR⟩ : ∃ R, B.orbit x = some R := by
      rcases ho : B.orbit x with _ | R
      · exact absurd hx ((hB.orbit_none x).1 ho)
      · exact ⟨R, rfl⟩
    rcases hx with hx | hx
    · exact ⟨1, _, R.1, B.a, Or.inl rfl, hδ _, R.2, h1, end_pos x hx R hR⟩
    · exact ⟨-1, _, R.1, B.a, Or.inr rfl, hδ _, R.2, h1, end_neg x hx R hR⟩

/-- **The areas of a glued building.** For a building `B` on a disjoint union of connected surfaces there is an open neighbourhood `W` of
its periodic orbits and of the values at its nodal points with the following property. Let `B` be glued with any discs and
admissible parameters, by a map `u'` which is `u` on the core, with discs and necks in `W`. Then the area of every component of the
glued surface is the sum of the areas of the components of `B` which are glued to it. So it is `≥ 0`, and it is `0` if and only if all
these areas are `0`; this is the case for a trivial cylinder. -/
theorem BuildingData.IsBuilding.exists_area_glue [T2Space Q] [CompactSpace Q] {B : BuildingData H (NodedSurface.sigma Y)}
    {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) :
    ∃ W : Set Q, IsOpen W ∧ (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ᶠ y in 𝓝[≠] z, B.u y ∈ W) ∧
      (∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∉ B.punct → B.u z ∈ W) ∧
      ∀ (𝒟 : MultiDisks Y) (a : MultiPar Y) (r : Fin B.top → ℝ) {k : ∀ c, AlmostComplexStructure E2 (Y c).S}
        (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (_ : ∀ c, PreservesOrientation (Y c) (k c)) (_ : B.Admissible a r)
        (_ : B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core a) (a' : (𝒟.glued a hk).S → ℝ) (u' : (𝒟.glued a hk).S → Q)
        (_ : IsEndMap H (𝒟.glued a hk) κ (B.glue 𝒟 a r hk a' u').punct (𝒟.glued a hk).nodalPts u')
        (_ : GlueMaps 𝒟 a hk W B.punct (B.glue 𝒟 a r hk a' u').punct B.u u') (ζ : (𝒟.glued a hk).S),
        (∃ s : Finset (NodedSurface.sigma Y).S,
          (∀ y ∈ s, ∀ p ∈ connectedComponent y, p ∈ 𝒟.dom a → 𝒟.proj a hk p ∈ connectedComponent ζ) ∧
          (∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ → ∃! y, y ∈ s ∧ p ∈ connectedComponent y) ∧
          (B.glue 𝒟 a r hk a' u').area ζ = ∑ y ∈ s, B.area y) ∧
        0 ≤ (B.glue 𝒟 a r hk a' u').area ζ ∧
        ((B.glue 𝒟 a r hk a' u').area ζ = 0 ↔ ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ → B.area p = 0) ∧
        ((B.glue 𝒟 a r hk a' u').IsTrivialCyl ζ → ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ → B.area p = 0) := by
  classical
  rcases isEmpty_or_nonempty (NodedSurface.sigma Y).S with hS | hS
  · exact ⟨univ, isOpen_univ, fun z => hS.elim z, fun z => hS.elim z, fun 𝒟 a r k hk _ _ _ a' u' _ _ ζ =>
      hS.elim (MultiDisks.exists_rep hk ζ).choose⟩
  have hQ : Nonempty Q := hS.map B.u
  have hu := hB.isEndMap hκ hδ
  have hPf : Finite B.punct := hu.finite_P
  choose γ b1 b2 using fun x hx => hu.exists_loop hκ (x := x) hx
  set Γ : Set (EmbeddedLoop E Q) := range fun x : B.punct => γ x x.2
  set F : Set Q := B.u '' (NodedSurface.sigma Y).nodalPts
  have hsub : ∀ x hx, range (γ x hx).1 ⊆ loopSet Γ F := fun x hx =>
    (subset_biUnion_of_mem (u := fun γ : EmbeddedLoop E Q => range γ.1) (show γ x hx ∈ Γ from ⟨⟨x, hx⟩, rfl⟩)).trans subset_union_left
  have hue : EndsIn (loopSet Γ F) B.punct (NodedSurface.sigma Y).nodalPts B.u :=
    ⟨fun x hx U hU hKU => b2 x hx U hU ((hsub x hx).trans hKU), fun x hx _ => Or.inr ⟨x, hx, rfl⟩⟩
  obtain ⟨W, hW, hKW, key⟩ := SFT.exists_area_glue (H := H) (Γ := Γ) (finite_range _) (by rintro _ ⟨x, rfl⟩; exact b1 _ _)
    ((NodedSurface.sigma Y).finite_nodalPts.image B.u)
  refine ⟨W, hW, fun z hz => ?_, fun z hz hzP => hKW (hue.2 z hz hzP), ?_⟩
  · by_cases hzP : z ∈ B.punct
    · exact hue.1 z hzP W hW hKW
    · exact nhdsWithin_le_nhds ((hu.continuousAt hzP).preimage_mem_nhds (hW.mem_nhds (hKW (hue.2 z (hz.resolve_left hzP) hzP))))
  intro 𝒟 a r k hk ho ha hfree a' u' hv hg ζ
  have hPg := hB.isShape.glue_punct (a' := a') (u' := u') hk ha hfree
  have hPc := hB.isShape.punct_subset_core (𝒟 := 𝒟) (a := a) hfree
  -- near the image of a point of the core the maps agree
  have hnear : ∀ p ∈ 𝒟.core a, ∀ᶠ q in 𝓝[≠] p, u' (𝒟.proj a hk q) = B.u q := fun p hp => by
    filter_upwards [nhdsWithin_le_nhds ((MultiDisks.isOpen_core (𝒟 := 𝒟) (a := a)).mem_nhds hp), eventually_notMem hu.finite_P p]
      with q h1 h2 using hg.core q h1 h2
  have hve : EndsIn (loopSet Γ F) (B.glue 𝒟 a r hk a' u').punct (𝒟.glued a hk).nodalPts u' := by
    constructor
    · intro ζ hζ U hU hKU
      rw [hPg] at hζ
      obtain ⟨p, hp, rfl⟩ := hζ
      have hpc := hPc hp
      rw [eventually_nhdsWithin_iff, MultiDisks.eventually_nhds_proj hk hp.2]
      filter_upwards [eventually_nhdsWithin_iff.1 (hue.1 p hp.1 U hU hKU), eventually_nhdsWithin_iff.1 (hnear p hpc)] with q h1 h2 h3
      have hqp : q ≠ p := fun h => h3 (congrArg (𝒟.proj a hk) h)
      rw [h2 hqp]; exact h1 hqp
    · intro ζ hζ hζP
      obtain ⟨z, hz, h0, rfl⟩ := (MultiDisks.mem_nodalPts_glued hk).1 hζ
      have hzc := MultiDisks.mem_core_of_at (𝒟 := 𝒟) hz h0
      have hzP : z ∉ B.punct := fun h => hζP (hPg ▸ ⟨z, ⟨h, MultiDisks.core_subset_dom hzc⟩, rfl⟩)
      rw [hg.core z hzc hzP]; exact hue.2 z hz hzP
  obtain ⟨s, s1, s2, s3⟩ := (key 𝒟 a hk ho hκ hu hv hue hve hg).2 ζ
  have harea : ∀ {y p : (NodedSurface.sigma Y).S}, p ∈ connectedComponent y → B.area p = B.area y := fun {y p} h => by
    rw [BuildingData.area, BuildingData.area, connectedComponent_eq h]
  have h0 : 0 ≤ (B.glue 𝒟 a r hk a' u').area ζ :=
    (Finset.sum_nonneg fun y _ => hB.area_nonneg y).trans_eq (show ∑ y ∈ s, B.area y = _ from s3.symm)
  have hiff : (B.glue 𝒟 a r hk a' u').area ζ = 0 ↔ ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ → B.area p = 0 := by
    have h1 : (B.glue 𝒟 a r hk a' u').area ζ = ∑ y ∈ s, B.area y := s3
    rw [h1, Finset.sum_eq_zero_iff_of_nonneg fun y _ => hB.area_nonneg y]
    constructor
    · intro h p hp hpζ
      obtain ⟨y, ⟨hy, hpy⟩, -⟩ := s2 p hp hpζ
      rw [harea hpy, h y hy]
    · intro h y hy
      obtain ⟨p, hp, hpy⟩ := BuildingData.exists_mem_dom (𝒟 := 𝒟) (a := a) (connectedComponent_isLocallyConstant y) y
      have hpy' : p ∈ connectedComponent y := hpy.mpr mem_connectedComponent
      rw [← harea hpy', h p hp (s1 y hy p hpy' hp)]
  exact ⟨⟨s, s1, s2, s3⟩, h0, hiff, fun ht => hiff.1 (BuildingData.area_eq_zero_of_isTrivialCyl hκ hv ht)⟩

/-- **Discs as in `IsBuilding.exists_area_glue` exist**: for an open set `W` as there, the closed discs at the nodal points are
mapped to `W`, and the free punctures and marked points lie in the core for all gluing parameters. -/
theorem BuildingData.IsBuilding.exists_disks_mapsTo {B : BuildingData H (NodedSurface.sigma Y)} {δ : OrbitsStar H → ℝ}
    (hB : B.IsBuilding κ δ) {W : Set Q}
    (h1 : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ᶠ y in 𝓝[≠] z, B.u y ∈ W)
    (h2 : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∉ B.punct → B.u z ∈ W) :
    ∃ 𝒟 : MultiDisks Y, ∀ a : MultiPar Y, B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core a ∧ ∀ p ∉ 𝒟.core a, p ∉ B.punct → B.u p ∈ W := by
  have hn : Disjoint (B.neg ∪ B.mark ∪ B.pos) (NodedSurface.sigma Y).nodalPts := hB.free_nodal
  have hN : ∀ z, {y : (NodedSurface.sigma Y).S | z ∈ (NodedSurface.sigma Y).nodalPts → y ∉ B.punct → B.u y ∈ W} ∈ 𝓝 z := fun z => by
    by_cases hz : z ∈ (NodedSurface.sigma Y).nodalPts
    · filter_upwards [eventually_nhdsWithin_iff.1 (h1 z (Or.inr hz))] with y hy _ hyP
      by_cases hyz : y = z
      · subst hyz; exact h2 y hz hyP
      · exact hy hyz
    · exact Filter.univ_mem' fun y h => absurd h hz
  obtain ⟨𝒟, -, -, -, h3, -, -, -, h4⟩ := exists_disks Y (F := ∅) (M := B.neg ∪ B.mark ∪ B.pos) finite_empty
    ((hB.finite_neg.union hB.finite_mark).union hB.finite_pos) (empty_disjoint _) hn (empty_disjoint _) hN
  refine ⟨𝒟, fun a => ⟨MultiDisks.subset_core_of_disjoint fun c x => (h4 c x).symm, fun p hp hpP => ?_⟩⟩
  obtain ⟨c, p⟩ := p
  obtain ⟨x, -, hx⟩ : ∃ x, (a c).at' x ≠ 0 ∧ p ∈ (𝒟 c).cdisk x 1 := by
    by_contra h
    exact hp fun x hx hpx => h ⟨x, hx, hpx⟩
  exact h3 c x ⟨p, hx, rfl⟩ (nodal_piece.2 x.2) hpP

end SFT
