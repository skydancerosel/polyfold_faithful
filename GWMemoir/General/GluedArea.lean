import GWMemoir.General.GluedMap
import GWMemoir.General.GluedClass

/-!
# The area of the glued map on the domain components

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4, 1.5 and 3.9: the
glued maps of the good uniformizing family are stable maps.  The integrals `∫_C u*ω ≥ 0` over the
domain components `C` of the glued surface are sums of such integrals over components of `S`.

* `areaOn X om u W`: the integral of `u*ω` over an open and closed set `W`; `areaOn_component`: it is
  `X.area` on a component; **`areaOn_nonneg`**, **`areaOn_pos`**: it is a sum of areas of components.
* **`areaOn_eq_of_homotopy`**: it is constant along a homotopy through admissible maps.
* `PreservesOrientation X k`: the almost complex structure `k` induces the orientation of `X`.
* `flatten`: the homotopy of `f` to a map which is constant near the nodal points.
* `exists_lift`: the open and closed subsets of `S_a` come from open and closed subsets of `S`.
* **`areaOn_gluedMap`**: for corresponding open and closed sets `C ⊆ S_a` and `W ⊆ S`,
  `∫_C (⊕_a f)*ω = ∫_W f*ω`.
* **`area_gluedMap_nonneg`**, **`area_gluedMap_pos`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {om : SymplecticForm E Q}

/-! ## 1. The integral over an open and closed set -/

/-- The integral of `u*ω` over an open and closed subset `W` of `S`. -/
def areaOn (X : NodalSurface m) (om : SymplecticForm E Q) (u : X.S → Q) (W : Set X.S) : ℝ :=
  X.surfaceIntegral (W.indicator (p1naPull X om u))

lemma areaOn_component (u : X.S → Q) (x : X.S) :
    areaOn X om u (connectedComponent x) = X.area om u x := rfl

instance (X : NodalSurface m) : LocallyConnectedSpace X.S :=
  ChartedSpace.locallyConnectedSpace E2 X.S

lemma isClopen_component (x : X.S) : IsClopen (connectedComponent x) :=
  ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩

/-- The indicator function of an open and closed set is smooth. -/
lemma contMDiff_indicator {W : Set X.S} (hW : IsClopen W) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (W.indicator fun _ => (1 : ℝ)) := fun y => by
  by_cases hy : y ∈ W
  · refine contMDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hW.isOpen.mem_nhds hy] with z hz
    rw [indicator_of_mem hz]
  · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hW.isClosed.isOpen_compl.mem_nhds hy] with z hz
    rw [indicator_of_notMem hz]

lemma indicator_eq_smul {W : Set X.S} (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) :
    W.indicator σ = fun y => W.indicator (fun _ => (1 : ℝ)) y • σ y := by
  funext y
  by_cases hy : y ∈ W
  · rw [indicator_of_mem hy, indicator_of_mem hy, one_smul]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_smul]

lemma SurfIntegrable.indicator {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (hσ : SurfIntegrable X σ)
    {W : Set X.S} (hW : IsClopen W) : SurfIntegrable X (W.indicator σ) := by
  rw [indicator_eq_smul]; exact hσ.smul_fun (contMDiff_indicator hW)

lemma PunctAdm.surfIntegrable_pull {P : Finset X.S} {u : X.S → Q} (hu : PunctAdm E X P u) :
    SurfIntegrable X (p1naPull X om u) := hu.surfIntegrable om.toClosed

/-- **The integral over `W` is the sum of the areas of the components in `W`.** -/
theorem areaOn_eq_sum {P : Finset X.S} {u : X.S → Q} (hu : PunctAdm E X P u) {W : Set X.S}
    (hW : IsClopen W) : ∃ s : Finset X.S, (∀ y ∈ s, y ∈ W) ∧
      (∀ y ∈ W, ∃ z ∈ s, connectedComponent z = connectedComponent y) ∧
      areaOn X om u W = ∑ y ∈ s, X.area om u y := by
  classical
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have hout : ∀ C : ConnectedComponents X.S, ConnectedComponents.mk (C.out : X.S) = C :=
    fun C => Quotient.out_eq C
  have hcomp : ∀ (C : ConnectedComponents X.S) (y),
      y ∈ connectedComponent (C.out : X.S) ↔ ConnectedComponents.mk y = C := fun C y => by
    rw [← ConnectedComponents.coe_eq_coe']
    constructor
    · intro h; rw [h]; exact hout C
    · intro h; rw [h]; exact (hout C).symm
  have hsub : ∀ {y z}, connectedComponent y = connectedComponent z → y ∈ W → z ∈ W :=
    fun {y z} h hy => hW.connectedComponent_subset hy (h ▸ mem_connectedComponent)
  set t : Finset (ConnectedComponents X.S) := Finset.univ.filter fun C => (C.out : X.S) ∈ W with ht
  have hinj : InjOn (fun C : ConnectedComponents X.S => (C.out : X.S)) t := fun C _ C' _ h => by
    rw [← hout C, ← hout C']; exact congrArg _ h
  refine ⟨t.image fun C => C.out, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 hC).2
  · have h1 : connectedComponent ((ConnectedComponents.mk y).out : X.S) = connectedComponent y :=
      ConnectedComponents.coe_eq_coe.1 (hout _)
    exact ⟨_, Finset.mem_image.2 ⟨ConnectedComponents.mk y,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub h1.symm hy⟩, rfl⟩, h1⟩
  · rw [Finset.sum_image hinj]
    have h0 := surfaceIntegral_finsetSum (X := X) t
      (F := fun C : ConnectedComponents X.S =>
        (connectedComponent (C.out : X.S)).indicator (p1naPull X om u))
      fun C _ => hu.surfIntegrable_pull.indicator
        ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    refine Eq.trans ?_ h0
    rw [areaOn]
    congr 1
    funext y
    by_cases hy : y ∈ W
    · have h1 : connectedComponent ((ConnectedComponents.mk y).out : X.S) = connectedComponent y :=
        ConnectedComponents.coe_eq_coe.1 (hout _)
      rw [indicator_of_mem hy, Finset.sum_eq_single (ConnectedComponents.mk y),
        indicator_of_mem ((hcomp _ y).2 rfl)]
      · intro C _ hC
        exact indicator_of_notMem (fun h => hC ((hcomp C y).1 h).symm) _
      · intro h
        have h2 : ConnectedComponents.mk y ∈ t :=
          (Finset.mem_filter (p := fun C : ConnectedComponents X.S => (C.out : X.S) ∈ W)).2
            ⟨Finset.mem_univ _, hsub h1.symm hy⟩
        exact absurd h2 h
    · rw [indicator_of_notMem hy]
      refine (Finset.sum_eq_zero fun C hC => indicator_of_notMem (fun h => hy ?_) _).symm
      exact hW.connectedComponent_subset (Finset.mem_filter.1 hC).2 h

theorem areaOn_nonneg {P : Finset X.S} {u : X.S → Q} (hu : PunctAdm E X P u) {W : Set X.S}
    (hW : IsClopen W) (h : ∀ x, 0 ≤ X.area om u x) : 0 ≤ areaOn X om u W := by
  obtain ⟨s, -, -, h3⟩ := areaOn_eq_sum (om := om) hu hW
  rw [h3]; exact Finset.sum_nonneg fun y _ => h y

lemma area_congr_component (u : X.S → Q) {x y : X.S}
    (h : connectedComponent x = connectedComponent y) : X.area om u x = X.area om u y := by
  rw [← areaOn_component, ← areaOn_component, h]

theorem areaOn_pos {P : Finset X.S} {u : X.S → Q} (hu : PunctAdm E X P u) {W : Set X.S}
    (hW : IsClopen W) (h : ∀ x, 0 ≤ X.area om u x) {x : X.S} (hx : x ∈ W)
    (h0 : 0 < X.area om u x) : 0 < areaOn X om u W := by
  obtain ⟨s, -, h2, h3⟩ := areaOn_eq_sum (om := om) hu hW
  obtain ⟨z, hz, hzx⟩ := h2 x hx
  rw [h3]
  exact Finset.sum_pos' (fun y _ => h y) ⟨z, hz, by rwa [area_congr_component u hzx]⟩

/-- The pull-back vanishes where the map is locally constant. -/
lemma p1naPull_of_const {u : X.S → Q} {y : X.S} {q : Q} (h : u =ᶠ[𝓝 y] fun _ => q) :
    p1naPull X om u y = 0 := by
  rw [p1naPull_congr X om h]
  have h1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun _ : X.S => q) y : E2 →L[ℝ] E) = 0 := mfderiv_const
  ext a b
  change om.form q ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun _ : X.S => q) y : E2 →L[ℝ] E) a)
    ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun _ : X.S => q) y : E2 →L[ℝ] E) b) = 0
  rw [h1]
  change om.form q (0 : E) (0 : E) = 0
  rw [map_zero]

/-- The pull-back under a biholomorphic map `F` of the pull-back `g*ω` is `(g ∘ F)*ω`. -/
lemma p1naPull_partialBihol {Y : NodalSurface m} (F : PartialBihol X Y) {g : Y.S → Q} {u : X.S → Q}
    {x : X.S} (hx : x ∈ F.e.source) (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) g (F.e x))
    (h : (fun p => g (F.e p)) =ᶠ[𝓝 x] u) :
    p1naPull X om u x = F.pull (p1naPull Y om g) x := by
  have h1 := mfderiv_comp x hg (F.mdiff hx)
  have h2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u x : E2 →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) g (F.e x) : E2 →L[ℝ] E).comp (F.D x) := by
    rw [← h.mfderiv_eq]; exact h1
  ext a b
  change om.form (u x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u x : E2 →L[ℝ] E) a)
    ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u x : E2 →L[ℝ] E) b) = _
  rw [h2, ← h.self_of_nhds]; rfl

/-- **The integral over an open and closed set is constant along a homotopy** through admissible
maps. -/
theorem areaOn_eq_of_homotopy {P : Finset X.S} {H : unitInterval → X.S → Q}
    (hH : Continuous fun p : unitInterval × X.S => H p.1 p.2) (hP : ∀ t, PunctAdm E X P (H t))
    {W : Set X.S} (hW : IsClopen W) (s t : unitInterval) :
    areaOn X om (H s) W = areaOn X om (H t) W := by
  classical
  -- the homotopy on `W`, constant on the complement
  rcases isEmpty_or_nonempty X.S with he | ⟨⟨x₀⟩⟩
  · congr 1; funext y; exact he.elim y
  set c₀ : Q := H 0 x₀ with hc₀
  set H' : unitInterval → X.S → Q := fun t y => if y ∈ W then H t y else c₀ with hH'
  have h1 : ∀ t, ∀ y ∈ W, H' t =ᶠ[𝓝 y] H t := fun t y hy => by
    filter_upwards [hW.isOpen.mem_nhds hy] with z hz using if_pos hz
  have h2 : ∀ t, ∀ y ∉ W, H' t =ᶠ[𝓝 y] fun _ => c₀ := fun t y hy => by
    filter_upwards [hW.isClosed.isOpen_compl.mem_nhds hy] with z hz using if_neg hz
  have hc : PunctAdm E X P fun _ => c₀ := punctAdm_of_contMDiff contMDiff_const P
  have hP' : ∀ t, PunctAdm E X P (H' t) := fun t => PunctAdm.of_locally fun y => by
    by_cases hy : y ∈ W
    · exact ⟨_, hP t, h1 t y hy⟩
    · exact ⟨_, hc, h2 t y hy⟩
  have hH'c : Continuous fun p : unitInterval × X.S => H' p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
    by_cases hy : y ∈ W
    · refine hH.continuousAt.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hW.isOpen.mem_nhds hy)] with p hp
      exact (if_pos hp).symm
    · refine (continuousAt_const (y := c₀)).congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        (hW.isClosed.isOpen_compl.mem_nhds hy)] with p hp
      exact (if_neg hp).symm
  have key : ∀ t, areaOn X om (H t) W = X.surfaceIntegral (p1naPull X om (H' t)) := fun t => by
    rw [areaOn]
    congr 1
    funext y
    by_cases hy : y ∈ W
    · rw [indicator_of_mem hy]; exact (p1naPull_congr X om (h1 t y hy)).symm
    · rw [indicator_of_notMem hy, p1naPull_of_const (h2 t y hy)]
  rw [key, key, ← (hP' s).homologyClass_toClosed, ← (hP' t).homologyClass_toClosed,
    homologyClass_eq_of_homotopy hH'c hP' s t]

/-! ## 2. The almost complex structure enters through the orientation -/

/-- `k` induces the orientation of `X`: in the charts of the atlas the signs of `j` and `k` agree. -/
def PreservesOrientation (X : NodalSurface m) (k : AlmostComplexStructure E2 X.S) : Prop :=
  ∀ i, ∀ y ∈ (extChartAt 𝓘(ℝ, E2) i).target, (withJ X k).areaSgn i y = X.areaSgn i y

lemma areaOn_withJ {k : AlmostComplexStructure E2 X.S} (hk : PreservesOrientation X k)
    (u : X.S → Q) (W : Set X.S) : areaOn (withJ X k) om u W = areaOn X om u W :=
  surfaceIntegral_congr_orientation _ k hk

/-- A map of class `(k, δ)` is admissible. -/
theorem MapClass.punctAdm {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    {u : X.S → Q} (hu : MapClass (E := E) k δ u) : PunctAdm E X (nodalFinset X) u :=
  let ⟨h1, h2, h3⟩ := (mapClass_iff hk hδ.le).1 hu
  punctAdm_of_regular hk hδ hδ' h1 h2 h3

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X}
  {ψ : nodalPts X → OpenPartialHomeomorph Q E} {f : X.S → Q} {β : ℝ → ℝ}
  {x y : nodalPts X} {p q : X.S} {k : ℕ} {δ : ℝ}

/-! ## 3. Flattening a map near the nodal points -/

/-- Cut-offs on the discs: `θ_x = 1` near `{|z_x| ≤ r}`, with support in `{|z_x| < 1}`. -/
structure IsDiskCutoff (𝒟 : SmallDiskStructure X) (θ : nodalPts X → X.S → ℝ) (r : ℝ) : Prop where
  smooth : ∀ x, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (θ x)
  one : ∀ x, ∀ p ∈ 𝒟.cdisk x r, ∀ᶠ p' in 𝓝 p, θ x p' = 1
  supp : ∀ x, tsupport (θ x) ⊆ 𝒟.disk x 1

lemma exists_isDiskCutoff (𝒟 : SmallDiskStructure X) {r : ℝ} (hr : r < 1) :
    ∃ θ, 𝒟.IsDiskCutoff θ r := by
  choose θ h1 h2 h3 _ using fun x => p1na_exists_cutoff X (isClosed_cdisk (𝒟 := 𝒟) x hr.le)
    (isOpen_disk x 1) (cdisk_subset_disk hr)
  exact ⟨θ, h1, h2, h3⟩

open Classical in
/-- **The homotopy of `f` to a map which is constant near the nodal points**, in the charts `ψ_x`:
`(1 - tθ_x) f + tθ_x f(x)` on `D_x`. -/
def flatten (𝒟 : SmallDiskStructure X) (ψ : nodalPts X → OpenPartialHomeomorph Q E)
    (θ : nodalPts X → X.S → ℝ) (f : X.S → Q) (t : ℝ) (p : X.S) : Q :=
  if h : ∃ x, p ∈ 𝒟.disk x 1 then (ψ h.choose).symm (ψ h.choose (f p) +
    (t * θ h.choose p) • (ψ h.choose (f h.choose.1) - ψ h.choose (f p))) else f p

variable {θ : nodalPts X → X.S → ℝ} {r t : ℝ}

lemma flatten_of_mem (hp : p ∈ 𝒟.disk x 1) : 𝒟.flatten ψ θ f t p =
    (ψ x).symm (ψ x (f p) + (t * θ x p) • (ψ x (f x.1) - ψ x (f p))) := by
  have h : ∃ x, p ∈ 𝒟.disk x 1 := ⟨x, hp⟩
  have hx : h.choose = x := eq_of_mem (disk_subset_cdisk _ _ h.choose_spec)
    (disk_subset_cdisk _ _ hp)
  rw [flatten, dif_pos h, hx]

lemma flatten_eq_self (hψ : 𝒟.GlueCharts ψ f) (h : ∀ x, p ∈ 𝒟.disk x 1 → t * θ x p = 0) :
    𝒟.flatten ψ θ f t p = f p := by
  by_cases hp : ∃ x, p ∈ 𝒟.disk x 1
  · obtain ⟨x, hx⟩ := hp
    rw [flatten_of_mem hx, h x hx, zero_smul, add_zero]
    exact (ψ x).left_inv (hψ.maps x p (disk_subset_cdisk _ _ hx))
  · exact dif_neg hp

lemma flatten_zero (hψ : 𝒟.GlueCharts ψ f) : 𝒟.flatten ψ θ f 0 = f :=
  funext fun _ => flatten_eq_self hψ fun _ _ => zero_mul _

/-- Off the open discs the map does not change, in a neighbourhood. -/
lemma eventually_cutoff_zero (hθ : 𝒟.IsDiskCutoff θ r) (hp : ∀ x, p ∉ 𝒟.disk x 1) :
    ∀ᶠ p' in 𝓝 p, ∀ x, θ x p' = 0 := eventually_all.2 fun x => by
  filter_upwards [(isClosed_tsupport (θ x)).isOpen_compl.mem_nhds fun h => hp x (hθ.supp x h)]
    with p' hp' using image_eq_zero_of_notMem_tsupport hp'

/-- At the end of the homotopy the map is constant near `{|z_x| ≤ r}`. -/
lemma flatten_one (hψ : 𝒟.GlueCharts ψ f) (hθ : 𝒟.IsDiskCutoff θ r) (hr : r < 1)
    (hp : p ∈ 𝒟.cdisk x r) : 𝒟.flatten ψ θ f 1 =ᶠ[𝓝 p] fun _ => f x.1 := by
  filter_upwards [hθ.one x p hp, (isOpen_disk x 1).mem_nhds (cdisk_subset_disk hr hp)]
    with p' h1 h2
  rw [flatten_of_mem h2, h1, mul_one, one_smul, add_sub_cancel]
  exact (ψ x).left_inv (hψ.maps x _ (self_mem_cdisk x zero_le_one))

lemma flatten_mem_source (hψ : 𝒟.GlueCharts ψ f) (hθ : 𝒟.IsDiskCutoff θ r)
    (hp : p ∈ 𝒟.cdisk x 1) : 𝒟.flatten ψ θ f t p ∈ (ψ x).source := by
  by_cases h : p ∈ 𝒟.disk x 1
  · rw [flatten_of_mem h]; exact (ψ x).map_target (by rw [hψ.onto]; trivial)
  · rw [flatten_eq_self hψ fun y hy => ?_]
    · exact hψ.maps x p hp
    · obtain rfl := eq_of_mem hp (disk_subset_cdisk _ _ hy)
      exact absurd hy h

lemma glueCharts_flatten (hψ : 𝒟.GlueCharts ψ f) (hθ : 𝒟.IsDiskCutoff θ r) (t : ℝ) :
    𝒟.GlueCharts ψ (𝒟.flatten ψ θ f t) :=
  ⟨hψ.atlas, hψ.onto, hψ.partner, fun _ _ hp => flatten_mem_source hψ hθ hp⟩

lemma continuous_flatten (hψ : 𝒟.GlueCharts ψ f) (hθ : 𝒟.IsDiskCutoff θ r) (hf : Continuous f) :
    Continuous fun q : ℝ × X.S => 𝒟.flatten ψ θ f q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, p⟩ => ?_
  by_cases h : ∃ x, p ∈ 𝒟.disk x 1
  · obtain ⟨x, hx⟩ := h
    have h1 : ContinuousAt (fun q : ℝ × X.S => ψ x (f q.2)) (t, p) :=
      ContinuousAt.comp (g := ψ x) (f := fun q : ℝ × X.S => f q.2)
        ((ψ x).continuousAt (hψ.maps x p (disk_subset_cdisk _ _ hx)))
        (hf.comp continuous_snd).continuousAt
    have h2 : ContinuousAt (fun q : ℝ × X.S => q.1 * θ x q.2) (t, p) :=
      (continuous_fst.mul ((hθ.smooth x).continuous.comp continuous_snd)).continuousAt
    refine (ContinuousAt.comp (g := (ψ x).symm) ((ψ x).continuousAt_symm ?_)
      (h1.add (h2.smul ((continuousAt_const (y := ψ x (f x.1))).sub h1)))).congr ?_
    · rw [hψ.onto]; trivial
    · filter_upwards [continuousAt_snd.preimage_mem_nhds ((isOpen_disk x 1).mem_nhds hx)]
        with q hq using (flatten_of_mem hq).symm
  · refine (hf.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [continuousAt_snd.eventually
      (eventually_cutoff_zero hθ (p := p) fun x hx => h ⟨x, hx⟩)] with q hq
    exact (flatten_eq_self hψ fun x _ => by rw [hq x, mul_zero]).symm

/-- The maps of the homotopy are of class `(k, δ)`. -/
theorem mapClass_flatten (hψ : 𝒟.GlueCharts ψ f) (hθ : 𝒟.IsDiskCutoff θ r) (hk : 3 ≤ k)
    (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) (hf : MapClass (E := E) k δ f) (t : ℝ) :
    MapClass (E := E) k δ (𝒟.flatten ψ θ f t) := by
  refine ⟨(continuous_flatten hψ hθ hf.continuous).comp (continuous_const.prodMk continuous_id),
    fun p => ?_⟩
  by_cases h : ∃ x, p ∈ 𝒟.disk x 1
  · obtain ⟨x, hx⟩ := h
    have hx' := disk_subset_cdisk _ _ hx
    refine ⟨ψ x, hψ.atlas x, flatten_mem_source hψ hθ hx', ?_⟩
    have h1 := hf.read hk (hψ.atlas x) (hψ.maps x p hx')
    have h2 : PtClass k δ (fun p => t * θ x p) p := PtClass.of_smooth hk hδ hδ'
      (Eventually.of_forall fun z => contMDiffAt_const.mul ((hθ.smooth x) z))
    refine (h1.add (h2.smul hk ((PtClass.const hδ (ψ x (f x.1))).add
      (h1.clm (-ContinuousLinearMap.id ℝ E))))).congr ?_
    filter_upwards [(isOpen_disk x 1).mem_nhds hx] with p' hp'
    rw [flatten_of_mem hp', (ψ x).right_inv (by rw [hψ.onto]; trivial)]
    simp [sub_eq_add_neg]
  · have he : f =ᶠ[𝓝 p] 𝒟.flatten ψ θ f t := by
      filter_upwards [eventually_cutoff_zero hθ (p := p) fun x hx => h ⟨x, hx⟩] with q hq
      exact (flatten_eq_self hψ fun x _ => by rw [hq x, mul_zero]).symm
    obtain ⟨ψ', h1, h2, h3⟩ := hf.cls p
    refine ⟨ψ', h1, by rwa [← he.self_of_nhds], h3.congr ?_⟩
    filter_upwards [he] with q hq
    rw [hq]

/-! ## 4. Open and closed subsets of the glued surface -/

/-- **The open and closed subsets of `S_a`** are the images of open and closed subsets of `S`: there
is an open and closed `W ⊆ S` with `W ∩ S° = proj⁻¹(C) ∩ S°`. -/
theorem exists_lift {C : Set (𝒟.Glued c)} (hC : IsClopen C) :
    ∃ W : Set X.S, IsClopen W ∧ ∀ p ∈ 𝒟.dom c, p ∈ W ↔ 𝒟.proj c p ∈ C := by
  classical
  choose b b' hb using fun x : {x : nodalPts X // c.at' x ≠ 0} => exists_relAt (𝒟 := 𝒟) x.2
  let L : Set (𝒟.Glued c) → Set X.S := fun C => {p |
    (∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1 ∧ 𝒟.proj c (b x) ∈ C) ∨
      ((∀ x : {x : nodalPts X // c.at' x ≠ 0}, p ∉ 𝒟.disk x.1 1) ∧ 𝒟.proj c p ∈ C)}
  have hdisk : ∀ {C}, IsClopen C → ∀ (x : {x : nodalPts X // c.at' x ≠ 0}), ∀ p ∈ 𝒟.dom c,
      p ∈ 𝒟.disk x.1 1 → (𝒟.proj c (b x) ∈ C → 𝒟.proj c p ∈ C) := by
    intro C hC x p hp hx h
    have h1 : IsPreconnected (𝒟.proj c '' (𝒟.dom c ∩ 𝒟.disk x.1 1)) :=
      (isPreconnected_dom_inter x.2).image _
        ((GluingRel.continuousOn_proj (G := 𝒟.plumb c)).mono inter_subset_left)
    exact h1.subset_isClopen hC ⟨_, ⟨_, ⟨(hb x).mem_dom, (hb x).2.1⟩, rfl⟩, h⟩
      ⟨p, ⟨hp, hx⟩, rfl⟩
  have hL : ∀ {C}, IsClopen C → ∀ p ∈ 𝒟.dom c, p ∈ L C ↔ 𝒟.proj c p ∈ C := by
    intro C hC p hp
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨-, h⟩)
      · exact hdisk hC x p hp hx h
      · exact h
    · intro h
      by_cases hx : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1
      · obtain ⟨x, hx⟩ := hx
        exact Or.inl ⟨x, hx, by_contra fun h' => hdisk hC.compl x p hp hx h' h⟩
      · exact Or.inr ⟨fun x h' => hx ⟨x, h'⟩, h⟩
  have hLo : ∀ {C}, IsClopen C → IsOpen (L C) := by
    intro C hC
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    by_cases hx : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1
    · obtain ⟨x, hx⟩ := hx
      rcases hp with ⟨y, hy, h⟩ | ⟨h, -⟩
      · filter_upwards [(isOpen_disk y.1 1).mem_nhds hy] with q hq using Or.inl ⟨y, hq, h⟩
      · exact absurd hx (h x)
    · have hpd : p ∈ 𝒟.dom c := fun x h0 h =>
        hx ⟨⟨x, h0⟩, cdisk_subset_disk (c.norm_lt x) h⟩
      filter_upwards [isOpen_dom.mem_nhds hpd,
        (GluingRel.continuousAt_proj (G := 𝒟.plumb c) hpd).preimage_mem_nhds
          (hC.isOpen.mem_nhds ((hL hC p hpd).1 hp))] with q h1 h2 using (hL hC q h1).2 h2
  have hLc : (L C)ᶜ = L Cᶜ := by
    ext p
    by_cases hx : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1
    · obtain ⟨x, hx⟩ := hx
      have hu : ∀ y : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk y.1 1 → y = x := fun y hy =>
        Subtype.ext (eq_of_mem (disk_subset_cdisk _ _ hy) (disk_subset_cdisk _ _ hx))
      constructor
      · intro h
        exact Or.inl ⟨x, hx, fun h' => h (Or.inl ⟨x, hx, h'⟩)⟩
      · rintro (⟨y, hy, h⟩ | ⟨h, -⟩)
        · rintro (⟨y', hy', h'⟩ | ⟨h', -⟩)
          · rw [hu y hy] at h; rw [hu y' hy'] at h'; exact h h'
          · exact h' x hx
        · exact absurd hx (h x)
    · have hx' : ∀ x : {x : nodalPts X // c.at' x ≠ 0}, p ∉ 𝒟.disk x.1 1 := fun x h => hx ⟨x, h⟩
      have hpd : p ∈ 𝒟.dom c := fun x h0 h =>
        hx' ⟨x, h0⟩ (cdisk_subset_disk (c.norm_lt x) h)
      rw [mem_compl_iff, hL hC p hpd, hL hC.compl p hpd]; rfl
  exact ⟨L C, ⟨isOpen_compl_iff.1 (hLc ▸ hLo hC.compl), hLo hC⟩, hL hC⟩

/-! ## 5. The integral of the glued map -/

/-- Radii for the comparison: `r < r' < 1` with `|c_x| ≤ r²` and with weight `1` for `|z| ≥ r'`. -/
lemma exists_radii (hc : LongNecks c) : ∃ r r' : ℝ, 0 < r ∧ r < r' ∧ r' < 1 ∧
    (∀ x, ‖c.at' x‖ ≤ r ^ 2) ∧
      ∀ x, c.at' x ≠ 0 → ∀ z : ℂ, r' ≤ ‖z‖ → radius z ≤ radius (c.at' x) / 2 - 1 := by
  have hpi := Real.pi_pos
  set e₀ := Real.exp (-2 * Real.pi * 2) with he₀
  have h1 : ∀ x, ‖c.at' x‖ < e₀ := fun x => by
    by_cases h : c.at' x = 0
    · rw [h, norm_zero]; exact Real.exp_pos _
    · exact (lt_radius_iff h).1 (hc x h)
  obtain ⟨M, hM1, hM0, hM⟩ : ∃ M < e₀, 0 < M ∧ ∀ x, ‖c.at' x‖ < M := by
    have h2 : ∀ᶠ M in 𝓝[<] e₀, 0 < M ∧ ∀ x, ‖c.at' x‖ < M :=
      ((lt_mem_nhds (Real.exp_pos _)).filter_mono nhdsWithin_le_nhds).and
        (eventually_all.2 fun x => (lt_mem_nhds (h1 x)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨M, h3, h4⟩ := (h2.and eventually_mem_nhdsWithin).exists
    exact ⟨M, h4, h3.1, h3.2⟩
  have hr : 0 < √M := Real.sqrt_pos.2 hM0
  have he1 : 1 < Real.exp (2 * Real.pi) := Real.one_lt_exp_iff.2 (by positivity)
  have hr2 : √M ^ 2 = M := Real.sq_sqrt hM0.le
  refine ⟨√M, √M * Real.exp (2 * Real.pi), hr, lt_mul_of_one_lt_right hr he1, ?_,
    fun x => by rw [hr2]; exact (hM x).le, fun x h0 z hz => ?_⟩
  · have h3 : √M < Real.exp (-(2 * Real.pi)) := by
      refine Real.sqrt_lt' (Real.exp_pos _) |>.2 (hM1.trans_eq ?_)
      rw [he₀, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc √M * Real.exp (2 * Real.pi) < Real.exp (-(2 * Real.pi)) * Real.exp (2 * Real.pi) :=
          mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · have hz0 : 0 < ‖z‖ := (by positivity : 0 < √M * Real.exp (2 * Real.pi)).trans_le hz
    have h3 := Real.log_le_log (by positivity) hz
    rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_sqrt hM0.le] at h3
    have h4 := Real.log_le_log (norm_pos_iff.2 h0) (hM x).le
    rw [radius, radius, div_div, div_sub_one (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith

variable {κ : AlmostComplexStructure E2 X.S}

/-- **The integral of the glued map** over an open and closed set of `S_a` is the integral of `f`
over the corresponding open and closed set of `S`. -/
theorem areaOn_gluedMap (hκ : 𝒟.AgreesOn κ) (ho : PreservesOrientation X κ) (hβ : IsCutoff β)
    (hψ : 𝒟.GlueCharts ψ f) (hc : LongNecks c) (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi)
    (hf : MapClass (E := E) k δ f) (hm : ∀ x : nodalPts X, f x.1 = f (partner x).1)
    {C : Set (𝒟.Glued c)} (hC : IsClopen C) {W : Set X.S} (hW : IsClopen W)
    (hWC : ∀ p ∈ 𝒟.dom c, p ∈ W ↔ 𝒟.proj c p ∈ C) :
    areaOn (𝒟.glueC c κ hκ) om (𝒟.gluedMap c β ψ f) C = areaOn X om f W := by
  classical
  obtain ⟨r, r', hr0, hrr', hr'1, hcr, hrad⟩ := exists_radii hc
  obtain ⟨r'', hr1, hr2⟩ := exists_between hrr'
  obtain ⟨θ, hθ⟩ := 𝒟.exists_isDiskCutoff hr'1
  set f' := 𝒟.flatten ψ θ f 1 with hf'
  have hψ' : 𝒟.GlueCharts ψ f' := glueCharts_flatten hψ hθ 1
  have hcls : ∀ t, MapClass (E := E) k δ (𝒟.flatten ψ θ f t) :=
    mapClass_flatten hψ hθ hk hδ.le hδ' hf
  have hjc : Continuous fun q : unitInterval × X.S => 𝒟.flatten ψ θ f q.1 q.2 :=
    (continuous_flatten hψ hθ hf.continuous).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  set g' := 𝒟.gluedMap c β ψ f' with hg'
  have hgcls : MapClass (E := E) (X := 𝒟.glueC c κ hκ) k δ g' :=
    mapClass_gluedMap hκ hβ hψ' hc hk (hcls 1)
  -- both integrals do not change under the homotopy
  have hA : areaOn (𝒟.glueC c κ hκ) om (𝒟.gluedMap c β ψ f) C =
      areaOn (𝒟.glueC c κ hκ) om g' C := by
    have h := areaOn_eq_of_homotopy (X := 𝒟.glueC c κ hκ) (om := om)
      (P := nodalFinset (𝒟.glueC c κ hκ))
      (H := fun t : unitInterval => 𝒟.gluedMap c β ψ (𝒟.flatten ψ θ f t))
      (continuous_gluedMap_family (T := unitInterval) (H := fun t => 𝒟.flatten ψ θ f t) hβ
        (fun t => glueCharts_flatten hψ hθ t) hc hjc)
      (fun t => (mapClass_gluedMap hκ hβ (glueCharts_flatten hψ hθ t) hc hk
        (hcls t)).punctAdm hk hδ hδ'.le) hC 0 1
    simpa only [Icc.coe_zero, Icc.coe_one, flatten_zero hψ] using h
  have hB : areaOn X om f W = areaOn X om f' W := by
    have h := areaOn_eq_of_homotopy (om := om) (P := nodalFinset X) hjc
      (fun t => (hcls t).punctAdm hk hδ hδ'.le) hW 0 1
    simpa only [Icc.coe_zero, Icc.coe_one, flatten_zero hψ] using h
  rw [hA, hB, ← areaOn_withJ ho]
  -- the flattened maps
  have hflat : ∀ x, ∀ p ∈ 𝒟.cdisk x r', f' =ᶠ[𝓝 p] fun _ => f x.1 := fun x p hp =>
    flatten_one hψ hθ hr'1 hp
  have hconst : ∀ {x p}, c.at' x ≠ 0 → p ∈ 𝒟.dom c → p ∈ 𝒟.cdisk x r' →
      𝒟.trans c x p ∈ 𝒟.cdisk (partner x) r' → 𝒟.preGlue c β ψ f' p = f x.1 := by
    intro x p h0 hp hx ht
    have h1 := (hflat x p hx).self_of_nhds
    have h2 := (hflat _ _ ht).self_of_nhds
    simp only at h1 h2
    rw [preGlue_of_mem h0 (cdisk_subset_disk hr'1 hx), h1, h2, ← hm, ← add_smul, add_sub_cancel,
      one_smul]
    exact (ψ x).left_inv (hψ.maps x _ (self_mem_cdisk x zero_le_one))
  have hsame : ∀ p ∈ 𝒟.outer c r, 𝒟.preGlue c β ψ f' p = f' p := by
    intro p hp
    have hpd := outer_subset_dom (fun x => (hcr x).trans (by nlinarith)) hp
    by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x r'
    · obtain ⟨x, h0, hx⟩ := h
      have hx1 : p ∈ 𝒟.disk x 1 := disk_mono hr'1.le hx
      have hR := relAt_trans h0 hx1 ((mem_dom_iff (disk_subset_cdisk _ _ hx1)).1 hpd h0)
      have h1 : r < ‖𝒟.chart x p‖ := not_le.1 fun h => hp x h0 ⟨hx.1, h⟩
      rw [hconst h0 hpd (disk_subset_cdisk _ _ hx) ⟨hR.2.2.1.1, ?_⟩]
      · exact ((hflat x p (disk_subset_cdisk _ _ hx)).self_of_nhds).symm
      · have h2 : ‖𝒟.chart x p‖ * ‖𝒟.chart (partner x) (𝒟.trans c x p)‖ ≤ r ^ 2 := by
          rw [← norm_mul, hR.2.2.2]; exact hcr x
        refine le_trans ?_ hrr'.le
        by_contra h3
        nlinarith [not_le.1 h3]
    · refine preGlue_eq_self hβ hψ' fun x h0 hx => hrad x h0 _ ?_
      exact not_lt.1 fun h' => h ⟨x, h0, hx.1, h'⟩
  -- the change of variables
  set B := outerBihol (𝒟 := 𝒟) hκ hr0.le (hrr'.trans hr'1).le hcr with hBdef
  have hBs : B.e.source = 𝒟.outer c r := rfl
  have hBe : ∀ p, B.e p = 𝒟.proj c p := fun p => rfl
  have hod : 𝒟.outer c r ⊆ 𝒟.dom c := outer_subset_dom fun x => (hcr x).trans (by nlinarith)
  set K₀ : Set X.S := {p | ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x r''} with hK₀
  have hK₀c : IsClosed K₀ := by
    have : K₀ = ⋂ x, {p | c.at' x ≠ 0 → p ∉ 𝒟.disk x r''} := by ext p; simp [hK₀]
    rw [this]
    refine isClosed_iInter fun x => ?_
    by_cases h : c.at' x = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, forall_const]
      exact (isOpen_disk x _).isClosed_compl
  have hK₀o : K₀ ⊆ 𝒟.outer c r := fun p hp x h0 h => hp x h0 (cdisk_subset_disk hr1 h)
  have hKc : IsClosed (𝒟.proj c '' K₀) := (hK₀c.isCompact.image_of_continuousOn
    ((GluingRel.continuousOn_proj (G := 𝒟.plumb c)).mono (hK₀o.trans hod))).isClosed
  have hgconst : ∀ ζ ∉ 𝒟.proj c '' K₀, ∃ q : Q, g' =ᶠ[𝓝 ζ] fun _ => q := by
    intro ζ hζ
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
    have h1 : p ∉ K₀ := fun h => hζ ⟨p, h, rfl⟩
    simp only [hK₀, mem_ofPred_eq, not_forall, not_not] at h1
    obtain ⟨x, h0, hx⟩ := h1
    refine ⟨f x.1, (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).2 ?_⟩
    filter_upwards [isOpen_dom.mem_nhds hp, (isOpen_disk x r'').mem_nhds hx,
      (GluingRel.continuousAt_proj (G := 𝒟.plumb c) hp).preimage_mem_nhds
        (hKc.isOpen_compl.mem_nhds hζ)] with p' hp' hx' hK'
    have hx1 : p' ∈ 𝒟.disk x 1 := disk_mono (hr2.trans hr'1).le hx'
    have hR := relAt_trans h0 hx1 ((mem_dom_iff (disk_subset_cdisk _ _ hx1)).1 hp' h0)
    have h2 : 𝒟.trans c x p' ∉ K₀ := fun h => hK' ⟨_, h, hR.proj_eq.symm⟩
    simp only [hK₀, mem_ofPred_eq, not_forall, not_not] at h2
    obtain ⟨y, hy0, hy⟩ := h2
    obtain rfl : partner x = y := eq_of_mem (disk_subset_cdisk _ _ hR.2.2.1)
      (disk_subset_cdisk _ _ (disk_mono (hr2.trans hr'1).le hy))
    refine (gluedMap_proj hβ hψ' hp').trans (hconst h0 hp' ?_ ?_)
    · exact disk_subset_cdisk _ _ (disk_mono hr2.le hx')
    · exact disk_subset_cdisk _ _ (disk_mono hr2.le hy)
  have hgi := ((hgcls.punctAdm hk hδ hδ'.le).surfIntegrable_pull (om := om)).indicator hC
  have hfP : PunctAdm E X (nodalFinset X) f' := (hcls 1).punctAdm hk hδ hδ'.le
  have hfP' : PunctAdm E (withJ X κ) (nodalFinset X) f' := ⟨hfP.1, hfP.2, hfP.3⟩
  have hfi := (hfP'.surfIntegrable_pull (om := om)).indicator (X := withJ X κ) hW
  have halt : ∀ {Y : NodalSurface m} (v : Y.S → Q) (V : Set Y.S) (z : Y.S) (a : E2),
      V.indicator (p1naPull Y om v) z a a = 0 := fun {Y} v V z a => by
    by_cases hz : z ∈ V
    · rw [indicator_of_mem hz]; exact pullTwo_self om.toClosed v z a
    · rw [indicator_of_notMem hz]; rfl
  refine (B.surfaceIntegral_eq (halt _ _) hgi (halt _ _) hfi ?_ ?_ hKc ?_ ?_).symm
  · intro p hp
    have hpd : p ∈ 𝒟.dom c := hod hp
    have hev : (fun p => g' (𝒟.proj c p)) =ᶠ[𝓝 p] f' := by
      filter_upwards [(isOpen_outer (𝒟 := 𝒟) (c := c) (hrr'.trans hr'1).le).mem_nhds hp] with q hq
      exact (gluedMap_proj hβ hψ' (hod hq)).trans (hsame q hq)
    by_cases hpW : p ∈ W
    · have hpC : B.e p ∈ C := (hWC p hpd).1 hpW
      have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) g' (𝒟.proj c p) := by
        by_cases hpn : p ∈ nodalPts X
        · have h1 := hflat ⟨p, hpn⟩ p (self_mem_cdisk (𝒟 := 𝒟) ⟨p, hpn⟩ (hr0.trans hrr').le)
          refine (mdifferentiableAt_const (c := f p)).congr_of_eventuallyEq
            ((GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hpd).2 ?_)
          filter_upwards [hev, h1] with q hq hq'
          exact hq.trans hq'
        · refine ((GluingRel.contMDiffAt_iff_comp_proj (G := 𝒟.plumb c) (n := 1) hpd).2
            ?_).mdifferentiableAt (by simp)
          exact (hfP.contMDiffAt p fun h => hpn (mem_nodalFinset.1 h)).congr_of_eventuallyEq hev
      have h1 := p1naPull_partialBihol (om := om) B hp hd hev
      rw [indicator_of_mem hpW, h1]
      ext a b
      rw [PartialBihol.pull_apply, PartialBihol.pull_apply, indicator_of_mem hpC]
    · have hpC : B.e p ∉ C := fun h => hpW ((hWC p hpd).2 h)
      rw [indicator_of_notMem hpW]
      ext a b
      rw [PartialBihol.pull_apply, indicator_of_notMem hpC]; rfl
  · intro p hp
    simp only [hBs, outer, mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨x, h0, hx⟩ := hp
    by_cases hpW : p ∈ W
    · rw [indicator_of_mem hpW]
      exact p1naPull_of_const (hflat x p (cdisk_mono hrr'.le hx))
    · exact indicator_of_notMem hpW _
  · rintro _ ⟨p, hp, rfl⟩
    exact B.e.map_source (hK₀o hp)
  · intro ζ hζ
    obtain ⟨q, hq⟩ := hgconst ζ hζ
    by_cases hζC : ζ ∈ C
    · rw [indicator_of_mem hζC]
      exact p1naPull_of_const (X := 𝒟.glueC c κ hκ) hq
    · exact indicator_of_notMem hζC _

/-! ## 6. The areas of the components of the glued surface -/

/-- **The part of `S`** from which the component of `S_a` through `ζ` is glued: an open and closed
subset of `S`, with `p ∈ part ζ` if and only if `[p]` lies in the component of `ζ`, `p ∈ S°`. -/
def part (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) (ζ : 𝒟.Glued c) : Set X.S :=
  (exists_lift (𝒟 := 𝒟) (c := c) (C := connectedComponent ζ)
    (isClopen_component (X := 𝒟.glueC c X.j 𝒟.agreesOn_j) ζ)).choose

lemma isClopen_part (ζ : 𝒟.Glued c) : IsClopen (𝒟.part c ζ) :=
  (exists_lift (𝒟 := 𝒟) (c := c) (C := connectedComponent ζ)
    (isClopen_component (X := 𝒟.glueC c X.j 𝒟.agreesOn_j) ζ)).choose_spec.1

lemma mem_part_iff {ζ : 𝒟.Glued c} (hp : p ∈ 𝒟.dom c) :
    p ∈ 𝒟.part c ζ ↔ 𝒟.proj c p ∈ connectedComponent ζ :=
  (exists_lift (𝒟 := 𝒟) (c := c) (C := connectedComponent ζ)
    (isClopen_component (X := 𝒟.glueC c X.j 𝒟.agreesOn_j) ζ)).choose_spec.2 p hp

/-- **The area of the glued map on a component of `S_a`** is the integral of `f*ω` over the part of
`S` from which the component is glued. -/
theorem area_gluedMap (hκ : 𝒟.AgreesOn κ) (ho : PreservesOrientation X κ) (hβ : IsCutoff β)
    (hψ : 𝒟.GlueCharts ψ f) (hc : LongNecks c) (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi)
    (hf : MapClass (E := E) k δ f) (hm : ∀ x : nodalPts X, f x.1 = f (partner x).1)
    (ζ : 𝒟.Glued c) : (𝒟.glueC c κ hκ).area om (𝒟.gluedMap c β ψ f) ζ =
      areaOn X om f (𝒟.part c ζ) :=
  areaOn_gluedMap hκ ho hβ hψ hc hk hδ hδ' hf hm
    (isClopen_component (X := 𝒟.glueC c κ hκ) ζ) (isClopen_part ζ) fun _ hp => mem_part_iff hp

/-- **The areas of the glued map are nonnegative** if those of `f` are. -/
theorem area_gluedMap_nonneg (hκ : 𝒟.AgreesOn κ) (ho : PreservesOrientation X κ) (hβ : IsCutoff β)
    (hψ : 𝒟.GlueCharts ψ f) (hc : LongNecks c) (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi)
    (hf : MapClass (E := E) k δ f) (hm : ∀ x : nodalPts X, f x.1 = f (partner x).1)
    (h : ∀ x, 0 ≤ X.area om f x) (ζ : 𝒟.Glued c) :
    0 ≤ (𝒟.glueC c κ hκ).area om (𝒟.gluedMap c β ψ f) ζ := by
  rw [area_gluedMap hκ ho hβ hψ hc hk hδ hδ' hf hm]
  exact areaOn_nonneg (hf.punctAdm hk hδ hδ'.le) (isClopen_part ζ) h

/-- **The area of the glued map on a component is positive** if one of the components of `S` from
which it is glued has positive area. -/
theorem area_gluedMap_pos (hκ : 𝒟.AgreesOn κ) (ho : PreservesOrientation X κ) (hβ : IsCutoff β)
    (hψ : 𝒟.GlueCharts ψ f) (hc : LongNecks c) (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi)
    (hf : MapClass (E := E) k δ f) (hm : ∀ x : nodalPts X, f x.1 = f (partner x).1)
    (h : ∀ x, 0 ≤ X.area om f x) {ζ : 𝒟.Glued c} {p : X.S} (hp : p ∈ 𝒟.part c ζ)
    (h0 : 0 < X.area om f p) : 0 < (𝒟.glueC c κ hκ).area om (𝒟.gluedMap c β ψ f) ζ := by
  rw [area_gluedMap hκ ho hβ hψ hc hk hδ hδ' hf hm]
  exact areaOn_pos (hf.punctAdm hk hδ hδ'.le) (isClopen_part ζ) h hp h0

end SmallDiskStructure

end GWMemoir.General
