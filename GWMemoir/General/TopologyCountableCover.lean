import GWMemoir.General.TopologyLocalCover
import GWMemoir.General.TopologyStableMaps

/-!
# Countably many good uniformizing families cover the space of stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.4, Lemmas 3.32–3.34.

By `exists_countable_strata` countably many deformations `v ↦ (S, j(v), M, D)` contain all stable noded surfaces.
Every stable map has a stabilization `Σ` whose points are mapped into submanifolds from a countable set
(`exists_isStabilization_labels`), so it is isomorphic to `(S, j(v), M, D, u)` with `(S, j(v), M ∪ Σ, D)` in one of
these deformations.  The pairs `(v, u)` form a subset of the second countable space `E × H^{3,δ₀}(S, ℝᴺ)`, and each of
them has a neighbourhood which is contained in one good uniformizing family.

* `exists_uniformizingDomain_of_slices`: a good family about a stable map with prescribed submanifolds and with a
  prescribed deformation of the surface.
* `IsFramed`: the stable maps `(S, j(v), M, D, u)` as above; `exists_framed`: every stable map is framed.
* **`exists_unif_eventually_framed`**: the framed stable maps near a given one belong to one good family.
* `exists_countable_unif_framed`, `exists_countable_unif_stratum`: countably many good families for one surface.
* **`countableGoodCover`**: countably many good uniformizing families cover the space of stable maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [CompactSpace Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

/-! ## 1. A good family about a stable map, with prescribed slices -/

/-- **A good uniformizing family with prescribed slices which contains the stable map `α`** (Theorem 3.8, Proposition
3.10): `α` is its member at a parameter `(0, 0, η₀)`.  The sections are within the radius of the exponential map. -/
theorem exists_uniformizingDomain_of_slices (h213 : Theorem_2_13 Unit .exponential)
    (α : StableMap om m 3 (δ 0)) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (hT : SmallDiskStructure.TorusConstituents α.dom) {A : Set α.dom.S} (hA : IsStabilization α A) {W : Type*}
    [TopologicalSpace W] [Zero W] {J : W → AlmostComplexStructure E2 α.dom.S}
    (𝔡₀ : GoodDeformation (stabSurface α A)) (hJ : 𝔡₀.Contains J) {e : Q → OpenPartialHomeomorph Q E}
    {Λ : Q → E →L[ℝ] E2} (s : IsSliceChoice α A e Λ) :
    ∃ (c : C(α.dom.S, Q)) (h : IsStableMapOn α c) (D : GoodData (replaceMap α c h)) (o : NodeOrder α.dom)
      (β : ℝ → ℝ) (hβ : IsCutoff β) (V : D.UniformizingDomain o hβ hT) (w₀ : D.Eu 0),
      D.IsWithinExpRadius ∧ D.stabSet = A ∧ D.family.𝔡.Contains J ∧ D.T.HasSlices e Λ ∧ (∀ z ∈ A, c z = α.u z) ∧ D.incE w₀ ∈ D.U ∧
      expMap D.L c (D.sec w₀) = α.u ∧ (∃ ρ : ExpRadius D.L D.g, ∀ z, (c z, α.u z) ∈ ρ.pair.target) ∧
      ((0, (0, w₀)) : D.ParSp 0) ∈ V.W := by
  obtain ⟨o⟩ : Nonempty (NodeOrder α.dom) := inferInstance
  by_cases hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u
  · obtain ⟨D₀, h1, h2, h3⟩ := exists_goodData_of_slices h213 α hs h0 hmono hlt hA 𝔡₀ hJ s
    obtain ⟨U', a1, a2, a3, a4, hR⟩ := D₀.exists_restrict_zero_isWithinExpRadius
    let D := D₀.restrict U' a1 a2 a3 a4
    obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := isCutoff_stdCutoff) (hT := hT)
    obtain ⟨ε₀, hε₀, hρ⟩ := exists_expRadius D.L D.g
    obtain ⟨ρ, -⟩ := hρ ε₀ hε₀ le_rfl
    refine ⟨⟨α.u, α.continuous⟩, ⟨α.nodal, α.regular, α.matching, α.area_nonneg, α.stable⟩, D, o, _,
      isCutoff_stdCutoff, V, 0, hR, h1, h2, h3, fun _ _ => rfl, ?_, ?_, ⟨ρ, fun z => ρ.diag_mem _⟩, V.zero_mem⟩
    · rw [map_zero]; exact D.zero_mem_U
    · have h4 : D.sec 0 = 0 := by
        change D.centre.sec (D.incE 0) = 0; rw [map_zero, map_zero]
      rw [h4]; exact expMap_zero
  · obtain ⟨c, h, D₀, t, h1, h2, h3, h4, htU₀, he, hρ, hinv, haut⟩ :=
      exists_goodData_near_of_slices h213 α h0 hmono hlt hA 𝔡₀ hJ s
    obtain ⟨U', a1, a2, a3, a4, hR, htU⟩ := let ⟨ρ, hρ⟩ := hρ
      D₀.exists_restrict_isWithinExpRadius ρ htU₀ hinv (D₀.metricNorm_sec_lt ρ htU₀ fun z => by
        have h5 : expMap D₀.L c (D₀.centre.sec t) z = α.u z := congrFun he z
        change (c z, expMap D₀.L c (D₀.centre.sec t) z) ∈ _
        rw [h5]; exact hρ z)
    let D := D₀.restrict U' a1 a2 a3 a4
    obtain ⟨w, rfl⟩ := D.exists_sec_eq (v := t) fun z hz => by
      refine D.mem_tangent_of_slice hz ?_
      have h5 : expMap D.L c (D.centre.sec t) z = c z := (congrFun he z).trans (h4 z (h1 ▸ hz)).symm
      change expMap D.L c (D.centre.sec t) z ∈ D.T.slice (c z)
      rw [h5]
      exact (h3 _ (mem_image_of_mem _ hz) _ (D.T.mem_source _ (TargetCharts.value_mem hz))).2 rfl
    have hinv' : ∀ g : StableMap.Iso (replaceMap α c h) (replaceMap α c h),
        pushSec g.φ (D.sec w) = D.sec w := fun g =>
      (D.centre.push_eq_iff D.centre g.φ g.comm _ _).1 (hinv g)
    have he' : expMap D.L c (D.sec w) = α.u := he
    obtain ⟨V, hV⟩ := D.exists_uniformizingDomain_sectionPar o isCutoff_stdCutoff hT htU hinv'
      (fun F hF => (haut F).2 fun p => by
        have h1 := hF p
        change expMap D.L c (D.sec w) (F.φ p) = expMap D.L c (D.sec w) p at h1
        rwa [he'] at h1)
      (by change ¬ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap D.L c (D.sec w)); rwa [he'])
    exact ⟨c, h, D, o, _, isCutoff_stdCutoff, V, w, hR, h1, h2, h3, h4, htU, he', hρ, hV⟩

/-! ## 2. Stable maps on the surfaces of a stratum -/

section Stratum

variable {B : MarkedSurface Unit} (𝔡 : GoodDeformation B) {μ : Fin m → B.X.S} (hμ : Injective μ)
  (hμn : ∀ i, ∀ p ∈ B.X.nodes, μ i ∉ p)

/-- **The noded surface `(S, j(v), M, D)`** with the ordered marked points `μ`. -/
def frameSurface (v : 𝔡.E) : NodalSurface m := (withJ B.X (𝔡.j v)).setMarked μ hμ hμn

/-- The complex structures `j(v)` agree near the nodal points. -/
lemma GoodDeformation.eventually_j_eq {v : 𝔡.E} (hv : v ∈ 𝔡.V) {y : B.X.S} (hy : y ∈ nodalPts B.X) :
    ∀ᶠ z in 𝓝 y, (𝔡.j v).J z = B.X.j.J z := by
  obtain ⟨U, hU, hZ, h⟩ := 𝔡.constant
  filter_upwards [hU.mem_nhds (hZ (Or.inr hy))] with z hz using h v hv z hz

/-- The class of a function on `S` is the same for all `j(v)`. -/
lemma ptClass_frameSurface_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {d : ℝ} {v : 𝔡.E}
    (hv : v ∈ 𝔡.V) {f : B.X.S → F} {y : B.X.S} :
    PtClass (X := frameSurface 𝔡 hμ hμn v) k d f y ↔ PtClass (X := B.X) k d f y :=
  ptClass_frame_iff hμ hμn fun hy => 𝔡.eventually_j_eq hv hy

/-- The class of a map on `S` is the same for all `j(v)`. -/
lemma mapClass_frameSurface {k : ℕ} {d : ℝ} {v v' : 𝔡.E} (hv : v ∈ 𝔡.V) (hv' : v' ∈ 𝔡.V) {u : B.X.S → Q}
    (h : MapClass (E := E) (X := frameSurface 𝔡 hμ hμn v) k d u) :
    MapClass (E := E) (X := frameSurface 𝔡 hμ hμn v') k d u :=
  ⟨h.continuous, fun y => let ⟨ψ, h1, h2, h3⟩ := h.cls y
    ⟨ψ, h1, h2, (ptClass_frameSurface_iff 𝔡 hμ hμn hv').2 ((ptClass_frameSurface_iff 𝔡 hμ hμn hv).1 h3)⟩⟩

/-- The deformation `w ↦ j(v₀ + w)` as a deformation of the surface of a stable map on `(S, j(v₀), M, D)`. -/
lemma exists_goodDeformation_contains (X : NodalSurface 0) (P P' : Unit → Set X.S) (hP : P = P')
    (e : Fin 0 ↪ X.S) (he : ∀ i, ∀ p ∈ X.nodes, e i ∉ p) {W : Type*} [TopologicalSpace W] [Zero W]
    {J : W → AlmostComplexStructure E2 X.S} (𝔡₀ : GoodDeformation ⟨X, P⟩) (hJ : 𝔡₀.Contains J) :
    ∃ 𝔡₁ : GoodDeformation ⟨{ X with marked := e, marked_not_nodal := he }, P'⟩, 𝔡₁.Contains J := by
  subst hP
  have h : e = X.marked := Subsingleton.elim _ _
  subst h
  exact ⟨𝔡₀, hJ⟩

/-- The noded surface with an isomorphism onto `(S, j(v₀), M, D)` whose structure is changed to an equal one. -/
private lemma exists_iso_of_j_eq {m : ℕ} {X Y : NodalSurface m} {κ κ' : AlmostComplexStructure E2 X.S} (h : κ = κ')
    (g : Y.Iso (withJ X κ)) : ∃ g' : Y.Iso (withJ X κ'), ∀ p, g'.φ p = g.φ p := by
  subst h
  exact ⟨g, fun _ => rfl⟩

variable (δ) in
/-- **A framed stable map**: `u` has the coordinates `f`, the stable map `γ` is isomorphic to `(S, j(v), M, D, u)`
with the stabilization `A`, and `u(z)`, `z ∈ A`, lies in the submanifold with the label `ℓ(z)`. -/
structure IsFramed (T : TargetCoordinates E Q) (A : Set B.X.S) (ℓ : A → SliceLabel E Q) (v : 𝔡.E)
    (f : B.X.S → T.I → E × ℝ) (γ : StableMap om m 3 (δ 0)) (u : B.X.S → Q) : Prop where
  mem_V : v ∈ 𝔡.V
  aut : 𝔡.AutExtends v
  coord : ∀ y, T.coord (u y) = f y
  iso : ∃ g : γ.dom.Iso (frameSurface 𝔡 hμ hμn v), (∀ p, u (g.φ p) = γ.u p) ∧ IsStabilization γ (g.φ ⁻¹' A)
  slice : ∀ z : A, IsSliceAt (X := B.X) u z.1 (ℓ z)
  label : ∀ z z' : A, u z.1 = u z'.1 → ℓ z = ℓ z'

variable {𝔡 hμ hμn}

/-- A framed stable map, as a stable map on the surface `(S, j(v), M, D)` itself. -/
lemma IsFramed.exists_onSurface (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {T : TargetCoordinates E Q} {A : Set B.X.S} {ℓ : A → SliceLabel E Q} {v : 𝔡.E}
    {f : B.X.S → T.I → E × ℝ} {γ : StableMap om m 3 (δ 0)} {u : B.X.S → Q}
    (h : IsFramed δ 𝔡 hμ hμn T A ℓ v f γ u) :
    MapClass (E := E) (X := frameSurface 𝔡 hμ hμn v) 3 (δ 0) u ∧ (∀ x y, s(x, y) ∈ B.X.nodes → u x = u y) ∧
    ∃ (g : γ.dom.Iso (frameSurface 𝔡 hμ hμn v)), (∀ p, u (g.φ p) = γ.u p) ∧
      (StableMap.onSurface h0 hmono hlt γ g).u = u ∧ IsStabilization (StableMap.onSurface h0 hmono hlt γ g) A := by
  obtain ⟨g, h1, h2⟩ := h.iso
  have hu : (StableMap.onSurface h0 hmono hlt γ g).u = u := funext fun p => by
    refine (h1 _).symm.trans (congrArg u ?_)
    exact g.φ.apply_symm_apply p
  refine ⟨?_, ?_, g, h1, hu, ?_⟩
  · have := StableMap.mapClass le_rfl h0.le (StableMap.onSurface h0 hmono hlt γ g)
    rw [hu] at this; exact this
  · have := (StableMap.onSurface h0 hmono hlt γ g).matching
    rw [hu] at this; exact this
  · have h3 := h2.map (StableMap.isoOnSurface h0 hmono hlt γ g)
    have h4 : g.φ '' (g.φ ⁻¹' A) = A := image_preimage_eq _ g.φ.surjective
    have h5 : (StableMap.isoOnSurface h0 hmono hlt γ g).φ.φ '' (g.φ ⁻¹' A) = A := h4
    rwa [h5] at h3

/-- **The framed stable maps near a framed stable map are members of one good uniformizing family.** -/
theorem exists_unif_eventually_framed (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi)
    (hT : ∀ γ : StableMap om m 3 (δ 0), SmallDiskStructure.TorusConstituents γ.dom)
    (hs : 𝔡.IsStronglyComplex) {A : Set B.X.S} (hBA : B.P = fun _ => range μ ∪ A) (T : TargetCoordinates E Q)
    (CS : ClassSpace B.X (δ 0) (T.I → E × ℝ)) (ℓ : A → SliceLabel E Q) {v₀ : 𝔡.E} {η₀ : CS.V}
    {γ₀ : StableMap om m 3 (δ 0)} {u₀ : B.X.S → Q} (h₀ : IsFramed δ 𝔡 hμ hμn T A ℓ v₀ (CS.fn η₀) γ₀ u₀) :
    ∃ Ψ : (goodUniformizers om m δ).Unif, ∀ᶠ t : 𝔡.E × CS.V in 𝓝 (v₀, η₀),
      ∀ (γ : StableMap om m 3 (δ 0)) (u : B.X.S → Q), IsFramed δ 𝔡 hμ hμn T A ℓ t.1 (CS.fn t.2) γ u →
        ∃ q : Ψ.1.O, (stableMaps om m δ).π (Ψ.1.obj q) = (stableMaps om m δ).π (γ, none) := by
  classical
  obtain ⟨hcl₀, hmat₀, g₀, hg₀, hu₀, hst⟩ := h₀.exists_onSurface h0 hmono hlt
  set α : StableMap om m 3 (δ 0) := StableMap.onSurface h0 hmono hlt γ₀ g₀ with hα
  -- the deformation `w ↦ j(v₀ + w)`
  obtain ⟨𝔡₀, hJ⟩ := exists_goodDeformation_contains (withJ B.X (𝔡.j v₀)) B.P (fun _ => range μ ∪ A) hBA
    α.dom.unmarked.marked α.dom.unmarked.marked_not_nodal (J := fun w : 𝔡.E => 𝔡.j (v₀ + w))
    (𝔡.recentre hs h₀.mem_V h₀.aut)
    ⟨id, continuousAt_id, rfl, Eventually.of_forall fun _ => rfl⟩
  -- the labels as functions of the values
  let lab : Q → SliceLabel E Q := fun q => if h : ∃ z : A, u₀ z.1 = q then ℓ h.choose else (q, 0, 0)
  have hlab : ∀ z : A, lab (u₀ z.1) = ℓ z := fun z => by
    have h : ∃ z' : A, u₀ z'.1 = u₀ z.1 := ⟨z, rfl⟩
    simp only [lab, dif_pos h]
    exact h₀.label _ _ h.choose_spec
  let e : Q → OpenPartialHomeomorph Q E := fun q => chartAt E (lab q).1
  let Λ : Q → E →L[ℝ] E2 := fun q => (lab q).2.1
  have hslice : IsSliceChoice α A e Λ := by
    refine ⟨fun w => IsManifold.chart_mem_maximalAtlas _, fun w => ?_, fun z hz => ?_⟩
    · by_cases h : ∃ z : A, u₀ z.1 = w
      · obtain ⟨z, rfl⟩ := h
        change u₀ z.1 ∈ (chartAt E (lab (u₀ z.1)).1).source
        rw [hlab]; exact (h₀.slice z).1
      · change w ∈ (chartAt E (lab w).1).source
        simp only [lab, dif_neg h]
        exact mem_chart_source E w
    · rw [hu₀]
      have h1 := (h₀.slice ⟨z, hz⟩).2.2
      rw [← hlab ⟨z, hz⟩] at h1
      exact h1
  obtain ⟨c, h, D, o, β, hβ, V, w₀, hR, k1, ⟨θ, hθ, hθ0, hθJ⟩, k3, k4, k5, k6, ⟨ρ, hρ⟩, k7⟩ :=
    exists_uniformizingDomain_of_slices h213 α h0 hmono hlt (hT α) hst 𝔡₀ hJ hslice
  refine ⟨⟨GoodData.uniformizer V, _, GoodData.uniformizer_isAt (GoodData.centrePt V), _, D, hR, o, β, hβ, hT α, V,
    rfl⟩, ?_⟩
  rw [hu₀] at k4 k6 hρ
  have hAf : A.Finite := hst.finite
  -- the sections near `η₀`
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := Filter.eventually_prod_iff.1
    (nhds_prod_eq (X := D.family.𝔡.E) (Y := D.Eu 0) ▸ GoodData.eventually_mem_dom V k5 k7)
  have hfc : ∀ η y, PtClass (X := (replaceMap α c h).dom) 3 (δ 0) (CS.fn η) y := fun η y =>
    (ptClass_frameSurface_iff 𝔡 hμ hμn h₀.mem_V).2 (CS.cls η y)
  have e1 := D.eventually_exists_sec T ρ (f := CS.fn) CS.continuous_fn hfc (u₀ := u₀) hcl₀ k6 k5 hρ h₀.coord
    (N := {w | pb w}) hpb
  -- the values at the points of `A`
  have e2 : ∀ᶠ η in 𝓝 η₀, ∀ z ∈ A, ∀ q, T.coord q = CS.fn η z → q ∈ (D.T.chart (c z)).source := by
    refine (Filter.eventually_all_finite hAf).2 fun z hz => ?_
    have h1 : c z ∈ (D.T.chart (c z)).source := D.T.mem_source _ (TargetCharts.value_mem (α := replaceMap α c h)
      (z := z) (k1.symm ▸ hz))
    refine (T.eventually_mem (X := B.X) CS.continuous_fn h₀.coord
      (Ω := (univ : Set B.X.S) ×ˢ (D.T.chart (c z)).source) (isOpen_univ.prod (D.T.chart (c z)).open_source)
      (isCompact_singleton (x := z)) ?_).mono fun η hη q hq => (hη z rfl q hq).2
    intro y hy
    rw [show y = z from hy]
    refine ⟨mem_univ _, ?_⟩
    change u₀ z ∈ _
    rw [← k4 z hz]; exact h1
  -- the parameters near `v₀`
  have hv : Tendsto (fun v : 𝔡.E => v - v₀) (𝓝 v₀) (𝓝 0) := by
    have h1 : ContinuousAt (fun v : 𝔡.E => v - v₀) v₀ := (continuous_id.sub continuous_const).continuousAt
    simpa [ContinuousAt] using h1
  have e3 := hv.eventually hθJ
  have hθ' : Tendsto θ (𝓝 0) (𝓝 0) := by
    have h1 := hθ.tendsto
    rw [hθ0] at h1; exact h1
  have e4 := hv.eventually (hθ'.eventually hpa)
  rw [nhds_prod_eq]
  filter_upwards [(e3.and e4).prod_mk (e1.and e2)] with ⟨v, η⟩ ⟨⟨f3, f4⟩, f1, f2⟩ γ u hγ
  obtain ⟨hcl, hmat, g, hg, -, -⟩ := hγ.exists_onSurface h0 hmono hlt
  obtain ⟨w, hw, hwu⟩ := f1 u hγ.coord (mapClass_frameSurface 𝔡 hμ hμn hγ.mem_V h₀.mem_V hcl) hmat fun z hz => by
    have hzA : z ∈ A := k1 ▸ hz
    refine (k3 _ (mem_image_of_mem _ hz) (u z) (f2 z hzA (u z) (hγ.coord z))).2 ?_
    change Λ (c z) (e (c z) (u z)) = Λ (c z) (e (c z) (c z))
    rw [k4 z hzA]
    change (lab (u₀ z)).2.1 (chartAt E (lab (u₀ z)).1 (u z)) = (lab (u₀ z)).2.1 (chartAt E (lab (u₀ z)).1 (u₀ z))
    rw [hlab ⟨z, hzA⟩]
    exact (hγ.slice ⟨z, hzA⟩).2.1.trans (h₀.slice ⟨z, hzA⟩).2.1.symm
  have hj : 𝔡.j v = D.family.𝔡.j (θ (v - v₀)) := by
    refine Eq.trans ?_ f3.symm
    change 𝔡.j v = 𝔡.j (v₀ + (v - v₀))
    rw [add_sub_cancel]
  obtain ⟨g', hg'⟩ := exists_iso_of_j_eq (X := (replaceMap α c h).dom) hj (Y := γ.dom) g
  obtain ⟨x, ⟨F⟩⟩ := GoodData.exists_iso_fam V (hpab f4 hw) γ g' fun p => by
    rw [hg']; exact (congrFun hwu _).trans (hg p)
  exact ⟨x, (namedCategory_π_eq_iff le_rfl _ _).2 ⟨F.symm⟩⟩

/-- **Countably many good uniformizing families contain all framed stable maps** with given surface `(S, M, D)`, given
deformation `v ↦ j(v)`, given stabilization and given labels: the parameters `(v, f)` form a second countable space. -/
theorem exists_countable_unif_framed (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi)
    (hT : ∀ γ : StableMap om m 3 (δ 0), SmallDiskStructure.TorusConstituents γ.dom)
    (hs : 𝔡.IsStronglyComplex) {A : Set B.X.S} (hBA : B.P = fun _ => range μ ∪ A) (T : TargetCoordinates E Q)
    (CS : ClassSpace B.X (δ 0) (T.I → E × ℝ)) (ℓ : A → SliceLabel E Q) :
    ∃ 𝒞 : Set (goodUniformizers om m δ).Unif, 𝒞.Countable ∧
      ∀ (v : 𝔡.E) (η : CS.V) (γ : StableMap om m 3 (δ 0)) (u : B.X.S → Q),
        IsFramed δ 𝔡 hμ hμn T A ℓ v (CS.fn η) γ u →
          ∃ Ψ ∈ 𝒞, ∃ q : Ψ.1.O, (stableMaps om m δ).π (Ψ.1.obj q) = (stableMaps om m δ).π (γ, none) := by
  have : ProperSpace 𝔡.E := FiniteDimensional.proper ℂ 𝔡.E
  let R : Set (𝔡.E × CS.V) := {t | ∃ (γ : StableMap om m 3 (δ 0)) (u : B.X.S → Q),
    IsFramed δ 𝔡 hμ hμn T A ℓ t.1 (CS.fn t.2) γ u}
  have key : ∀ t ∈ R, ∃ Ψ : (goodUniformizers om m δ).Unif, ∀ᶠ t' in 𝓝 t,
      ∀ (γ : StableMap om m 3 (δ 0)) (u : B.X.S → Q), IsFramed δ 𝔡 hμ hμn T A ℓ t'.1 (CS.fn t'.2) γ u →
        ∃ q : Ψ.1.O, (stableMaps om m δ).π (Ψ.1.obj q) = (stableMaps om m δ).π (γ, none) := by
    rintro ⟨v, η⟩ ⟨γ, u, h⟩
    exact exists_unif_eventually_framed h213 h0 hmono hlt hT hs hBA T CS ℓ h
  rcases R.eq_empty_or_nonempty with hR | ⟨t₀, ht₀⟩
  · refine ⟨∅, countable_empty, fun v η γ u h => ?_⟩
    have : ((v, η) : 𝔡.E × CS.V) ∈ R := ⟨γ, u, h⟩
    rw [hR] at this; exact absurd this (notMem_empty _)
  have : Nonempty (goodUniformizers om m δ).Unif := ⟨(key t₀ ht₀).choose⟩
  choose! Ψ hΨ using key
  obtain ⟨t, htR, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := R)
    fun x hx => mem_nhdsWithin_of_mem_nhds (hΨ x hx)
  refine ⟨Ψ '' t, htc.image _, fun v η γ u h => ?_⟩
  obtain ⟨x, hx, hvx⟩ := mem_iUnion₂.1 (ht (show ((v, η) : 𝔡.E × CS.V) ∈ R from ⟨γ, u, h⟩))
  exact ⟨Ψ x, mem_image_of_mem _ hx, hvx γ u h⟩

end Stratum

/-- The stable maps over one stratum: all orders of the marked points and all labels from a countable set. -/
theorem exists_countable_unif_stratum (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi)
    (hT : ∀ γ : StableMap om m 3 (δ 0), SmallDiskStructure.TorusConstituents γ.dom)
    {B : MarkedSurface Unit} (hB : (B.P ()).Finite) (𝔡 : GoodDeformation B) (hs : 𝔡.IsStronglyComplex)
    (T : TargetCoordinates E Q) (CS : ClassSpace B.X (δ 0) (T.I → E × ℝ)) {𝓛 : Set (SliceLabel E Q)}
    (h𝓛 : 𝓛.Countable) :
    ∃ 𝒞 : Set (goodUniformizers om m δ).Unif, 𝒞.Countable ∧
      ∀ (μ : Fin m → B.P ()) (hμ : Injective fun i => (μ i).1) (hμn : ∀ i, ∀ p ∈ B.X.nodes, (μ i).1 ∉ p)
        (ℓ : ↥(B.P () \ range fun i => (μ i).1) → 𝓛) (v : 𝔡.E) (η : CS.V) (γ : StableMap om m 3 (δ 0))
        (u : B.X.S → Q), IsFramed δ 𝔡 hμ hμn T _ (fun z => (ℓ z).1) v (CS.fn η) γ u →
          ∃ Ψ ∈ 𝒞, ∃ q : Ψ.1.O, (stableMaps om m δ).π (Ψ.1.obj q) = (stableMaps om m δ).π (γ, none) := by
  classical
  have := hB.to_subtype
  have := h𝓛.to_subtype
  have hf : ∀ μ : Fin m → B.P (), Finite ↥(B.P () \ range fun i => (μ i).1) := fun μ =>
    (hB.subset sdiff_subset).to_subtype
  let I := Σ μ : Fin m → B.P (), (↥(B.P () \ range fun i => (μ i).1) → 𝓛)
  have : Countable I := inferInstance
  have key : ∀ i : I, ∃ 𝒞 : Set (goodUniformizers om m δ).Unif, 𝒞.Countable ∧
      ∀ (hμ : Injective fun j => (i.1 j).1) (hμn : ∀ j, ∀ p ∈ B.X.nodes, (i.1 j).1 ∉ p) (v : 𝔡.E) (η : CS.V)
        (γ : StableMap om m 3 (δ 0)) (u : B.X.S → Q),
        IsFramed δ 𝔡 hμ hμn T _ (fun z => (i.2 z).1) v (CS.fn η) γ u →
          ∃ Ψ ∈ 𝒞, ∃ q : Ψ.1.O, (stableMaps om m δ).π (Ψ.1.obj q) = (stableMaps om m δ).π (γ, none) := by
    rintro ⟨μ, ℓ⟩
    by_cases h : Injective (fun j => (μ j).1) ∧ ∀ j, ∀ p ∈ B.X.nodes, (μ j).1 ∉ p
    · have hBA : B.P = fun _ => range (fun j => (μ j).1) ∪ (B.P () \ range fun j => (μ j).1) := funext fun _ =>
        (union_sdiff_cancel (range_subset_iff.2 fun j => (μ j).2)).symm
      obtain ⟨𝒞, h1, h2⟩ := exists_countable_unif_framed (hμ := h.1) (hμn := h.2) h213 h0 hmono hlt hT hs hBA T CS
        fun z => (ℓ z).1
      exact ⟨𝒞, h1, fun _ _ => h2⟩
    · exact ⟨∅, countable_empty, fun hμ hμn => absurd ⟨hμ, hμn⟩ h⟩
  choose 𝒞 h1 h2 using key
  refine ⟨⋃ i, 𝒞 i, countable_iUnion h1, fun μ hμ hμn ℓ v η γ u h => ?_⟩
  obtain ⟨Ψ, hΨ, hq⟩ := h2 ⟨μ, ℓ⟩ hμ hμn v η γ u h
  exact ⟨Ψ, mem_iUnion.2 ⟨_, hΨ⟩, hq⟩

/-! ## 3. Every stable map is framed -/

/-- The labels of a stabilization depend only on the values of the map. -/
private lemma exists_labels {γ : StableMap om m 3 (δ 0)} {A : Set γ.dom.S} (hA : IsStabilization γ A)
    {𝓛 : Set (SliceLabel E Q)} (h : ∀ z ∈ A, ∃ ℓ ∈ 𝓛, IsSliceAt γ.u z ℓ) :
    ∃ lab : A → 𝓛, (∀ z : A, IsSliceAt γ.u z.1 (lab z).1) ∧ ∀ z z' : A, γ.u z.1 = γ.u z'.1 → lab z = lab z' := by
  classical
  have h1 : ∀ q : γ.u '' A, ∃ ℓ : 𝓛, ∀ z ∈ A, γ.u z = q.1 → IsSliceAt γ.u z ℓ.1 := by
    rintro ⟨_, z, hz, rfl⟩
    obtain ⟨ℓ, hℓ, hz'⟩ := h z hz
    exact ⟨⟨ℓ, hℓ⟩, fun z' hz'' he => hA.toIsPartialStabilization.isSliceAt_of_eq le_rfl hz hz'' he.symm hz'⟩
  choose lab hlab using h1
  refine ⟨fun z => lab ⟨γ.u z.1, mem_image_of_mem _ z.2⟩, fun z => hlab _ z.1 z.2 rfl, fun z z' he => ?_⟩
  exact congrArg lab (Subtype.ext he)

/-- **Every stable map is framed** on the surface of a member of the countable set of strata. -/
theorem exists_framed (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (T : TargetCoordinates E Q) {𝓛 : Set (SliceLabel E Q)} (γ : StableMap om m 3 (δ 0)) {A : Set γ.dom.S}
    (hA : IsStabilization γ A) (h𝓛 : ∀ z ∈ A, ∃ ℓ ∈ 𝓛, IsSliceAt γ.u z ℓ) {B : MarkedSurface Unit}
    (CS : ClassSpace B.X (δ 0) (T.I → E × ℝ)) (𝔡 : GoodDeformation B) {v : 𝔡.E} (hv : v ∈ 𝔡.V)
    (haut : 𝔡.AutExtends v) (G : MarkedSurface.Iso (stabSurface γ A) (B.withJ (𝔡.j v))) :
    ∃ (μ : Fin m → B.P ()) (hμ : Injective fun i => (μ i).1) (hμn : ∀ i, ∀ p ∈ B.X.nodes, (μ i).1 ∉ p)
      (ℓ : ↥(B.P () \ range fun i => (μ i).1) → 𝓛) (η : CS.V) (u : B.X.S → Q),
        IsFramed δ 𝔡 hμ hμn T _ (fun z => (ℓ z).1) v (CS.fn η) γ u := by
  have hP : G.1.φ '' (range γ.dom.marked ∪ A) = B.P () := G.2 ()
  have hAP : ∀ z ∈ A, G.1.φ z ∈ B.P () := fun z hz => hP ▸ mem_image_of_mem _ (Or.inr hz)
  let μ : Fin m → B.P () := fun i => ⟨G.1.φ (γ.dom.marked i), hP ▸ mem_image_of_mem _ (Or.inl ⟨i, rfl⟩)⟩
  have hμ : Injective fun i => (μ i).1 := fun i j h => γ.dom.marked.injective (G.1.φ.injective h)
  have hμn : ∀ i, ∀ p ∈ B.X.nodes, (μ i).1 ∉ p := fun i p hp h => by
    have h1 : G.1.φ (γ.dom.marked i) ∈ nodalPts (B.withJ (𝔡.j v)).X := ⟨p, hp, h⟩
    exact γ.dom.marked_notMem_nodalPts i ((isoMap_mem_nodalPts_iff G.1).1 h1)
  let g : γ.dom.Iso (frameSurface 𝔡 hμ hμn v) := ⟨G.1.φ, G.1.holo, fun _ => rfl, G.1.nodes⟩
  -- the stabilization on `S`
  have hA' : g.φ ⁻¹' (B.P () \ range fun i => (μ i).1) = A := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : G.1.φ z ∈ G.1.φ '' (range γ.dom.marked ∪ A) := hP.symm ▸ h1
      obtain ⟨z', hz', he⟩ := h1'
      rcases (G.1.φ.injective he) ▸ hz' with ⟨i, rfl⟩ | h3
      · exact absurd ⟨i, rfl⟩ h2
      · exact h3
    · intro hz
      refine ⟨hAP z hz, ?_⟩
      rintro ⟨i, hi⟩
      have : γ.dom.marked i = z := G.1.φ.injective hi
      exact hA.toIsPartialStabilization.notMem_special hz (Or.inl ⟨i, this⟩)
  let u : B.X.S → Q := fun p => γ.u (g.φ.symm p)
  have hu : ∀ p, u (g.φ p) = γ.u p := fun p => congrArg γ.u (g.φ.symm_apply_apply p)
  have hcl : MapClass (E := E) (X := frameSurface 𝔡 hμ hμn v) 3 (δ 0) u :=
    StableMap.mapClass le_rfl h0.le (StableMap.onSurface h0 hmono hlt γ g)
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, T.I → E × ℝ) ∞ T.coord :=
    contMDiff_pi_space.2 fun l => (T.smooth_a l).prodMk_space (T.smooth_b l)
  obtain ⟨η, hη⟩ := CS.exists_eq (fun p => T.coord (u p))
    (fun y => (ptClass_frameSurface_iff 𝔡 hμ hμn hv).1 (ptClass_comp_smooth le_rfl hcl hsm y))
    (fun x y h => congrArg T.coord ((StableMap.onSurface h0 hmono hlt γ g).matching x y h))
  obtain ⟨lab, hl1, hl2⟩ := exists_labels hA h𝓛
  have hmem : ∀ z : ↥(B.P () \ range fun i => (μ i).1), g.φ.symm z.1 ∈ A := fun z => by
    rw [← hA', mem_preimage]
    have e : g.φ (g.φ.symm z.1) = z.1 := g.φ.apply_symm_apply _
    rw [e]; exact z.2
  refine ⟨μ, hμ, hμn, fun z => lab ⟨g.φ.symm z.1, hmem z⟩, η, u, hv, haut, fun y => (congrFun hη y).symm,
    ⟨g, hu, (congrArg (IsStabilization γ) hA').mpr hA⟩, fun z => ?_, fun z z' he => congrArg Subtype.val (hl2 _ _ he)⟩
  have h1 := hl1 ⟨g.φ.symm z.1, hmem z⟩
  have e : g.φ (g.φ.symm z.1) = z.1 := g.φ.apply_symm_apply _
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u (g.φ (g.φ.symm z.1)) := by
    refine (StableMap.contMDiffAt le_rfl (StableMap.onSurface h0 hmono hlt γ g) fun hn => ?_).mdifferentiableAt
      one_ne_zero
    exact hA.toIsPartialStabilization.notMem_nodalPts (hmem z) ((isoMap_mem_nodalPts_iff g).1 hn)
  have h2 := h1.map (Y := B.X) g.φ (v := u) hu hd
  exact (congrArg (fun p : B.X.S => IsSliceAt (X := B.X) u p (lab ⟨g.φ.symm z.1, hmem z⟩).1) e).mp h2

/-! ## 4. The countable cover -/

/-- **Countably many good uniformizing families cover the space `Z` of stable maps** (Lemma 3.34), for a closed
symplectic manifold `Q` and `0 < δ₀ < δ₁ < ⋯ < 2π`.  The hypotheses are the memoir's Theorem 2.2 (the space of the
stable noded surfaces is second countable) and Theorem 2.13, both for unordered marked points. -/
theorem countableGoodCover (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (hT : ∀ γ : StableMap om m 3 (δ 0), SmallDiskStructure.TorusConstituents γ.dom) :
    CountableGoodCover m om δ := by
  classical
  obtain ⟨𝒮, h𝒮c, h𝒮, hcov⟩ := exists_countable_strata h22 h213
  obtain ⟨𝓛, h𝓛c, h𝓛⟩ := exists_countable_labels E Q
  obtain ⟨T⟩ := exists_targetCoordinates (E := E) (Q := Q)
  have hCS : ∀ s : 𝒮, Nonempty (ClassSpace s.1.1.X (δ 0) (T.I → E × ℝ)) := fun s =>
    nonempty_classSpace s.1.1.X h0 hmono hlt _
  let CS : ∀ s : 𝒮, ClassSpace s.1.1.X (δ 0) (T.I → E × ℝ) := fun s => (hCS s).some
  have hfin : ∀ s : 𝒮, (s.1.1.P ()).Finite := fun s =>
    (h𝒮 _ s.2).1.finite.subset (subset_iUnion (fun l => s.1.1.P l) ())
  choose 𝒞 h1 h2 using fun s : 𝒮 => exists_countable_unif_stratum (om := om) h213 h0 hmono hlt hT (hfin s)
    s.1.2.𝔡 (h𝒮 _ s.2).2.2.2 T (CS s) h𝓛c
  have := h𝒮c.to_subtype
  refine ⟨⋃ s, 𝒞 s, countable_iUnion h1, fun z => ?_⟩
  obtain ⟨⟨γ, n⟩, rfl⟩ := (stableMaps om m δ).toGroupoidStr.surjective_π z
  obtain ⟨A, hA, hAℓ⟩ := exists_isStabilization_labels le_rfl γ h𝓛
  obtain ⟨s, hs, o, ho, ⟨G⟩⟩ := hcov (stabSurface γ A) (admissible_stabSurface hA.toIsPartialStabilization)
    (isStable_stabSurface hA)
  obtain ⟨μ, hμ, hμn, ℓ, η, u, hf⟩ := exists_framed h0 hmono hlt T γ hA hAℓ (CS ⟨s, hs⟩) s.2.𝔡
    (s.2.v_mem o) ((h𝒮 s hs).2.2.1.autExtends o ho) G
  obtain ⟨Ψ, hΨ, q, hq⟩ := h2 ⟨s, hs⟩ μ hμ hμn ℓ _ η γ u hf
  exact ⟨Ψ, mem_iUnion.2 ⟨_, hΨ⟩, q, hq.trans ((namedCategory_π_eq_iff le_rfl _ _).2 ⟨StableMap.Iso.refl γ⟩)⟩

end GWMemoir.General
