import GWMemoir.General.GluedLocalClasses

/-!
# Forms on the glued surface and on `S°`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surface) and
§3.6, pp. 91–93 (complex anti-linear maps `(T_zS_a, j_a) → T_{⊕_a u(z)}Q` along the glued map).

`S_a` is the glued noded surface of an arbitrary nodal surface, `w : S_a → Q` a map and `Z` a field
of linear maps `T_zS_a → T_{w(z)}Q`.  The projection `S° → S_a` is a local diffeomorphism, and `Z`
is studied through its pull-back to `S°`.

## Main results

* **`SmallDiskStructure.contMDiff_gluedMap`**: the glued map of a smooth map is smooth.
* `SmallDiskStructure.pullForm Z`: the pull-back `Z ∘ Tπ` to `S°`;
  `SmallDiskStructure.formRead_pushChart`: its readings; `isAnti_proj_iff`.
* **`SmallDiskStructure.formReg_proj_iff`**, **`formCont_proj_iff`**, **`formEnd_proj_iff`**: the
  classes of `Z` are those of the pull-back.
* `SmallDiskStructure.areaMD_trans`: the differential of `z ↦ c / z` in the disc coordinates.
* `SmallDiskStructure.dneckMap_partner`: `∂_s` at the two ends of a neck are opposite.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {δ : ℝ}

/-- The continuity of a form depends only on the map and the form near the point. -/
lemma FormCont.congr_both {u' : X.S → Q} {ξ ξ' : Form E X} {y : X.S} (h : FormCont u ξ y)
    (hu : u =ᶠ[𝓝 y] u') (e : ξ =ᶠ[𝓝 y] ξ') : FormCont u' ξ' y := by
  obtain ⟨κ, h1, h2, ψ, h3, h4, h5⟩ := h
  refine ⟨κ, h1, h2, ψ, h3, by rwa [← hu.self_of_nhds], h5.congr ?_⟩
  filter_upwards [hu, e] with z hz hz'
  rw [formRead, formRead, hz, hz']

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {x : nodalPts X} {p q : X.S}

/-! ## 1. The glued map of a smooth map -/

/-- **The glued map of a smooth map is smooth.** -/
theorem contMDiff_gluedMap {ψ : nodalPts X → OpenPartialHomeomorph Q E} {β : ℝ → ℝ}
    (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ u) (hc : LongNecks c)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (𝒟.gluedMap c β ψ u) := by
  intro z
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) z
  refine GluingRel.contMDiffAt_lift (G := 𝒟.plumb c) (n := ⊤) (preGlue_rel hβ hψ) hp ?_
  by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := h
    have hr := relAt_of_mem_dom hp h0 hx
    have hw : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun p' => weight β (c.at' x) (𝒟.chart x p')) p :=
      (contDiffAt_weight hβ hr.chart_ne_zero).contMDiffAt.comp p (contMDiffAt_chart hr.2.1.1)
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun p' => ψ x (u p')) p :=
      (contMDiffAt_of_mem_maximalAtlas (hψ.atlas x) (hψ.maps x p (disk_subset_cdisk _ _ hx))).comp p
        (hu p)
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun p' => ψ x (u (𝒟.trans c x p'))) p := by
      have hs : u (𝒟.trans c x p) ∈ (ψ x).source := by
        rw [← hψ.partner]; exact hψ.maps _ _ (disk_subset_cdisk _ _ hr.2.2.1)
      exact ((contMDiffAt_of_mem_maximalAtlas (hψ.atlas x) hs).comp _ (hu _)).comp p
        (contMDiffAt_trans hr)
    have ht : ∀ v : E, v ∈ (ψ x).target := fun v => by rw [hψ.onto]; trivial
    refine ContMDiffAt.congr_of_eventuallyEq ((contMDiffAt_symm_of_mem_maximalAtlas (hψ.atlas x)
      (ht _)).comp p ((hw.smul h1).add ((contMDiffAt_const (c := (1 : ℝ))).sub hw |>.smul h2))) ?_
    filter_upwards [(isOpen_disk x 1).mem_nhds hx] with p' hp'
    exact preGlue_of_mem h0 hp'
  · exact (hu p).congr_of_eventuallyEq
      (preGlue_eventuallyEq hβ hψ hc fun x h0 hx => h ⟨x, h0, hx⟩)

/-! ## 2. The pull-back to `S°` -/

variable (𝒟 c) in
/-- **The pull-back** `Z ∘ Tπ` of a field of linear maps along the projection `π : S° → S_a`. -/
def pullForm (Z : 𝒟.Glued c → E2 →L[ℝ] E) : Form E X := fun p =>
  (Z (𝒟.proj c p)).comp ((𝒟.plumb c).dproj p)

lemma pullForm_apply (Z : 𝒟.Glued c → E2 →L[ℝ] E) (p : X.S) (v : E2) :
    𝒟.pullForm c Z p v = Z (𝒟.proj c p) ((𝒟.plumb c).dproj p v) := rfl

/-- A field on `S_a` is determined by its pull-back. -/
lemma pullForm_injective {Z Z' : 𝒟.Glued c → E2 →L[ℝ] E}
    (h : ∀ p ∈ 𝒟.dom c, 𝒟.pullForm c Z p = 𝒟.pullForm c Z' p) : Z = Z' := by
  funext z
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) z
  ext v
  obtain ⟨v, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb c) hp).2 v
  exact congrArg (fun L : E2 →L[ℝ] E => L v) (h p hp)

section Charts

variable {φ : OpenPartialHomeomorph X.S ℂ} (hd : φ.source ⊆ 𝒟.dom c)
  (hi : InjOn (𝒟.proj c) φ.source) (hφ : P1soHolChart X φ)

include hφ in
/-- The coordinate vectors of a pushed chart. -/
lemma dsymm_pushChart {z : ℂ} (hz : z ∈ φ.target) (v : ℂ) :
    Dsymm (X := 𝒟.glueC c X.j agreesOn_j) (pushChart φ hd hi) z v =
      (𝒟.plumb c).dproj (φ.symm z) (Dsymm φ z v) := by
  have h1 := mfderiv_comp z (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c)
    (hd (φ.map_target hz))) (hφ.mdiff_symm hz)
  exact congrArg (fun L : ℂ →L[ℝ] E2 => L v) h1

include hφ in
/-- **The readings of a form on `S_a`** in a pushed chart are those of its pull-back. -/
lemma formRead_pushChart (w : 𝒟.Glued c → Q) (ψ : OpenPartialHomeomorph Q E)
    (Z : 𝒟.Glued c → E2 →L[ℝ] E) (hp : p ∈ φ.source) :
    formRead (X := 𝒟.glueC c X.j agreesOn_j) w (pushChart φ hd hi) ψ Z (𝒟.proj c p) =
      formRead (X := X) (fun p => w (𝒟.proj c p)) φ ψ (𝒟.pullForm c Z) p := by
  rw [formRead, formRead, pushChart_proj hd hi hp, dsymm_pushChart hd hi hφ (φ.map_source hp),
    φ.left_inv hp]
  rfl

include hφ in
lemma dsVal_pushChart (w : 𝒟.Glued c → Q) (ψ : OpenPartialHomeomorph Q E)
    (Z : 𝒟.Glued c → E2 →L[ℝ] E) (hp : p ∈ φ.source) :
    dsVal (X := 𝒟.glueC c X.j agreesOn_j) w (pushChart φ hd hi) ψ Z (𝒟.proj c p) =
      dsVal (X := X) (fun p => w (𝒟.proj c p)) φ ψ (𝒟.pullForm c Z) p := by
  rw [dsVal, dsVal, pushChart_proj hd hi hp, dsymm_pushChart hd hi hφ (φ.map_source hp),
    φ.left_inv hp]
  rfl

include hφ in
lemma polarRead_pushChart (w : 𝒟.Glued c → Q) (ψ : OpenPartialHomeomorph Q E)
    (Z : 𝒟.Glued c → E2 →L[ℝ] E) {q : ℝ × ℝ} (hq : expPolar q ∈ φ.target) :
    polarRead (X := 𝒟.glueC c X.j agreesOn_j) w (pushChart φ hd hi) ψ Z q =
      polarRead (X := X) (fun p => w (𝒟.proj c p)) φ ψ (𝒟.pullForm c Z) q := by
  simp only [polarRead, paramRead]
  rw [dsymm_pushChart hd hi hφ hq]
  rfl

end Charts

/-- Holomorphic charts at a point of `S°` on which the projection is injective. -/
lemma exists_small_chart {φ₀ : OpenPartialHomeomorph X.S ℂ} (hφ₀ : P1soHolChart X φ₀)
    (hp : p ∈ 𝒟.dom c) (hp₀ : p ∈ φ₀.source) : ∃ φ : OpenPartialHomeomorph X.S ℂ,
      P1soHolChart X φ ∧ p ∈ φ.source ∧ φ.source ⊆ 𝒟.dom c ∧ InjOn (𝒟.proj c) φ.source ∧
        (φ : X.S → ℂ) = φ₀ ∧ (φ.symm : ℂ → X.S) = φ₀.symm ∧ Dsymm φ = Dsymm φ₀ := by
  obtain ⟨U, hU, hpU, hUd, hUi⟩ := GluingRel.exists_injOn (G := 𝒟.plumb c) hp
  have hsrc : (φ₀.restrOpen U hU).source = φ₀.source ∩ U :=
    OpenPartialHomeomorph.restrOpen_source _ _ _
  refine ⟨φ₀.restrOpen U hU, P1soHolChart_restrOpen hφ₀ hU, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [hsrc]; exact ⟨hp₀, hpU⟩
  · rw [hsrc]; exact fun q hq => hUd hq.2
  · rw [hsrc]; exact hUi.mono inter_subset_right

/-! ## 3. The classes -/

section Classes

variable {w : 𝒟.Glued c → Q} {Z : 𝒟.Glued c → E2 →L[ℝ] E}
  {JW : ComplexAlong (E := E) (X := 𝒟.glueC c X.j agreesOn_j) w}

/-- **Anti-linearity** at a point of `S_a` and on `S°`. -/
lemma isAnti_proj_iff (hp : p ∈ 𝒟.dom c) :
    JW.IsAnti Z (𝒟.proj c p) ↔
      ∀ v, 𝒟.pullForm c Z p (X.j.J p v) = -(JW.J (𝒟.proj c p) (𝒟.pullForm c Z p v)) := by
  constructor
  · intro h v
    rw [pullForm_apply, proj_holo agreesOn_j hp]
    exact h ((𝒟.plumb c).dproj p v)
  · intro h v
    obtain ⟨v, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb c) hp).2 v
    have h1 := h v
    rw [pullForm_apply, proj_holo agreesOn_j hp] at h1
    exact h1

/-- The remaining nodal points of `S_a` are the images of the nodal points in `S°`. -/
lemma proj_mem_nodalPts_iff (hp : p ∈ 𝒟.dom c) :
    𝒟.proj c p ∈ nodalPts (𝒟.glueC c X.j agreesOn_j) ↔ p ∈ nodalPts X := by
  constructor
  · intro h
    obtain ⟨y, h0, hy⟩ := (mem_nodalPts_glueC agreesOn_j).1 h
    exact (proj_nodal_eq_iff h0 hp).1 hy ▸ y.2
  · intro h
    exact (mem_nodalPts_glueC agreesOn_j).2 ⟨⟨p, h⟩, (nodal_mem_dom_iff ⟨p, h⟩).1 hp, rfl⟩

/-- The anti-linearity near a point which is not nodal. -/
lemma eventually_anti_proj (hZ : ∀ z ∉ nodalPts (𝒟.glueC c X.j agreesOn_j), JW.IsAnti Z z)
    (hp : p ∈ 𝒟.dom c) (hn : p ∉ nodalPts X) :
    ∀ᶠ z in 𝓝 (𝒟.proj c p), JW.IsAnti Z z := by
  exact eventually_anti (X := 𝒟.glueC c X.j agreesOn_j) hZ
    fun h => hn ((proj_mem_nodalPts_iff hp).1 h)

/-- **The class `H^k_loc` of a form** at a point of `S_a` is that of its pull-back. -/
theorem formReg_proj_iff (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w)
    (hZ : ∀ z ∉ nodalPts (𝒟.glueC c X.j agreesOn_j), JW.IsAnti Z z) (hp : p ∈ 𝒟.dom c)
    (hn : p ∉ nodalPts X) :
    FormReg (X := 𝒟.glueC c X.j agreesOn_j) w k Z (𝒟.proj c p) ↔
      FormReg (X := X) (fun p => w (𝒟.proj c p)) k (𝒟.pullForm c Z) p := by
  have key : ∀ (φ : OpenPartialHomeomorph X.S ℂ) (hd : φ.source ⊆ 𝒟.dom c)
      (hi : InjOn (𝒟.proj c) φ.source), P1soHolChart X φ → p ∈ φ.source →
      ∀ ψ : OpenPartialHomeomorph Q E, (SobInvHloc k
        (formRead (X := 𝒟.glueC c X.j agreesOn_j) w (pushChart φ hd hi) ψ Z) (𝒟.proj c p) ↔
          SobInvHloc k (formRead (X := X) (fun p => w (𝒟.proj c p)) φ ψ (𝒟.pullForm c Z)) p) := by
    intro φ hd hi hφ hpφ ψ
    refine (hloc_proj_iff hp).trans ⟨fun h => sobInvHloc_congr h ?_, fun h => sobInvHloc_congr h ?_⟩
    · filter_upwards [φ.open_source.mem_nhds hpφ] with q hq
      exact formRead_pushChart hd hi hφ w ψ Z hq
    · filter_upwards [φ.open_source.mem_nhds hpφ] with q hq
      exact (formRead_pushChart hd hi hφ w ψ Z hq).symm
  constructor
  · intro h
    obtain ⟨φ₀, hφ₀, hp₀, -⟩ := p1so_exists_holChart X p
    obtain ⟨φ, hφ, hpφ, hd, hi, -, -, -⟩ := exists_small_chart hφ₀ hp hp₀
    have h1 := h.all (X := 𝒟.glueC c X.j agreesOn_j) hw (eventually_anti_proj hZ hp hn)
      (pushChart_hol hd hi agreesOn_j (k := X.j) hφ)
      (by rw [pushChart_source]; exact ⟨p, hpφ, rfl⟩) (HolAtlas.chartAt_mem _)
      (mem_chart_source E (w (𝒟.proj c p)))
    exact ⟨φ, hφ, hpφ, _, HolAtlas.chartAt_mem _, mem_chart_source E _,
      (key φ hd hi hφ hpφ _).1 h1⟩
  · rintro ⟨φ₀, hφ₀, hp₀, ψ, hψ, hy, h⟩
    obtain ⟨φ, hφ, hpφ, hd, hi, e1, e2, e3⟩ := exists_small_chart hφ₀ hp hp₀
    refine ⟨pushChart φ hd hi, pushChart_hol hd hi agreesOn_j (k := X.j) hφ,
      by rw [pushChart_source]; exact ⟨p, hpφ, rfl⟩, ψ, hψ, hy, (key φ hd hi hφ hpφ ψ).2 ?_⟩
    have e : formRead (X := X) (fun p => w (𝒟.proj c p)) φ ψ (𝒟.pullForm c Z) =
        formRead (X := X) (fun p => w (𝒟.proj c p)) φ₀ ψ (𝒟.pullForm c Z) := by
      funext y; simp only [formRead, e1, e3]
    rwa [e]

/-- **The continuity of a form** at a point of `S_a` is that of its pull-back. -/
theorem formCont_proj_iff (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w)
    (hZ : ∀ z ∉ nodalPts (𝒟.glueC c X.j agreesOn_j), JW.IsAnti Z z) (hp : p ∈ 𝒟.dom c)
    (hn : p ∉ nodalPts X) :
    FormCont (X := 𝒟.glueC c X.j agreesOn_j) w Z (𝒟.proj c p) ↔
      FormCont (X := X) (fun p => w (𝒟.proj c p)) (𝒟.pullForm c Z) p := by
  have key : ∀ (φ : OpenPartialHomeomorph X.S ℂ) (hd : φ.source ⊆ 𝒟.dom c)
      (hi : InjOn (𝒟.proj c) φ.source), P1soHolChart X φ → p ∈ φ.source →
      ∀ ψ : OpenPartialHomeomorph Q E, (ContinuousAt
        (formRead (X := 𝒟.glueC c X.j agreesOn_j) w (pushChart φ hd hi) ψ Z) (𝒟.proj c p) ↔
          ContinuousAt (formRead (X := X) (fun p => w (𝒟.proj c p)) φ ψ (𝒟.pullForm c Z)) p) := by
    intro φ hd hi hφ hpφ ψ
    refine (GluingRel.continuousAt_iff_comp_proj (G := 𝒟.plumb c) hp).trans (continuousAt_congr ?_)
    filter_upwards [φ.open_source.mem_nhds hpφ] with q hq
    exact formRead_pushChart hd hi hφ w ψ Z hq
  constructor
  · intro h
    obtain ⟨φ₀, hφ₀, hp₀, -⟩ := p1so_exists_holChart X p
    obtain ⟨φ, hφ, hpφ, hd, hi, -, -, -⟩ := exists_small_chart hφ₀ hp hp₀
    have h1 := h.all (X := 𝒟.glueC c X.j agreesOn_j) hw (eventually_anti_proj hZ hp hn)
      (pushChart_hol hd hi agreesOn_j (k := X.j) hφ)
      (by rw [pushChart_source]; exact ⟨p, hpφ, rfl⟩) (HolAtlas.chartAt_mem _)
      (mem_chart_source E (w (𝒟.proj c p)))
    exact ⟨φ, hφ, hpφ, _, HolAtlas.chartAt_mem _, mem_chart_source E _,
      (key φ hd hi hφ hpφ _).1 h1⟩
  · rintro ⟨φ₀, hφ₀, hp₀, ψ, hψ, hy, h⟩
    obtain ⟨φ, hφ, hpφ, hd, hi, e1, e2, e3⟩ := exists_small_chart hφ₀ hp hp₀
    refine ⟨pushChart φ hd hi, pushChart_hol hd hi agreesOn_j (k := X.j) hφ,
      by rw [pushChart_source]; exact ⟨p, hpφ, rfl⟩, ψ, hψ, hy, (key φ hd hi hφ hpφ ψ).2 ?_⟩
    have e : formRead (X := X) (fun p => w (𝒟.proj c p)) φ ψ (𝒟.pullForm c Z) =
        formRead (X := X) (fun p => w (𝒟.proj c p)) φ₀ ψ (𝒟.pullForm c Z) := by
      funext y; simp only [formRead, e1, e3]
    rwa [e]

/-- **The class `(k, δ)` of a form** at a remaining nodal point of `S_a` is that of its
pull-back. -/
theorem formEnd_proj_iff (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w)
    (hZ : ∀ z ∉ nodalPts (𝒟.glueC c X.j agreesOn_j), JW.IsAnti Z z) (hp : p ∈ 𝒟.dom c) :
    FormEnd (X := 𝒟.glueC c X.j agreesOn_j) w k δ Z (𝒟.proj c p) ↔
      FormEnd (X := X) (fun p => w (𝒟.proj c p)) k δ (𝒟.pullForm c Z) p := by
  have key : ∀ (φ : OpenPartialHomeomorph X.S ℂ) (hd : φ.source ⊆ 𝒟.dom c)
      (hi : InjOn (𝒟.proj c) φ.source), P1soHolChart X φ → p ∈ φ.source → φ p = 0 →
      ∀ ψ : OpenPartialHomeomorph Q E, (P1WiEnd k δ
        (polarRead (X := 𝒟.glueC c X.j agreesOn_j) w (pushChart φ hd hi) ψ Z) ↔
          P1WiEnd k δ (polarRead (X := X) (fun p => w (𝒟.proj c p)) φ ψ (𝒟.pullForm c Z))) := by
    intro φ hd hi hφ hpφ h0 ψ
    obtain ⟨s, hs⟩ := exists_polar_mem hpφ h0 (φ.open_source.mem_nhds hpφ)
    have e : ∀ q : ℝ × ℝ, s ≤ q.1 → polarRead (X := 𝒟.glueC c X.j agreesOn_j) w
        (pushChart φ hd hi) ψ Z q =
          polarRead (X := X) (fun p => w (𝒟.proj c p)) φ ψ (𝒟.pullForm c Z) q := fun q hq =>
      polarRead_pushChart hd hi hφ w ψ Z (hs q hq).1
    exact ⟨fun h => h.congr (s₁ := s) fun q hq => e q hq,
      fun h => h.congr (s₁ := s) fun q hq => (e q hq).symm⟩
  constructor
  · intro h
    obtain ⟨φ₀, hφ₀, hp₀, h0₀⟩ := p1so_exists_holChart X p
    obtain ⟨φ, hφ, hpφ, hd, hi, e1, -, -⟩ := exists_small_chart hφ₀ hp hp₀
    have h0 : φ p = 0 := by rw [e1]; exact h0₀
    have h1 := h.all (X := 𝒟.glueC c X.j agreesOn_j) hw
      (eventually_anti_node (X := 𝒟.glueC c X.j agreesOn_j) hZ _)
      (pushChart_hol hd hi agreesOn_j (k := X.j) hφ)
      (by rw [pushChart_source]; exact ⟨p, hpφ, rfl⟩) ((pushChart_proj hd hi hpφ).trans h0)
      (HolAtlas.chartAt_mem _) (mem_chart_source E (w (𝒟.proj c p)))
    exact ⟨φ, hφ, hpφ, h0, _, HolAtlas.chartAt_mem _, mem_chart_source E _,
      (key φ hd hi hφ hpφ h0 _).1 h1⟩
  · rintro ⟨φ₀, hφ₀, hp₀, h0₀, ψ, hψ, hy, h⟩
    obtain ⟨φ, hφ, hpφ, hd, hi, e1, e2, e3⟩ := exists_small_chart hφ₀ hp hp₀
    have h0 : φ p = 0 := by rw [e1]; exact h0₀
    refine ⟨pushChart φ hd hi, pushChart_hol hd hi agreesOn_j (k := X.j) hφ,
      by rw [pushChart_source]; exact ⟨p, hpφ, rfl⟩, (pushChart_proj hd hi hpφ).trans h0,
      ψ, hψ, hy, (key φ hd hi hφ hpφ h0 ψ).2 ?_⟩
    have e : polarRead (X := X) (fun p => w (𝒟.proj c p)) φ ψ (𝒟.pullForm c Z) =
        polarRead (X := X) (fun p => w (𝒟.proj c p)) φ₀ ψ (𝒟.pullForm c Z) := by
      funext y; simp only [polarRead, paramRead, e2, e3]
    rwa [e]

/-- **The class of a form at a point of `S_a`** is that of its pull-back. -/
theorem formClassAt_proj_iff (hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w)
    (hZ : ∀ z ∉ nodalPts (𝒟.glueC c X.j agreesOn_j), JW.IsAnti Z z) (hp : p ∈ 𝒟.dom c) :
    FormClassAt (X := 𝒟.glueC c X.j agreesOn_j) w k δ Z (𝒟.proj c p) ↔
      FormClassAt (X := X) (fun p => w (𝒟.proj c p)) k δ (𝒟.pullForm c Z) p := by
  have h := proj_mem_nodalPts_iff (𝒟 := 𝒟) hp
  by_cases hn : p ∈ nodalPts X
  · have hn' := h.2 hn
    exact ⟨fun h1 => ⟨fun h2 => absurd hn h2, fun _ => (formEnd_proj_iff hw hZ hp).1 (h1.2 hn')⟩,
      fun h1 => ⟨fun h2 => absurd hn' h2, fun _ => (formEnd_proj_iff hw hZ hp).2 (h1.2 hn)⟩⟩
  · have hn' := fun h' => hn (h.1 h')
    exact ⟨fun h1 => ⟨fun _ => (formReg_proj_iff hw hZ hp hn).1 (h1.1 hn'), fun h2 => absurd h2 hn⟩,
      fun h1 => ⟨fun _ => (formReg_proj_iff hw hZ hp hn).2 (h1.1 hn), fun h2 => absurd h2 hn'⟩⟩

end Classes

/-! ## 4. The transition maps and the neck coordinates -/

/-- **The differential of `z ↦ c / z`** in the disc coordinates. -/
lemma areaMD_trans (h : 𝒟.RelAt c x p q) (v : E2) :
    X.areaMD (𝒟.chart (partner x)) q
      (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans c x) p v) =
        -(c.at' x) / (𝒟.chart x p) ^ 2 * X.areaMD (𝒟.chart x) p v := by
  have hq : 𝒟.trans c x p = q := h.eq_trans.symm
  have hz := h.chart_ne_zero
  have a0 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝒟.chart (partner x)) (𝒟.trans c x p) := by
    rw [hq]; exact (contMDiffAt_chart h.2.2.1.1).mdifferentiableAt (by simp)
  have a1 := mfderiv_comp p a0 ((contMDiffAt_trans h).mdifferentiableAt (by simp))
  have d1 : HasDerivAt (fun z : ℂ => c.at' x / z) (-(c.at' x) / (𝒟.chart x p) ^ 2)
      (𝒟.chart x p) := by
    have := ((hasDerivAt_id (𝒟.chart x p)).inv hz).const_mul (c.at' x)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · simp only [id_eq]; ring
    · exact div_eq_mul_inv _ _
  have d2 : HasFDerivAt (fun z : ℂ => c.at' x / z) _ (𝒟.chart x p) :=
    d1.hasFDerivAt.restrictScalars ℝ
  have a2 := d2.hasMFDerivAt.comp p
    ((contMDiffAt_chart h.2.1.1).mdifferentiableAt (by simp)).hasMFDerivAt
  have a3 : (𝒟.chart (partner x) ∘ 𝒟.trans c x) =ᶠ[𝓝 p]
      ((fun z : ℂ => c.at' x / z) ∘ 𝒟.chart x) := by
    filter_upwards [eventually_relAt_trans h] with r hr
    rw [comp_apply, comp_apply, eq_div_iff hr.chart_ne_zero, mul_comm]
    exact hr.2.2.2
  rw [a3.mfderiv_eq, a2.mfderiv, hq] at a1
  have := congrArg (fun L => L v) a1
  refine this.symm.trans ?_
  let L : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (-(c.at' x) / (𝒟.chart x p) ^ 2)).restrictScalars ℝ
  change L (X.areaMD (𝒟.chart x) p v) = _
  change X.areaMD (𝒟.chart x) p v • (-(c.at' x) / (𝒟.chart x p) ^ 2) = _
  rw [smul_eq_mul, mul_comm]

/-- The projection is invariant under the transition maps, to first order. -/
lemma dproj_trans (h : 𝒟.RelAt c x p q) (v : E2) :
    (𝒟.plumb c).dproj q (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans c x) p v) =
      (𝒟.plumb c).dproj p v := by
  have hq : 𝒟.trans c x p = q := h.eq_trans.symm
  have a0 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.proj c) (𝒟.trans c x p) := by
    rw [hq]; exact GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) h.symm.mem_dom
  have a1 := mfderiv_comp p a0 ((contMDiffAt_trans h).mdifferentiableAt (by simp))
  have a3 : (𝒟.proj c ∘ 𝒟.trans c x) =ᶠ[𝓝 p] 𝒟.proj c := by
    filter_upwards [eventually_relAt_trans h] with r hr using hr.proj_eq.symm
  rw [a3.mfderiv_eq, hq] at a1
  exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) a1).symm

/-- The two coordinates of a neck agree on a neighbourhood of the circle `|z| = |c|`. -/
lemma neckMap_partner_of_lt_one (h0 : c.at' x ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    𝒟.neckMap c x z = 𝒟.neckMap c (partner x) (c.at' x / z) := by
  have h1 := norm_pos_iff.2 hz0
  have h2 := norm_pos_iff.2 h0
  have h3 : ‖c.at' (partner x)‖ < ‖c.at' x / z‖ := by
    rw [c.at_partner, norm_div, lt_div_iff₀ h1]; nlinarith
  rw [neckMap_of_lt h3]
  by_cases h4 : ‖c.at' x‖ ≤ ‖z‖
  · exact neckMap_eq_of_lt_one h0 h4 hz
  · exact if_neg fun h5 => h4 h5.le

/-- The neck coordinate near a point of the disc at `x`. -/
lemma dneckMap_of_lt {z : ℂ} (h : ‖c.at' x‖ < ‖z‖) (hz : ‖z‖ ≤ 1) (v : ℂ) :
    𝒟.dneckMap c x z v = (𝒟.plumb c).dproj (𝒟.pt x z) (Dsymm (𝒟.chart x) z v) := by
  have h1 := (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) (pt_mem_dom h hz)).hasMFDerivAt.comp
    z ((contMDiffAt_pt hz).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun T : ℂ →L[ℝ] E2 => T v)
    (((neckMap_eventuallyEq_left h).mfderiv_eq).trans h1.mfderiv)

/-- **`∂_s` at the two ends of a neck are opposite**: the vector with the coordinate `-2πz` at `x`
has the coordinate `2π c/z` at the partner. -/
lemma dneckMap_partner (h0 : c.at' x ≠ 0) {z : ℂ} (h : ‖c.at' x‖ ≤ ‖z‖) (hz : ‖z‖ < 1)
    (r : ℂ) :
    𝒟.dneckMap c x z (r * z) = 𝒟.dneckMap c (partner x) (c.at' x / z) (-(r * (c.at' x / z))) := by
  have h2 := norm_pos_iff.2 h0
  have h1 := h2.trans_le h
  have hz0 := norm_pos_iff.1 h1
  have h3 : ‖c.at' x / z‖ ≤ 1 := by rw [norm_div, div_le_one h1]; exact h
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟.neckMap c (partner x)) (c.at' x / z) :=
    (contMDiffAt_neckMap (by rwa [c.at_partner]) (by
      rw [c.at_partner, norm_div, le_div_iff₀ h1]; nlinarith) h3).mdifferentiableAt (by simp)
  let L : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (c.at' x * (-(z ^ 2)⁻¹))).restrictScalars ℝ
  have d1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => c.at' x / w) z L := by
    have : HasDerivAt (fun w : ℂ => c.at' x / w) (c.at' x * (-(z ^ 2)⁻¹)) z := by
      simp only [div_eq_mul_inv]; exact (hasDerivAt_inv hz0).const_mul _
    exact (this.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have e : 𝒟.neckMap c x =ᶠ[𝓝 z] 𝒟.neckMap c (partner x) ∘ fun w : ℂ => c.at' x / w := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz,
      isOpen_ne.mem_nhds hz0] with w hw hw0 using neckMap_partner_of_lt_one h0 hw0 hw
  have h4 := congrArg (fun T : ℂ →L[ℝ] E2 => T (r * z))
    ((e.mfderiv_eq).trans (hd.hasMFDerivAt.comp z d1).mfderiv)
  refine h4.trans (congrArg (𝒟.dneckMap c (partner x) (c.at' x / z)) ?_)
  change r * z * (c.at' x * (-(z ^ 2)⁻¹)) = _
  field_simp

end SmallDiskStructure

end GWMemoir.General
