import GWMemoir.Torus4ZL4
import GWMemoir.TorusIntegralGlue
import GWMemoir.TorusUnitForm
import GWMemoir.TorusMaps
import Polyfold.Chapter15.EmbeddedSubmanifolds

/-!
# The torus as an M-polyfold: tangent vectors, graph charts of open sets, and `∫ α`

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), §9.1 (pp. 397–411) for submanifolds and their
tangent spaces and §9.5 (pp. 435–439) for the integrals, for the torus `Q = E/Λ` with the constant
sc-structure.

* `g1wTP L`: the M-polyfold of `Q`; `g1wTCh m`: its chart at `m`, a translation of a lift;
  `isSmoothSubmanifold_g1wTP`: the open subsets of `Q` are smooth submanifolds.
* `g1wTVec m v`: the tangent vector of `Q` at `m` which the charts read as `v ∈ E`
  (`chartVec_g1wTVec`; the coordinate changes are translations).
* `g1wTGraph`: a graph chart of an open `V ⊆ Q` inside a chart, with coordinates a linear
  isomorphism `ψ : E ≅ ℝⁿ`; its frame is `g1wTVec m (ψ⁻¹ e_j)`.
* `g1wTInt L b α`: **the integral `∫_Q α`** of an `n`-form `α` on `Q` for the orientation of an
  orthonormal basis `b` of `E`: `∫_D α_{π e}(b₁, …, bₙ) de` over the fundamental domain `D` of `Λ`,
  with Lebesgue measure.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.MPolyfold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) [Fact L.Cocompact]

/-! ### The M-polyfold of the torus -/

/-- **The torus `Q = E/Λ` as an M-polyfold**, with the constant sc-structure. -/
abbrev g1wTP : MPolyfold (TorusQ L) := manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) (Homeomorph.refl _)

/-- The chart of `Q` at `m`. -/
abbrev g1wTCh (m : TorusQ L) : MChart (TorusQ L) :=
  manifoldChart 𝓘(ℝ, E) (Homeomorph.refl _) (chartAt E m)

/-- The coordinate of the chart of `Q` at `m`, as a map to `E`. -/
def g1wTCo (m : TorusQ L) : TorusQ L → E := torusChart L m

theorem isChart_g1wTCh (m : TorusQ L) : (g1wTP L).IsChart (g1wTCh L m) :=
  isChart_manifoldChart_chartAt (Homeomorph.refl _) m

theorem mem_g1wTCh (m : TorusQ L) : m ∈ (g1wTCh L m).source :=
  mem_manifoldChart_chartAt_source (I := 𝓘(ℝ, E)) (Homeomorph.refl (TorusQ L)) m

/-- **The chart at `π e₀` is a translation of the lift near `e₀`.** -/
theorem g1wTCh_pi_near {e₀ e : E} (h : ‖e - e₀‖ < 1 / 4) :
    torusPi L e ∈ (g1wTCh L (torusPi L e₀)).source ∧
      g1wTCo L (torusPi L e₀) (torusPi L e) =
        e + (torusLift L (torusPi L e₀) - e₀) :=
  torus_chart_pi_near L h

/-- The chart inverts `π`. -/
theorem g1wTCh_pi {m y : TorusQ L} (hy : y ∈ (g1wTCh L m).source) :
    torusPi L (g1wTCo L m y) = y :=
  (torus_chart_spec L m y hy).2

theorem isOpen_g1wTCh_O (m : TorusQ L) : IsOpen ((g1wTCh L m).model.O : Set E) :=
  (chartAt E m).isOpen_extend_target (I := 𝓘(ℝ, E))

theorem isRelOpen_g1wTCh (m : TorusQ L) : IsRelOpenInQuadrant (g1wTCh L m).model.E
    (g1wTCh L m).model.C (g1wTCh L m).model.O :=
  ⟨isPartialQuadrant_univ _, _, isOpen_g1wTCh_O L m, (inter_univ _).symm⟩

theorem isCornerChart_g1wTCh (m : TorusQ L) : (g1wTCh L m).IsCornerChart :=
  ⟨E, inferInstance, inferInstance, inferInstance, univ, _, isRelOpen_g1wTCh L m, rfl⟩

theorem hasCornerStructure_g1wTP : (g1wTP L).HasCornerStructure :=
  hasCornerStructure_iff.2 fun m =>
    ⟨g1wTCh L m, isChart_g1wTCh L m, mem_g1wTCh L m, isCornerChart_g1wTCh L m⟩

/-- **The open subsets of the torus are smooth submanifolds.** -/
theorem isSmoothSubmanifold_g1wTP {V : Set (TorusQ L)} (hV : IsOpen V) :
    (g1wTP L).IsSmoothSubmanifold V := by
  have h := (hasCornerStructure_g1wTP L).isSmoothSubmanifold_univ
  intro a ha
  obtain ⟨W, hW, haW, s, hs, himg⟩ := h.inter_isOpen hV a ⟨mem_univ a, ha⟩
  exact ⟨W, hW, haW, s, hs, by rw [himg, univ_inter]⟩

theorem mem_levelSet_g1wTP (m : TorusQ L) (k : ℕ) : m ∈ (g1wTP L).levelSet k := by
  rw [manifoldMPolyfold_levelSet]; exact mem_univ m

/-! ### The tangent vectors -/

theorem exists_g1wTVec (m : TorusQ L) (v : E) : ∃ α : (g1wTP L).TangentSpace,
    (g1wTP L).levelVal 1 ((g1wTP L).tangentProj α) = m ∧
      chartVec (isChart_g1wTCh L m) α = v := by
  have hm1 := mem_levelSet_g1wTP L m 1
  have hb := (g1wTP L).toBase_levelLift (isChart_g1wTCh L m) (mem_g1wTCh L m) hm1
  have hT : (v : (g1wTCh L m).model.E 0) ∈ Polyfold.tangentSpace (g1wTCh L m).model.E
      (g1wTCh L m).model.C (g1wTCh L m).model.O (levelLift (g1wTCh L m) 1 m) := by
    rw [tangentSpace_relOpen (isRelOpen_g1wTCh L m) (by
      change (g1wTCh L m).model.E.toBase 1 _ ∈ (g1wTCh L m).model.O
      rw [hb]; exact (g1wTCh L m).mapsTo_model _ (mem_g1wTCh L m))]
    exact mem_univ _
  obtain ⟨α, hα, hv⟩ := exists_tangentChartMap_eq (isChart_g1wTCh L m) (mem_g1wTCh L m) hm1 hT
  exact ⟨α, hα, congrArg Prod.snd hv⟩

/-- **The tangent vector of the torus at `m` read as `v ∈ E` by the charts.** -/
def g1wTVec (m : TorusQ L) (v : E) : (g1wTP L).TangentSpace := (exists_g1wTVec L m v).choose

theorem levelVal_g1wTVec (m : TorusQ L) (v : E) :
    (g1wTP L).levelVal 1 ((g1wTP L).tangentProj (g1wTVec L m v)) = m :=
  (exists_g1wTVec L m v).choose_spec.1

/-- The coordinate change of two charts of the torus is a translation near every point. -/
theorem hasFDerivAt_g1wTCh {m m' y : TorusQ L} (h : y ∈ (g1wTCh L m).source)
    (h' : y ∈ (g1wTCh L m').source) :
    HasFDerivAt (fun z : E => g1wTCo L m' ((torusChart L m).symm z))
      (ContinuousLinearMap.id ℝ E) (g1wTCo L m y) := by
  obtain ⟨k, hk⟩ := torus_trans_eq L m m'
  have hmem : (g1wTCo L m y) ∈ ((torusChart L m).symm ≫ₕ torusChart L m').source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨(torusChart L m).map_source h, ?_⟩
    change (torusChart L m).symm (torusChart L m y) ∈ (torusChart L m').source
    rw [(torusChart L m).left_inv h]; exact h'
  refine ((hasFDerivAt_id _).add_const k).congr_of_eventuallyEq ?_
  filter_upwards [((torusChart L m).symm ≫ₕ torusChart L m').open_source.mem_nhds hmem] with w hw
  exact hk w hw

/-- **Every chart of the torus reads `g1wTVec y v` as `v`.** -/
theorem chartVec_g1wTVec {m y : TorusQ L} (h : y ∈ (g1wTCh L m).source) (v : E) :
    chartVec (isChart_g1wTCh L m) (g1wTVec L y v) = v := by
  have hD := hasFDerivAt_g1wTCh L (mem_g1wTCh L y) h
  have key := t4zl_tangentChartMap_of_hasFDerivAt (P := g1wTP L) (Q := g1wTP L)
    isScSmoothMap_id (isChart_g1wTCh L y) (isOpen_g1wTCh_O L y) (isRelOpen_g1wTCh L y)
    (isChart_g1wTCh L m) (levelVal_g1wTVec L y v) (mem_g1wTCh L y) h hD
  rw [MPolyfold.tangentMap_id] at key
  exact key.trans (exists_g1wTVec L y v).choose_spec.2

/-- **All of `E` is tangent to an open subset of the torus.** -/
theorem chartTangent_g1wTP {V : Set (TorusQ L)} (hV : IsOpen V) {m y : TorusQ L}
    (hy : y ∈ V) (h : y ∈ (g1wTCh L m).source) :
    (g1wTP L).chartTangent (isChart_g1wTCh L m) V y = univ := by
  refine eq_univ_of_forall fun v => ⟨g1wTVec L y v, ?_, chartVec_g1wTVec L h v⟩
  have hs := (hasCornerStructure_g1wTP L).isSmoothSubmanifold_univ
  rw [show V = univ ∩ V from (univ_inter V).symm, submanifoldTangent_inter_isOpen hV hy]
  exact ⟨levelVal_g1wTVec L y v, ⟨univ, id, isOpen_univ, (by
    have hc := hasCornerStructure_iff.1 (hasCornerStructure_g1wTP L)
    exact ⟨isScSmoothMap_id, fun _ _ => mem_univ _, fun _ _ => rfl,
      fun x _ => mem_levelSet_g1wTP L x 1, fun x₀ => (isScSmoothMap_toLevelOne_of_cover x₀
        fun x => by
          obtain ⟨χ, hχ, hx, hcorner⟩ := hc x
          exact ⟨χ, hχ, hx, hcorner.isScPlusRetract⟩).2⟩), by simp⟩, mem_univ _,
    congrFun (tangentMapOn_univ (isScSmoothMap_id (P := g1wTP L)) |>.trans MPolyfold.tangentMap_id) _⟩

/-! ### Graph charts of open sets -/

section Chart

variable {n : ℕ} (ψ : E ≃L[ℝ] EuclideanSpace ℝ (Fin n))

/-- **A graph chart of an open subset of the torus** (2021 §9.5) inside the chart at `m`, with
coordinates `ψ : E ≅ ℝⁿ` and parametrization `u ↦ π(ψ⁻¹ u)`. -/
def g1wTGraph {V : Set (TorusQ L)} (hV : IsOpen V) (m : TorusQ L)
    (hVm : V ⊆ (g1wTCh L m).source) : (g1wTP L).GraphChart n V where
  φ := g1wTCh L m
  isChart := isChart_g1wTCh L m
  subset_source := hVm
  p := (ψ : E →L[ℝ] EuclideanSpace ℝ (Fin n))
  q u := torusPi L (ψ.symm u)
  q_coord y hy := by
    change torusPi L (ψ.symm (ψ (g1wTCo L m y))) = y
    rw [ψ.symm_apply_apply, g1wTCh_pi L (hVm hy)]
  L _ := (ψ.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
  measurableSet_dom := by
    have h : (fun y => ψ (g1wTCo L m y)) '' V = ψ '' ((torusChart L m) '' V) := by
      rw [image_image]; rfl
    change MeasurableSet ((fun y => ψ (g1wTCo L m y)) '' V)
    rw [h]
    exact (ψ.toHomeomorph.isOpenMap _
      ((torusChart L m).isOpen_image_of_subset_source hV hVm)).measurableSet
  p_L _ _ v := ψ.apply_symm_apply v
  range_L y hy := by
    rw [chartTangent_g1wTP L hV hy (hVm hy)]
    exact ψ.symm.surjective.range_eq
  hasFDerivWithinAt y hy := by
    have hy' := hVm hy
    have h1 : HasFDerivAt (fun z : E => g1wTCo L m (torusPi L z))
        (ContinuousLinearMap.id ℝ E) (g1wTCo L m y) :=
      hasFDerivAt_g1wTCh L hy' hy'
    have h2 : HasFDerivAt (fun u => ψ.symm u)
        (ψ.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (ψ (g1wTCo L m y)) :=
      ψ.symm.hasFDerivAt
    have h1' : HasFDerivAt (fun z : E => g1wTCo L m (torusPi L z))
        (ContinuousLinearMap.id ℝ E) (ψ.symm (ψ (g1wTCo L m y))) := by
      rw [ψ.symm_apply_apply]; exact h1
    have h3 := h1'.comp (ψ (g1wTCo L m y)) h2
    rw [ContinuousLinearMap.id_comp] at h3
    exact h3.hasFDerivWithinAt
  continuousOn_L := continuousOn_const

variable {V : Set (TorusQ L)} (hV : IsOpen V) (m : TorusQ L) (hVm : V ⊆ (g1wTCh L m).source)

theorem g1wTGraph_coord (y : TorusQ L) :
    (g1wTGraph L ψ hV m hVm).coord y = ψ (g1wTCo L m y) := rfl

theorem g1wTGraph_q (u : EuclideanSpace ℝ (Fin n)) :
    (g1wTGraph L ψ hV m hVm).q u = torusPi L (ψ.symm u) := rfl

/-- **The frame of the graph chart at `y` is `g1wTVec y (ψ⁻¹ e_j)`.** -/
theorem g1wTGraph_tvec {y : TorusQ L} (hy : y ∈ V) (j : Fin n) :
    (g1wTGraph L ψ hV m hVm).tvec y j =
      g1wTVec L y (ψ.symm (EuclideanSpace.single j 1)) := by
  have h := (g1wTGraph L ψ hV m hVm).tvec_spec hy j
  refine chartVec_injOn (isChart_g1wTCh L m) (hVm hy) (levelVal_tangentProj_of_mem h.1)
    (levelVal_g1wTVec L y _) ?_
  exact h.2.trans (chartVec_g1wTVec L (hVm hy) _).symm

end Chart

/-! ### The integral of a form over the torus -/

section Integral

variable [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- **`∫_Q α`** for an `n`-form `α` on the torus `Q = E/Λ`, oriented by the orthonormal basis `b` of
`E`: the integral of the coefficient `e ↦ α_{π e}(b₁, …, bₙ)` over the fundamental domain of `Λ`,
with Lebesgue measure. -/
def g1wTInt (b : OrthonormalBasis (Fin n) ℝ E) (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) n) : ℝ :=
  ∫ e in torusDomain L Fact.out, α (torusPi L e) (fun j => b j)

end Integral

end GWMemoir
