import GWMemoir.General.RegularityMaps
import GWMemoir.General.LiftedFamily

/-!
# The class of a section from the class of the map `exp_u(η)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (3), (5) and Section 4.2.

If `u` and `exp_u(η)` are of class `(k, δ)` and the vectors `η(z)` are shorter than a radius `ε` for which
`(p, v) ↦ (p, exp_p(v))` is a diffeomorphism of `{|v| < ε}` onto a neighbourhood of the diagonal (`ExpRadius`),
then `η` is of class `(k, δ)`.  This is the converse of `mapClass_expMap`.

In Definition 3.6 the maps `exp_p` are embeddings of the domains `O_p`; in `LocalAddition` they are embeddings of
topological spaces.  That the inverse of `exp_p` is smooth along the vectors in use is expressed by the condition
`GoodData.IsWithinExpRadius`.  It is used in addition to `GoodData.IsShort`, which concerns only the complex linear
part of the derivative of `exp_p`.  On a closed manifold both conditions hold after `U` has been replaced by a
smaller neighbourhood.

## Main results

* **`secClass_of_mapClass_expMap`**: the class of `η` from the class of `exp_u(η)`.
* `GoodData.IsWithinExpRadius`; **`exists_goodData_isShort_isWithinExpRadius`**: such good data exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The class of the section -/

section Log

variable {L : LocalAddition E Q} {g : RiemMetric E Q}

variable {n : ℕ} {X : NodalSurface n} {w : X.S → Q} {ζ : Section E X} {k : ℕ} {δ : ℝ}

/-- **The class of `ζ` from the class of `exp_w(ζ)`**, for sections `ζ` shorter than the radius `ε`. -/
theorem secClass_of_mapClass_expMap (ρ : ExpRadius L g) (hk : 3 ≤ k) (hw : MapClass (E := E) k δ w)
    (hζ : ∀ z, metricNorm g (vecAt w ζ z) < ρ.ε) (h : MapClass (E := E) k δ (expMap L w ζ)) :
    SecClass k δ w ζ := fun y => by
  set e := chartAt E (w y)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem (w y)
  have hy : w y ∈ e.source := mem_chart_source E (w y)
  set e' := chartAt E (expMap L w ζ y)
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem _
  have hy' : expMap L w ζ y ∈ e'.source := mem_chart_source E _
  refine ⟨e, he, hy, ?_⟩
  set T := tangentChart e he
  have hlog : ∀ z, ρ.log (w z, expMap L w ζ z) = vecAt w ζ z := fun z => ρ.log_ex (hζ z)
  have hmem : ∀ z, (w z, expMap L w ζ z) ∈ ρ.pair.target := fun z => ρ.mem_target (hζ z)
  set F : E × E → E := fun p => (T (ρ.log (e.symm p.1, e'.symm p.2))).2 with hF
  have h1 : PtClass k δ (fun z => (e (w z), e' (expMap L w ζ z))) y :=
    (hw.read hk he hy).pair (h.read hk he' hy')
  set p₀ : E × E := (e (w y), e' (expMap L w ζ y)) with hp₀
  have hinv : (e.symm p₀.1, e'.symm p₀.2) = (w y, expMap L w ζ y) :=
    Prod.ext (e.left_inv hy) (e'.left_inv hy')
  have hc : ContinuousAt (fun p : E × E => (e.symm p.1, e'.symm p.2)) p₀ :=
    ((e.continuousAt_symm (e.map_source hy)).comp (f := Prod.fst) continuousAt_fst).prodMk
      ((e'.continuousAt_symm (e'.map_source hy')).comp (f := Prod.snd) continuousAt_snd)
  have hc2 : ContinuousAt (fun p : E × E => (ρ.log (e.symm p.1, e'.symm p.2)).proj) p₀ := by
    have h2 : ContinuousAt ρ.log (e.symm p₀.1, e'.symm p₀.2) := by
      rw [hinv]; exact (ρ.contMDiffAt_log (hmem y)).continuousAt
    exact continuous_proj'.continuousAt.comp
      (ContinuousAt.comp (g := ρ.log) (f := fun p : E × E => (e.symm p.1, e'.symm p.2)) h2 hc)
  have h2 : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ F p := by
    filter_upwards [(e.open_target.prod e'.open_target).mem_nhds
        (⟨e.map_source hy, e'.map_source hy'⟩ : p₀ ∈ e.target ×ˢ e'.target),
      hc.preimage_mem_nhds (ρ.pair.open_target.mem_nhds (by rw [hinv]; exact hmem y)),
      hc2.preimage_mem_nhds (e.open_source.mem_nhds (by
        rw [hinv, hlog]; exact hy))] with p hp hp1 hp2
    have a1 : ContMDiffAt 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun p : E × E => (e.symm p.1, e'.symm p.2)) p := by
      refine ContMDiffAt.prodMk ?_ ?_
      · exact ContMDiffAt.comp (g := e.symm) p (contMDiffAt_symm_of_mem_maximalAtlas he hp.1)
          contDiff_fst.contMDiff.contMDiffAt
      · exact ContMDiffAt.comp (g := e'.symm) p (contMDiffAt_symm_of_mem_maximalAtlas he' hp.2)
          contDiff_snd.contMDiff.contMDiffAt
    have a2 := ContMDiffAt.comp (g := ρ.log) p (ρ.contMDiffAt_log hp1) a1
    have a3 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (fun x => vecCoord e x)
        (ρ.log (e.symm p.1, e'.symm p.2)) :=
      (contMDiffOn_vecCoord he).contMDiffAt ((isOpen_over e).mem_nhds hp2)
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun x => vecCoord e x) p a3 a2)
  refine (h1.comp hk h2).congr ?_
  filter_upwards [hw.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy),
    h.continuous.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hy')] with z hz hz'
  have e1 : (e.symm (e (w z)), e'.symm (e' (expMap L w ζ z))) = (w z, expMap L w ζ z) :=
    Prod.ext (e.left_inv hz) (e'.left_inv hz')
  change (T (ρ.log (e.symm (e (w z)), e'.symm (e' (expMap L w ζ z))))).2 = _
  rw [e1, hlog]
  rfl

end Log

/-! ## 2. Good data within the radius of the exponential map -/

variable {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable (D : GoodData α)

/-- **The sections in `U` are within the radius of the exponential map**: there is `ε > 0` such that
`(p, v) ↦ (p, exp_p(v))` is a diffeomorphism of `{|v| < ε}` onto a neighbourhood of the diagonal, and
`|η(z)| < ε` for `η ∈ U` and all `z ∈ S`. -/
def IsWithinExpRadius : Prop :=
  ∃ ρ : ExpRadius D.L D.g, ∀ v ∈ D.U, ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε

/-- After `U` is replaced by a smaller neighbourhood the sections in `U` are short and within the radius of the
exponential map. -/
theorem exists_isShort_isWithinExpRadius (D : GoodData α) [CompactSpace Q] [T2Space Q] (J : AlmostComplexStructure E Q) :
    ∃ D' : GoodData α, D'.IsShort J ∧ D'.IsWithinExpRadius := by
  obtain ⟨ρ, hρ⟩ := exists_radius_transportUnits J D.L D.g
  have hsub : Tendsto (fun v : D.centre.sections 0 => v.1) (𝓝 0) (𝓝 (0 : _)) :=
    (continuous_subtype_val (p := fun x => x ∈ D.A.sectionSpace δ D.centre.pos.le
      D.centre.mono)).tendsto (0 : D.centre.sections 0)
  have e1 := hsub.eventually (HolAtlas.eventually_vecAt_mem (A := D.A) (h0 := D.centre.pos.le)
    (hmono := D.centre.mono) α.continuous
    (isOpen_lt (continuous_metricNorm D.g) (continuous_const (y := ρ.ε))) fun z => by
      rw [mem_setOf_eq, metricNorm_zero]; exact ρ.pos)
  have e2 : ∀ᶠ v in 𝓝 (0 : D.centre.sections 0),
      ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε := e1.mono fun v hv z =>
    hv _ (D.centre.isContSection_sec v) (D.centre.isRep_sec v) z
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 e2
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  have key : ∀ v : D.centre.sections 0, (∀ g : StableMap.Iso α α, D.centre.act g 0 v ∈ V) →
      ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ρ.ε := fun v hv z => by
    have h5 : D.centre.act (1 : StableMap.Iso α α) 0 v = v := D.centre.push_refl v
    exact hV v (h5 ▸ hv 1) z
  let U' : Set (D.centre.sections 0) := D.U ∩ ⋂ g : StableMap.Iso α α, D.centre.act g 0 ⁻¹' V
  refine ⟨D.restrict U'
    (D.isOpen_U.inter (isOpen_iInter_of_finite fun g => hVo.preimage (D.centre.act g 0).continuous))
    ⟨D.zero_mem_U, mem_iInter.2 fun g => by rw [mem_preimage, map_zero]; exact h0V⟩
    inter_subset_left (fun g v hv => ⟨D.invariant_U g v hv.1, mem_iInter.2 fun g' => ?_⟩),
    ⟨ρ.ε, hρ, fun v hv z => key v (fun g => mem_iInter.1 hv.2 g) z⟩,
    ⟨ρ, fun v hv z => key v (fun g => mem_iInter.1 hv.2 g) z⟩⟩
  have h4 : D.centre.act (g' * g) 0 v ∈ V := mem_iInter.1 hv.2 (g' * g)
  have h5 : D.centre.act (g' * g) 0 v = D.centre.act g' 0 (D.centre.act g 0 v) :=
    D.centre.push_trans D.centre D.centre g.φ g.comm g'.φ g'.comm v
  rwa [h5] at h4

end GoodData

/-- **Good data with short sections within the radius of the exponential map exist** for every stable map with a
smooth map into a closed manifold, under the hypotheses of Lemma 3.7 (Proposition 2.7 and Theorem 2.13 of the
memoir). -/
theorem exists_goodData_isShort_isWithinExpRadius [CompactSpace Q] [T2Space Q] (h27 : Prop_2_7 Unit)
    (h213 : Theorem_2_13 Unit .exponential) (α : StableMap om m 3 (δ 0))
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) (J : AlmostComplexStructure E Q) :
    ∃ D : GoodData α, D.IsShort J ∧ D.IsWithinExpRadius :=
  let ⟨D⟩ := exists_goodData h27 h213 α hu h0 hmono hlt
  D.exists_isShort_isWithinExpRadius J

end GWMemoir.General
