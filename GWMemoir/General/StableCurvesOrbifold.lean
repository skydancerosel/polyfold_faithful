import GWMemoir.General.StableCurvesTopology
import GWMemoir.General.StableCurvesTransitions
import GWMemoir.General.OrbifoldFromTransitions
import GWMemoir.General.TopologyFaithful
import GWMemoir.General.EvaluationMaps

/-!
# The space of stable noded Riemann surfaces as an orbifold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (the space `M̄_{g,m}`), §2.1, Theorem 2.2,
Proposition 2.7, Theorems 2.13–2.16 and 2.19.

There are no hypotheses: the properties of the topology of Theorem 2.2 which are used (Hausdorff, second countable) and the
existence of the universal families are proved in `StableCurvesTopology`.

* `LocalFamily.actionCLM`: the linear action on `N × E`; **`isZhouAt_uniformizer`**: an automorphism which acts
  trivially on the tangent space at a point of `O` acts trivially on `O`.
* **`stableCurves_orbifoldData`**: the uniformizing families define a polyfold structure on the set of isomorphism
  classes, with finite-dimensional models.
* **`stableCurvesOrbitHomeomorph`**: its topology is that of Theorem 2.2.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.MPolyfold

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface

variable {L : Type} {κ : GluingProfile} {α : MarkedSurface L}

/-! ## 1. The condition (ZHOU) -/

/-- **The linear action of an automorphism on `N × E`.** -/
def LocalFamily.actionCLM (F : LocalFamily α) (g : α.Aut) : F.Param →L[ℝ] F.Param :=
  LinearMap.toContinuousLinearMap
    { toFun := F.act g
      map_add' := fun x y => Prod.ext (map_add (mapN g.1 F.𝒟 F.𝒟) x.1 y.1) (map_add (F.𝔡.ρ g) x.2 y.2)
      map_smul' := fun r x => Prod.ext
        (by change mapN g.1 F.𝒟 F.𝒟 (r • x.1) = r • mapN g.1 F.𝒟 F.𝒟 x.1
            exact ((mapN g.1 F.𝒟 F.𝒟).restrictScalars ℝ).map_smul r x.1)
        (((F.𝔡.ρ g).restrictScalars ℝ).map_smul r x.2) }

lemma LocalFamily.actionCLM_apply (F : LocalFamily α) (g : α.Aut) (x : F.Param) : F.actionCLM g x = F.act g x := rfl

/-- **An automorphism which fixes a point of `O` and its tangent space acts trivially on `O`.** -/
theorem IsUniformizing.isZhouAt_uniformizer {F : LocalFamily α} (h : IsUniformizing κ F)
    (y : h.uniformizer.P.SmoothLevel) : h.uniformizer.IsZhouAt y := by
  intro g _ hT'
  suffices hact : ∀ u : F.Param, F.act (show F.CurveGrp from g).down u = u by
    exact Eventually.of_forall fun q => ULift.ext _ _ (Subtype.ext (hact _))
  intro u
  let χ := saURetractChart F.isScRetract_O 0
  have hχ : h.uniformizer.P.IsChart χ := F.curvePolyfold.isChart_of_mem (mem_singleton _)
  let x₀ := h.uniformizer.P.levelVal 1 (h.uniformizer.P.smoothIncl y 1)
  have hx₀ : x₀ ∈ h.uniformizer.P.levelSet 1 := (h.uniformizer.P.smoothIncl y 1).2
  set X : (ScBanach.const F.Param) 1 := levelLift χ 1 x₀
  have hXb : (ScBanach.const F.Param).toBase 1 X = (h.curvePar x₀).1 :=
    h.uniformizer.P.toBase_levelLift hχ (mem_univ _) hx₀
  have hline : ∀ᶠ t in 𝓝 (0 : ℝ), (ScBanach.const F.Param).toBase 1 (X + t • (u : (ScBanach.const F.Param) 1)) ∈ F.O := by
    have e : ∀ t : ℝ, (ScBanach.const F.Param).toBase 1 (X + t • (u : (ScBanach.const F.Param) 1)) =
        (h.curvePar x₀).1 + t • u := fun t => by
      rw [map_add, map_smul, hXb]; rfl
    have hc : Continuous fun t : ℝ => (h.curvePar x₀).1 + t • u :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : F.O ∈ 𝓝 ((h.curvePar x₀).1 + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]; exact F.isOpen_O.mem_nhds (h.curvePar x₀).2
    filter_upwards [hc.continuousAt.preimage_mem_nhds h0] with t ht
    rw [e]; exact ht
  have hu : (X, u) ∈ retractTangent χ.model.E χ.model.C χ.model.O :=
    mem_retractTangent_of_line F.isScRetract_O hline
  let ξ : h.uniformizer.P.TangentSpace := TangentSpace.mk (TangentPre.ofVec hχ hu)
  have hξ : ξ ∈ h.uniformizer.P.tangentFiber (h.uniformizer.P.smoothIncl y 1) := by
    refine MPolyfold.level_ext ?_
    change χ.symm (χ.model.E.toBase 1 (levelLift χ 1 x₀)) = x₀
    exact (congrArg χ.symm (h.uniformizer.P.toBase_levelLift hχ (mem_univ _) hx₀)).trans
      (χ.symm_apply_apply (mem_univ _))
  have hξχ : ξ ∈ tangentChartSet χ := mem_univ _
  have hL := tangentChartMap_tangentMap_of_linear (h.uniformizer.smooth_smul g) hχ hχ
    (clmOp (W := ScBanach.const F.Param) (F.actionCLM (show F.CurveGrp from g).down)) (fun _ _ => mem_univ _)
    (fun _ _ => rfl) hξχ
  rw [show tangentMap (h.uniformizer.smooth_smul g) ξ = ξ from hT' ξ hξ] at hL
  have e1 : (tangentChartMap hχ ξ).2 = u := congrArg Prod.snd (tangentChartMap_mk_ofVec hχ hu)
  have e2 : (tangentChartMap hχ ξ).2 = F.act (show F.CurveGrp from g).down (tangentChartMap hχ ξ).2 :=
    congrArg Prod.snd hL
  rw [e1] at e2
  exact e2.symm

/-! ## 2. The uniformizing families cover the space -/

/-- A family with the universal property as a member of the uniformizer construction. -/
def IsUniversalFamily.unif {F : LocalFamily α} (h : IsUniversalFamily κ F) : (stableCurveUniformizers L κ).Unif :=
  ⟨h.toIsUniformizing.uniformizer, h.toIsUniformizing.curveObj 0,
    h.toIsUniformizing.uniformizer_isAt (ULift.up 0), α, F, h, rfl⟩

theorem hasClassUniformizers_stableCurves (hU : HasUniversalFamilies L κ) :
    (stableCurveUniformizers L κ).HasClassUniformizers := by
  intro z
  obtain ⟨a, rfl⟩ := (stableCurves L).toGroupoidStr.surjective_π z
  obtain ⟨F, hF⟩ := hU _ (show StableCurveObj L from a).1.adm
    (show StableCurveObj L from a).1.stable
  exact ⟨hF.toIsUniformizing.curveObj 0, (stableCurves_π_eq_iff _ _).2 ⟨(F.isoZero κ).symm⟩, _,
    hF.toIsUniformizing.uniformizer_isAt (ULift.up 0), _, F, hF, rfl⟩

/-- **The closure of the image of a small neighbourhood in `O` is contained in the image of `O`**, if the space of
isomorphism classes is a Hausdorff space. -/
theorem imageClosed_stableCurves [T2Space (Moduli L)] : ImageClosed (stableCurveUniformizers L κ) := by
  intro Ψ o
  obtain ⟨Ψ, a, -, α, F, h, rfl⟩ := Ψ
  let hF := h.toIsUniformizing
  have : LocallyCompactSpace F.O := F.isOpen_O.locallyCompactSpace
  obtain ⟨K, hK, hoK⟩ := exists_compact_mem_nhds (hF.curvePar o)
  refine ⟨hF.curvePar ⁻¹' interior K, isOpen_interior.preimage hF.continuous_curvePar, mem_interior_iff_mem_nhds.2 hoK,
    fun Ψ' => ?_⟩
  obtain ⟨Ψ', a', -, α', F', h', rfl⟩ := Ψ'
  intro q q' p' hq hq' e
  let hF' := h'.toIsUniformizing
  have h1 : IsClosed (F.cls κ hF.adm hF.stable '' K) := (hK.image hF.continuous).isClosed
  have h2 : Tendsto (fun k => F'.cls κ hF'.adm hF'.stable (hF'.curvePar (q' k))) atTop
      (𝓝 (F'.cls κ hF'.adm hF'.stable (hF'.curvePar p'))) :=
    ((hF'.continuous.comp hF'.continuous_curvePar).tendsto p').comp hq'
  have h3 := h1.mem_of_tendsto h2 (Eventually.of_forall fun k => ⟨hF.curvePar (q k), interior_subset (hq k),
    congrArg (stableCurvesOrbitEquiv L) (e k)⟩)
  obtain ⟨p, -, hp⟩ := h3
  exact ⟨(ULift.up p : ULift.{1} F.O), (stableCurvesOrbitEquiv L).injective hp⟩

/-- **Countably many families cover the space**, if the space of isomorphism classes is second countable. -/
theorem countable_stableCurves [SecondCountableTopology (Moduli L)] (hU : HasUniversalFamilies L κ) : ∃ 𝒞 : Set (stableCurveUniformizers L κ).Unif, 𝒞.Countable ∧
      (∀ Ψ ∈ 𝒞, SecondCountableTopology Ψ.1.O) ∧
      ∀ z : (stableCurves L).OrbitSpace, ∃ Ψ ∈ 𝒞, ∃ q : Ψ.1.O, (stableCurves L).π (Ψ.1.obj q) = z := by
  have h1 : ∀ z : Moduli L, ∃ (Ψ : (stableCurveUniformizers L κ).Unif) (W : Set (Moduli L)),
      SecondCountableTopology Ψ.1.O ∧ IsOpen W ∧ z ∈ W ∧
        ∀ w ∈ W, ∃ q : Ψ.1.O, stableCurvesOrbitEquiv L ((stableCurves L).π (Ψ.1.obj q)) = w := fun z => by
    obtain ⟨α, hα, hst, rfl⟩ := z.exists_rep
    obtain ⟨F, hF⟩ := hU _ hα hst
    refine ⟨hF.unif, range (F.cls κ hF.adm hF.stable), ?_, hF.toIsUniformizing.isOpen_range, ⟨0, ?_⟩, ?_⟩
    · exact (Homeomorph.ulift : ULift.{1} F.O ≃ₜ F.O).isEmbedding.secondCountableTopology
    · exact hF.toIsUniformizing.cls_zero
    · rintro _ ⟨o, rfl⟩
      exact ⟨(ULift.up o : ULift.{1} F.O), rfl⟩
  choose Ψ W h2 h3 h4 h5 using h1
  obtain ⟨t, ht, htU⟩ := TopologicalSpace.countable_cover_nhds fun z => (h3 z).mem_nhds (h4 z)
  refine ⟨Ψ '' t, ht.image _, ?_, fun z => ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact h2 z
  · obtain ⟨w, hw, hz⟩ := mem_iUnion₂.1 (htU ▸ mem_univ (stableCurvesOrbitEquiv L z))
    obtain ⟨q, hq⟩ := h5 w _ hz
    exact ⟨Ψ w, mem_image_of_mem _ hw, q, (stableCurvesOrbitEquiv L).injective hq⟩

/-! ## 3. The orbifold -/

variable (L κ) in
/-- **The uniformizing families define a polyfold structure** on the space of the isomorphism classes of stable noded
Riemann surfaces.  Its models have finite dimension. -/
theorem stableCurves_orbifoldData [Finite L] : OrbifoldData (stableCurveUniformizers L κ) (curveCS L κ) where
  cover := hasClassUniformizers_stableCurves (hasUniversalFamilies L κ)
  compatible := stableCurves_thm313
  germs := stableCurves_csClosed
  imageClosed := by
    have := t2Space_moduli L
    exact imageClosed_stableCurves
  countable := by
    have := secondCountable_moduli L
    exact countable_stableCurves (hasUniversalFamilies L κ)
  zhou Ψ y := by
    obtain ⟨Ψ, a, -, α, F, h, rfl⟩ := Ψ
    exact h.toIsUniformizing.isZhouAt_uniformizer y

section Homeo

variable (H : Thm313 (stableCurveUniformizers L κ) (curveCS L κ))
  (hB : (stableCurveUniformizers L κ).HasClassUniformizers)

/-- **The topology of the orbit space is that of Theorem 2.2** (p. 15). -/
theorem isHomeomorph_stableCurvesOrbitEquiv :
    @IsHomeomorph _ _ (orbitTop H hB) _ (stableCurvesOrbitEquiv L) := by
  let _inst := orbitTop H hB
  have h0 : ∀ z : (stableCurves L).OrbitSpace, ∃ (α : MarkedSurface L) (F : LocalFamily α) (h : IsUniversalFamily κ F)
      (o : F.O), (stableCurves L).π (h.unif.1.obj (ULift.up o : ULift.{1} F.O)) = z := fun z => by
    obtain ⟨Ψ, q, hq⟩ := exists_unif_eq hB z
    obtain ⟨Ψ, a, ha, α, F, h, rfl⟩ := Ψ
    exact ⟨α, F, h, h.toIsUniformizing.curvePar q, hq⟩
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, isOpenMap_iff_nhds_le.2 fun z => ?_,
    (stableCurvesOrbitEquiv L).bijective⟩
  · obtain ⟨α, F, h, o, rfl⟩ := h0 z
    have hch := isOrbitChart_orbitTop H hB h.unif
    intro W hW
    have h1 : F.cls κ h.adm h.stable ⁻¹' W ∈ 𝓝 o := h.continuous.continuousAt hW
    have h2 : (h.toIsUniformizing.curvePar ⁻¹' (F.cls κ h.adm h.stable ⁻¹' W) : Set h.unif.1.O) ∈
        𝓝 (ULift.up o : ULift.{1} F.O) := h.toIsUniformizing.continuous_curvePar.continuousAt h1
    refine mem_map.2 (mem_of_superset (hch.isOpenMap.image_mem_nhds h2) ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact hq
  · obtain ⟨α, F, h, o, rfl⟩ := h0 z
    intro W hW
    have h1 : (fun q => (stableCurves L).π (h.unif.1.obj q)) ⁻¹' (stableCurvesOrbitEquiv L ⁻¹' W) ∈
        𝓝 (ULift.up o : ULift.{1} F.O) := (continuous_orbitTop H hB h.unif).continuousAt hW
    have h2 : (fun o : F.O => (ULift.up o : ULift.{1} F.O)) ⁻¹'
        ((fun q => (stableCurves L).π (h.unif.1.obj q)) ⁻¹' (stableCurvesOrbitEquiv L ⁻¹' W)) ∈ 𝓝 o :=
      continuous_uliftUp.continuousAt h1
    refine mem_of_superset (h.isOpenMap.image_mem_nhds h2) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hp

/-- **The orbit space is homeomorphic to the space `Moduli L`** with the topology of Theorem 2.2. -/
def stableCurvesOrbitHomeomorph : @Homeomorph (stableCurves L).OrbitSpace (Moduli L) (orbitTop H hB) _ :=
  let _inst := orbitTop H hB
  (isHomeomorph_stableCurvesOrbitEquiv H hB).homeomorph

end Homeo

end GWMemoir.General
