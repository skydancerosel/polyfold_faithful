import GWMemoir.General.StabilizationFunctor
import GWMemoir.General.CoreJoinLiftedCharts
import GWMemoir.General.LiftedFormFamily
import GWMemoir.General.GluingConstantSmooth
import GWMemoir.General.GenusFamily

/-!
# The stabilized domains in good uniformizing families of stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 and §2.1–2.2 (Lemma 2.17, Proposition 2.18),
§3.2: in a good uniformizing family `q = (a, v, η) ↦ α_q` of stable maps the domain of `α_q` is `(S_a, j(a, v), M_a, D_a)`, for
the exponential gluing profile.  Near the centre its stabilization is a member `γ_{μ(a', v)}` of a universal family of stable
surfaces for the logarithmic gluing profile, where `a'` is the parameter of the same gluing for the logarithmic profile.  The
map `(a, v) ↦ μ(a', v)` is smooth, and depends only on finitely many of the parameters `q`.

* `GoodData.logPar`: the map `(a, v) ↦ (a', v)`.
* `StabilizationFamily`: a good uniformizing family with a chart for the stabilization of its domains.
* `StabilizationFamily.choice`: the stabilization of the domain of `α_q`.
* **`StabilizationFamily.smooth_curvePar`**: `q ↦ μ(a', v)` is sc-smooth.
* **`exists_stabilizationFamily`**: every stable map with `2g + m ≥ 3` is isomorphic to a member of such a family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open NodalSurface MarkedSurface

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

/-! ## 1. The parameters for the logarithmic profile -/

namespace GoodData

variable {α : StableMap om m 3 (δ 0)} (D : GoodData α)

/-- The map `(a, v) ↦ (a', v)` on the space of the parameters. -/
def logParam (p : D.family.Param) : D.family.Param := (fun e => gluingConst (p.1 e), p.2)

lemma contDiff_logParam : ContDiff ℝ ∞ D.logParam :=
  (contDiff_pi.2 fun e => contDiff_gluingConst.comp ((contDiff_apply ℝ ℂ e).comp contDiff_fst)).prodMk contDiff_snd

/-- **The parameter `(a', v)` for the logarithmic profile** of the surface with the parameter `(a, v)` for the exponential
profile. -/
def logPar (p : D.family.O) : D.family.toGluingData.family.O :=
  ⟨D.logParam p.1, fun e => norm_gluingConst_lt_half ((D.family.subset p.2).1 e), (D.family.subset p.2).2⟩

lemma continuous_logPar : Continuous D.logPar :=
  (D.contDiff_logParam.continuous.comp continuous_subtype_val).subtype_mk _

lemma logPar_eq_zero {p : D.family.O} (h : p.1 = 0) : D.logPar p = 0 := by
  refine Subtype.ext ?_
  change D.logParam p.1 = 0
  rw [h]
  exact Prod.ext (funext fun e => gluingConst_zero) rfl

/-- **A map which is a smooth function of `(a, v)`** on an open set of a good uniformizing family is sc-smooth. -/
theorem UniformizingDomain.isScSmoothOn_of_surfPar {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
    {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT) {L : Type} {γ : MarkedSurface L}
    {F' : LocalFamily γ} {μ : V.Space → F'.O} {W : Set D.family.Param} (hW : IsOpen W) {f : D.family.Param → F'.Param}
    (hf : ContDiffOn ℝ ∞ f W) (h : ∀ y : V.Space, D.surfPar y.down.1 ∈ W → (μ y).1 = f (D.surfPar y.down.1)) :
    V.polyfold.IsScSmoothOn F'.curvePolyfold (fun y => ULift.up (μ y)) {y | D.surfPar y.down.1 ∈ W} := by
  have hWd : IsScDomain (ScBanach.const D.family.Param) W := isScDomain_open hW
  have hW' : IsOpen (D.surfPar ⁻¹' W) := hW.preimage D.continuous_surfPar
  have hs : IsScSmooth (F := ScBanach.const F'.Param) (D.surfPar ⁻¹' W) (f ∘ D.surfPar) :=
    IsScSmooth.comp (isScDomain_open hW') hWd
      (IsScSmooth.of_contDiffOn_finiteDimensional (V := F'.Param) hWd hf)
      (D.surfParOp.isScSmooth (isScDomain_open hW')) fun _ hp => hp
  exact saC_isScSmoothOn_retract V.isScRetract ⟨0, V.zero_mem_dom⟩ F'.isScRetract_O 0
    (hW'.preimage (continuous_subtype_val.comp continuous_uliftDown)) (isScDomain_open hW') hs (fun _ hy => hy) h

end GoodData

/-! ## 2. The families -/

/-- The statements on a chart for the stabilization at a parameter. -/
def StabilizationChart.IsGoodAt {L : Type} {α : MarkedSurface L} {G : GluingData α} {P : Fin m → α.X.S}
    (C : StabilizationChart G P) (o : G.family.O) : Prop :=
  (ContinuousAt C.μ o ∧ ∃ f : G.Param → C.F'.Param, ContDiffAt ℝ ∞ f o.1 ∧ ∀ᶠ o' in 𝓝 o, (C.μ o').1 = f o'.1) ∧
    StabilizesTo (orderedSurf G P .logarithmic o) (C.F'.surf .logarithmic (C.μ o)) (C.E o) ∧
    StabContinuousAt G.𝒟 (G.family.c .logarithmic) C.F' C.μ C.E o

lemma StabilizationChart.eventually_isGoodAt {L : Type} {α : MarkedSurface L} {G : GluingData α} {P : Fin m → α.X.S}
    (C : StabilizationChart G P) : ∀ᶠ o in 𝓝 (0 : G.family.O), C.IsGoodAt o := by
  filter_upwards [C.smooth, C.stab, C.cont] with o h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Near a parameter the map `μ` is the restriction of a smooth map** on an open set. -/
theorem StabilizationChart.exists_contDiffOn {L : Type} {α : MarkedSurface L} {G : GluingData α} {P : Fin m → α.X.S}
    (C : StabilizationChart G P) {o₀ : G.family.O} (h : ∀ᶠ o in 𝓝 o₀, C.IsGoodAt o) :
    ∃ (N : Set G.Param) (f : G.Param → C.F'.Param), IsOpen N ∧ o₀.1 ∈ N ∧ ContDiffOn ℝ ∞ f N ∧
      ∀ o : G.family.O, o.1 ∈ N → (C.μ o).1 = f o.1 := by
  obtain ⟨-, f, -, he⟩ := h.self_of_nhds.1
  obtain ⟨U, hU, hUo, hoU⟩ := _root_.eventually_nhds_iff.1 (h.and he)
  have hemb : Topology.IsOpenEmbedding (Subtype.val : G.family.O → G.Param) := G.family.isOpen_O.isOpenEmbedding_subtypeVal
  refine ⟨(Subtype.val : G.family.O → G.Param) '' U, f, hemb.isOpenMap _ hUo, ⟨_, hoU, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨o, ho, rfl⟩
    obtain ⟨-, f', hf', he'⟩ := (hU o ho).1.1
    refine (hf'.congr_of_eventuallyEq ?_).contDiffWithinAt
    have h1 : ∀ᶠ o' : G.family.O in 𝓝 o, f o'.1 = f' o'.1 := by
      filter_upwards [he', hUo.mem_nhds ho] with o' h2 h3
      exact (hU o' h3).2.symm.trans h2
    have h2 : ∀ᶠ p in map (Subtype.val : G.family.O → G.Param) (𝓝 o), f p = f' p := h1
    exact (Filter.ext_iff.1 (hemb.map_nhds_eq o) {p | f p = f' p}).1 h2
  · rintro o ⟨o', ho', e⟩
    obtain rfl := Subtype.ext e
    exact (hU _ ho').2

open GoodData GoodData.UniformizingDomain

variable (om m δ) in
/-- **A good uniformizing family of stable maps with a chart for the stabilization of the domains** at all its parameters. -/
structure StabilizationFamily : Type 1 where
  α : StableMap om m 3 (δ 0)
  D : GoodData α
  within : D.IsWithinExpRadius
  o : NodeOrder α.dom
  β : ℝ → ℝ
  hβ : IsCutoff β
  hT : SmallDiskStructure.TorusConstituents α.dom
  V : D.UniformizingDomain o hβ hT
  chart : StabilizationChart D.family.toGluingData (α.dom.marked : Fin m → α.dom.S)
  good : ∀ q : D.params o hβ, q.1 ∈ V.W → ∀ᶠ p in 𝓝 (D.logPar (base q)), chart.IsGoodAt p

namespace StabilizationFamily

variable (B : StabilizationFamily om m δ)

/-- The parameter of the stabilization. -/
def curvePar (q : B.D.params B.o B.hβ) : B.chart.F'.O := B.chart.μ (B.D.logPar (base q))

/-- **The inclusion of the stabilization** in the domain of `α_q`. -/
def incl (q : B.D.params B.o B.hβ) :
    B.chart.F'.𝒟.Glued (B.chart.F'.c .logarithmic (B.curvePar q)) → B.D.𝒟.Glued (gl q).toPlumbing :=
  B.chart.E (B.D.logPar (base q))

lemma continuous_base : Continuous fun q : B.D.params B.o B.hβ => base q :=
  (B.D.continuous_surfPar.comp continuous_subtype_val).subtype_mk _

lemma continuousAt_curvePar {q : B.D.params B.o B.hβ} (hq : q.1 ∈ B.V.W) : ContinuousAt B.curvePar q :=
  (B.good q hq).self_of_nhds.1.1.comp (f := fun q => B.D.logPar (base q)) (B.D.continuous_logPar.comp B.continuous_base).continuousAt

/-- The surface `(S_a, j(a, v), M_a, D_a)` of the family of surfaces is the domain of `α_q`. -/
def domIso (q : B.D.params B.o B.hβ) : MarkedSurface.Iso
    (orderedSurf B.D.family.toGluingData (B.α.dom.marked : Fin m → B.α.dom.S) .logarithmic (B.D.logPar (base q)))
    (ofOrdered (fam B.hT q).dom) :=
  let e := MarkedSurface.Iso.refl
    (orderedSurf B.D.family.toGluingData (B.α.dom.marked : Fin m → B.α.dom.S) .logarithmic (B.D.logPar (base q)))
  ⟨⟨e.1.φ, e.1.holo, fun i => i.elim0, e.1.nodes⟩, fun l => (e.2 l).trans image_singleton⟩

/-- **The stabilization of the domain of `α_q`.** -/
theorem stabilizesTo {q : B.D.params B.o B.hβ} (hq : q.1 ∈ B.V.W) :
    StabilizesTo (ofOrdered (fam B.hT q).dom) (B.chart.F'.surf .logarithmic (B.curvePar q)) (B.incl q) :=
  (B.good q hq).self_of_nhds.2.1.iso_left (B.domIso q)

/-- The inclusions depend continuously on `q`. -/
theorem stabContinuousAt {q : B.D.params B.o B.hβ} (hq : q.1 ∈ B.V.W) :
    StabContinuousAt B.D.𝒟 (fun q : B.D.params B.o B.hβ => (gl q).toPlumbing) B.chart.F' B.curvePar B.incl q :=
  StabContinuousAt.pullback (lam := fun q => B.D.logPar (base q)) (B.good q hq).self_of_nhds.2.2
    (B.D.continuous_logPar.comp B.continuous_base).continuousAt

/-- The universal family of the chart. -/
abbrev isUniformizing : IsUniformizing .logarithmic B.chart.F' := B.chart.universal.toIsUniformizing

/-- **The stabilization of the domain of `α_x`**, `x ∈ O`, as a member of the universal family. -/
def choice (x : B.V.Space) : StabilizationChoice om m δ where
  map := (uniformizer B.V).obj x
  curve := B.isUniformizing.curveObj (B.curvePar (par x))
  incl := B.incl (par x)
  stab := B.stabilizesTo x.down.2.2

/-- **`q ↦ μ(a', v)` is sc-smooth** on the good uniformizing family. -/
theorem smooth_curvePar : B.V.polyfold.IsScSmoothMap B.chart.F'.curvePolyfold
    fun x => ULift.up (B.curvePar (par x)) := by
  refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun x _ => ?_
  obtain ⟨N, f, hN, hxN, hf, he⟩ := B.chart.exists_contDiffOn (B.good (par x) x.down.2.2)
  -- the map is given by a smooth function of `(a, v)`
  have hW : IsOpen (B.D.logParam ⁻¹' N) := hN.preimage B.D.contDiff_logParam.continuous
  have hg : ContDiffOn ℝ ∞ (f ∘ B.D.logParam) (B.D.logParam ⁻¹' N) :=
    hf.comp B.D.contDiff_logParam.contDiffOn fun _ hp => hp
  have h1 : ∀ y : B.V.Space, B.D.surfPar y.down.1 ∈ B.D.logParam ⁻¹' N →
      (B.curvePar (par y)).1 = (f ∘ B.D.logParam) (B.D.surfPar y.down.1) := fun y hy => he (B.D.logPar (base (par y))) hy
  exact ⟨_, (hW.preimage B.D.continuous_surfPar).preimage (continuous_subtype_val.comp continuous_uliftDown), hxN,
    subset_univ _, B.V.isScSmoothOn_of_surfPar hW hg h1⟩

end StabilizationFamily

/-! ## 3. Existence -/

/-- **Every stable map is isomorphic to a member `α_q` of a good uniformizing family with `q = (0, 0, η)`**, `η` a section which is
invariant under the automorphisms of the centre (Theorem 3.8 and Proposition 3.10). -/
theorem exists_goodFamily_fixedPar [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) (γ : StableMap om m 3 (δ 0)) :
    ∃ (α : StableMap om m 3 (δ 0)) (D : GoodData α) (_ : D.IsWithinExpRadius) (o : NodeOrder α.dom) (β : ℝ → ℝ) (hβ : IsCutoff β)
      (hT : SmallDiskStructure.TorusConstituents α.dom) (V : D.UniformizingDomain o hβ hT) (q : D.params o hβ),
      q.1 ∈ V.W ∧ D.surfPar q.1 = 0 ∧ (∀ g : StableMap.Iso α α, D.act g q.1 = q.1) ∧ Nonempty (StableMap.Iso γ (fam hT q)) := by
  have hT := SmallDiskStructure.torusConstituents γ.dom
  obtain ⟨A, hA⟩ := exists_isStabilization le_rfl γ
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  by_cases hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u
  · obtain ⟨D₀, -⟩ := exists_goodData_of_stab (prop_2_7 Unit) h213 γ hs h0 hmono hlt hA
    obtain ⟨U', a1, a2, a3, a4, hR⟩ := D₀.exists_restrict_zero_isWithinExpRadius
    let D := D₀.restrict U' a1 a2 a3 a4
    obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := Neck.isCutoff_stdCutoff) (hT := hT)
    exact ⟨γ, D, hR, o, _, Neck.isCutoff_stdCutoff, hT, V, zeroPar D o _, V.zero_mem, rfl,
      fun g => congrArg Subtype.val (GoodData.smul_zeroPar (o := o) (hβ := Neck.isCutoff_stdCutoff) g), ⟨GoodData.isoZero hT⟩⟩
  · obtain ⟨v, h, D, t, hR, -, htU, he, hinv, htan, haut⟩ := exists_goodData_near_isWithinExpRadius h213 γ h0 hmono hlt hA
    obtain ⟨w, rfl⟩ := D.exists_sec_eq htan
    have he' : expMap D.L v (D.sec w) = γ.u := he
    have hinv' : ∀ g : StableMap.Iso (replaceMap γ v h) (replaceMap γ v h),
        pushSec g.φ (D.sec w) = D.sec w := fun g =>
      (D.centre.push_eq_iff D.centre g.φ g.comm _ _).1 (hinv g)
    obtain ⟨V, hV⟩ := D.exists_uniformizingDomain_sectionPar o Neck.isCutoff_stdCutoff hT htU hinv'
      (fun F hF => (haut F).2 fun p => by
        have h1 := hF p
        change expMap D.L v (D.sec w) (F.φ p) = expMap D.L v (D.sec w) p at h1
        rwa [he'] at h1)
      (by change ¬ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap D.L v (D.sec w)); rwa [he'])
    have e1 : ∀ p, expMap D.L (replaceMap γ v h).u (D.sec w) p = γ.u p := fun p => congrFun he' p
    have e2 : γ.dom = (replaceMap γ v h).dom := rfl
    have F := GoodData.sectionStableIso (D := D) (w := w) o Neck.isCutoff_stdCutoff hT htU γ e2 e1
    exact ⟨replaceMap γ v h, D, hR, o, _, Neck.isCutoff_stdCutoff, hT, V, D.sectionPar o Neck.isCutoff_stdCutoff w htU, hV, rfl,
      fun g => congrArg Subtype.val (GoodData.smul_sectionPar htU g (hinv' g)), ⟨F⟩⟩

/-- **A chart for the stabilization of the domains near the centre** of a good uniformizing family. -/
theorem GoodData.exists_stabilizationChart {α : StableMap om m 3 (δ 0)} (D : GoodData α) (h3 : 3 ≤ 2 * α.dom.arithGenus + m)
    (hU : ∀ L : Type, HasUniversalFamilies L .logarithmic) (hC : ∀ L : Type, StabilizationInFamilies L) :
    Nonempty (StabilizationChart D.family.toGluingData (α.dom.marked : Fin m → α.dom.S)) := by
  refine GWMemoir.General.exists_stabilizationChart (A := D.stabSet) (admissible_stabSurface D.stab.toIsPartialStabilization)
    (isStable_stabSurface D.stab) α.dom.marked.injective ?_ (marks_stabSurface α D.stabSet).symm (fun g => ?_) h3 hU hC
  · refine disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ h
    exact D.stab.toIsPartialStabilization.notMem_special h (Or.inl ⟨i, rfl⟩)
  · rw [marks_stabSurface]
    exact ⟨fun h => h (), fun h _ => h⟩

/-- **Every stable map with `2g + m ≥ 3` is isomorphic to a member of a good uniformizing family with a chart for the
stabilization of the domains.** -/
theorem exists_stabilizationFamily [CompactSpace Q] (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) (hU : ∀ L : Type, HasUniversalFamilies L .logarithmic)
    (hC : ∀ L : Type, StabilizationInFamilies L) (γ : StableMap om m 3 (δ 0)) (h3 : 3 ≤ 2 * γ.dom.arithGenus + m) :
    ∃ (B : StabilizationFamily om m δ) (x : B.V.Space), Nonempty (StableMap.Iso γ (fam B.hT (par x))) := by
  obtain ⟨α, D, hR, o, β, hβ, hT, V, q, hqV, hq0, hfix, ⟨F⟩⟩ := exists_goodFamily_fixedPar h213 h0 hmono hlt γ
  have hg : α.dom.arithGenus = γ.dom.arithGenus := ((arithGenus_iso F.φ).trans (arithGenus_of_family hT q)).symm
  obtain ⟨C⟩ := D.exists_stabilizationChart (hg ▸ h3) hU hC
  obtain ⟨U, hU', hUo, h0U⟩ := _root_.eventually_nhds_iff.1 C.eventually_isGoodAt
  obtain ⟨N, hN, rfl⟩ := isOpen_induced_iff.1 hUo
  have hN0 : D.logParam 0 ∈ N := by
    have h1 := D.logPar_eq_zero (p := ⟨0, D.family.zero_mem⟩) rfl
    have h2 : (D.logPar ⟨0, D.family.zero_mem⟩).1 ∈ N := by rw [h1]; exact h0U
    exact h2
  obtain ⟨V', h1, h2⟩ := V.exists_subset_of_fixed (U₀ := D.surfPar ⁻¹' (D.logParam ⁻¹' N))
    ((hN.preimage D.contDiff_logParam.continuous).preimage D.continuous_surfPar) hN0 hqV
    (by rw [mem_preimage, hq0]; exact hN0) hfix
  exact ⟨⟨α, D, hR, o, β, hβ, hT, V', C, fun q hq => Filter.eventually_of_mem (hUo.mem_nhds (h1 hq).2) hU'⟩,
    ULift.up ⟨q.1, q.2, h2⟩, ⟨F⟩⟩

end GWMemoir.General
