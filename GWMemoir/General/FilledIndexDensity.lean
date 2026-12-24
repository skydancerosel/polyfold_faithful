import GWMemoir.General.TopologyLiftedCharts
import GWMemoir.General.FilledIndexCentre

/-!
# Smooth maps near a given stable map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Theorem 3.8, Proposition 3.10, §4.4.

A point of a good uniformizing family which is smooth in the sense of the scales represents a stable map of the classes
`(3 + n, δ_n)` for all `n`; at the nodal points this map need not be differentiable.  Such a map is the limit, in the
topology of the space of stable maps, of stable maps on the same noded surface which are smooth everywhere.  The good
uniformizing families are centred at maps of the second kind.

* `mem_closure_inter_ker`: a dense linear subspace meets a closed subspace of finite codimension in a dense subspace;
* **`GoodData.mem_closure_isSmoothSection`**: the smooth sections in `E_u` are dense in `E_u`;
* `GoodData.contMDiff_sectionPar`: the maps of the members at `(0, 0, η)`, `η` smooth;
* `exists_liftedChart_centre`, `exists_liftedChart_sectionPar`: every stable map is a member at a parameter `(0, 0, η)`;
* **`exists_smooth_map_near`**: every neighbourhood of a point of a lifted family contains a smooth point whose map is
  smooth.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

/-! ## 1. Dense subspaces -/

/-- **A dense linear subspace `S` meets the kernel** of a continuous linear map `T` into a finite-dimensional space in
a dense subspace of the kernel. -/
theorem mem_closure_inter_ker {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (T : X →L[ℝ] F) {S : Submodule ℝ X} (hS : Dense (S : Set X)) {x : X}
    (hx : T x = 0) : x ∈ closure {y | y ∈ S ∧ T y = 0} := by
  -- the values of `T` on `S` are all values of `T`
  have h1 : ∀ y, T y ∈ S.map (T : X →ₗ[ℝ] F) := fun y => by
    have hc : IsClosed (S.map (T : X →ₗ[ℝ] F) : Set F) := (S.map (T : X →ₗ[ℝ] F)).closed_of_finiteDimensional
    have h2 : T y ∈ closure (T '' (S : Set X)) := image_closure_subset_closure_image T.continuous ⟨y, hS y, rfl⟩
    exact hc.closure_subset_iff.2 Subset.rfl h2
  let R : Submodule ℝ F := S.map (T : X →ₗ[ℝ] F)
  let T' : S →ₗ[ℝ] R := (T : X →ₗ[ℝ] F).submoduleMap S
  obtain ⟨K, hK⟩ := T'.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 ((T : X →ₗ[ℝ] F).submoduleMap_surjective S))
  let K' : R →ₗ[ℝ] X := S.subtype ∘ₗ K
  have hK' : Continuous K' := K'.continuous_of_finiteDimensional
  let Φ : X → X := fun y => y - K' ⟨T y, h1 y⟩
  have hΦ : Continuous Φ := continuous_id.sub (hK'.comp (T.continuous.subtype_mk _))
  have hΦx : Φ x = x := by
    have : (⟨T x, h1 x⟩ : R) = 0 := Subtype.ext hx
    change x - K' ⟨T x, h1 x⟩ = x
    rw [this, map_zero, sub_zero]
  have h3 : Φ x ∈ closure (Φ '' (S : Set X)) := image_closure_subset_closure_image hΦ ⟨x, hS x, rfl⟩
  rw [hΦx] at h3
  refine closure_mono ?_ h3
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨S.sub_mem hy (K _).2, ?_⟩
  have h4 : T (K' ⟨T y, h1 y⟩) = T y := congrArg Subtype.val (LinearMap.congr_fun hK ⟨T y, h1 y⟩)
  change T (y - K' ⟨T y, h1 y⟩) = 0
  rw [map_sub, h4, sub_self]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

/-! ## 2. Smooth sections in `E_u` -/

/-- The smooth sections as a linear subspace. -/
def IsCentre.smoothSections {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} (h : IsCentre A δ) :
    Submodule ℝ (h.sections 0) where
  carrier := {v | IsSmoothSection u (h.sec v)}
  add_mem' ha hb := by
    change IsSmoothSection u _
    rw [map_add]; exact IsSmoothSection.add h.smooth ha hb
  zero_mem' := by
    change IsSmoothSection u _
    rw [map_zero]; exact IsSmoothSection.zero
  smul_mem' c v hv := by
    change IsSmoothSection u _
    rw [map_smul]; exact IsSmoothSection.smul hv c

/-- **The smooth sections are dense.** -/
theorem IsCentre.dense_smoothSections {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u}
    (h : IsCentre A δ) : Dense (h.smoothSections : Set (h.sections 0)) := by
  intro v
  have h1 : v.1 ∈ closure (A.smoothSet δ h.pos.le h.mono 0) :=
    HolAtlas.mem_closure_smooth h.sep h.regular h.lt 0 (show v.1 ∈ _ from v.2)
  have hind : Topology.IsInducing (Subtype.val : h.sections 0 → _) := Topology.IsInducing.subtypeVal
  refine (hind.closure_eq_preimage_closure_image _).symm.subset (closure_mono ?_ h1)
  rintro w ⟨η, hm, hr, hcl, -, hs⟩
  obtain ⟨v', hv'⟩ := h.exists_sec_eq hm (hcl 0)
  refine ⟨v', ?_, ?_⟩
  · change IsSmoothSection u (h.sec v')
    rw [hv']; exact hs h.smooth
  · have := h.isRep_sec v'
    rw [hv'] at this
    exact this.unique hr

/-- Smooth sections are smooth points. -/
theorem IsCentre.mem_smooth_of_isSmoothSection {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u}
    (h : IsCentre A δ) {v : h.sections 0} (hv : IsSmoothSection u (h.sec v)) : v ∈ h.sections.smooth :=
  h.sections.mem_smooth_iff.2 fun n => h.mem_sections_level.2
    (hv.secClass h.smooth (Nat.le_add_right 3 n) (h.nonneg n) (h.lt n))

namespace GoodData

section Sections

variable (D : GoodData α)

/-- The values at the points of `Σ` modulo the constraints, as a continuous map. -/
def valuesModL : D.centre.sections 0 →L[ℝ] ∀ i : Fin D.constr.ns, E ⧸ D.constr.H i :=
  ⟨D.valuesMod, continuous_pi fun i => (Submodule.mkQL (D.constr.H i)).continuous.comp (D.centre.continuous_sec _)⟩

/-- **The smooth sections in `E_u` are dense in `E_u`.** -/
theorem mem_closure_isSmoothSection (w : D.Eu 0) : w ∈ closure {w' : D.Eu 0 | IsSmoothSection α.u (D.sec w')} := by
  have hw : D.valuesModL (D.incE w) = 0 := LinearMap.mem_ker.1 (D.ker_valuesMod.symm.le ⟨w, rfl⟩)
  haveI : ∀ i, IsClosed (D.constr.H i : Set E) := fun i => (D.constr.H i).closed_of_finiteDimensional
  have h1 : D.incE w ∈ closure {y | y ∈ D.centre.smoothSections ∧ D.valuesModL y = 0} :=
    mem_closure_inter_ker D.valuesModL D.centre.dense_smoothSections hw
  have hind : Topology.IsInducing D.incE := by
    have h2 : Topology.IsInducing (Subtype.val : D.centre.sections 0 → _) := Topology.IsInducing.subtypeVal
    have h3 : Topology.IsInducing (Subtype.val : D.Eu 0 → _) := Topology.IsInducing.subtypeVal
    exact Topology.IsInducing.of_comp D.incE.continuous h2.continuous h3
  refine (hind.closure_eq_preimage_closure_image _).symm.subset (closure_mono ?_ h1)
  rintro v ⟨hv, hv0⟩
  obtain ⟨w', rfl⟩ := D.ker_valuesMod.le (LinearMap.mem_ker.2 hv0)
  exact ⟨w', hv, rfl⟩

lemma mem_smooth_Eu {w : D.Eu 0} (hw : IsSmoothSection α.u (D.sec w)) : w ∈ D.Eu.smooth := by
  have h1 := D.centre.mem_smooth_of_isSmoothSection hw
  refine D.Eu.mem_smooth_iff.2 fun n => ?_
  have h2 := (ScBanach.ofSubspace_mem_range_toBase_iff (HolAtlas.sectionsDense D.centre.sep D.centre.regular
    D.centre.lt D.centre.pos.le D.centre.mono)).1 (D.centre.sections.mem_smooth_iff.1 h1 n)
  exact (ScBanach.ofSubspace_mem_range_toBase_iff D.constr_dense).2 h2

lemma mem_smooth_section {w : D.Eu 0} (hw : IsSmoothSection α.u (D.sec w)) :
    ((0, (0, w)) : D.ParSp 0) ∈ D.ParSp.smooth := by
  refine D.ParSp.mem_smooth_iff.2 fun n => ?_
  obtain ⟨y, hy⟩ := D.Eu.mem_smooth_iff.1 (D.mem_smooth_Eu hw) n
  refine ⟨((0, (0, y)) : D.ParSp n), ?_⟩
  rw [parDom_toBase, ScBanach.prod_toBase, hy, map_zero]

variable {D} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom)

/-- **The map of the member at `(0, 0, η)` is smooth** if `η` is smooth. -/
theorem contMDiff_sectionPar {w : D.Eu 0} (hw : D.incE w ∈ D.U) (hs : IsSmoothSection α.u (D.sec w)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fam hT (D.sectionPar o hβ w hw)).u := by
  have h1 := contMDiff_expMap D.centre.smooth hs (D.inDomain _ hw)
  have h2 : (fam hT (D.sectionPar o hβ w hw)).u =
      expMap D.L α.u (D.sec w) ∘ (sectionIso (o := o) (hβ := hβ) hT hw).symm.φ := funext fun p => by
    have h := fam_u_sectionIso (o := o) (hβ := hβ) hT hw ((sectionIso (o := o) (hβ := hβ) hT hw).symm.φ p)
    rw [show (sectionIso (o := o) (hβ := hβ) hT hw).φ ((sectionIso (o := o) (hβ := hβ) hT hw).symm.φ p) = p from
      (sectionIso (o := o) (hβ := hβ) hT hw).φ.apply_symm_apply p] at h
    exact h
  rw [h2]
  exact h1.comp (sectionIso (o := o) (hβ := hβ) hT hw).symm.φ.contMDiff

end Sections

end GoodData

/-! ## 3. Lifted families through a stable map -/

section Charts

variable [CompactSpace Q] [T2Space Q] (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  (hlt : ∀ n, δ n < 2 * Real.pi)

include h213 h0 hmono hlt

/-- **A lifted family centred at a given stable map** whose map is smooth. -/
theorem exists_liftedChart_centre (J : AlmostComplexStructure E Q) {γ : StableMap om m 3 (δ 0)}
    (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u) :
    ∃ B : LiftedChart om m δ J, Nonempty (StableMap.Iso γ B.α) ∧
      Nonempty (StableMap.Iso γ (fam B.hT (par (centrePt B.V)))) := by
  have hT := SmallDiskStructure.torusConstituents γ.dom
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  obtain ⟨D, hD, hR⟩ := exists_goodData_isShort_isWithinExpRadius (prop_2_7 Unit) h213 γ hs h0 hmono hlt J
  obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := isCutoff_stdCutoff) (hT := hT)
  exact ⟨⟨γ, D, hD, hR, o, _, isCutoff_stdCutoff, hT, V⟩, ⟨StableMap.Iso.refl γ⟩, ⟨GoodData.isoZero hT⟩⟩

/-- **Proposition 3.10**: every stable map is isomorphic to the member of a lifted family at a parameter `(0, 0, η)`. -/
theorem exists_liftedChart_sectionPar (J : AlmostComplexStructure E Q) (γ : StableMap om m 3 (δ 0)) :
    ∃ (B : LiftedChart om m δ J) (w : B.D.Eu 0) (hw : B.D.incE w ∈ B.D.U),
      (B.D.sectionPar B.o B.hβ w hw).1 ∈ B.V.W ∧
        Nonempty (StableMap.Iso γ (fam B.hT (B.D.sectionPar B.o B.hβ w hw))) := by
  have hT := SmallDiskStructure.torusConstituents γ.dom
  obtain ⟨A, hA⟩ := exists_isStabilization le_rfl γ
  obtain ⟨o⟩ : Nonempty (NodeOrder γ.dom) := inferInstance
  by_cases hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u
  · obtain ⟨D, hD, hR⟩ := exists_goodData_isShort_isWithinExpRadius (prop_2_7 Unit) h213 γ hs h0 hmono hlt J
    obtain ⟨V⟩ := D.nonempty_uniformizingDomain (o := o) (hβ := isCutoff_stdCutoff) (hT := hT)
    exact ⟨⟨γ, D, hD, hR, o, _, isCutoff_stdCutoff, hT, V⟩, 0, by rw [map_zero]; exact D.zero_mem_U, V.zero_mem,
      ⟨GoodData.isoZero hT⟩⟩
  · obtain ⟨v, h, D, t, hD, hR, htU, he, hinv, htan, haut⟩ := exists_goodData_near_isShort h213 J γ h0 hmono hlt hA
    obtain ⟨w, rfl⟩ := D.exists_sec_eq htan
    have he' : expMap D.L v (D.sec w) = γ.u := he
    have hinv' : ∀ g : StableMap.Iso (replaceMap γ v h) (replaceMap γ v h),
        pushSec g.φ (D.sec w) = D.sec w := fun g =>
      (D.centre.push_eq_iff D.centre g.φ g.comm _ _).1 (hinv g)
    obtain ⟨V, hV⟩ := D.exists_uniformizingDomain_sectionPar o isCutoff_stdCutoff hT htU hinv'
      (fun F hF => (haut F).2 fun p => by
        have h1 := hF p
        change expMap D.L v (D.sec w) (F.φ p) = expMap D.L v (D.sec w) p at h1
        rwa [he'] at h1)
      (by change ¬ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (expMap D.L v (D.sec w)); rwa [he'])
    have e1 : ∀ p, expMap D.L (replaceMap γ v h).u (D.sec w) p = γ.u p := fun p => congrFun he' p
    have e2 : γ.dom = (replaceMap γ v h).dom := rfl
    have F := GoodData.sectionStableIso (D := D) (w := w) o isCutoff_stdCutoff hT htU γ e2 e1
    exact ⟨⟨replaceMap γ v h, D, hD, hR, o, _, isCutoff_stdCutoff, hT, V⟩, w, htU, hV, ⟨F⟩⟩

/-- **Smooth maps near a point of a lifted family**: every neighbourhood `N` of a point `x` contains a smooth point `y`
whose stable map has a smooth map `S → Q`. -/
theorem exists_smooth_map_near (TD : (goodUniformizers om m δ).TransitionData) {J : AlmostComplexStructure E Q}
    (B : LiftedChart om m δ J) (x : B.V.Space) {N : Set B.V.Space} (hN : N ∈ 𝓝 x) :
    ∃ y ∈ N, y ∈ B.V.polyfold.smoothSet ∧ ∃ γ : StableMap om m 3 (δ 0), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ γ.u ∧
      Nonempty (StableMap.Iso γ (fam B.hT (par y))) := by
  obtain ⟨B', w, hw, hV, ⟨f⟩⟩ := exists_liftedChart_sectionPar (om := om) (m := m) h213 h0 hmono hlt J
    (fam B.hT (par x))
  let z : B'.V.Space := ULift.up ⟨_, (B'.D.sectionPar B'.o B'.hβ w hw).2, hV⟩
  let h : B'.unif.Trans B.unif := ⟨z, namedMor le_rfl f.symm (B'.unif.obj z).2 (B.unif.obj x).2, x, rfl, rfl⟩
  let Ψ : (goodUniformizers om m δ).Unif := ⟨B'.unif, _, B'.unif_mem z⟩
  let Ψ' : (goodUniformizers om m δ).Unif := ⟨B.unif, _, B.unif_mem x⟩
  obtain ⟨g, hg⟩ := TD.diffeo Ψ Ψ' h
  have hz : z ∈ TD.dom Ψ Ψ' h := TD.mem_dom Ψ Ψ' h
  have hzx : (TD.map Ψ Ψ' h z).tgt = x := congrArg (fun a => a.tgt) (TD.map_src Ψ Ψ' h)
  have hc : ContinuousAt (fun q => (TD.map Ψ Ψ' h q).tgt) z :=
    hg.isScSmoothOn.continuousOn.continuousAt ((TD.isOpen_dom Ψ Ψ' h).mem_nhds hz)
  have hN' : N ∈ 𝓝 (TD.map Ψ Ψ' h z).tgt := (congrArg (fun a => N ∈ 𝓝 a) hzx).mpr hN
  have hev : ∀ᶠ q in 𝓝 z, q ∈ TD.dom Ψ Ψ' h ∧ (TD.map Ψ Ψ' h q).tgt ∈ N :=
    (show ∀ᶠ q in 𝓝 z, q ∈ TD.dom Ψ Ψ' h from (TD.isOpen_dom Ψ Ψ' h).mem_nhds hz).and
      (hc.preimage_mem_nhds hN')
  -- a smooth section near `w`
  obtain ⟨O, hOs, hO, hzO⟩ := mem_nhds_iff.1 hev
  obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨O₂, hO₂, rfl⟩ := isOpen_induced_iff.1 hO₁
  have hj : Continuous fun w' : B'.D.Eu 0 => ((0, (0, w')) : B'.D.ParSp 0) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hopen : IsOpen {w' : B'.D.Eu 0 | B'.D.incE w' ∈ B'.D.U ∧ ((0, (0, w')) : B'.D.ParSp 0) ∈ B'.V.W ∩ O₂} :=
    (B'.D.isOpen_U.preimage B'.D.incE.continuous).inter ((B'.V.isOpen.inter hO₂).preimage hj)
  obtain ⟨w', ⟨hw', hw'V, hw'O⟩, hs⟩ := mem_closure_iff.1 (B'.D.mem_closure_isSmoothSection w) _ hopen
    ⟨hw, hV, hzO⟩
  let q : B'.V.Space := ULift.up ⟨_, (B'.D.sectionPar B'.o B'.hβ w' hw').2, hw'V⟩
  obtain ⟨hqd, hqN⟩ := hOs (show q ∈ _ from hw'O)
  let b := TD.map Ψ Ψ' h q
  have hbs : b.src = q := TD.src_map Ψ Ψ' h q hqd
  have hqs : q ∈ B'.V.polyfold.smoothSet :=
    (mem_smoothSet_iff_smooth q).2 (B'.D.mem_smooth_section hs)
  refine ⟨b.tgt, hqN, mem_iInter.2 fun n => ?_, fam B'.hT (B'.D.sectionPar B'.o B'.hβ w' hw'),
    contMDiff_sectionPar B'.hT hw' hs, ?_⟩
  · exact MPolyfold.IsScSmoothOn.mapsTo_levelSet hg.isScSmoothOn n ⟨hqd, mem_iInter.1 hqs n⟩
  · refine (namedCategory_π_eq_iff le_rfl (B'.unif.obj q) (B.unif.obj b.tgt)).1 ?_
    refine (stableMaps om m δ).toGroupoidStr.π_eq_π_iff.2 ⟨b.mor, ?_, b.tgt_mor⟩
    rw [b.src_mor, hbs]

end Charts

end GWMemoir.General
