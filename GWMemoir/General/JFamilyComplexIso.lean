import GWMemoir.General.JFamilyPath
import GWMemoir.General.LiftedTransition
import GWMemoir.General.CRSectionLifted

/-!
# The fibres of `W` for two almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 6–8), §3.6 (pp. 91–98), and Theorem 1.12 with
the paragraph after Remark 1.13: the invariants do not depend on the compatible almost complex structure.

Let `J'`, `J` be almost complex structures on `Q` and `B` a smooth field of isomorphisms of `TQ` with `B J' = J B`.  Then
`ξ ↦ B ∘ ξ` is an isomorphism from the `(J', j)`-antilinear forms onto the `(J, j)`-antilinear forms, which commutes with the
pull-back by isomorphisms of stable maps.  It is an isomorphism of the bundles `W` for `J'` and for `J`.

## Main definitions and results

* `IsSmoothEndo`: smooth fields of endomorphisms of `TQ`;
* `ComplexIso J' J`: a smooth field of isomorphisms `B` of `TQ` with `B J' = J B`; `ComplexIso.symm`;
* **`ComplexIso.formEquiv`**: `ξ ↦ B ∘ ξ`, on the forms of class `(k, δ)` along a map; `ComplexIso.stableEquiv`: on the
  fibres of `W`;
* **`GoodData.fibreChange`**: the isomorphism of the fibres of `K̂` for `J'` and for `J` over a parameter `q`;
  `GoodData.liftForm_fibreChange`, `GoodData.eq_fibreChange`: its characterization, `Ξ_J(q, ξ') = B ∘ Ξ_{J'}(q, ξ)`;
* **`GoodData.fibreMap_fibreChange`**: it commutes with the transitions between the lifted families;
* `stableCRField J S α`: the form `½ (S ∘ Tu + J ∘ S ∘ Tu ∘ j)` over a stable map, for a field `S` of endomorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Smooth fields of endomorphisms -/

/-- A smooth field of endomorphisms of `TQ`, in the sense of `AlmostComplexStructure.smooth`. -/
def IsSmoothEndo (T : Q → E →L[ℝ] E) : Prop :=
  ∀ x₀ : Q, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id T x₀) x₀

/-- A smooth field read in a chart. -/
theorem IsSmoothEndo.contDiffAt_read {T : Q → E →L[ℝ] E} (hT : IsSmoothEndo T) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {a₀ : E} (ha₀ : a₀ ∈ ψ.target) :
    ContDiffAt ℝ ∞ (fun a => (dchart ψ (ψ.symm a)).comp ((T (ψ.symm a)).comp (dchartSymm ψ a))) a₀ := by
  have hs := contMDiffAt_symm_of_mem_maximalAtlas hψ ha₀
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun a : E => a) ψ.symm (fun a => dchartSymm ψ a) a₀) a₀ :=
    hs.mfderiv_const (m := ∞) (by simp)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC ψ.symm ψ.symm (fun a => T (ψ.symm a)) a₀) a₀ := (hT (ψ.symm a₀)).comp a₀ hs
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC ψ.symm (fun a => ψ (ψ.symm a)) (fun a => dchart ψ (ψ.symm a)) a₀) a₀ :=
    ((contMDiffAt_of_mem_maximalAtlas hψ (ψ.map_target ha₀)).mfderiv_const (m := ∞)
      (by simp)).comp a₀ hs
  refine contMDiffAt_iff_contDiffAt.1 ((h3.clm_comp (h2.clm_comp h1)).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_mem_chart (E := E) hs.continuousAt] with a ha
  have hE : ∀ b c : E, b ∈ (chartAt E c).source := fun b c => by rw [chartAt_self_eq]; trivial
  rw [← inTC_comp (φ := fun a => dchartSymm ψ a) (ψ := fun a => T (ψ.symm a)) (hE _ _) ha ha,
    ← inTC_comp (φ := fun a => (T (ψ.symm a)).comp (dchartSymm ψ a))
      (ψ := fun a => dchart ψ (ψ.symm a)) (hE _ _) ha (hE _ _)]
  rw [inTC, inTangentCoordinates_model_space]

/-- A smooth field along a map of class `m`. -/
theorem IsSmoothEndo.isBundleMap {T : Q → E →L[ℝ] E} (hT : IsSmoothEndo T) {n m : ℕ} {X : NodalSurface n} {w : X.S → Q}
    (hm : 3 ≤ m) (hw : MapClass (E := E) m 0 w) : IsBundleMap m w w fun y => T (w y) := fun y => by
  refine ⟨chartAt E (w y), HolAtlas.chartAt_mem _, chartAt E (w y), HolAtlas.chartAt_mem _, mem_chart_source E _,
    mem_chart_source E _, ?_⟩
  refine (ptClass_comp_map hm hw (HolAtlas.chartAt_mem _) (mem_chart_source E _) univ_mem
    fun _ ha _ => hT.contDiffAt_read (HolAtlas.chartAt_mem (w y)) ha).congr ?_
  filter_upwards [eventually_source hw.continuous (mem_chart_source E (w y))] with z hz
  rw [(chartAt E (w y)).left_inv hz]; rfl

theorem IsSmoothEndo.comp {T T' : Q → E →L[ℝ] E} (hT : IsSmoothEndo T) (hT' : IsSmoothEndo T') :
    IsSmoothEndo fun x => (T x).comp (T' x) := fun x₀ => by
  refine ((hT x₀).clm_comp (hT' x₀)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  exact inTC_comp (f := id) (g := id) (h := id) (φ := T') (ψ := T) (x₀ := x₀) hx hx hx

theorem IsSmoothEndo.add {T T' : Q → E →L[ℝ] E} (hT : IsSmoothEndo T) (hT' : IsSmoothEndo T') :
    IsSmoothEndo fun x => T x + T' x := fun x₀ => by
  refine ((hT x₀).add (hT' x₀)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  simp only [Pi.add_apply, inTangentCoordinates_eq (f := id) (g := id) _ hx hx]
  ext v; simp

theorem IsSmoothEndo.const_smul {T : Q → E →L[ℝ] E} (hT : IsSmoothEndo T) (c : ℝ) :
    IsSmoothEndo fun x => c • T x := fun x₀ => by
  refine ContMDiffAt.congr_of_eventuallyEq (((contDiff_const_smul (n := ∞) c).contMDiff.contMDiffAt).comp x₀ (hT x₀)) ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  simp only [comp_apply, inTangentCoordinates_eq (f := id) (g := id) _ hx hx]
  ext v; simp

theorem isSmoothEndo_id : IsSmoothEndo fun _ : Q => ContinuousLinearMap.id ℝ E := fun x₀ => by
  refine (contMDiffAt_const (c := ContinuousLinearMap.id ℝ E)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  exact inTC_id (f := id) (x₀ := x₀) hx

theorem IsSmoothEndo.ringInverse {T : Q → E →L[ℝ] E} (hT : IsSmoothEndo T) (hu : ∀ x, IsUnit (T x)) :
    IsSmoothEndo fun x => Ring.inverse (T x) := fun x₀ => by
  obtain ⟨u, hu₀⟩ := (isUnit_inTC_iff (φ := T) (f := id) (g := id) (x₀ := x₀) (x := x₀) (mem_chart_source E _)
    (mem_chart_source E _)).2 (hu x₀)
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) u
  rw [hu₀] at h1
  refine (h1.contMDiffAt.comp x₀ (hT x₀)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  exact inTC_ringInverse (f := id) (g := id) (φ := T) hx hx (hu x)

/-! ## 2. Isomorphisms between two almost complex structures -/

/-- **A smooth field `B` of isomorphisms of `TQ` with `B J' = J B`.** -/
structure ComplexIso (J' J : AlmostComplexStructure E Q) where
  map : Q → E →L[ℝ] E
  inv : Q → E →L[ℝ] E
  smooth_map : IsSmoothEndo map
  smooth_inv : IsSmoothEndo inv
  comm : ∀ x v, map x (J'.J x v) = J.J x (map x v)
  inv_map : ∀ x v, inv x (map x v) = v
  map_inv : ∀ x v, map x (inv x v) = v

namespace ComplexIso

variable {J' J : AlmostComplexStructure E Q} (B : ComplexIso J' J)

/-- The inverse field. -/
@[simps] def symm : ComplexIso J J' where
  map := B.inv
  inv := B.map
  smooth_map := B.smooth_inv
  smooth_inv := B.smooth_map
  comm x v := by rw [← B.inv_map x (J'.J x _), B.comm, B.map_inv]
  inv_map := B.map_inv
  map_inv := B.inv_map

/-! ## 3. The forms -/

section Forms

variable {n k m : ℕ} {δ : ℝ} {X : NodalSurface n} {w : X.S → Q}

/-- **`ξ ↦ B ∘ ξ`** on the forms of class `(k, δ)` along a map of class `m`. -/
def formEquiv (hm : 3 ≤ m) (hw : MapClass (E := E) m 0 w) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ) :
    formsAlong (.of J' hm hw) hk hkm hδ ≃ₗ[ℝ] formsAlong (.of J hm hw) hk hkm hδ :=
  bundleMapEquiv (T := fun y => B.map (w y)) (T' := fun y => B.inv (w y)) (.of J' hm hw) (.of J hm hw) hk hkm hδ
    (B.smooth_map.isBundleMap hm hw) (B.smooth_inv.isBundleMap hm hw) (fun _ => B.comm _) (fun _ => B.inv_map _)
    fun _ => B.map_inv _

lemma formEquiv_val (hm : 3 ≤ m) (hw : MapClass (E := E) m 0 w) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ)
    (ξ : formsAlong (.of J' hm hw) hk hkm hδ) :
    (B.formEquiv hm hw hk hkm hδ ξ).1 = compForm (fun y => B.map (w y)) ξ.1 := rfl

/-- `ξ ↦ B ∘ ξ` is injective on all forms. -/
lemma compForm_injective : Injective (compForm (X := X) fun y => B.map (w y)) := fun ξ ξ' h => by
  funext y; ext1 v
  have h1 := congrArg (fun ξ : Form E X => ξ y v) h
  simp only [compForm_apply] at h1
  rw [← B.inv_map (w y) (ξ y v), h1, B.inv_map]

/-- `B ∘ ξ` commutes with the pull-back by isomorphisms. -/
lemma pullbackForm_compForm {X' : NodalSurface n} (g : X.Iso X') {w' : X'.S → Q} (h : ∀ z, w' (g.φ z) = w z)
    (T : Q → E →L[ℝ] E) (ξ : Form E X') :
    g.pullbackForm (compForm (fun y => T (w' y)) ξ) = compForm (fun y => T (w y)) (g.pullbackForm ξ) := by
  funext y; ext1 v
  change T (w' (g.φ y)) _ = T (w y) _
  rw [h]; rfl

end Forms

/-- **The isomorphism of the fibres of `W`** for `J'` and for `J` over a stable map. -/
def stableEquiv {om : SymplecticForm E Q} {m : ℕ} {δ₀ : ℝ} (hδ : 0 ≤ δ₀) (α : StableMap om m 3 δ₀) :
    α.fibre J' hδ ≃ₗ[ℝ] α.fibre J hδ :=
  B.formEquiv le_rfl (mapClass_zero hδ α) le_rfl (by norm_num) hδ

end ComplexIso

/-! ## 4. The derivative of a stable map and a field of endomorphisms -/

section Field

variable {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

open Classical in
/-- **The form `½ (S ∘ Tu + J ∘ S ∘ Tu ∘ j)`** over a stable map, for a field `S` of endomorphisms of `TQ`, with the value `0` at
the nodal points.  For `S = 1` it is `∂̄_J u`. -/
def stableCRField (J : AlmostComplexStructure E Q) (S : Q → E →L[ℝ] E) (α : StableMap om m k d) : Form E α.dom := fun z =>
  if z ∈ nodalPts α.dom then 0 else (1 / 2 : ℝ) • ((S (α.u z)).comp (dAt α.u z : E2 →L[ℝ] E) +
    (J.J (α.u z)).comp ((S (α.u z)).comp ((dAt α.u z : E2 →L[ℝ] E).comp (α.dom.j.J z))))

variable (J : AlmostComplexStructure E Q) (S : Q → E →L[ℝ] E) (α : StableMap om m k d) {z : α.dom.S}

lemma stableCRField_node (hz : z ∈ nodalPts α.dom) : stableCRField J S α z = 0 := if_pos hz

lemma stableCRField_apply (hz : z ∉ nodalPts α.dom) (v : E2) : stableCRField J S α z v = (1 / 2 : ℝ) •
    (S (α.u z) ((dAt α.u z : E2 →L[ℝ] E) v) + J.J (α.u z) (S (α.u z) ((dAt α.u z : E2 →L[ℝ] E) (α.dom.j.J z v)))) :=
  congrArg (fun T : E2 →L[ℝ] E => T v) (if_neg hz)

end Field

/-! ## 5. The fibres of the lifted families -/

namespace GoodData

variable {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}
  {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom) {J' J : AlmostComplexStructure E Q}
  (hU' : D.IsShort J') (hU : D.IsShort J) (B : ComplexIso J' J) (q : D.params o hβ)

/-- The algebraic part of `fibreChange`. -/
def fibreChangeₗ : hatFibre J' q 0 ≃ₗ[ℝ] hatFibre J q 0 :=
  (liftFibre hT hU' q).trans ((B.stableEquiv D.centre.pos.le (fam hT q)).trans (liftFibre hT hU q).symm)

lemma liftForm_fibreChangeₗ (w : hatFibre J' q 0) :
    liftForm hT q (fibreChangeₗ hT hU' hU B q w).1 =
      compForm (fun y => B.map ((fam hT q).u y)) (liftForm hT q w.1) :=
  congrArg Subtype.val ((liftFibre hT hU q).apply_symm_apply
    (B.stableEquiv D.centre.pos.le (fam hT q) (liftFibre hT hU' q w)))

include hU in
/-- `ξ ∈ F` is determined by `ρ_a ξ = ξ` and `Ξ(q, ξ)`. -/
lemma eq_of_liftForm {w₁ w₂ : D.Fu J 0} (h₁ : w₁ ∈ hatFibre J q 0) (h₂ : w₂ ∈ hatFibre J q 0)
    (h : liftForm hT q w₁ = liftForm hT q w₂) : w₁ = w₂ :=
  congrArg Subtype.val ((liftFibre hT hU q).injective (a₁ := ⟨w₁, h₁⟩) (a₂ := ⟨w₂, h₂⟩) (Subtype.ext h))

lemma continuous_fibreChangeₗ : Continuous (fibreChangeₗ hT hU' hU B q).toLinearMap := by
  refine LinearMap.continuous_of_isClosed_graph _ ?_
  have e : ((fibreChangeₗ hT hU' hU B q).toLinearMap.graph : Set (hatFibre J' q 0 × hatFibre J q 0)) =
      ⋂ z, {p | liftForm hT q p.2.1 z = (B.map ((fam hT q).u z)).comp (liftForm hT q p.1.1 z)} := by
    ext p
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h z
      rw [h]
      exact congrFun (liftForm_fibreChangeₗ hT hU' hU B q p.1) z
    · intro h
      refine Subtype.ext (eq_of_liftForm hT hU q p.2.2 (Subtype.mem _) ?_)
      exact (funext h).trans (liftForm_fibreChangeₗ hT hU' hU B q p.1).symm
  rw [e]
  refine isClosed_iInter fun z => isClosed_eq ?_ ?_
  · exact (continuous_liftForm hT q z).comp (continuous_subtype_val.comp continuous_snd)
  · exact continuous_const.clm_comp ((continuous_liftForm hT q z).comp (continuous_subtype_val.comp continuous_fst))

/-- **The isomorphism `ξ ↦ ξ'` of the fibres of `K̂` for `J'` and for `J`** over the parameter `q`, with
`Ξ_J(q, ξ') = B ∘ Ξ_{J'}(q, ξ)`. -/
def fibreChange : hatFibre J' q 0 ≃L[ℝ] hatFibre J q 0 :=
  (fibreChangeₗ hT hU' hU B q).toContinuousLinearEquivOfContinuous (continuous_fibreChangeₗ hT hU' hU B q)

/-- **`Ξ_J(q, ξ') = B ∘ Ξ_{J'}(q, ξ)`.** -/
theorem liftForm_fibreChange (w : hatFibre J' q 0) : liftForm hT q (fibreChange hT hU' hU B q w).1 =
    compForm (fun y => B.map ((fam hT q).u y)) (liftForm hT q w.1) := liftForm_fibreChangeₗ hT hU' hU B q w

/-- `ξ'` is the only solution with `ρ_a ξ' = ξ'`. -/
theorem eq_fibreChange {w : hatFibre J' q 0} {w' : D.Fu J 0} (h' : w' ∈ hatFibre J q 0)
    (h : liftForm hT q w' = compForm (fun y => B.map ((fam hT q).u y)) (liftForm hT q w.1)) :
    w' = (fibreChange hT hU' hU B q w).1 :=
  eq_of_liftForm hT hU q h' (Subtype.mem _) (h.trans (liftForm_fibreChange hT hU' hU B q w).symm)

theorem fibreChange_symm (w : hatFibre J q 0) :
    (fibreChange hT hU' hU B q).symm w = fibreChange hT hU hU' B.symm q w := by
  refine (fibreChange hT hU' hU B q).symm_apply_eq.2 (Subtype.ext (eq_fibreChange hT hU' hU B q w.2 ?_))
  rw [liftForm_fibreChange]
  funext y; ext1 v
  exact (B.map_inv _ _).symm

variable {α₂ : StableMap om m 3 (δ 0)} {D₂ : GoodData α₂} {o₂ : NodeOrder α₂.dom} {β₂ : ℝ → ℝ} {hβ₂ : IsCutoff β₂}
  (hT₂ : SmallDiskStructure.TorusConstituents α₂.dom) (hU₂' : D₂.IsShort J') (hU₂ : D₂.IsShort J)
  {q} {q₂ : D₂.params o₂ hβ₂}

/-- **The isomorphisms commute with the transitions** between the lifted families. -/
theorem fibreMap_fibreChange (Φ : StableMap.Iso (fam hT q) (fam hT₂ q₂)) (w : hatFibre J' q 0) :
    fibreMap hT hT₂ hU hU₂ Φ (fibreChange hT hU' hU B q w) =
      fibreChange hT₂ hU₂' hU₂ B q₂ (fibreMap hT hT₂ hU' hU₂' Φ w) := by
  refine Subtype.ext (eq_fibreMap hT hT₂ hU hU₂ Φ (Subtype.mem _) ?_).symm
  rw [liftForm_fibreChange, liftForm_fibreChange, ComplexIso.pullbackForm_compForm Φ.φ Φ.comm, pullbackForm_fibreMap]

end GoodData

end GWMemoir.General
