import GWMemoir.ConstantInstance
import GWMemoir.Groupoid
import GWMemoir.NodeSaMfdMob

/-!
# The bundle uniformizers of Theorem 1.10 on the category of stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 (p. 7) and
§3.6 (the lifted families, pp. 91–98), read through `GWMemoir.Bundle`.

`memoir_theorem_1_10` asks, besides the base hypotheses (among them `PointFinite U`), for a
strong bundle uniformizer construction `F̄`.  The covering family of strong bundle uniformizers
(`exists_bundleCoveringFamily`) needs one member of `F̄` at one object of every isomorphism class
(`HasBundleUniformizersOnClasses`).  Asked at every object (`HasBundleUniformizers`), the
hypothesis puts every object into the image of a uniformizer of `F`, since the underlying
uniformizer of a member of `F̄(α)` belongs to `F(α)` and is at `α`.  This file records what that
form gives together with `PointFinite`.

## What is proved

* `ObjectsInImages U`: every object lies in the image of a uniformizer of `F`;
  `HasUniformizers.objectsInImages`, and `HasBundleUniformizers.objectsInImages` (for the
  polyfold construction of a basic construction, Theorem 19.5.3 (2)).
* **`pointFinite_isomorphic_inImage_finite`**: for `Ψ ∈ F` and `o ∈ O`, the objects isomorphic to
  `Ψ(o)` that lie in the image of a uniformizer of `F` form a finite set.  Such an object
  `β = Ψ'(q)` gives an element `(o, φ, q)` of `M(Ψ, Ψ')`; `PointFinite` leaves finitely many `Ψ'`,
  and for each of them there are finitely many elements over `o` (2021 p. 749,
  `Uniformizer.finite_fiber`).
* **`pointFinite_objectsInImages_finite`**: with `PointFinite U` and `ObjectsInImages U`, every
  isomorphism class is a finite set of objects, in every groupoidal category.
* On the category of stable maps with `m ≥ 3` marked points: `sphereMarked f` (the sphere with
  marked points `f` and no nodes) and `sphereConst` (the constant map on it) are a noded Riemann
  surface and a stable map; a Möbius map `z ↦ c/z` (`mobInv`, `GWMemoir.NodeSaMfdMob`) is an
  isomorphism onto the same map with the marked points moved (`sphereConstIso`).
  **`gw_class_infinite`**: the class of a constant stable map is infinite (`c = 1, 2, 3, …` move
  the first marked point to pairwise different points).
* **`gw_pointFinite_objectwise_uniformizers_isEmpty`**: on `gwCategory` with `m ≥ 3`,
  `PointFinite U` and `ObjectsInImages U` leave no object: a stable map gives a point `q` of `Q`,
  and the constant map at `q` has an infinite class.
* **`gw_theorem_1_10_objectwise_isEmpty`**: the same for the hypotheses of
  `memoir_theorem_1_10` with `HasBundleUniformizers Fb` on `gwCategory`, `m ≥ 3`.

## Readings

* The memoir lifts every good uniformizing family (§3.6).  As we read Theorem 1.10, the lifted
  families sit at one object of every class, and `PointFinite` is asked of the family of good
  uniformizers; bundle uniformizers at every object together with `PointFinite` do not hold as we
  read them on the category of all stable maps with at least three marked points.
  `memoir_theorem_1_10` therefore takes `HasBundleUniformizersOnClasses Fb`, which
  `HasBundleUniformizers Fb` implies (`HasBundleUniformizers.onClasses`).
* `pointFinite_and_onClasses_of_lift`: with the base hypotheses, a lift of every member of `F`
  gives the class form; `const_pointFinite_and_onClasses_of_lift` on the constant maps.  No
  strong bundle uniformizer construction over a polyfold construction of stable maps is built
  here, so the lifts stay a hypothesis.
* The local instances (`gwSub` of the image of one family) are not affected: there every object
  lies in the image of the family by construction.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory

/-! ## 1. Point-finiteness and uniformizers at every object -/

section General

universe u

variable {C : GroupoidalCategory.{u}} (U : C.UniformizerConstruction)

/-- **Every object lies in the image of a uniformizer of `F`.** -/
def ObjectsInImages : Prop := ∀ α : C.Obj, ∃ Ψ : U.Unif, Ψ.1.IsAt α

variable {U}

/-- `F(α) ≠ ∅` for every `α` puts every object into the image of a uniformizer of `F`. -/
theorem UniformizerConstruction.HasUniformizers.objectsInImages (h : U.HasUniformizers) :
    ObjectsInImages U := fun α =>
  let ⟨Ψ, hΨ⟩ := h α
  ⟨⟨Ψ, α, hΨ⟩, U.isAt α Ψ hΨ⟩

/-- **Objects isomorphic to `Ψ(o)` inside images are finitely many**: with `PointFinite U`, the
objects isomorphic to `Ψ(o)` that lie in the image of a uniformizer of `F` form a finite set. -/
theorem pointFinite_isomorphic_inImage_finite (hPF : PointFinite U) (Ψ : U.Unif) (o : Ψ.1.O) :
    {β : C.Obj | C.toGroupoidStr.Isomorphic (Ψ.1.obj o) β ∧ ∃ Ψ' : U.Unif, Ψ'.1.IsAt β}.Finite := by
  refine ((hPF Ψ o).biUnion fun Ψ' _ =>
    ((Uniformizer.finite_fiber (Ψ := Ψ.1) (Ψ' := Ψ'.1) o).image
      fun e => Ψ'.1.obj e.tgt)).subset ?_
  rintro β ⟨⟨φ, hs, ht⟩, Ψ', q, rfl⟩
  exact mem_iUnion₂.2 ⟨Ψ', ⟨⟨o, φ, q, hs, ht⟩, rfl⟩, ⟨o, φ, q, hs, ht⟩, rfl, rfl⟩

/-- **With `PointFinite U` and `ObjectsInImages U` every isomorphism class is finite.** -/
theorem pointFinite_objectsInImages_finite (hPF : PointFinite U) (hU : ObjectsInImages U)
    (α : C.Obj) : {β : C.Obj | C.π β = C.π α}.Finite := by
  obtain ⟨Ψ, o, rfl⟩ := hU α
  exact (pointFinite_isomorphic_inImage_finite hPF Ψ o).subset fun β hβ =>
    ⟨C.π_eq_π_iff.1 hβ.symm, hU β⟩

open BasicConstruction in
/-- **Bundle uniformizers at every object put every object into the image of a uniformizer of
`F`**: the underlying uniformizer of a member of `F̄(α)` belongs to `F(α)` (Definition 17.7.3,
Theorem 19.5.3 (2)), and is at `α`. -/
theorem HasBundleUniformizers.objectsInImages {B : C.BasicConstruction}
    {hB : B.U.HasClassUniformizers}
    {hm : @TopologicalSpace.MetrizableSpace C.OrbitSpace (B.natTop hB)}
    {V : (B.toGCTOfMetrizable hB hm).VectorBundle}
    {Fb : V.StrongBundleUniformizerConstruction (toPolyfoldConstruction hm)}
    (hF : HasBundleUniformizers Fb) : ObjectsInImages B.U := fun α =>
  let ⟨Ψ, hΨ⟩ := hF α
  have h : Ψ.base.toUniformizer ∈ B.U.F α := Fb.base_mem α Ψ hΨ
  ⟨⟨Ψ.base.toUniformizer, α, h⟩, B.U.isAt α _ h⟩

end General

/-! ## 2. Infinite isomorphism classes of stable maps -/

section GW

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ}

/-- **The sphere `(S², j)` with marked points `f` and no nodes** (Memoir Definition 1.2). -/
def sphereMarked (f : Fin m ↪ S2) : NodalSurface m where
  S := S2
  j := jStd
  marked := f
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

theorem sphereMarked_injective : Injective (sphereMarked (m := m)) := by
  intro f f' h
  simp only [sphereMarked, NodalSurface.mk.injEq] at h
  exact eq_of_heq h.2.2.2.2.1

/-- With at least three marked points the sphere is stable. -/
theorem sphereMarked_not_unstable (hm : 3 ≤ m) (f : Fin m ↪ S2) (x : (sphereMarked f).S) :
    ¬ (sphereMarked f).IsUnstableComponent x := by
  have hC : connectedComponent x = univ :=
    PreconnectedSpace.connectedComponent_eq_univ (X := S2) x
  have hsp : (sphereMarked f).special ∩ connectedComponent x = (range f : Set S2) := by
    rw [hC, inter_univ]
    ext y
    exact ⟨fun h => h.elim id fun ⟨_, hp, _⟩ => absurd hp (Set.notMem_empty _), Or.inl⟩
  have h3 : ((sphereMarked f).special ∩ connectedComponent x).ncard = m := by
    rw [hsp]
    exact (ncard_range_of_injective f.injective).trans (by simp)
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · omega
  · rw [h, ncard_empty] at h3; omega

/-- **The constant stable map `(S², j, f, ∅, u ≡ q)`** of class `(k, δ)`, for `m ≥ 3`. -/
def sphereConst (om : SymplecticForm E Q) (k : ℕ) (δ : ℝ) (hm : 3 ≤ m) (f : Fin m ↪ S2) (q : Q) :
    StableMap om m k δ where
  dom := sphereMarked f
  u _ := q
  continuous := continuous_const
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular x _ := isHlocNear_const (sphereMarked f) S2_target k q x
  matching _ _ _ := rfl
  area_nonneg x := ((sphereMarked f).area_const om q x).symm.le
  stable x h := absurd h (sphereMarked_not_unstable hm f x)

/-- **A `j`-holomorphic diffeomorphism `g` of `S²` is an isomorphism** from the sphere with marked
points `f` to the sphere with marked points `g ∘ f`. -/
def sphereMarkedIso (f : Fin m ↪ S2) (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hg : ∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y).comp (jStdMap y) =
      (jStdMap (g y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y)) :
    (sphereMarked f).Iso (sphereMarked (f.trans g.toEquiv.toEmbedding)) where
  φ := g
  holo := hg
  marked _ := rfl
  nodes := image_empty _

/-- The same, for the constant stable maps. -/
def sphereConstIso (om : SymplecticForm E Q) (k : ℕ) (δ : ℝ) (hm : 3 ≤ m) (f : Fin m ↪ S2) (q : Q)
    (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hg : ∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y).comp (jStdMap y) =
      (jStdMap (g y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y)) :
    StableMap.Iso (sphereConst om k δ hm f q)
      (sphereConst om k δ hm (f.trans g.toEquiv.toEmbedding) q) :=
  ⟨sphereMarkedIso f g hg, fun _ => rfl⟩

/-- **The Möbius map `z ↦ c/z`** of `S²` (in the chart `χ`), `c ≠ 0`. -/
def mobInv (c : ℂ) (hc : c ≠ 0) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (p := 0) (q := c) (r := 1) (t := 0) one_ne_zero (nodeSaMfd_det_inv hc)

theorem mobInv_holo (c : ℂ) (hc : c ≠ 0) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mobInv c hc) y).comp (jStdMap y) =
      (jStdMap (mobInv c hc y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mobInv c hc) y) :=
  (nodeSaMfd_mob_smooth one_ne_zero (nodeSaMfd_det_inv hc) y).2

variable (m) in
/-- The marked points `χ⁻¹(1), χ⁻¹(2), …, χ⁻¹(m)`. -/
def sphereEmb : Fin m ↪ S2 :=
  ⟨fun i => nodeU_chart.symm (((i : ℕ) : ℂ) + 1), fun i j h => by
    have h' := congrArg nodeU_chart h
    simp only [nodeSa_chi_chi_symm] at h'
    exact Fin.ext (Nat.cast_injective (add_right_cancel h'))⟩

theorem mobInv_sphereEmb (c : ℂ) (hc : c ≠ 0) (hm : 0 < m) :
    mobInv c hc (sphereEmb m ⟨0, hm⟩) = nodeU_chart.symm c := by
  have h1 : sphereEmb m ⟨0, hm⟩ = nodeU_chart.symm 1 := by
    change nodeU_chart.symm (((0 : ℕ) : ℂ) + 1) = _
    simp
  rw [h1]
  change nodeSaMfd_mob 0 c 1 0 _ = _
  rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne 1) (by rw [nodeSa_chi_chi_symm]; norm_num),
    nodeSa_chi_chi_symm]
  congr 1
  simp [nodeSaMfd_F]

/-- **The isomorphism class of a constant stable map with `m ≥ 3` marked points is infinite**:
the Möbius maps `z ↦ (n + 1)/z` give isomorphic copies with pairwise different marked points. -/
theorem gw_class_infinite (om : SymplecticForm E Q) {k : ℕ} {δ : ℝ} (hm : 3 ≤ m)
    (hfin : FiniteIsos' (om := om) m k δ) (q : Q) :
    {β : (gwCategory hfin).Obj | (gwCategory hfin).π β =
      (gwCategory hfin).π (sphereConst om k δ hm (sphereEmb m) q)}.Infinite := by
  have hc : ∀ n : ℕ, ((n : ℂ) + 1) ≠ 0 := fun n => Nat.cast_add_one_ne_zero n
  let F : ℕ → StableMap om m k δ := fun n =>
    sphereConst om k δ hm ((sphereEmb m).trans (mobInv _ (hc n)).toEquiv.toEmbedding) q
  refine Set.infinite_of_injective_forall_mem (f := F) (fun n n' h => ?_) fun n => ?_
  · have h1 : sphereMarked _ = sphereMarked _ := congrArg StableMap.dom h
    have h2 := sphereMarked_injective h1
    have h3 := congrArg (fun e : Fin m ↪ S2 => e ⟨0, by omega⟩) h2
    change mobInv _ (hc n) (sphereEmb m ⟨0, _⟩) = mobInv _ (hc n') (sphereEmb m ⟨0, _⟩) at h3
    rw [mobInv_sphereEmb, mobInv_sphereEmb] at h3
    have h4 := congrArg nodeU_chart h3
    rw [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h4
    exact Nat.cast_injective (add_right_cancel h4)
  · exact (gwCategory_π_eq_iff om m k δ hfin _ _).2
      ⟨(sphereConstIso om k δ hm (sphereEmb m) q _ (mobInv_holo _ (hc n))).symm⟩

/-- **On the category of stable maps with `m ≥ 3` marked points, `PointFinite U` together with
`ObjectsInImages U` leaves no object**: a stable map `α` gives a point `q = u(x)` of `Q`, the class
of the constant map at `q` is infinite (`gw_class_infinite`), and the two hypotheses make every
class finite (`pointFinite_objectsInImages_finite`). -/
theorem gw_pointFinite_objectwise_uniformizers_isEmpty {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}
    (hm : 3 ≤ m)
    (hfin : FiniteIsos' (om := om) m k δ) {U : (gwCategory hfin).UniformizerConstruction}
    (hPF : PointFinite U) (hU : ObjectsInImages U) : IsEmpty (gwCategory hfin).Obj := by
  refine ⟨fun α => ?_⟩
  have hne : Nonempty α.dom.S := by
    obtain ⟨x⟩ := α.dom.connected.toNonempty
    induction x using Quot.ind with
    | mk a => exact ⟨a⟩
  exact gw_class_infinite om hm hfin (α.u (Classical.arbitrary α.dom.S))
    (pointFinite_objectsInImages_finite hPF hU _)

end GW

/-! ## 3. The hypotheses of `memoir_theorem_1_10` with bundle uniformizers at every object -/

section Thm110

open BasicConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

/-- **The hypotheses of `memoir_theorem_1_10` with `HasBundleUniformizers Fb` leave no object on
the category of stable maps with `m ≥ 3` marked points**: the bundle uniformizers at every object
put every object into the image of a uniformizer of `F` (`HasBundleUniformizers.objectsInImages`),
and `PointFinite U` then leaves no object (`gw_pointFinite_objectwise_uniformizers_isEmpty`). -/
theorem gw_theorem_1_10_objectwise_isEmpty (hm : 3 ≤ m) (hfin : FiniteIsos' (om := om) m k δ)
    {U : (gwCategory hfin).UniformizerConstruction} {CS : CSPred U}
    (h310 : U.HasClassUniformizers) (H : Theorem_3_13 U CS) (hCS : CSClosed U CS)
    (hPF : PointFinite U) (h322 : Theorem_3_22 U (gwTransitionData H hCS hPF))
    (h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310)
    {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16))
    (hF : HasBundleUniformizers Fb) : IsEmpty (gwCategory hfin).Obj :=
  gw_pointFinite_objectwise_uniformizers_isEmpty hm hfin hPF
    (HasBundleUniformizers.objectsInImages hF)

/-! ## 4. Bundle uniformizers on every class -/

open BasicConstruction in
/-- **Bundle uniformizers on every class from Proposition 3.10 and lifts**: for the polyfold
construction of a basic construction (Theorem 19.5.3 (2)), `B.U.HasClassUniformizers` and a lift
of every member of `F` to a member of `F̄` give `HasBundleUniformizersOnClasses`. -/
theorem hasBundleUniformizersOnClasses_of_lift_basic {C : GroupoidalCategory.{1}}
    {B : C.BasicConstruction} {hB : B.U.HasClassUniformizers}
    {hm : @TopologicalSpace.MetrizableSpace C.OrbitSpace (B.natTop hB)}
    {V : (B.toGCTOfMetrizable hB hm).VectorBundle}
    {Fb : V.StrongBundleUniformizerConstruction (toPolyfoldConstruction hm)}
    (hl : ∀ α, ∀ Ψ ∈ (toPolyfoldConstruction hm).F α, ∃ Ψb ∈ Fb.F α, Ψb.base = Ψ) :
    HasBundleUniformizersOnClasses Fb :=
  hasBundleUniformizersOnClasses_of_lift (fun z =>
    let ⟨α, hα, _, hΨ⟩ := hB z
    ⟨α, hα, toLocalUniformizer hm hΨ, toLocalUniformizer_mem hm hΨ⟩) hl

/-- **The hypotheses of `memoir_theorem_1_10` on the bundle uniformizers, read on classes**: with
the base hypotheses (among them `PointFinite U` and Proposition 3.10) a lift of every member of
`F` gives `HasBundleUniformizersOnClasses Fb`; no object outside the images of `F` is asked to
carry a bundle uniformizer, so the count of `gw_pointFinite_objectwise_uniformizers_isEmpty` does
not apply. -/
theorem pointFinite_and_onClasses_of_lift {C : GroupoidalCategory.{1}}
    {U : C.UniformizerConstruction} {CS : CSPred U}
    (h310 : U.HasClassUniformizers) (H : Theorem_3_13 U CS) (hCS : CSClosed U CS)
    (hPF : PointFinite U) (h322 : Theorem_3_22 U (gwTransitionData H hCS hPF))
    (h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310)
    {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16))
    (hl : ∀ α, ∀ Ψ ∈ (gwPolyfoldConstruction h310 H hCS hPF h322 h16).F α,
      ∃ Ψb ∈ Fb.F α, Ψb.base = Ψ) :
    PointFinite U ∧ HasBundleUniformizersOnClasses Fb :=
  ⟨hPF, hasBundleUniformizersOnClasses_of_lift_basic hl⟩

/-- **On the constant maps from the three-pointed sphere** (`GWMemoir.ConstantInstance`, all base
hypotheses proved): `PointFinite` holds, and every strong bundle uniformizer construction lifting
the uniformizer `constUnif` has bundle uniformizers on every class. -/
theorem const_pointFinite_and_onClasses_of_lift
    [FiniteDimensional ℝ E] [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q]
    [Nonempty Q] {V : (constGCT om k δ).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction (constPC om k δ))
    (hl : ∀ α, ∀ Ψ ∈ (constPC om k δ).F α, ∃ Ψb ∈ Fb.F α, Ψb.base = Ψ) :
    PointFinite (constU om k δ) ∧ HasBundleUniformizersOnClasses Fb :=
  pointFinite_and_onClasses_of_lift _ _ _ _ _ _ Fb hl

end Thm110

end GWMemoir
