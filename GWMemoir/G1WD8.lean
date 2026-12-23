import GWMemoir.G1WD7
import GWMemoir.G1WC3
import GWMemoir.TorusOrient

/-!
# `P(4,6)` with a parameter: the complex orientation as an orientation of the sc-Fredholm section

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 6.6.16,
12.5.4 and 16.6.5 and Theorem 16.6.6.

## What is formalized (namespace `GWMemoir`)

* **`g1wOrC 𝒪`**: the complex orientation of `f = (0, w)` over `G1wObj × M`, for an oriented atlas
  `𝒪` of `M`: the unique orientation with the property `IsG1wComplex 𝒪` of `G1WD5`
  (`isG1wComplex_g1wOrC`, `eq_g1wOrC`).
* `definition_12_5_4_of_isG1wComplex`: it is an orientation in the sense of Definition 12.5.4.
* **`g1wOrRep 𝒪`**: the orientation of `g1wFredholmSection` in the sense of Definition 16.6.5;
  **`canonicalGermInput_g1wOrRep`**: the standing input of Theorem 16.6.6, index `n = dim M`.
* `g1wTorCh b m`, **`g1wOrT2 b`**: the charts of `T² = ℝ²/ℤ²` with the coordinates of a basis `b`
  of `ℝ²`, and the oriented atlas; the transitions are translations.
* **`g1wOrRepPt`**, **`g1wOrRepT2`**: the orientation for `M` a point and for `M = T²` with the
  basis `∂_x, ∂_y`, for which the unit form `dx ∧ dy` is positive.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Polyfold Polyfold.MPolyfold

open scoped ContDiff Manifold

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.StrongRetr AffOrient
  Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization

section Main

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ} (𝒪 : G1wOrAtlas PM n)

/-- **The complex orientation of `f = (0, w)`**: the unique orientation which is the orientation
of `M` at every complex linear isomorphism `(z, w) ↦ (v₁, v₂)`. -/
def g1wOrC : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet),
    Orx (B := (g1wAM PM).B) (g1wFM PM) (isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn).2 y hy :=
  (existsUnique_isG1wComplex 𝒪 (isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn).2).choose

theorem isG1wComplex_g1wOrC :
    IsG1wComplex 𝒪 (isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn).2 (g1wOrC 𝒪) :=
  (existsUnique_isG1wComplex 𝒪
    (isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn).2).choose_spec.1

variable {𝒪} in
/-- `g1wOrC` is the only orientation with this property. -/
theorem eq_g1wOrC {o : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet),
      Orx (B := (g1wAM PM).B) (g1wFM PM)
        (isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn).2 y hy}
    (ho : IsG1wComplex 𝒪 (isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn).2 o) :
    o = g1wOrC 𝒪 :=
  (existsUnique_isG1wComplex 𝒪 (isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn).2).unique ho
    (isG1wComplex_g1wOrC 𝒪)

theorem hasScPlusSectionsThrough_g1wAM (hM : IsLocallyRn PM n) :
    (g1wAM PM).B.HasScPlusSectionsThrough :=
  (admitsBumpFunctions_g1wAM hM).hasScPlusSectionsThrough

/-- The topology of Theorem 6.6.17 on the orientations of `f`. -/
@[reducible] def g1wOrTop (hM : IsLocallyRn PM n) :
    TopologicalSpace (OrSpace (B := (g1wAM PM).B) (g1wFM PM)
      (isScFredholmSectionFunctor_g1wFM hM).2) :=
  haveI := paracompactSpace_rn_prod (g1wAM PM).X.PObj
  haveI := paracompactSpace_rn_pullback (g1wAM PM).B
  haveI := paracompactSpace_rn_rn_prod (g1wAM PM).X.PObj
  haveI := paracompactSpace_rn_rn_pullback (g1wAM PM).B
  orTopology (orLocalTransport (isTame_g1wXM hM) (admitsBumpFunctions_g1wAM hM)
    (isScFredholmSectionTame_g1wFM hM) (hasScPlusSectionsThrough_g1wAM hM))

theorem isOrientationTopology_g1wOrTop (hM : IsLocallyRn PM n) :
    haveI := paracompactSpace_rn_prod (g1wAM PM).X.PObj
    haveI := paracompactSpace_rn_pullback (g1wAM PM).B
    IsOrientationTopology (B := (g1wAM PM).B) (g1wFM PM) (isScFredholmSectionFunctor_g1wFM hM).2
      (g1wOrTop hM) := by
  have := paracompactSpace_rn_prod (g1wAM PM).X.PObj
  have := paracompactSpace_rn_pullback (g1wAM PM).B
  have := paracompactSpace_rn_rn_prod (g1wAM PM).X.PObj
  have := paracompactSpace_rn_rn_pullback (g1wAM PM).B
  obtain ⟨t₀, ht₀⟩ := (theorem_6_6_17 (isTame_g1wXM hM) (admitsBumpFunctions_g1wAM hM)
    (isScFredholmSectionTame_g1wFM hM)).exists
  have e := eq_orTopology_of (isTame_g1wXM hM) (admitsBumpFunctions_g1wAM hM)
    (isScFredholmSectionTame_g1wFM hM) (hasScPlusSectionsThrough_g1wAM hM)
    ht₀.isLocalHomeomorph ht₀.propagation
  exact (congrArg (IsOrientationTopology (B := (g1wAM PM).B) (g1wFM PM)
    (isScFredholmSectionFunctor_g1wFM hM).2) e).mp ht₀

variable {𝒪} in
/-- **The complex orientation is an orientation in the sense of Definition 12.5.4**: continuous
for the topology of Theorem 6.6.17 and invariant under all morphisms. -/
theorem definition_12_5_4_of_isG1wComplex
    {o : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (B := (g1wAM PM).B) (g1wFM PM)
      (isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn).2 y hy}
    (ho : IsG1wComplex 𝒪 (isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn).2 o) :
    haveI := paracompactSpace_rn_prod (g1wAM PM).X.PObj
    haveI := paracompactSpace_rn_pullback (g1wAM PM).B
    (g1wAM PM).E.definition_12_5_4 (isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn)
      (hasScPlusSectionsThrough_g1wAM 𝒪.isLocallyRn)
      (g1wOrTop 𝒪.isLocallyRn) o := by
  have := paracompactSpace_rn_prod (g1wAM PM).X.PObj
  have := paracompactSpace_rn_pullback (g1wAM PM).B
  have := paracompactSpace_rn_rn_prod (g1wAM PM).X.PObj
  have := paracompactSpace_rn_rn_pullback (g1wAM PM).B
  have hM := 𝒪.isLocallyRn
  exact ⟨(isSectionOrientation_iff_continuous (isTame_g1wXM hM) (admitsBumpFunctions_g1wAM hM)
      (isScFredholmSectionTame_g1wFM hM) (hasScPlusSectionsThrough_g1wAM hM)
      o).1 ho.isSectionOrientation,
    isOrInvariant_of_isG1wComplex _ _ ho⟩

/-- **The complex orientation of the sc-Fredholm section `|(p, m)| ↦ |(f(p), m)|`**
(Definition 16.6.5), over the model `g1wRep`. -/
def g1wOrRep : OrientationRep (g1wFredholmSection 𝒪.isLocallyRn) where
  a := g1wRep 𝒪.isLocallyRn
  ha := rfl
  hF := isScFredholmSectionFunctor_g1wFM 𝒪.isLocallyRn
  hsec := hasScPlusSectionsThrough_g1wAM 𝒪.isLocallyRn
  t := g1wOrTop 𝒪.isLocallyRn
  isOrientationTopology := isOrientationTopology_g1wOrTop 𝒪.isLocallyRn
  o := g1wOrC 𝒪
  isOrientation := definition_12_5_4_of_isG1wComplex (isG1wComplex_g1wOrC 𝒪)

theorem g1wOrRep_a : (g1wOrRep 𝒪).a = g1wRep 𝒪.isLocallyRn := rfl

/-- **The standing input of Theorem 16.6.6 for the complex orientation**: tame germ data and the
index `n = dim M`. -/
theorem canonicalGermInput_g1wOrRep : CanonicalGermInput (g1wOrRep 𝒪) n :=
  canonicalGermInput_g1wRep 𝒪.isLocallyRn (g1wOrRep_a 𝒪)

end Main

/-! ### `M` a point -/

/-- **The complex orientation for `M` a point** (index `0`). -/
def g1wOrRepPt : OrientationRep (g1wFredholmSection (isLocallyRn_rn 0)) := g1wOrRep (g1wOrRn 0)

theorem canonicalGermInput_g1wOrRepPt : CanonicalGermInput g1wOrRepPt 0 :=
  canonicalGermInput_g1wOrRep (g1wOrRn 0)

/-! ### `M = T²` -/

local notation "Λ₁" => stdLattice 1

variable (b : Basis (Fin 2) ℝ (StdE 1))

/-- The coordinates of the basis `b`. -/
def g1wTorL : StdE 1 ≃L[ℝ] (Fin 2 → ℝ) := b.equivFun.toContinuousLinearEquiv

theorem g1wTorL_basis (j : Fin 2) : g1wTorL b (b j) = Pi.basisFun ℝ (Fin 2) j := by
  change b.equivFun (b j) = _
  rw [Pi.basisFun_apply]
  ext k
  rw [b.equivFun_self, Pi.single_apply]
  simp only [eq_comm]

/-- **The chart of `T²` at `m`**: the lift to `ℝ²` near `m`, in the coordinates of `b`. -/
def g1wTorCh (m : G1wT2) : G1wMChart g1wPT2 2 where
  U := (torusChart Λ₁ m).source
  V := (g1wTorL b).symm ⁻¹' torusB Λ₁ m
  φ x := g1wTorL b (torusChart Λ₁ m x)
  ψ v := torusPi Λ₁ ((g1wTorL b).symm v)
  hd := by
    let L := g1wTorL b
    let c := manifoldChart 𝓘(ℝ, StdE 1) (Homeomorph.refl G1wT2) (chartAt (StdE 1) m)
    have hcc : g1wPT2.IsChart c := isChart_manifoldChart_chartAt (Homeomorph.refl _) m
    let S : Set G1wT2 := c.source
    let T : Set (StdE 1) := c.toPartialEquiv.target
    let f : G1wT2 → StdE 1 := c
    let g : StdE 1 → G1wT2 := c.symm
    have hT : IsOpen T := (chartAt (StdE 1) m).isOpen_extend_target (I := 𝓘(ℝ, StdE 1))
    have hLT : IsOpen (L.symm ⁻¹' T) := hT.preimage L.symm.continuous
    have hfc : ContinuousOn f S := c.continuousOn_toFun
    have hgc : ContinuousOn g T := c.continuousOn_invFun
    have hf : ∀ x ∈ S, f x ∈ T := fun _ hx => c.toPartialEquiv.map_source hx
    have hg : ∀ y ∈ T, g y ∈ S := fun _ hy => c.toPartialEquiv.map_target hy
    have hgf : ∀ x ∈ S, g (f x) = x := fun _ hx => c.toPartialEquiv.left_inv hx
    have hfg : ∀ y ∈ T, f (g y) = y := fun _ hy => c.toPartialEquiv.right_inv hy
    have himg : c '' S = T := c.toPartialEquiv.image_source_eq_target
    have e : rnChart 2 0 '' (L.symm ⁻¹' T) = L.symm ⁻¹' T := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [rnChart_apply, sub_zero]; exact hw
      · intro hz
        exact ⟨z, hz, sub_zero (z : Fin 2 → ℝ)⟩
    have hTe : T = torusB Λ₁ m := torus_extChart_target Λ₁ m
    have key : g1wPT2.IsScDiffeoOn (rnPolyfold 2) (fun x => L (f x)) (fun y => g (L.symm y)) S
        (L.symm ⁻¹' T) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine MPolyfold.IsScSmoothOn.of_exists_charts c.isOpen_source
          (L.continuous.comp_continuousOn hfc) fun x hx => ?_
        refine ⟨c, rnChart 2 0, S, hcc, isChart_rnChart 0, c.isOpen_source, hx,
          fun y hy => ⟨hy, hy⟩, fun _ _ => mem_univ _, ?_⟩
        rw [himg]
        have k : IsScSmoothRetractMap (ScBanach.const (StdE 1)) univ T
            (ScBanach.const (Fin 2 → ℝ)) univ univ (fun y => L (f (g y)) - 0) := by
          refine isScSmoothRetractMap_const_of_contDiffOn hT ?_ fun _ _ => mem_univ _
          refine L.contDiff.contDiffOn.congr fun y hy => ?_
          rw [sub_zero, hfg y hy]
        exact k
      · refine MPolyfold.IsScSmoothOn.of_exists_charts hLT
          (hgc.comp L.symm.continuous.continuousOn fun y hy => hy) fun y hy => ?_
        refine ⟨rnChart 2 0, c, L.symm ⁻¹' T, isChart_rnChart 0, hcc, hLT, hy,
          fun z hz => ⟨hz, mem_univ _⟩, fun z hz => hg _ hz, ?_⟩
        rw [e]
        have hmaps : ∀ z ∈ L.symm ⁻¹' T, f (g (L.symm (z + 0))) = L.symm z := fun z hz => by
          rw [add_zero, hfg _ hz]
        have k : IsScSmoothRetractMap (ScBanach.const (Fin 2 → ℝ)) univ (L.symm ⁻¹' T)
            (ScBanach.const (StdE 1)) univ T (fun z => f (g (L.symm (z + 0)))) := by
          refine isScSmoothRetractMap_const_of_contDiffOn hLT
            (L.symm.contDiff.contDiffOn.congr hmaps) fun z hz => ?_
          rw [hmaps z hz]
          exact hz
        exact k
      · intro x hx
        change L.symm (L (f x)) ∈ T
        rw [L.symm_apply_apply]; exact hf x hx
      · exact fun y hy => hg _ hy
      · intro x hx
        rw [L.symm_apply_apply, hgf x hx]
      · intro y hy
        rw [hfg _ hy, L.apply_symm_apply]
    rw [← hTe]
    have hS : S = (torusChart Λ₁ m).source := by
      ext x
      exact Iff.rfl
    rw [← hS]
    exact key

/-- **`T² = ℝ²/ℤ²` with the orientation of the basis `b` of `ℝ²`.** -/
def g1wOrT2 : G1wOrAtlas g1wPT2 2 where
  ι := G1wT2
  ch := g1wTorCh b
  ix m := m
  mem_ix m := torus_mem_chart_source Λ₁ m
  pos x y m hx hy := by
    refine ⟨ContinuousLinearMap.id ℝ _, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := torus_trans_eq Λ₁ x y
      let L := g1wTorL b
      have hO : IsOpen (L.symm ⁻¹' ((torusChart Λ₁ x).symm ≫ₕ torusChart Λ₁ y).source) :=
        ((torusChart Λ₁ x).symm ≫ₕ torusChart Λ₁ y).open_source.preimage L.symm.continuous
      have hm : L (torusChart Λ₁ x m) ∈
          L.symm ⁻¹' ((torusChart Λ₁ x).symm ≫ₕ torusChart Λ₁ y).source := by
        rw [mem_preimage, L.symm_apply_apply, OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.symm_source]
        refine ⟨(torusChart Λ₁ x).map_source hx, ?_⟩
        rw [mem_preimage, (torusChart Λ₁ x).left_inv hx]
        exact hy
      have hev : ((g1wTorCh b y).φ ∘ (g1wTorCh b x).ψ) =ᶠ[𝓝 (L (torusChart Λ₁ x m))]
          fun v => v + L k := by
        filter_upwards [hO.mem_nhds hm] with v hv
        refine (congrArg L (hk _ hv)).trans ?_
        rw [map_add, L.apply_symm_apply]
      exact ((hasFDerivAt_id _).add_const (L k)).congr_of_eventuallyEq hev
    · have h : ((ContinuousLinearMap.id ℝ (Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = LinearMap.id := rfl
      rw [h, LinearMap.det_id]; exact one_pos

/-- **The complex orientation for `M = T²`** (index `2`), `T²` with the orientation of
`(∂_x, ∂_y)`, for which `dx ∧ dy` is positive. -/
def g1wOrRepT2 : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2) :=
  g1wOrRep (g1wOrT2 (stdCBasis 1))

theorem canonicalGermInput_g1wOrRepT2 : CanonicalGermInput g1wOrRepT2 2 :=
  canonicalGermInput_g1wOrRep (g1wOrT2 (stdCBasis 1))

end GWMemoir
