import GWMemoir.G1WA4
import Polyfold.Chapter19.StrongBundleTransport
import Polyfold.Chapter16.CircleSectionCobordism
import Polyfold.Chapter16.PolyfoldBump
import Polyfold.Chapter15.ProductMultisection
import Polyfold.Chapter15.ProductFredholm

/-!
# Flat charts and the index; the zero bundle over an M-polyfold

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.6.5,
5.1.1, 6.2.1.

## What is formalized (namespace `GWMemoir`)

* `HasFlatChart B x a b`: there is a strong bundle chart of `B` around `x` whose bundle retraction
  is the identity, with models of dimensions `a` (base) and `b` (fibre).
  `isIndexAt_of_hasFlatChart`: then **the index of every sc-Fredholm section at a smooth point `x`
  is `a - b`** (given sc⁺-sections through the smooth points).  `hasFlatChart_bundle`,
  `HasFlatChart.of_localIso`, `HasFlatChart.prod`.
* `IsLocallyRn PM n`: the M-polyfold `M` is locally sc-diffeomorphic to `ℝⁿ`.  Consequences:
  `IsLocallyRn.isTame`, `IsLocallyRn.degIndex`, `IsLocallyRn.smoothSet`.
* `zeroLocalIso`: over an sc-diffeomorphism of open sets of the bases, two strong bundles with
  one-point fibres are isomorphic.
* `g1wZ0 PM : StrongBundle PM g1wPM`: the strong bundle over `M` with fibre `0`; its total space is
  `M` and `g1wPM : M → M` is the identity.  `isScFredholmSectionTame_g1wPM`,
  `hasFlatChart_g1wZ0`, `isAuxNorm_g1wZ0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter Module

open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.StrongRetr

/-! ### Flat charts -/

section Flat

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]

/-- **A flat chart at `x`**: a strong bundle chart around `x` with the identity as bundle
retraction, on finite-dimensional models of dimensions `a` and `b`. -/
def HasFlatChart (B : StrongBundle PX P) (x : X) (a b : ℕ) : Prop :=
  ∃ c : StrongBundleChart PX P, B.IsChart c ∧ x ∈ c.φ.source ∧ (∀ w, c.R w = w) ∧
    FiniteDimensional ℝ (c.φ.model.E 0) ∧ FiniteDimensional ℝ (c.F 0) ∧
    finrank ℝ (c.φ.model.E 0) = a ∧ finrank ℝ (c.F 0) = b

variable {B : StrongBundle PX P} {B' : StrongBundle PX' P'}

/-- **The index in a flat chart is `a - b`** (Definition 6.2.1). -/
theorem isIndexAt_of_hasFlatChart {f : X → Y} {x : X} {a b : ℕ} (h : HasFlatChart B x a b)
    (hf : B.IsScFredholmSection f) (hx : x ∈ PX.smoothSet) (hsec : B.HasScPlusSectionsThrough) :
    B.IsIndexAt f x ((a : ℤ) - b) := by
  obtain ⟨c, hc, hxc, hR, hE, hF, ha, hb⟩ := h
  obtain ⟨z, hz⟩ := (PX.mem_levelSet_iff c.isChart hxc).1 (mem_iInter.1 hx 1)
  let p : ChartPoint B x := ⟨c, hc, hxc, z, hz⟩
  have hr : r c.R = id := funext fun u => congrArg Prod.fst (hR (u, 0))
  have hzU : z ∈ c.φ.model.E.lvlSet c.U 1 := p.mem_U
  have hDr : scDeriv c.U (r c.R) z = ContinuousLinearMap.id ℝ _ := by
    rw [hr]
    exact scDeriv_eq_of_hasFDerivAt c.relOpen (isScSmooth_id c.relOpen.isScDomain 1).isSc1 hzU
      (hasFDerivAt_id _)
  have hT : p.T = ⊤ := by
    change rangeS (scDeriv c.U (r c.R) z) = ⊤
    rw [rangeS, hDr]
    exact LinearMap.range_id
  have hK : p.K = ⊤ := by
    refine eq_top_iff.2 fun k _ => ⟨k, ?_⟩
    exact congrArg Prod.snd (hR (_, k))
  have : FiniteDimensional ℝ (p.c.φ.model.E 0) := hE
  have : FiniteDimensional ℝ (p.c.F 0) := hF
  obtain ⟨L, hL⟩ := p.linSet_nonempty hf hx hsec
  have h1 := (p.isFredholm_isIndexAt_of_mem_linSet hf hL).2
  have eT : finrank ℝ ↥p.T = a := by rw [hT]; exact (finrank_top ℝ _).trans ha
  have eK : finrank ℝ ↥p.K = b := by rw [hK]; exact (finrank_top ℝ _).trans hb
  rwa [fredholmIndex_of_finiteDimensional, eT, eK] at h1

/-- Trivial bundles over `ℝⁿ` have flat charts. -/
theorem hasFlatChart_bundle {n k : ℕ} (x : Fin n → ℝ) : HasFlatChart (bundle n k) x n k :=
  ⟨chart x, isChart_chart x, mem_univ _, fun _ => rfl,
    (inferInstance : FiniteDimensional ℝ (Fin n → ℝ)),
    (inferInstance : FiniteDimensional ℝ (Fin k → ℝ)),
    (Module.finrank_fin_fun ℝ : finrank ℝ (Fin n → ℝ) = n),
    (Module.finrank_fin_fun ℝ : finrank ℝ (Fin k → ℝ) = k)⟩

/-- Flat charts are carried back along local strong bundle isomorphisms. -/
theorem HasFlatChart.of_localIso {U : Set X} {U' : Set X'} (L : LocalIso B B' U U') {x : X}
    (hx : x ∈ U) {a b : ℕ} (h : HasFlatChart B' (L.ϕ x) a b) : HasFlatChart B x a b := by
  obtain ⟨c, hc, hxc, hR, hE, hF, ha, hb⟩ := h
  have hU' := L.isOpen_U'
  have hsub : (c.restrictInter hU').φ.source ⊆ U' := c.restrictInter_source_subset hU'
  exact ⟨L.transportChart (c.restrictInter hU') hsub,
    L.isChart_transportChart _ hsub (hc.restrictInter hU'),
    ⟨hx, c.mem_restrictInter_source hU' hxc (L.base.mapsTo hx)⟩, hR, hE, hF, ha, hb⟩

/-- Products of flat charts are flat. -/
theorem HasFlatChart.prod [ParacompactSpace (X × X')] [ParacompactSpace (Y × Y')] {x : X}
    {x' : X'} {a b a' b' : ℕ} (h : HasFlatChart B x a b) (h' : HasFlatChart B' x' a' b') :
    HasFlatChart (B.prod B') (x, x') (a + a') (b + b') := by
  obtain ⟨c, hc, hxc, hR, hE, hF, ha, hb⟩ := h
  obtain ⟨c', hc', hxc', hR', hE', hF', ha', hb'⟩ := h'
  refine ⟨c.prod c', StrongBundle.IsChart.prod hc hc', ⟨hxc, hxc'⟩, fun w => ?_,
    (inferInstance : FiniteDimensional ℝ (c.φ.model.E 0 × c'.φ.model.E 0)),
    (inferInstance : FiniteDimensional ℝ (c.F 0 × c'.F 0)), ?_, ?_⟩
  · change prodBundleMap c.R c'.R w = w
    refine (prodBundleMap_apply c.R c'.R w).trans ?_
    have h1 := hR (w.1.1, w.2.1)
    have h2 := hR' (w.1.2, w.2.2)
    rw [h1, h2]
    rfl
  · exact (Module.finrank_prod (R := ℝ) (M := c.φ.model.E 0) (M' := c'.φ.model.E 0)).trans
      (by rw [ha, ha'])
  · exact (Module.finrank_prod (R := ℝ) (M := c.F 0) (M' := c'.F 0)).trans (by rw [hb, hb'])

end Flat

/-! ### M-polyfolds locally sc-diffeomorphic to `ℝⁿ` -/

section LocRn

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]

/-- **`M` is locally sc-diffeomorphic to `ℝⁿ`**: a finite-dimensional M-polyfold without boundary
and without retracts of jumping dimension. -/
def IsLocallyRn (PM : MPolyfold M) (n : ℕ) : Prop :=
  ∀ m : M, ∃ (U : Set M) (V : Set (Fin n → ℝ)) (φ : M → (Fin n → ℝ)) (ψ : (Fin n → ℝ) → M),
    m ∈ U ∧ PM.IsScDiffeoOn (rnPolyfold n) φ ψ U V

variable {PM : MPolyfold M} {n : ℕ}

theorem IsLocallyRn.isTame (h : IsLocallyRn PM n) : PM.IsTame :=
  PM.isTame_of_forall_exists_chart fun m => by
    obtain ⟨U, V, φ, ψ, hm, hd⟩ := h m
    exact hd.exists_tame_chart rnPolyfold_isTame hm

/-- `M` has no boundary. -/
theorem IsLocallyRn.degIndex (h : IsLocallyRn PM n) (m : M) : PM.degIndex m = 0 := by
  obtain ⟨U, V, φ, ψ, hm, hd⟩ := h m
  exact (proposition_2_4_4 hd hm).trans (MPolyfold.degIndex_rn _)

/-- Every point of `M` is smooth. -/
theorem IsLocallyRn.smoothSet (h : IsLocallyRn PM n) : PM.smoothSet = univ := by
  refine eq_univ_of_forall fun m => mem_iInter.2 fun k => ?_
  obtain ⟨U, V, φ, ψ, hm, hd⟩ := h m
  have h1 : φ m ∈ (rnPolyfold n).smoothSet := by rw [rnPolyfold_smoothSet]; exact mem_univ _
  exact (hd.mem_levelSet_iff hm k).1 (mem_iInter.1 h1 k)

end LocRn

/-! ### Strong bundles with one-point fibres -/

section ZeroFib

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B : StrongBundle PX P} {B' : StrongBundle PX' P'}

theorem isScSmoothMap_zeroOne : PX.IsScSmoothMap B.toMPolyfold1 B.zeroOne := by
  obtain ⟨-, G, hG, hGs⟩ :=
    (B.isScPlusSection_iff _).1 (StrongBundle.isScPlusSection_fiberZero (B := B))
  have h : G = B.zeroOne := funext fun x => B.oneVal_injective (congrFun hG x)
  rwa [h] at hGs

theorem isScSmoothMap_fiberZero : PX.IsScSmoothMap B.toMPolyfold0 (fiberZero P) :=
  B.isScSmoothMap_oneVal.comp isScSmoothMap_zeroOne

theorem isScSmoothMap_proj_oneVal : B.toMPolyfold1.IsScSmoothMap PX (P ∘ B.oneVal) :=
  B.isScSmoothMap_proj.comp B.isScSmoothMap_oneVal

/-- If `P` is injective, every point of the total space is a zero vector. -/
theorem eq_fiberZero_of_injective (hP : Injective P) (y : Y) : fiberZero P (P y) = y :=
  hP (proj_fiberZero P _)

theorem eq_zeroOne_of_injective (hP : Injective P) (w : B.One) :
    B.zeroOne (P (B.oneVal w)) = w :=
  B.oneVal_injective (eq_fiberZero_of_injective hP _)

/-- **Strong bundles with one-point fibres are isomorphic over an sc-diffeomorphism of open sets
of their bases.** -/
def zeroLocalIso (hP : Injective P) (hP' : Injective P') {φ : X → X'} {ψ : X' → X} {U : Set X}
    {U' : Set X'} (hd : PX.IsScDiffeoOn PX' φ ψ U U') : LocalIso B B' U U' where
  ϕ := φ
  g := ψ
  Φ y := fiberZero P' (φ (P y))
  Ψ y := fiberZero P (ψ (P' y))
  Φ₁ w := B'.zeroOne (φ (P (B.oneVal w)))
  Ψ₁ w := B.zeroOne (ψ (P' (B'.oneVal w)))
  base := hd
  zero := by
    have a1 := IsScSmoothOn.comp hd.isScSmoothOn (B.isScSmoothMap_proj.mono
      (hd.isScSmoothOn.isOpen.preimage B.continuous) (subset_univ _)) fun _ hy => hy
    have a2 := IsScSmoothOn.comp hd.isScSmoothOn_inv (B'.isScSmoothMap_proj.mono
      (hd.isScSmoothOn_inv.isOpen.preimage B'.continuous) (subset_univ _)) fun _ hy => hy
    exact
    { isScSmoothOn := IsScSmoothOn.comp (isScSmoothMap_fiberZero (B := B')) a1 (mapsTo_univ _ _)
      isScSmoothOn_inv :=
        IsScSmoothOn.comp (isScSmoothMap_fiberZero (B := B)) a2 (mapsTo_univ _ _)
      mapsTo := fun y hy => by
        change P' (fiberZero P' (φ (P y))) ∈ U'
        rw [proj_fiberZero P']; exact hd.mapsTo hy
      mapsTo_inv := fun y hy => by
        change P (fiberZero P (ψ (P' y))) ∈ U
        rw [proj_fiberZero P]; exact hd.mapsTo_inv hy
      left_inv := fun y hy => by
        rw [proj_fiberZero P', hd.left_inv (P y) hy, eq_fiberZero_of_injective hP]
      right_inv := fun y hy => by
        rw [proj_fiberZero P, hd.right_inv (P' y) hy, eq_fiberZero_of_injective hP'] }
  one := by
    have a1 := IsScSmoothOn.comp hd.isScSmoothOn ((isScSmoothMap_proj_oneVal (B := B)).mono
      (hd.isScSmoothOn.isOpen.preimage (B.continuous.comp B.continuous_oneVal))
      (subset_univ _)) fun _ hy => hy
    have a2 := IsScSmoothOn.comp hd.isScSmoothOn_inv ((isScSmoothMap_proj_oneVal (B := B')).mono
      (hd.isScSmoothOn_inv.isOpen.preimage (B'.continuous.comp B'.continuous_oneVal))
      (subset_univ _)) fun _ hy => hy
    exact
    { isScSmoothOn := IsScSmoothOn.comp (isScSmoothMap_zeroOne (B := B')) a1 (mapsTo_univ _ _)
      isScSmoothOn_inv :=
        IsScSmoothOn.comp (isScSmoothMap_zeroOne (B := B)) a2 (mapsTo_univ _ _)
      mapsTo := fun y hy => by
        change P' (B'.oneVal (B'.zeroOne _)) ∈ U'
        rw [B'.proj_oneVal_zeroOne]; exact hd.mapsTo hy
      mapsTo_inv := fun y hy => by
        change P (B.oneVal (B.zeroOne _)) ∈ U
        rw [B.proj_oneVal_zeroOne]; exact hd.mapsTo_inv hy
      left_inv := fun y hy => by
        rw [B'.proj_oneVal_zeroOne, hd.left_inv (P (B.oneVal y)) hy, eq_zeroOne_of_injective hP]
      right_inv := fun y hy => by
        rw [B.proj_oneVal_zeroOne, hd.right_inv (P' (B'.oneVal y)) hy,
          eq_zeroOne_of_injective hP'] }
  covers y _ := proj_fiberZero P' _
  oneVal_Φ₁ w _ := rfl
  fiber_linear x x' hx hx' := by
    have hs : Subsingleton (P' ⁻¹' {x'}) := ⟨fun a b => Subtype.ext (hP' (a.2.trans b.2.symm))⟩
    exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- **`0` is an auxiliary norm of a strong bundle with one-point fibres.** -/
theorem isAuxNorm_zero_of_injective (hP : Injective P) : B.IsAuxNorm fun _ => 0 where
  continuous := continuous_const
  fiber x := by
    have hs : Subsingleton (B.oneFiber x) :=
      ⟨fun a b => Subtype.ext (Subtype.ext (hP (a.1.2.trans b.1.2.symm)))⟩
    exact
    { eq_zero := fun v _ => Subsingleton.elim _ _
      smul := fun _ _ => (mul_zero _).symm
      add_le := fun _ _ => (add_zero (0 : ℝ)).ge
      complete := fun _ _ => ⟨0, tendsto_const_nhds⟩ }
  tendsto_zeroOne w x h _ := by
    have h1 := ((isScSmoothMap_zeroOne (B := B)).continuousOn.continuousAt
      (univ_mem : univ ∈ 𝓝 x)).tendsto.comp h
    exact h1.congr fun k => eq_zeroOne_of_injective hP _

end ZeroFib

/-! ### The zero bundle over `M` -/

section ZeroBundle

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]

/-- The projection of the zero bundle: the identity of `M`. -/
def g1wPM (m : M) : M := m

theorem injective_g1wPM : Injective (g1wPM : M → M) := fun _ _ h => h

instance (m : M) : Unique (g1wPM ⁻¹' {m} : Set M) where
  default := ⟨m, rfl⟩
  uniq a := Subtype.ext a.2

/-- The fibre over `m` is the zero space. -/
def g1wPMEquiv (m : M) : (g1wPM ⁻¹' {m} : Set M) ≃ PUnit.{1} := Equiv.ofUnique _ _

instance (m : M) : AddCommGroup (g1wPM ⁻¹' {m} : Set M) := (g1wPMEquiv m).addCommGroup

instance (m : M) : Module ℝ (g1wPM ⁻¹' {m} : Set M) := (g1wPMEquiv m).module ℝ

/-- The constant map to `ℝ⁰`. -/
def g1wTo0 (_ : M) : Fin 0 → ℝ := 0

variable (PM : MPolyfold M)

theorem isScSmoothMap_g1wTo0 : PM.IsScSmoothMap (rnPolyfold 0) (g1wTo0 : M → Fin 0 → ℝ) :=
  isScSmoothMap_const_of_mem_smoothSet_poly (by rw [rnPolyfold_smoothSet]; exact mem_univ _)

/-- The total space of the pull-back of `ℝ⁰ → ℝ⁰`. -/
abbrev G1wPb (M : Type*) : Type _ := pullbackSpace (proj 0 0) (g1wTo0 : M → Fin 0 → ℝ)

omit [TopologicalSpace M] [T2Space M] [ParacompactSpace M] in
theorem pullback0_ext {p q : G1wPb M} (h : p.1.1 = q.1.1) : p = q :=
  Subtype.ext (Prod.ext h (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))

/-- The total space of the pull-back of `ℝ⁰ → ℝ⁰` is `M`. -/
def g1wTot0 : G1wPb M ≃ₜ M where
  toFun p := p.1.1
  invFun m := ⟨(m, (0, 0)), rfl⟩
  left_inv p := pullback0_ext rfl
  right_inv m := rfl
  continuous_toFun := by
    have h : Continuous fun p : G1wPb M => (p.1 : M × ((Fin 0 → ℝ) × (Fin 0 → ℝ))) :=
      continuous_subtype_val
    exact continuous_fst.comp h
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

instance (m : M) : Subsingleton (pullbackProj (proj 0 0) (g1wTo0 : M → Fin 0 → ℝ) ⁻¹' {m}) :=
  ⟨fun a b => Subtype.ext (pullback0_ext ((show a.1.1.1 = m from a.2).trans
    (show b.1.1.1 = m from b.2).symm))⟩

/-- The fibres of the two zero bundles. -/
def g1wFib0 (m : M) :
    (pullbackProj (proj 0 0) (g1wTo0 : M → Fin 0 → ℝ) ⁻¹' {m}) ≃ₗ[ℝ] (g1wPM ⁻¹' {m} : Set M) where
  toFun v := ⟨g1wTot0 v.1, show v.1.1.1 = m from v.2⟩
  invFun v := ⟨g1wTot0.symm v.1, show v.1 = m from v.2⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _
  map_smul' _ _ := Subsingleton.elim _ _

instance : ParacompactSpace (pullbackSpace (proj 0 0) (g1wTo0 : M → Fin 0 → ℝ)) :=
  g1wTot0.isClosedEmbedding.paracompactSpace

/-- **The strong bundle over `M` with fibre `0`**; its total space is `M`. -/
def g1wZ0 : StrongBundle PM (g1wPM : M → M) :=
  ((bundle 0 0).pullback (isScSmoothMap_g1wTo0 PM)).transport g1wTot0 g1wFib0 fun _ _ => rfl

variable {PM}

/-- The zero section of the zero bundle. -/
theorem fiberZero_g1wPM (m : M) : fiberZero (g1wPM : M → M) m = m := proj_fiberZero g1wPM m

variable {n : ℕ}

theorem injective_proj_zero : Injective (proj n 0) :=
  fun _ _ h => Prod.ext h (Subsingleton.elim _ _)

/-- Over an open set of `M` sc-diffeomorphic to an open set of `ℝⁿ`, the zero bundle is the
trivial bundle `ℝⁿ × ℝ⁰`. -/
def g1wZ0LocalIso {φ : M → (Fin n → ℝ)} {ψ : (Fin n → ℝ) → M} {U : Set M} {V : Set (Fin n → ℝ)}
    (hd : PM.IsScDiffeoOn (rnPolyfold n) φ ψ U V) : LocalIso (g1wZ0 PM) (bundle n 0) U V :=
  zeroLocalIso injective_g1wPM injective_proj_zero hd

/-- The zero section of the zero bundle, as the identity map of `M`. -/
theorem isScSmoothSection_g1wPM : (g1wZ0 PM).IsScSmoothSection (g1wPM : M → M) := by
  have h := isScSmoothMap_fiberZero (B := g1wZ0 PM)
  have e : fiberZero (g1wPM : M → M) = g1wPM := funext fiberZero_g1wPM
  rw [e] at h
  exact ⟨fun _ => rfl, h⟩

/-- **The section `0` of the zero bundle is a tame sc-Fredholm section** (Definition 3.6.5), for
`M` locally sc-diffeomorphic to `ℝⁿ`. -/
theorem isScFredholmSectionTame_g1wPM (hM : IsLocallyRn PM n) :
    (g1wZ0 PM).IsScFredholmSectionTame (g1wPM : M → M) := by
  refine isScFredholmSectionTame_of_forall (B' := bundle n 0) isScSmoothSection_g1wPM fun m => ?_
  obtain ⟨U, V, φ, ψ, hm, hd⟩ := hM m
  refine ⟨U, V, g1wZ0LocalIso hd, graphSection (n := n) (k := 0) fun _ => 0, hm, fun y hy => ?_,
    isScFredholmSectionTame_graphSection contDiff_const⟩
  change y = fiberZero g1wPM (ψ (φ y))
  rw [fiberZero_g1wPM, hd.left_inv y hy]

/-- The zero bundle has flat charts of dimensions `n` and `0`. -/
theorem hasFlatChart_g1wZ0 (hM : IsLocallyRn PM n) (m : M) : HasFlatChart (g1wZ0 PM) m n 0 := by
  obtain ⟨U, V, φ, ψ, hm, hd⟩ := hM m
  exact HasFlatChart.of_localIso (g1wZ0LocalIso hd) hm (hasFlatChart_bundle (k := 0) (φ m))

/-- `0` is an auxiliary norm of the zero bundle. -/
theorem isAuxNorm_g1wZ0 : (g1wZ0 PM).IsAuxNorm fun _ => 0 :=
  isAuxNorm_zero_of_injective injective_g1wPM

end ZeroBundle

end GWMemoir
