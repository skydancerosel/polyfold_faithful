import GWMemoir.G1WA8
import GWMemoir.G1WD2

/-!
# `P(4,6)` with a parameter: linear charts of the bundle over an oriented parameter space

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 6.6.12 and
6.6.16.

`M` is covered by charts with values in open sets of `ℝⁿ` whose transitions have positive Jacobian
determinant (`G1wOrAtlas PM n`): an orientation of `M`.  With a slice `i ∈ {0, 1}` and a chart `α`
of `M` the bundle `G1wTot × M → G1wObj × M` has the chart `((i, x), m) ↦ (x, φ_α m)`.  A section
`((i, x), m) ↦ ((i, x), h(x), m)` reads `(x, v) ↦ (h(x), 0)` in it.  In particular `h = id`
gives a section which is linear and onto in each of these charts, with kernel `T M`.

## What is formalized (namespace `GWMemoir`)

* `G1wMChart PM n`, `G1wOrAtlas PM n`: the charts and the oriented atlases of `M`.
* `g1wdCh i α`: the charts of the bundle; `g1wdGr h`: the sections; `principal_g1wdGr`.
* `g1wdT n`, `g1wdKer n`, `g1wdθ n`: the linear map `(x, v) ↦ (x, 0)`, the identification of `ℝⁿ`
  with its kernel, and the orientation of the kernel given by the standard basis of `ℝⁿ`.
* `isAffChart_g1wdGr`: the section `h = id` in the charts `g1wdCh i α`.
* `g1wdAtlas 𝒪 hM`: the atlas of these charts, for an orientation `𝒪` of `M` (`G1wAffAtlas`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Polyfold Polyfold.MPolyfold

open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.StrongRetr AffOrient

/-! ### The standard orientation of `ℝⁿ` -/

section Std

variable (n : ℕ)

/-- **The orientation of `ℝⁿ` given by the standard basis**, as a ray of `Λ^max ℝⁿ`. -/
def g1wdStd : Module.Ray ℝ (maxPow (Fin n → ℝ)) :=
  rayOfNeZero ℝ (wedge (Pi.basisFun ℝ (Fin n)) (by simp))
    (wedge_basis_ne_zero' (Pi.basisFun ℝ (Fin n)) (by simp))

variable {n}

/-- A linear isomorphism of `ℝⁿ` with positive determinant preserves the standard orientation. -/
theorem g1wdStd_map (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (he : 0 < LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) :
    Module.Ray.map (maxPowEquiv e) (g1wdStd n) = g1wdStd n := by
  have hk : n = finrank ℝ (Fin n → ℝ) := by simp
  have h1 : maxPowEquiv e (wedge (Pi.basisFun ℝ (Fin n)) hk) =
      LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) • wedge (Pi.basisFun ℝ (Fin n)) hk := by
    rw [maxPowEquiv_wedge, wedge_eq_det_smul' (Pi.basisFun ℝ (Fin n))]
    congr 1
    have h := (Pi.basisFun ℝ (Fin n)).det_comp (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (Pi.basisFun ℝ (Fin n))
    rw [Basis.det_self, mul_one] at h
    exact h
  unfold g1wdStd
  rw [Module.Ray.map_apply, ray_eq_iff]
  change SameRay ℝ (maxPowEquiv e (wedge (Pi.basisFun ℝ (Fin n)) hk)) _
  rw [h1]
  exact SameRay.sameRay_pos_smul_left _ he

end Std

/-! ### Oriented atlases of `M` -/

section Atlas

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]

/-- **A chart of `M` with values in an open set of `ℝⁿ`.** -/
structure G1wMChart (PM : MPolyfold M) (n : ℕ) where
  /-- The domain. -/
  U : Set M
  /-- The image. -/
  V : Set (Fin n → ℝ)
  /-- The chart. -/
  φ : M → (Fin n → ℝ)
  /-- The inverse. -/
  ψ : (Fin n → ℝ) → M
  hd : PM.IsScDiffeoOn (rnPolyfold n) φ ψ U V

/-- **An oriented atlas of `M`**: charts with values in `ℝⁿ` whose transitions are differentiable
with positive determinant. -/
structure G1wOrAtlas (PM : MPolyfold M) (n : ℕ) where
  /-- The index set. -/
  ι : Type
  /-- The charts. -/
  ch : ι → G1wMChart PM n
  /-- A chart around every point. -/
  ix : M → ι
  mem_ix : ∀ m, m ∈ (ch (ix m)).U
  pos : ∀ a b m, m ∈ (ch a).U → m ∈ (ch b).U → ∃ D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
    HasFDerivAt ((ch b).φ ∘ (ch a).ψ) D ((ch a).φ m) ∧
      0 < LinearMap.det (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

variable {PM : MPolyfold M} {n : ℕ}

theorem G1wOrAtlas.isLocallyRn (𝒪 : G1wOrAtlas PM n) : IsLocallyRn PM n := fun m =>
  ⟨_, _, _, _, 𝒪.mem_ix m, (𝒪.ch (𝒪.ix m)).hd⟩

/-- **The standard orientation of `ℝⁿ`**: the atlas of the identity chart.  For `n = 0` this is the
positive point. -/
def g1wOrRn (n : ℕ) : G1wOrAtlas (rnPolyfold n) n where
  ι := Unit
  ch _ := ⟨univ, univ, id, id, isScSmoothMap_id, isScSmoothMap_id, mapsTo_univ _ _,
    mapsTo_univ _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  ix _ := ()
  mem_ix m := mem_univ m
  pos _ _ m _ _ := ⟨ContinuousLinearMap.id ℝ _, hasFDerivAt_id _, by
    have h : ((ContinuousLinearMap.id ℝ (Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = LinearMap.id := rfl
    rw [h, LinearMap.det_id]; exact one_pos⟩

variable (α : G1wMChart PM n)

theorem G1wMChart.isOpen_V : IsOpen α.V := α.hd.isOpen_target

/-- The chart of the zero bundle over `M` from a chart of `M`. -/
def G1wMChart.sbc : StrongBundleChart PM (g1wPM : M → M) :=
  (g1wZ0LocalIso α.hd).transportChart ((chart (k := 0) (0 : Fin n → ℝ)).restrictInter α.isOpen_V)
    (StrongBundleChart.restrictInter_source_subset _ _)

theorem G1wMChart.isChart_sbc : (g1wZ0 PM).IsChart α.sbc :=
  (g1wZ0LocalIso α.hd).isChart_transportChart _ _ ((isChart_chart 0).restrictInter _)

theorem G1wMChart.mem_sbc {m : M} (hm : m ∈ α.U) : m ∈ α.sbc.φ.source :=
  ⟨hm, mem_univ _, α.hd.mapsTo hm⟩

theorem G1wMChart.of_mem_sbc {m : M} (hm : m ∈ α.sbc.φ.source) : m ∈ α.U := hm.1

theorem G1wMChart.sbc_φ (m : M) : (α.sbc.φ m : Fin n → ℝ) = α.φ m := sub_zero (α.φ m)

theorem G1wMChart.sbc_symm (v : Fin n → ℝ) : α.sbc.φ.symm v = α.ψ v :=
  congrArg α.ψ (add_zero v)

theorem G1wMChart.sbc_U : (α.sbc.U : Set (Fin n → ℝ)) = α.V := by
  have h0 := StrongBundleChart.restrict_U (chart (k := 0) (0 : Fin n → ℝ))
    (s := (chart (k := 0) (0 : Fin n → ℝ)).φ.source ∩ α.V) inter_subset_left
    ((chart (k := 0) (0 : Fin n → ℝ)).φ.isOpen_source.inter α.isOpen_V)
  refine Eq.trans h0 ?_
  ext v
  constructor
  · rintro ⟨-, ⟨w, ⟨-, hw⟩, he⟩⟩
    have h : w - 0 = v := he
    rw [sub_zero] at h
    exact h ▸ hw
  · intro hv
    exact ⟨mem_univ _, ⟨v, ⟨mem_univ _, hv⟩, sub_zero v⟩⟩

theorem G1wMChart.sbc_O : (α.sbc.φ.model.O : Set (Fin n → ℝ)) = α.V := by
  ext v
  constructor
  · rintro ⟨w, ⟨hw, -⟩, he⟩
    have h : w - 0 = v := he
    rw [sub_zero] at h
    exact h ▸ hw
  · intro hv
    exact ⟨v, ⟨hv, mem_univ _, hv⟩, sub_zero v⟩

end Atlas

/-! ### Sections of a disjoint union -/

section Sigma

universe u v

variable {ι : Type*} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, ParacompactSpace (X i)] {PX : ∀ i, MPolyfold (X i)}
  {Y : ι → Type v} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
  [∀ i, ParacompactSpace (Y i)] {p : ∀ i, Y i → X i}
  [∀ i x, AddCommGroup (p i ⁻¹' {x})] [∀ i x, Module ℝ (p i ⁻¹' {x})]
  (B : ∀ i, StrongBundle (PX i) (p i))

/-- A family of sc⁺-sections is an sc⁺-section of the disjoint union. -/
theorem g1wd_isScPlusSection_sigma {g : ∀ i, X i → Y i} (hg : ∀ i, (B i).IsScPlusSection (g i)) :
    (StrongBundle.sigma B).IsScPlusSection (sigmaSection g) := by
  have h := fun i => ((B i).isScPlusSection_iff (g i)).1 (hg i)
  choose hsec g₀ hg₀ hg₀s using h
  refine ((StrongBundle.sigma B).isScPlusSection_iff _).2
    ⟨isSection_sigmaSection hsec, (sigmaOneEquiv B).symm ∘ Sigma.map id g₀, ?_, ?_⟩
  · funext x
    obtain ⟨i, x⟩ := x
    change (⟨i, (B i).oneVal (g₀ i x)⟩ : Σ i, Y i) = ⟨i, g i x⟩
    rw [← hg₀ i]
    rfl
  · exact (isScSmoothMap_sigmaOneEquiv_symm B).comp
      (MPolyfold.isScSmoothMap_sigmaMap _ fun i => hg₀s i)

end Sigma

/-! ### The charts of the bundle -/

section Charts

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ}

/-- The chart `(i, x) ↦ x` of the bundle over the slice `i`. -/
def g1wdSlCh (i : Fin 2) : StrongBundleChart g1wPObj g1wP :=
  (chart (n := 4) (k := 4) 0).sigmaPush (i := i) (PX := fun _ : Fin 2 => rnPolyfold 4)
    (p := fun _ : Fin 2 => proj 4 4) (bundle 4 4).continuous

theorem isChart_g1wdSlCh (i : Fin 2) : g1wB.IsChart (g1wdSlCh i) :=
  isChart_sigmaPush (B := fun _ : Fin 2 => bundle 4 4) (isChart_chart 0)

theorem g1wdSlCh_φ (i : Fin 2) (x : Fin 4 → ℝ) : ((g1wdSlCh i).φ ⟨i, x⟩ : Fin 4 → ℝ) = x :=
  (MPolyfold.sigmaChart_apply _ _ _).trans (sub_zero x)

theorem g1wdSlCh_symm (i : Fin 2) (x : Fin 4 → ℝ) : (g1wdSlCh i).φ.symm x = ⟨i, x⟩ :=
  congrArg (Sigma.mk i) (add_zero x)

/-- **The chart `((i, x), m) ↦ (x, φ_α m)`** of the bundle `G1wTot × M → G1wObj × M`. -/
def g1wdCh (i : Fin 2) (α : G1wMChart PM n) :
    StrongBundleChart (g1wAM PM).X.PObj (g1wAM PM).P := (g1wdSlCh i).prod α.sbc

theorem isChart_g1wdCh (i : Fin 2) (α : G1wMChart PM n) : (g1wAM PM).B.IsChart (g1wdCh i α) :=
  StrongBundle.IsChart.prod (isChart_g1wdSlCh i) α.isChart_sbc

theorem mem_g1wdCh {i : Fin 2} {α : G1wMChart PM n} {y : G1wObj × M} :
    y ∈ (g1wdCh i α).φ.source ↔ y.1.1 = i ∧ y.2 ∈ α.U := by
  constructor
  · rintro ⟨⟨x, -, hx⟩, hm⟩
    exact ⟨(congrArg Sigma.fst hx).symm, α.of_mem_sbc hm⟩
  · rintro ⟨rfl, hm⟩
    exact ⟨⟨y.1.2, mem_univ _, rfl⟩, α.mem_sbc hm⟩

theorem g1wdCh_φ {i : Fin 2} {α : G1wMChart PM n} (x : Fin 4 → ℝ) (m : M) :
    ((g1wdCh i α).φ ((⟨i, x⟩ : G1wObj), m) : (Fin 4 → ℝ) × (Fin n → ℝ)) = (x, α.φ m) :=
  Prod.ext (g1wdSlCh_φ i x) (α.sbc_φ m)

theorem g1wdCh_φ_of_mem {i : Fin 2} {α : G1wMChart PM n} {y : G1wObj × M}
    (hy : y ∈ (g1wdCh i α).φ.source) :
    ((g1wdCh i α).φ y : (Fin 4 → ℝ) × (Fin n → ℝ)) = (y.1.2, α.φ y.2) := by
  obtain ⟨⟨j, x⟩, m⟩ := y
  obtain ⟨h, -⟩ := mem_g1wdCh.1 hy
  have h' : j = i := h
  subst h'
  exact g1wdCh_φ x m

theorem g1wdCh_symm {i : Fin 2} {α : G1wMChart PM n} (x : Fin 4 → ℝ) (v : Fin n → ℝ) :
    (g1wdCh i α).φ.symm (x, v) = ((⟨i, x⟩ : G1wObj), α.ψ v) :=
  Prod.ext (g1wdSlCh_symm i x) (α.sbc_symm v)

theorem g1wdCh_U (i : Fin 2) (α : G1wMChart PM n) :
    ((g1wdCh i α).U : Set ((Fin 4 → ℝ) × (Fin n → ℝ))) = univ ×ˢ α.V :=
  congrArg (fun S : Set (Fin n → ℝ) => (univ : Set (Fin 4 → ℝ)) ×ˢ S) α.sbc_U

theorem g1wdCh_R (i : Fin 2) (α : G1wMChart PM n) (p) : (g1wdCh i α).R p = p := by
  refine (prodBundleMap_apply (g1wdSlCh i).R α.sbc.R p).trans ?_
  rfl

/-! ### The sections `h` -/

/-- **The section `((i, x), m) ↦ ((i, x), h(x), m)`.** -/
def g1wdGr (PM : MPolyfold M) (h : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    (g1wAM PM).Obj → (g1wAM PM).W :=
  Prod.map (StrongBundle.sigmaSection fun _ : Fin 2 => graphSection h) (g1wPM : M → M)

theorem g1wFM_eq_g1wdGr : g1wFM PM = g1wdGr PM g1wPhi := rfl

theorem g1wdGr_apply (h : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (p : G1wObj) (m : M) :
    g1wdGr PM h (p, m) = (g1wTM p (h p.2), m) := rfl

theorem isSection_g1wdGr (h : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    IsSection (g1wAM PM).P (g1wdGr PM h) := fun _ => rfl

/-- **`g1wdGr h` reads `(x, v) ↦ (h(x), 0)`** in the charts `g1wdCh i α`. -/
theorem principal_g1wdGr {i : Fin 2} {α : G1wMChart PM n} (h : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (u : (Fin 4 → ℝ) × (Fin n → ℝ)) :
    ((g1wdCh i α).principal (g1wdGr PM h) u : (Fin 4 → ℝ) × (Fin 0 → ℝ)) = (h u.1, 0) := by
  refine Prod.ext ?_ (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  have h1 : ((g1wdCh i α).principal (g1wdGr PM h) u : (Fin 4 → ℝ) × (Fin 0 → ℝ)).1 =
      (g1wdSlCh i).principal (StrongBundle.sigmaSection fun _ : Fin 2 => graphSection h) u.1 := rfl
  rw [h1]
  have h2 := principal_sigmaPush (i := i) (c := chart (n := 4) (k := 4) 0)
    (PX := fun _ : Fin 2 => rnPolyfold 4) (p := fun _ : Fin 2 => proj 4 4)
    (hP := (bundle 4 4).continuous) (fun _ : Fin 2 => graphSection h)
  refine (congrFun h2 u.1).trans ?_
  change h (u.1 + 0) = h u.1
  rw [add_zero]

/-- `g1wdGr h + g1wdGr h' = g1wdGr (h + h')`. -/
theorem sectionAdd_g1wdGr (h h' : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    sectionAdd (g1wAM PM).P (g1wdGr PM h) (g1wdGr PM h') = g1wdGr PM (h + h') := by
  funext y
  rw [sectionAdd_apply (isSection_g1wdGr h) (isSection_g1wdGr h')]
  exact Prod.ext rfl rfl

/-- `g1wdGr h` is a tame sc-Fredholm section for smooth `h`. -/
theorem isScFredholmSectionTame_g1wdGr (hM : IsLocallyRn PM n) {h : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hh : ContDiff ℝ ∞ h) : (g1wAM PM).B.IsScFredholmSectionTame (g1wdGr PM h) :=
  StrongBundle.IsScFredholmSectionTame.prod
    ((isScFredholmSectionTame_sigma_iff _ _).2 fun _ => isScFredholmSectionTame_graphSection hh)
    (isScFredholmSectionTame_g1wPM hM)

/-- `g1wdGr h` is an sc⁺-section for smooth `h`. -/
theorem isScPlusSection_g1wdGr {h : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hh : ContDiff ℝ ∞ h) :
    (g1wAM PM).B.IsScPlusSection (g1wdGr PM h) := by
  refine StrongBundle.IsScPlusSection.prod (B := g1wB) (B' := g1wZ0 PM)
    (g1wd_isScPlusSection_sigma _ fun _ => isScPlusSection_graphSection hh) ?_
  have e : fiberZero (g1wPM : M → M) = (fun m => m : M → M) := funext fiberZero_g1wPM
  have h : (g1wZ0 PM).IsScPlusSection (fiberZero (g1wPM : M → M)) :=
    StrongBundle.isScPlusSection_fiberZero
  rw [e] at h
  exact h

/-! ### The linear map of the section `h = id` -/

variable (n) in
/-- **The map `(x, v) ↦ (x, 0)`**, `ℝ⁴ × ℝⁿ → ℝ⁴ × ℝ⁰`. -/
def g1wdT : ScOperator ((rnSc 4).prod (rnSc n)) ((rnSc 4).prod (rnSc 0)) where
  lvl _ := (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin n → ℝ)).prod
    (0 : (Fin 4 → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ))
  incl_comm _ _ := rfl

theorem g1wdT_apply (u : (Fin 4 → ℝ) × (Fin n → ℝ)) :
    (g1wdT n 0 u : (Fin 4 → ℝ) × (Fin 0 → ℝ)) = (u.1, 0) := rfl

theorem surjective_g1wdT : Surjective (g1wdT n 0) := fun k =>
  ⟨((k : (Fin 4 → ℝ) × (Fin 0 → ℝ)).1, (0 : Fin n → ℝ)),
    Prod.ext rfl (Subsingleton.elim (α := Fin 0 → ℝ) _ _)⟩

theorem mem_kerOp_g1wdT {u : (Fin 4 → ℝ) × (Fin n → ℝ)} : u ∈ kerOp (g1wdT n) ↔ u.1 = 0 := by
  constructor
  · intro h
    exact congrArg (fun k : (Fin 4 → ℝ) × (Fin 0 → ℝ) => k.1) (LinearMap.mem_ker.1 h)
  · intro h
    exact LinearMap.mem_ker.2 (Prod.ext h rfl)

variable (n) in
/-- **The kernel of `(x, v) ↦ (x, 0)` is `ℝⁿ`**: `v ↦ (0, v)`. -/
def g1wdKer : (Fin n → ℝ) ≃ₗ[ℝ] kerOp (g1wdT n) where
  toFun v := ⟨((0 : Fin 4 → ℝ), v), mem_kerOp_g1wdT.2 rfl⟩
  invFun u := (u : (Fin 4 → ℝ) × (Fin n → ℝ)).2
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero (0 : Fin 4 → ℝ)).symm rfl)
  map_smul' c _ := Subtype.ext (Prod.ext (smul_zero c).symm rfl)
  left_inv _ := rfl
  right_inv u := Subtype.ext (Prod.ext (mem_kerOp_g1wdT.1 u.2).symm rfl)

theorem coe_g1wdKer (v : Fin n → ℝ) :
    ((g1wdKer n v : kerOp (g1wdT n)) : (Fin 4 → ℝ) × (Fin n → ℝ)) = (0, v) := rfl

variable (n) in
/-- **The orientation of the kernel `0 × ℝⁿ` given by the standard basis of `ℝⁿ`.** -/
def g1wdθ : Module.Ray ℝ (maxPow (kerOp (g1wdT n))) :=
  Module.Ray.map (maxPowEquiv (g1wdKer n)) (g1wdStd n)

/-- An automorphism of the kernel which is `D` on `ℝⁿ`, `det D > 0`, preserves the orientation. -/
theorem g1wdθ_map (e : kerOp (g1wdT n) ≃ₗ[ℝ] kerOp (g1wdT n)) (D : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (h : ∀ v, e (g1wdKer n v) = g1wdKer n (D v))
    (hD : 0 < LinearMap.det (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) :
    Module.Ray.map (maxPowEquiv e) (g1wdθ n) = g1wdθ n := by
  have h1 : (g1wdKer n).trans e = D.trans (g1wdKer n) := LinearEquiv.ext h
  unfold g1wdθ
  rw [ray_map_map, ← maxPowEquiv_trans, h1, maxPowEquiv_trans, ← ray_map_map, g1wdStd_map D hD]

/-! ### The affine charts and the atlas -/

/-- **In the charts `g1wdCh i α` the section `h = id` is `(x, v) ↦ (x, 0)`.** -/
theorem isAffChart_g1wdGr (i : Fin 2) (α : G1wMChart PM n) :
    IsAffChart (g1wAM PM).B (g1wdGr PM id) (g1wdCh i α) (g1wdT n)
      (fun k : (Fin 4 → ℝ) × (Fin 0 → ℝ) => g1wdGr PM fun _ => k.1) where
  isChart := isChart_g1wdCh i α
  isSection_f := isSection_g1wdGr id
  R_eq := g1wdCh_R i α
  isOpen_U := by
    have h : IsOpen (univ ×ˢ α.V : Set ((Fin 4 → ℝ) × (Fin n → ℝ))) := isOpen_univ.prod α.isOpen_V
    exact (congrArg (fun S : Set ((Fin 4 → ℝ) × (Fin n → ℝ)) => IsOpen S) (g1wdCh_U i α)).mpr h
  O_eq := by
    refine Eq.trans ?_ (g1wdCh_U i α).symm
    exact congrArg (fun S : Set (Fin n → ℝ) => (univ : Set (Fin 4 → ℝ)) ×ˢ S) α.sbc_O
  principal_f u _ := principal_g1wdGr id u
  isSection_s _ := isSection_g1wdGr _
  isScPlus_s _ _ := isScPlusSection_g1wdGr contDiff_const
  principal_s k u _ := (principal_g1wdGr _ u).trans
    (Prod.ext rfl (Subsingleton.elim (α := Fin 0 → ℝ) _ _))

/-- **The transition of two charts over the same slice is `(x, v) ↦ (x, φ_β (ψ_α v))`.** -/
theorem g1wdCh_transition (i : Fin 2) (α β : G1wMChart PM n) (u : (Fin 4 → ℝ) × (Fin n → ℝ)) :
    ((g1wdCh i α).φ.transition (g1wdCh i β).φ u : (Fin 4 → ℝ) × (Fin n → ℝ)) =
      (u.1, β.φ (α.ψ u.2)) := by
  have h : (g1wdCh i α).φ.transition (g1wdCh i β).φ u =
      (g1wdCh i β).φ ((g1wdCh i α).φ.symm (u.1, u.2)) := rfl
  rw [h, g1wdCh_symm]
  exact g1wdCh_φ _ _

/-- The tangent map of the transition of two charts over the same slice. -/
theorem g1wdCh_baseDeriv {i : Fin 2} {α β : G1wMChart PM n} {y : G1wObj × M}
    (hy : y ∈ (g1wdCh i α).φ.source) (hy' : y ∈ (g1wdCh i β).φ.source)
    (z : (g1wdCh i α).φ.model.E 1) (hz : (g1wdCh i α).φ.model.E.toBase 1 z = (g1wdCh i α).φ y)
    (z' : (g1wdCh i β).φ.model.E 1) (hz' : (g1wdCh i β).φ.model.E.toBase 1 z' = (g1wdCh i β).φ y)
    {D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hD : HasFDerivAt (β.φ ∘ α.ψ) D (α.φ y.2))
    (u : (Fin 4 → ℝ) × (Fin n → ℝ)) :
    ((chartPt (g1wdCh i α) (isChart_g1wdCh i α) hy z hz).baseDeriv
        (chartPt (g1wdCh i β) (isChart_g1wdCh i β) hy' z' hz') u : (Fin 4 → ℝ) × (Fin n → ℝ)) =
      (u.1, D u.2) := by
  have h0 : HasFDerivAt (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) => (u.1, (β.φ ∘ α.ψ) u.2))
      ((ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin n → ℝ)).prod
        (D.comp (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin n → ℝ)))) (y.1.2, α.φ y.2) :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (y.1.2, α.φ y.2)
      (f := (Prod.snd : (Fin 4 → ℝ) × (Fin n → ℝ) → (Fin n → ℝ))) hD hasFDerivAt_snd)
  have h1 : ((g1wdCh i α).φ.transition (g1wdCh i β).φ ∘
      (chartPt (g1wdCh i α) (isChart_g1wdCh i α) hy z hz).baseRet
        (chartPt (g1wdCh i β) (isChart_g1wdCh i β) hy' z' hz')) =
      fun u : (Fin 4 → ℝ) × (Fin n → ℝ) => (u.1, (β.φ ∘ α.ψ) u.2) := by
    funext u
    refine (congrArg ((g1wdCh i α).φ.transition (g1wdCh i β).φ) ?_).trans
      (g1wdCh_transition i α β u)
    exact congrArg Prod.fst (g1wdCh_R i α (u, 0))
  rw [← h1, ← g1wdCh_φ_of_mem hy] at h0
  exact congrArg (fun A : (Fin 4 → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin 4 → ℝ) × (Fin n → ℝ) => A u)
    ((chartPt (g1wdCh i α) (isChart_g1wdCh i α) hy z hz).baseDeriv_eq_of_hasFDerivAt
      (chartPt (g1wdCh i β) (isChart_g1wdCh i β) hy' z' hz') h0)

/-- **The orientations of the kernels are compatible.** -/
theorem orTransfer_g1wdθ (hf : (g1wAM PM).B.IsScFredholmSection (g1wdGr PM id)) {i j : Fin 2}
    {α β : G1wMChart PM n} {y : G1wObj × M}
    (hy : y ∈ (g1wdCh i α).φ.source) (hy' : y ∈ (g1wdCh j β).φ.source)
    (hs : y ∈ (g1wAM PM).X.PObj.smoothSet)
    (z : (g1wdCh i α).φ.model.E 1) (hz : (g1wdCh i α).φ.model.E.toBase 1 z = (g1wdCh i α).φ y)
    (z' : (g1wdCh j β).φ.model.E 1) (hz' : (g1wdCh j β).φ.model.E.toBase 1 z' = (g1wdCh j β).φ y)
    {D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hD : HasFDerivAt (β.φ ∘ α.ψ) D (α.φ y.2))
    (hdet : 0 < LinearMap.det (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) :
    (chartPt (g1wdCh i α) (isAffChart_g1wdGr i α).isChart hy z hz).orTransfer
        (chartPt (g1wdCh j β) (isAffChart_g1wdGr j β).isChart hy' z' hz') hf hs
        ((isAffChart_g1wdGr i α).orθ hf surjective_g1wdT (g1wdθ n) hy z hz hs) =
      (isAffChart_g1wdGr j β).orθ hf surjective_g1wdT (g1wdθ n) hy' z' hz' hs := by
  have hij : i = j := (mem_g1wdCh.1 hy).1.symm.trans (mem_g1wdCh.1 hy').1
  subst hij
  let D' : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearMap.equivOfDetNeZero _ hdet.ne'
  have hD' : ∀ v, D' v = D v := fun _ => rfl
  have hDe : (D' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :=
    LinearMap.ext hD'
  let e : kerOp (g1wdT n) ≃ₗ[ℝ] kerOp (g1wdT n) := (g1wdKer n).symm.trans (D'.trans (g1wdKer n))
  have he : ∀ v, e (g1wdKer n v) = g1wdKer n (D' v) := fun v =>
    congrArg (fun w => g1wdKer n (D' w)) ((g1wdKer n).symm_apply_apply v)
  refine ((isAffChart_g1wdGr i α).orTransfer_orθ hf (isAffChart_g1wdGr i β) surjective_g1wdT
    surjective_g1wdT (g1wdθ n) hy hy' hs z hz z' hz' ?_ e fun v => ?_).trans ?_
  · have h1 : ((g1wdT n 0 ((g1wdCh i α).φ y) : (Fin 4 → ℝ) × (Fin 0 → ℝ))) =
        (g1wdT n 0 ((g1wdCh i β).φ y) : (Fin 4 → ℝ) × (Fin 0 → ℝ)) := by
      have k1 := congrArg (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) => u.1) (g1wdCh_φ_of_mem hy)
      have k2 := congrArg (fun u : (Fin 4 → ℝ) × (Fin n → ℝ) => u.1) (g1wdCh_φ_of_mem hy')
      exact congrArg (fun x : Fin 4 → ℝ => (x, (0 : Fin 0 → ℝ))) (k1.trans k2.symm)
    exact congrArg (fun k : (Fin 4 → ℝ) × (Fin 0 → ℝ) => g1wdGr PM fun _ => (-k).1) h1
  · refine Eq.trans ?_ (g1wdCh_baseDeriv hy hy' z hz z' hz' hD v.1).symm
    have hv : (v.1 : (Fin 4 → ℝ) × (Fin n → ℝ)).1 = 0 := mem_kerOp_g1wdT.1 v.2
    exact Prod.ext hv.symm rfl
  · exact congrArg (fun θ => (isAffChart_g1wdGr i β).orθ hf surjective_g1wdT θ hy' z' hz' hs)
      (g1wdθ_map e D' he (by rw [hDe]; exact hdet))

/-- **The atlas of linear charts of the section `h = id`**, for an orientation `𝒪` of `M`. -/
def g1wdAtlas (𝒪 : G1wOrAtlas PM n) (hf : (g1wAM PM).B.IsScFredholmSection (g1wdGr PM id)) :
    G1wAffAtlas (g1wAM PM).B (g1wdGr PM id) hf where
  ι := Fin 2 × 𝒪.ι
  c a := g1wdCh a.1 (𝒪.ch a.2)
  T _ := g1wdT n
  s _ := fun k : (Fin 4 → ℝ) × (Fin 0 → ℝ) => g1wdGr PM fun _ => k.1
  isAff a := isAffChart_g1wdGr a.1 (𝒪.ch a.2)
  onto _ := surjective_g1wdT
  θ _ := g1wdθ n
  ix y := (y.1.1, 𝒪.ix y.2)
  mem_ix y := mem_g1wdCh.2 ⟨rfl, 𝒪.mem_ix y.2⟩
  compat a b y hy hy' hs z hz z' hz' := by
    obtain ⟨D, hD, hdet⟩ := 𝒪.pos a.2 b.2 y.2 (mem_g1wdCh.1 hy).2 (mem_g1wdCh.1 hy').2
    exact orTransfer_g1wdθ hf hy hy' hs z hz z' hz' hD hdet

end Charts

end GWMemoir
