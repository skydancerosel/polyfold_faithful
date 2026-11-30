import GWMemoir.IndexAtLocal
import GWMemoir.Invariants

/-!
# Theorem 4.6 as a conjunction over chart families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101), in
the form `GWMemoir.Index_4_6`: at every smooth point `x` of the Gromov–Witten polyfold the
representative `F` of the orientation has index `d` in the sense of Definition 6.2.1 of the book
(2021 p. 201, `StrongBundle.IsIndexAt`).

## The reduction

`Index_4_6 o d` is a statement about every smooth point, so it is the conjunction of its
restrictions `Index46On o S d` (the same statement at the smooth points of `S`) over any cover of
the smooth points (`index_4_6_iff_cover`).  On each piece of the cover the index is computed in
one strong bundle chart:

* `Index46ChartModel B f x D`: there are a chart point `p` at `x` (`Polyfold.ChartPoint`) and a
  member `L` of `Lin(f, x)` read in `p` (`Polyfold.ChartPoint.linSet`, Definition 6.2.1) which is
  `D` up to linear isomorphisms `T_zO ≅ V` and `K_z ≅ W` on both sides.  This is how the memoir
  reads the linearization in a chart as a local model (pp. 101–104);
* **`index46_isIndexAt_of_chartModel`**: for an sc-Fredholm section, `Index46ChartModel B f x D`
  with `D` Fredholm gives `B.IsIndexAt f x (ind D)`;
* `index46ModelSet B f 𝒯`: the points at which `f` is modelled on `T₀` for some `T ∈ 𝒯`, a set of
  sc-operators; `index46Lins hg`: the linearizations `Dg(x)` of a map `g` at the smooth points
  of its domain;
* **`index46On_modelSet`**: if every `T ∈ 𝒯` is sc-Fredholm of index `i`, then
  `Index46On o (index46ModelSet o.a.S.A.B o.a.F 𝒯) i`;
* **`index_4_6_iff_cover`**, **`index_4_6_of_modelCover`**: `Index_4_6 o d` is the conjunction
  of its restrictions over any cover of the smooth points, and it holds when the smooth points
  are covered by model sets of families of sc-Fredholm operators of index `d`.

## The chart hypothesis is satisfiable

* **`index46_chartModel_ia`**: in the local strong bundle `E₀ ◁ F → E₀` (`iaBundle`), the section
  `x ↦ (x, g(x))` of an sc-smooth `g` is modelled at every smooth point `x` on `Dg(x)`, in the
  one chart of the bundle;
* `index46_mem_modelSet_ia`: so every smooth point of `E₀` lies in the model set of
  `index46Lins hg` for that section, and `index46_mem_modelSet_ia_op`: for an sc-operator `T`,
  in the model set of `{T}` for the section `x ↦ (x, T₀x)`.

## Reading

`Index46ChartModel` asks for one chart and one member of `Lin(f, x)`; by
`Polyfold.ChartPoint.exists_index_linSet` the index is then that of every member in every chart.
The linear isomorphisms need not be continuous: only kernels and cokernels enter the index.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace GWMemoir

open Polyfold StrongBundle StrongRetr

universe u v w₁ w₂

section Chart

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

variable (B f) in
/-- **The section is modelled on `D` at `x`**: in some strong bundle chart around `x`, some
member `L` of `Lin(f, x)` (Definition 6.2.1 of the book) is `D` after linear isomorphisms
`α : T_zO ≅ V` and `β : K_z ≅ W`, `β ∘ L = D ∘ α`. -/
def Index46ChartModel (x : X) {V : Type w₁} {W : Type w₂} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (D : V →L[ℝ] W) : Prop :=
  ∃ (p : ChartPoint B x) (L : ↥p.T →L[ℝ] ↥p.K), L ∈ p.linSet f ∧
    ∃ (α : ↥p.T ≃ₗ[ℝ] V) (β : ↥p.K ≃ₗ[ℝ] W), ∀ v, β (L v) = D (α v)

variable {V : Type w₁} {W : Type w₂} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The index read in a chart model** (Definition 6.2.1 of the book, 2021 p. 201): if the
sc-Fredholm section `f` is modelled at `x` on a Fredholm operator `D`, then `f` has index
`ind D` at `x`. -/
theorem index46_isIndexAt_of_chartModel (hf : B.IsScFredholmSection f) {x : X}
    {D : V →L[ℝ] W} (hD : D.IsFredholm) (h : Index46ChartModel B f x D) :
    B.IsIndexAt f x (fredholmIndex D) := by
  obtain ⟨p, L, hL, α, β, hLD⟩ := h
  obtain ⟨-, hi⟩ := p.isFredholm_isIndexAt_of_mem_linSet hf hL
  have heq : (L : ↥p.T →ₗ[ℝ] ↥p.K) =
      (β.symm : W →ₗ[ℝ] ↥p.K) ∘ₗ (D : V →ₗ[ℝ] W) ∘ₗ (α : ↥p.T →ₗ[ℝ] V) := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearMap.coe_coe]
    rw [← hLD v, LinearEquiv.symm_apply_apply]
  have hDfi : HasFiniteIndex (D : V →ₗ[ℝ] W) := Polyfold.IsFredholm.hasFiniteIndex hD
  have h1 := HasFiniteIndex.comp (HasFiniteIndex.equiv α) hDfi
  have hLi : fredholmIndex L = fredholmIndex D := by
    change linIndex (L : ↥p.T →ₗ[ℝ] ↥p.K) = linIndex (D : V →ₗ[ℝ] W)
    rw [heq, linIndex_comp h1 (HasFiniteIndex.equiv β.symm),
      linIndex_comp (HasFiniteIndex.equiv α) hDfi, linIndex_equiv, linIndex_equiv, zero_add,
      add_zero]
  rw [← hLi]
  exact hi

/-- With an sc-Fredholm model operator `T` of index `i` on level `0`. -/
theorem index46_isIndexAt_of_scOperator (hf : B.IsScFredholmSection f) {x : X}
    {E F : ScBanach} {T : ScOperator E F} (hT : IsScFredholm T) {i : ℤ} (hi : scIndex T = i)
    (h : Index46ChartModel B f x (T 0)) : B.IsIndexAt f x i := by
  rw [← hi, scIndex_eq_fredholmIndex]
  exact index46_isIndexAt_of_chartModel hf (isScFredholm_iff.1 hT).1 h

/-- **The index is determined by a chart model**: if `f` has index `i` at `x` and is modelled
there on a Fredholm `D`, then `i = ind D`. -/
theorem index46_eq_of_chartModel (hf : B.IsScFredholmSection f) {x : X} {i : ℤ}
    (hi : B.IsIndexAt f x i) {D : V →L[ℝ] W} (hD : D.IsFredholm)
    (h : Index46ChartModel B f x D) : i = fredholmIndex D :=
  hi.unique hf (index46_isIndexAt_of_chartModel hf hD h)

variable (B f) in
/-- **The points modelled on a family of sc-operators**: `x` with `Index46ChartModel B f x T₀`
for some `T ∈ 𝒯`. -/
def index46ModelSet {E F : ScBanach} (𝒯 : Set (ScOperator E F)) : Set X :=
  {x | ∃ T ∈ 𝒯, Index46ChartModel B f x (T 0)}

/-- At the points modelled on a family of sc-Fredholm operators of index `i`, the index is `i`. -/
theorem isIndexAt_of_mem_index46ModelSet (hf : B.IsScFredholmSection f) {E F : ScBanach}
    {𝒯 : Set (ScOperator E F)} {i : ℤ} (h𝒯 : ∀ T ∈ 𝒯, IsScFredholm T ∧ scIndex T = i) {x : X}
    (hx : x ∈ index46ModelSet B f 𝒯) : B.IsIndexAt f x i := by
  obtain ⟨T, hT, hm⟩ := hx
  exact index46_isIndexAt_of_scOperator hf (h𝒯 T hT).1 (h𝒯 T hT).2 hm

end Chart

/-! ## Linearizations of a local model -/

section Lins

variable {E F : ScBanach} {U : Set (E 0)} {g : E 0 → F 0}

/-- **The linearizations `Dg(x)` at the smooth points of the domain**, as sc-operators
(`derivOpAt`). -/
def index46Lins (hg : IsScSmooth U g) : Set (ScOperator E F) :=
  {T | ∃ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1), derivOpAt hg hx hs = T}

/-- If every linearization at a smooth point is sc-Fredholm of index `i`, so is every member of
`index46Lins hg`. -/
theorem index46Lins_spec {hg : IsScSmooth U g} {i : ℤ}
    (h : ∀ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1),
      IsScFredholm (derivOpAt hg hx hs) ∧ scIndex (derivOpAt hg hx hs) = i) :
    ∀ T ∈ index46Lins hg, IsScFredholm T ∧ scIndex T = i := by
  rintro T ⟨x, hx, hs, rfl⟩
  exact h x hx hs

/-- `index46Lins hg` is nonempty when the domain contains `0`. -/
theorem index46Lins_nonempty (hg : IsScSmooth U g) (h0 : (0 : E 0) ∈ U) :
    (index46Lins hg).Nonempty := by
  have hx : (0 : E 1) ∈ E.lvlSet U 1 := by
    change E.toBase 1 0 ∈ U
    rw [map_zero]; exact h0
  have hs : (0 : E 1) ∈ E.smoothLvl 1 := by
    change E.toBase 1 0 ∈ E.smooth
    rw [map_zero]; exact E.smooth.zero_mem
  exact ⟨_, 0, hx, hs, rfl⟩

end Lins

/-! ## The chart hypothesis in the local strong bundles -/

section Local

variable {E F : ScBanach}

/-- **The section of a local model is modelled on its linearization**: in `E₀ ◁ F → E₀`, for
`g : E₀ → F₀` sc-smooth, the section `x ↦ (x, g(x))` is modelled at every smooth point `x` on
`Dg(x)` (the derivative at the level-`1` point `e₁` over `x`), in the one chart of the bundle,
with the sc⁺-section `−g(x)` and the identity isomorphisms. -/
theorem index46_chartModel_ia {g : E 0 → F 0} (hg : IsScSmooth univ g)
    (x : (univ : Set (E 0)))
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E) isOpen_univ)
      (lmPt (E := E))).smoothSet)
    (e₁ : E 1) (he₁ : E.toBase 1 e₁ = (x : E 0)) :
    Index46ChartModel (iaBundle E F) (LocalBundle.sec g) x (scDeriv univ g e₁) := by
  classical
  have hU := relOpen_of_isOpen (E := E) isOpen_univ
  have hgs : (iaBundle E F).IsScSmoothSection (LocalBundle.sec g) :=
    LocalBundle.isScSmoothSection_sec hU lmPt hg
  set e : E 0 := (x : E 0) with hedef
  have he : e ∈ E.smooth := (LocalBundle.mem_smoothSet_iff hU lmPt).1 hx
  have hb : g e ∈ F.smooth := hg.isSc1.isSc0.mem_smooth (mem_univ _) he
  set S := LocalBundle.sec (U := (univ : Set (E 0))) (F := F) fun _ => -g e with hSdef
  have hS : (iaBundle E F).IsScPlusSection S :=
    indexAt_isScPlusSection_const (F.smooth.neg_mem hb)
  have hFs := hgs.sectionAdd hS
  set c := LocalBundle.chart (F := F) hU lmPt with hcdef
  have hc : (iaBundle E F).IsChart c := LocalBundle.isChart_chart hU lmPt
  have hprin : ∀ v : E 0,
      c.principal (sectionAdd LocalBundle.proj (LocalBundle.sec g) S) v = g v + -g e := by
    intro v
    rw [c.principal_sectionAdd hgs.1 hS.1 (show v ∈ c.φ.model.O from mem_univ _)]
    have h1 : ((LocalBundle.baseChart hU lmPt).toPartialEquiv.symm v : E 0) = v :=
      (LocalBundle.baseChart hU lmPt).toPartialEquiv.right_inv (mem_univ _)
    change g ((LocalBundle.baseChart hU lmPt).toPartialEquiv.symm v : E 0) + -g e = g v + -g e
    rw [h1]
  have hsrc : x ∈ c.φ.source := mem_univ _
  have h0z : IsZeroAt LocalBundle.proj (sectionAdd LocalBundle.proj (LocalBundle.sec g) S) x :=
    (c.isZeroAt_iff hFs.1 hsrc).2 ((hprin _).trans (add_neg_cancel _))
  let p₀ : ChartPoint (iaBundle E F) x :=
    { c := c
      isChart := hc
      mem_source := hsrc
      z := e₁
      toBase_z := he₁ }
  have hzU : p₀.z ∈ E.lvlSet c.U 1 := mem_univ _
  have hr : r c.R = id := funext fun u => rfl
  have hDr : scDeriv c.U (r c.R) p₀.z = ContinuousLinearMap.id ℝ _ := by
    rw [hr]
    exact scDeriv_eq_of_hasFDerivAt c.relOpen (isScSmooth_id c.relOpen.isScDomain).isSc1 hzU
      (hasFDerivAt_id _)
  have hsm : IsScSmooth c.U
      (c.principal (sectionAdd LocalBundle.proj (LocalBundle.sec g) S) ∘ r c.R) := by
    have h1 := (hFs.isScSmoothRetractMap hc).comp_isScSmooth
      (c.isRetraction.baseRetraction c.relOpen) c.base_retract
    exact (h1.snd c.relOpen.isScDomain).congr c.relOpen.isScDomain fun _ _ => rfl
  have hcomp : c.principal (sectionAdd LocalBundle.proj (LocalBundle.sec g) S) ∘ r c.R =
      fun v => g v + -g e := by
    rw [hr]; exact funext hprin
  have hDg : scDeriv c.U (c.principal (sectionAdd LocalBundle.proj (LocalBundle.sec g) S) ∘
      r c.R) p₀.z = scDeriv univ g e₁ := by
    rw [hcomp]
    have hsm' : IsScSmooth c.U (fun v => g v + -g e) := hcomp ▸ hsm
    have hA := hsm'.isSc1.isSc1With_scDeriv.hasFDerivWithinAt p₀.z hzU
    have hB : HasFDerivWithinAt ((fun v => g v + -g e) ∘ E.toBase 1)
        ((scDeriv univ g e₁).comp (E.toBase 1)) (E.lvlSet univ 1) e₁ :=
      (hg.isSc1.isSc1With_scDeriv.hasFDerivWithinAt e₁ (mem_univ _)).add_const (-g e)
    exact ContinuousLinearMap.ext_of_comp_toBase_one (E := E)
      ((hU.isScDomain.uniqueDiffWithinAt 1 e₁ (mem_univ _)).eq hA hB)
  have hK := p₀.scDeriv_mem_K hFs h0z
  set L : ↥p₀.T →L[ℝ] ↥p₀.K :=
    (linAt p₀.c.U p₀.c.R (p₀.c.principal (sectionAdd LocalBundle.proj (LocalBundle.sec g) S))
      p₀.z).codRestrict p₀.K (fun v => hK v) with hLdef
  have hL : L ∈ p₀.linSet (LocalBundle.sec g) :=
    ⟨S, hS, h0z, 0, p₀.isScPlusOp_zero hx, fun v => by
      rw [zero_apply, Submodule.coe_zero, add_zero]; rfl⟩
  have hTt : p₀.T = ⊤ := eq_top_iff.2 fun v _ => ⟨v, by rw [hDr]; rfl⟩
  have hKt : p₀.K = ⊤ := eq_top_iff.2 fun k _ => ⟨k, rfl⟩
  refine ⟨p₀, L, hL, LinearEquiv.ofTop p₀.T hTt, LinearEquiv.ofTop p₀.K hKt, fun v => ?_⟩
  change ((L v : ↥p₀.K) : p₀.c.F 0) = scDeriv univ g e₁ ((v : ↥p₀.T) : p₀.c.φ.model.E 0)
  rw [hLdef]
  exact congrArg (fun D : E 0 →L[ℝ] F 0 => D v.1) hDg

/-- **Every smooth point of `E₀` is modelled on the linearizations of `g`**: it lies in
`index46ModelSet` of `index46Lins hg` for the section `x ↦ (x, g(x))` of `E₀ ◁ F`. -/
theorem index46_mem_modelSet_ia {g : E 0 → F 0} (hg : IsScSmooth univ g)
    (x : (univ : Set (E 0)))
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E) isOpen_univ)
      (lmPt (E := E))).smoothSet) :
    x ∈ index46ModelSet (iaBundle E F) (LocalBundle.sec g) (index46Lins hg) := by
  have hU := relOpen_of_isOpen (E := E) isOpen_univ
  have he : (x : E 0) ∈ E.smooth := (LocalBundle.mem_smoothSet_iff hU lmPt).1 hx
  obtain ⟨e₁, he₁⟩ := (E.mem_smooth_iff.1 he) 1
  have hx1 : e₁ ∈ E.lvlSet univ 1 := mem_univ _
  have hs1 : e₁ ∈ E.smoothLvl 1 := by
    change E.toBase 1 e₁ ∈ E.smooth
    rw [he₁]; exact he
  refine ⟨derivOpAt hg hx1 hs1, ⟨e₁, hx1, hs1, rfl⟩, ?_⟩
  rw [derivOpAt_zero]
  exact index46_chartModel_ia hg x hx e₁ he₁

/-- **An sc-operator as a local model**: every smooth point of `E₀` lies in the model set of
any family `𝒯 ∋ T` for the section `x ↦ (x, T₀x)` of `E₀ ◁ F`. -/
theorem index46_mem_modelSet_ia_op {T : ScOperator E F} {𝒯 : Set (ScOperator E F)} (hT : T ∈ 𝒯)
    (x : (univ : Set (E 0)))
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E) isOpen_univ)
      (lmPt (E := E))).smoothSet) :
    x ∈ index46ModelSet (iaBundle E F) (LocalBundle.sec (T 0)) 𝒯 := by
  have hU := relOpen_of_isOpen (E := E) isOpen_univ
  have he : (x : E 0) ∈ E.smooth := (LocalBundle.mem_smoothSet_iff hU lmPt).1 hx
  obtain ⟨e₁, he₁⟩ := (E.mem_smooth_iff.1 he) 1
  have hg := T.isScSmooth hU.isScDomain
  have hD : scDeriv univ (T 0) e₁ = T 0 :=
    scDeriv_eq_of_hasFDerivAt hU hg.isSc1 (mem_univ _) (T 0).hasFDerivAt
  refine ⟨T, hT, ?_⟩
  have h := index46_chartModel_ia (F := F) hg x hx e₁ he₁
  rwa [hD] at h

end Local

/-! ## Restrictions of the index statement of an orientation -/

section Orient

open Polyfold.StrongPolyfoldBundle

variable {Yb Zb : Type u} [TopologicalSpace Yb] [TopologicalSpace Zb] {pb : Yb → Zb}
  {cb : StrongPolyfoldBundle pb} {s : FredholmSection cb}

/-- **The index statement at the smooth points of `S`**: the representative `F` of the
orientation has index `i` at every smooth point of `S`. -/
def Index46On (o : OrientationRep s) (S : Set o.a.S.A.Obj) (i : ℤ) : Prop :=
  ∀ x ∈ o.a.S.A.X.PObj.smoothSet, x ∈ S → o.a.S.A.B.IsIndexAt o.a.F x i

variable {o : OrientationRep s} {i : ℤ}

/-- **The statement over a union is the conjunction of the statements over the pieces.** -/
theorem index46On_iUnion {ι : Sort*} (S : ι → Set o.a.S.A.Obj) :
    Index46On o (⋃ j, S j) i ↔ ∀ j, Index46On o (S j) i := by
  constructor
  · intro h j x hx hxS
    exact h x hx (mem_iUnion.2 ⟨j, hxS⟩)
  · intro h x hx hxS
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxS
    exact h j x hx hj

/-- **The statement on a cover of the smooth points is the statement on all of them.** -/
theorem index46On_cover {ι : Sort*} (S : ι → Set o.a.S.A.Obj)
    (hcov : o.a.S.A.X.PObj.smoothSet ⊆ ⋃ j, S j) :
    (∀ x ∈ o.a.S.A.X.PObj.smoothSet, o.a.S.A.B.IsIndexAt o.a.F x i) ↔
      ∀ j, Index46On o (S j) i := by
  rw [← index46On_iUnion S]
  constructor
  · intro h x hx _
    exact h x hx
  · intro h x hx
    exact h x hx (hcov hx)

/-- **The index on the model set of a family of sc-Fredholm operators of index `i`.** -/
theorem index46On_modelSet {E F : ScBanach} (𝒯 : Set (ScOperator E F))
    (h𝒯 : ∀ T ∈ 𝒯, IsScFredholm T ∧ scIndex T = i) :
    Index46On o (index46ModelSet o.a.S.A.B o.a.F 𝒯) i :=
  fun _ _ hx => isIndexAt_of_mem_index46ModelSet o.hF.2 h𝒯 hx

/-- **The index on the points modelled on the linearizations of a local model** `g` whose
linearizations at smooth points are sc-Fredholm of index `i`. -/
theorem index46On_lins {E F : ScBanach} {U : Set (E 0)} {g : E 0 → F 0} (hg : IsScSmooth U g)
    (h : ∀ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1),
      IsScFredholm (derivOpAt hg hx hs) ∧ scIndex (derivOpAt hg hx hs) = i) :
    Index46On o (index46ModelSet o.a.S.A.B o.a.F (index46Lins hg)) i :=
  index46On_modelSet _ (index46Lins_spec h)

/-- **The index on a cover by model sets**: if the smooth points are covered by the model sets of
families `𝒯 j` of sc-Fredholm operators of index `i`, the index is `i` at every smooth point. -/
theorem index46_of_modelCover {ι : Type} {X Y : ι → ScBanach}
    (𝒯 : ∀ j, Set (ScOperator (X j) (Y j))) (h𝒯 : ∀ j, ∀ T ∈ 𝒯 j, IsScFredholm T ∧ scIndex T = i)
    (hcov : o.a.S.A.X.PObj.smoothSet ⊆ ⋃ j, index46ModelSet o.a.S.A.B o.a.F (𝒯 j)) :
    ∀ x ∈ o.a.S.A.X.PObj.smoothSet, o.a.S.A.B.IsIndexAt o.a.F x i :=
  (index46On_cover _ hcov).2 fun j => index46On_modelSet (𝒯 j) (h𝒯 j)

end Orient

/-! ## `Index_4_6` -/

section GW

open Polyfold.StrongPolyfoldBundle GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q} {k' : ℕ} {δ' : ℝ}

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel om m k δ C}
  {ιV : FibreRepresentation om m k δ L V.toBanachFunctor J k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}
  {h : CRProps Fb h339 ιV hd c} {o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h)}

/-- **`Index_4_6` is the statement on all smooth points.** -/
theorem index_4_6_iff_index46On (d : ℕ) : Index_4_6 o d ↔ Index46On o univ (d : ℤ) :=
  ⟨fun H x hx _ => H x hx, fun H x hx => H x hx (mem_univ x)⟩

/-- **Memoir Theorem 4.6 as a conjunction over a cover** (p. 101): for any cover `S` of the
smooth points of the Gromov–Witten polyfold, `Index_4_6 o d` holds iff it holds on every
piece. -/
theorem index_4_6_iff_cover {ι : Sort*} (S : ι → Set o.a.S.A.Obj)
    (hcov : o.a.S.A.X.PObj.smoothSet ⊆ ⋃ j, S j) (d : ℕ) :
    Index_4_6 o d ↔ ∀ j, Index46On o (S j) (d : ℤ) :=
  index46On_cover S hcov

/-- **Memoir Theorem 4.6 from a cover by chart models** (p. 101): if every smooth point of the
Gromov–Witten polyfold is modelled, in a strong bundle chart, on an sc-Fredholm operator of
index `d` from one of the families `𝒯 j`, then `Index_4_6 o d`. -/
theorem index_4_6_of_modelCover {ι : Type} {X Y : ι → ScBanach}
    (𝒯 : ∀ j, Set (ScOperator (X j) (Y j))) {d : ℕ}
    (h𝒯 : ∀ j, ∀ T ∈ 𝒯 j, IsScFredholm T ∧ scIndex T = d)
    (hcov : o.a.S.A.X.PObj.smoothSet ⊆ ⋃ j, index46ModelSet o.a.S.A.B o.a.F (𝒯 j)) :
    Index_4_6 o d :=
  index46_of_modelCover 𝒯 h𝒯 hcov

end GW

end GWMemoir
