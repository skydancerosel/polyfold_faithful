import GWMemoir.Index46FBridge

/-!
# Theorem 4.6 from the fillings of the Cauchy–Riemann section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101), as
the named `GWMemoir.Index_4_6`, and Propositions 4.7, 4.23, 4.25 in the charts of the
Gromov–Witten polyfold (`GWMemoir.CRProps`, `GWMemoir.ChartProps`).

## Reduction to the fillings

`CRProps` provides at every smooth point `x₀` a strong bundle chart centred at `x₀` and a
filling `g` of the principal part of `∂̄_J` with `Dg(0)` sc-Fredholm.  By
`GWMemoir.index46F_isIndexAt` the index of Definition 6.2.1 at `x₀` is `ind Dg(0)`.  So:

* **`index_4_6_iff_fillerIndex`**: with the orientation `o` on the model functor (`o.a` the
  representative of `∂̄_J` built from the functor, as in `memoir_theorem_1_12`), `Index_4_6 o d`
  holds iff at every smooth point every filling index (`Index46FFillerIndex`) is `d`; and at every
  smooth point a filling index exists (`exists_fillerIndex_gw`);
* the statement uses no chart hypothesis beyond `CRProps`.

## The fillings that are local models

* `Index46FFillerModel B f x₀ 𝒯`: a centred chart at `x₀` with a filling `g`, sc-smooth on `U`,
  whose linearization `Dg(0)` is `T₀` for some `T ∈ 𝒯` up to topological linear isomorphisms;
  `index46FModelSet B f 𝒯`: these points;
* **`index46F_isIndexAt_of_fillerModel`**: if every `T ∈ 𝒯` is sc-Fredholm of index `i`, the
  index at such a point is `i`; **`index46FOn_modelSet`**, `index46FOn_lins`: the statement
  `Index46On o S i` on these points, for any orientation (no `Index46ChartModel` hypothesis);
* `index_4_6_of_fillerModelCover`: `Index_4_6 o d` when every smooth point is such a point for a
  family of index `d`;
* **`index46F_lins_witness`**, **`index46F_mem_modelSet_ia`**: the hypothesis holds at `0` in the
  local strong bundle of the model itself (the identity chart, which is centred at `0`, and the
  model as its own filling).
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace GWMemoir

open Polyfold StrongBundle StrongRetr

universe u v w₁ w₂

/-! ## Fillings conjugate to a model -/

section Model

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

variable (B f) in
/-- **The filling at `x₀` is a local model from `𝒯`**: a strong bundle chart `c` centred at
`x₀`, a filling `g` of `f̂` (Definition 3.1.4) sc-smooth on `U`, an sc-operator `T ∈ 𝒯` and
topological linear isomorphisms `α : E₀ ≅ X₀`, `β : F₀ ≅ Y₀` with `β ∘ Dg(0) = T₀ ∘ α`. -/
def Index46FFillerModel (x₀ : X) {E' F' : ScBanach} (𝒯 : Set (ScOperator E' F')) : Prop :=
  ∃ (c : StrongBundleChart PX P) (_ : B.IsChart c) (_ : x₀ ∈ c.φ.source) (_ : c.φ x₀ = 0)
    (h0 : (0 : c.φ.model.E 0) ∈ c.U) (g : c.φ.model.E 0 → c.F 0)
    (_ : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f) g) (_ : IsScSmooth c.U g),
    ∃ T ∈ 𝒯, ∃ (α : c.φ.model.E 0 ≃L[ℝ] E' 0) (β : c.F 0 ≃L[ℝ] F' 0),
      ∀ v, β (scDeriv c.U g 0 v) = T 0 (α v)

variable (B f) in
/-- The points at which the filling is a local model from `𝒯`. -/
def index46FModelSet {E' F' : ScBanach} (𝒯 : Set (ScOperator E' F')) : Set X :=
  {x | Index46FFillerModel B f x 𝒯}

/-- **A filling conjugate to an sc-Fredholm model of index `i` has filling index `i`.** -/
theorem index46F_fillerIndex_of_fillerModel {E' F' : ScBanach} {𝒯 : Set (ScOperator E' F')}
    {i : ℤ} (h𝒯 : ∀ T ∈ 𝒯, IsScFredholm T ∧ scIndex T = i) {x₀ : X}
    (h : Index46FFillerModel B f x₀ 𝒯) : Index46FFillerIndex B f x₀ i := by
  obtain ⟨c, hc, hxV, hφ0, h0, g, hfill, hg, T, hT, α, β, hαβ⟩ := h
  have hTF := (isScFredholm_iff.1 (h𝒯 T hT).1).1
  obtain ⟨hiff, hind⟩ := isFredholm_iff_of_conj (L := scDeriv c.U g 0) (L' := T 0) (A := α)
    (Γ := β) fun v => (hαβ v).symm
  have hF := hiff.2 hTF
  refine ⟨c, hc, hxV, hφ0, h0, g, hfill, hg, hF, ?_⟩
  rw [← hind hF, ← scIndex_eq_fredholmIndex]
  exact (h𝒯 T hT).2

/-- **The index at a point whose filling is a local model of index `i` is `i`.** -/
theorem index46F_isIndexAt_of_fillerModel (hf : B.IsScFredholmSection f)
    (hsec : B.HasScPlusSectionsThrough) {E' F' : ScBanach} {𝒯 : Set (ScOperator E' F')}
    {i : ℤ} (h𝒯 : ∀ T ∈ 𝒯, IsScFredholm T ∧ scIndex T = i) {x₀ : X}
    (hx₀ : x₀ ∈ PX.smoothSet) (h : x₀ ∈ index46FModelSet B f 𝒯) : B.IsIndexAt f x₀ i :=
  (index46F_isIndexAt_iff hf hsec hx₀ (index46F_fillerIndex_of_fillerModel h𝒯 h) i).2 rfl

end Model

/-! ## The statement on the points whose filling is a local model -/

section Orient

open Polyfold.StrongPolyfoldBundle

variable {Yb Zb : Type u} [TopologicalSpace Yb] [TopologicalSpace Zb] {pb : Yb → Zb}
  {cb : StrongPolyfoldBundle pb} {s : FredholmSection cb} {o : OrientationRep s} {i : ℤ}

/-- **The index on the points whose filling is a model from a family of index `i`**, for any
orientation. -/
theorem index46FOn_modelSet {E F : ScBanach} (𝒯 : Set (ScOperator E F))
    (h𝒯 : ∀ T ∈ 𝒯, IsScFredholm T ∧ scIndex T = i) :
    Index46On o (index46FModelSet o.a.S.A.B o.a.F 𝒯) i :=
  fun _ hx hm => index46F_isIndexAt_of_fillerModel o.hF.2 o.hsec h𝒯 hx hm

/-- **The index on the points whose filling is a linearization of a local model** `g` whose
linearizations at smooth points are sc-Fredholm of index `i`. -/
theorem index46FOn_lins {E F : ScBanach} {U : Set (E 0)} {g : E 0 → F 0} (hg : IsScSmooth U g)
    (h : ∀ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1),
      IsScFredholm (derivOpAt hg hx hs) ∧ scIndex (derivOpAt hg hx hs) = i) :
    Index46On o (index46FModelSet o.a.S.A.B o.a.F (index46Lins hg)) i :=
  index46FOn_modelSet _ (index46Lins_spec h)

/-- **The index on a cover by filling models**: if the smooth points are covered by the points
whose filling is a model from families `𝒯 j` of index `i`, the index is `i` at every smooth
point. -/
theorem index46F_of_modelCover {ι : Type} {X Y : ι → ScBanach}
    (𝒯 : ∀ j, Set (ScOperator (X j) (Y j))) (h𝒯 : ∀ j, ∀ T ∈ 𝒯 j, IsScFredholm T ∧ scIndex T = i)
    (hcov : o.a.S.A.X.PObj.smoothSet ⊆ ⋃ j, index46FModelSet o.a.S.A.B o.a.F (𝒯 j)) :
    ∀ x ∈ o.a.S.A.X.PObj.smoothSet, o.a.S.A.B.IsIndexAt o.a.F x i :=
  (index46On_cover _ hcov).2 fun j => index46FOn_modelSet (𝒯 j) (h𝒯 j)

end Orient

/-! ## The hypothesis holds in the local strong bundles -/

section Local

variable {E F : ScBanach}

/-- The point `0` of the local strong bundle `E₀ ◁ F → E₀`. -/
abbrev iaZero (E : ScBanach) : (univ : Set (E 0)) := ⟨0, mem_univ _⟩

lemma iaZero_mem_smoothSet :
    iaZero E ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E) isOpen_univ)
      (lmPt (E := E))).smoothSet :=
  (LocalBundle.mem_smoothSet_iff _ _).2 E.smooth.zero_mem

/-- **A local model is its own filling at `0`**: in `E₀ ◁ F → E₀`, for `g` sc-smooth on `E₀`, the
point `0` lies in `index46FModelSet` of the linearizations of `g` for the section
`x ↦ (x, g(x))`, in the one chart of the bundle (centred at `0`), with `g` as the filling and
the identity isomorphisms. -/
theorem index46F_mem_modelSet_ia {g : E 0 → F 0} (hg : IsScSmooth univ g) :
    iaZero E ∈ index46FModelSet (iaBundle E F) (LocalBundle.sec g) (index46Lins hg) := by
  classical
  have hU := relOpen_of_isOpen (E := E) isOpen_univ
  set c := LocalBundle.chart (F := F) hU lmPt with hcdef
  have hc : (iaBundle E F).IsChart c := LocalBundle.isChart_chart hU lmPt
  have hprin : c.principal (LocalBundle.sec g) = g := by
    funext v
    have h1 : ((LocalBundle.baseChart hU lmPt).toPartialEquiv.symm v : E 0) = v :=
      (LocalBundle.baseChart hU lmPt).toPartialEquiv.right_inv (mem_univ _)
    change g ((LocalBundle.baseChart hU lmPt).toPartialEquiv.symm v : E 0) = g v
    rw [h1]
  have h0 : (0 : c.φ.model.E 0) ∈ c.U := mem_univ _
  have hfill : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal (LocalBundle.sec g)) g := by
    rw [hprin]
    exact isFilling2021_of_R_eq_self c.relOpen c.isRetraction (fun _ => rfl) h0 hg
  have hx1 : (0 : E 1) ∈ E.lvlSet univ 1 := mem_univ _
  have hs1 : (0 : E 1) ∈ E.smoothLvl 1 := by
    change E.toBase 1 0 ∈ E.smooth
    rw [map_zero]; exact E.smooth.zero_mem
  refine ⟨c, hc, mem_univ _, rfl, h0, g, hfill, hg, derivOpAt hg hx1 hs1, ⟨0, hx1, hs1, rfl⟩,
    ContinuousLinearEquiv.refl ℝ _, ContinuousLinearEquiv.refl ℝ _, fun v => ?_⟩
  rw [derivOpAt_zero]
  rfl

/-- **Every family has points whose filling is one of its linearizations**: if the domain `U` of
`g` contains `0`, some linearization `T` of `g` has the point `0` of the local strong bundle of
`x ↦ (x, T₀x)` in `index46FModelSet` of the linearizations of `g`. -/
theorem index46F_lins_witness {U : Set (E 0)} {g : E 0 → F 0} (hg : IsScSmooth U g)
    (h0 : (0 : E 0) ∈ U) :
    ∃ T ∈ index46Lins hg,
      iaZero E ∈ index46FModelSet (iaBundle E F) (LocalBundle.sec (T 0)) (index46Lins hg) := by
  obtain ⟨T, hT⟩ := index46Lins_nonempty hg h0
  have hU := relOpen_of_isOpen (E := E) isOpen_univ
  have hTs := T.isScSmooth hU.isScDomain
  obtain ⟨c, hc, hxV, hφ0, h0', g', hfill, hg', T', hT', α, β, hαβ⟩ :=
    index46F_mem_modelSet_ia (F := F) hTs
  refine ⟨T, hT, c, hc, hxV, hφ0, h0', g', hfill, hg', T, hT, α, β, fun v => ?_⟩
  obtain ⟨x, hx, hs, rfl⟩ := hT'
  rw [hαβ v, derivOpAt_scOperator T isOpen_univ hTs hx hs]

end Local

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

/-- `ChartProps` at every smooth point, for the representative built from the model functor. -/
theorem chartProps_of_sectionRep (h : CRProps Fb h339 ιV hd c)
    (a : SectionRep (gwBundle hTF hLF Fb h339 c))
    (ha : a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1) :
    ∀ x ∈ a.S.A.X.PObj.smoothSet, ChartProps (B := a.S.A.B) a.F x := by
  subst ha
  exact h.2

variable {h : CRProps Fb h339 ιV hd c} {o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h)}

/-- **A filling index exists at every smooth point** of the Gromov–Witten polyfold, for the
representative built from the model functor, and the index there is that of the filling. -/
theorem exists_fillerIndex_gw
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1) :
    ∀ x ∈ o.a.S.A.X.PObj.smoothSet, ∃ i : ℤ,
      Index46FFillerIndex o.a.S.A.B o.a.F x i ∧ o.a.S.A.B.IsIndexAt o.a.F x i :=
  fun x hx => index46F_isIndexAt_of_chartProps o.hF.2 o.hsec hx
    (chartProps_of_sectionRep h o.a ho x hx)

/-- **Memoir Theorem 4.6 is the index of the fillings** (p. 101, with Propositions 4.7, 4.23,
4.25 in the charts of `CRProps`): for the orientation on the model functor, `Index_4_6 o d`
holds iff at every smooth point every filling of `∂̄_J` in a centred chart has `ind Dg(0) = d`. -/
theorem index_4_6_iff_fillerIndex
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1) (d : ℕ) :
    Index_4_6 o d ↔ ∀ x ∈ o.a.S.A.X.PObj.smoothSet, ∀ i : ℤ,
      Index46FFillerIndex o.a.S.A.B o.a.F x i → i = d := by
  constructor
  · intro H x hx i hi
    exact ((index46F_isIndexAt_iff o.hF.2 o.hsec hx hi d).1 (H x hx)).symm
  · intro H x hx
    obtain ⟨i, hi, hidx⟩ := exists_fillerIndex_gw ho x hx
    rwa [H x hx i hi] at hidx

/-- **`Index_4_6` from one filling at each point**: it suffices that at every smooth point some
filling has `ind Dg(0) = d`. -/
theorem index_4_6_of_fillerIndex {d : ℕ}
    (H : ∀ x ∈ o.a.S.A.X.PObj.smoothSet, Index46FFillerIndex o.a.S.A.B o.a.F x d) :
    Index_4_6 o d :=
  fun x hx => (index46F_isIndexAt_iff o.hF.2 o.hsec hx (H x hx) d).2 rfl

/-- **Memoir Theorem 4.6 from fillings that are local models** (p. 101): if at every smooth point
the filling in some centred chart is a model from one of the families `𝒯 j` of sc-Fredholm
operators of index `d`, then `Index_4_6 o d`. -/
theorem index_4_6_of_fillerModelCover {ι : Type} {X Y : ι → ScBanach}
    (𝒯 : ∀ j, Set (ScOperator (X j) (Y j))) {d : ℕ}
    (h𝒯 : ∀ j, ∀ T ∈ 𝒯 j, IsScFredholm T ∧ scIndex T = d)
    (hcov : o.a.S.A.X.PObj.smoothSet ⊆ ⋃ j, index46FModelSet o.a.S.A.B o.a.F (𝒯 j)) :
    Index_4_6 o d :=
  index46F_of_modelCover 𝒯 h𝒯 hcov

end GW

end GWMemoir
