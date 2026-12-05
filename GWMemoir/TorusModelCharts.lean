import GWMemoir.TorusChartProps
import GWMemoir.CauchyRiemannFredholm
import Polyfold.Chapter18.AuxiliaryNormsDirect
import GWMemoir.SaFibSection

/-!
# Propositions 4.7, 4.23, 4.25 in the charts of the strong bundle model

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101),
Propositions 4.7 (p. 102), 4.23 (p. 118), 4.25 (p. 121), and the strong bundle model
`W_Ψ̄ = ⊔ K_λ → X_Ψ = ⊔ O_λ` of the 2021 book, §17.7 (pp. 826–828).

The memoir's `CRProps` asks Proposition 4.7 and the chart data of Propositions 4.7, 4.23, 4.25 for
the model functor `F` of a covering family, in the charts of the disjoint union `⊔ K_λ`.  The
charts of `⊔ K_λ` are the charts of the summands pushed forward along `Sigma.mk λ`
(`StrongBundle.sigma`), so these properties are those of the pieces `F_λ : O_λ → K_λ`.

## What is formalized

* `chartProps_sigmaSection`: `ChartProps` for a piece `g_λ` at `x` gives `ChartProps` for
  `sigmaSection g` at `(λ, x)`, in the pushed chart.
* `prop_4_7_section_sigmaSection`: Proposition 4.7 (sc-smooth, regularizing) for every piece gives
  it for `sigmaSection g`.
* `eq_sigmaSection_pieces`: every section of `⊔ K_λ → ⊔ O_λ` is `sigmaSection` of its pieces.
* **`chartProps_modelSEP_of_local`** and **`crProps_of_pieces`**: `CRProps` for the model functor
  `F = ∂̄_J` of a covering family follows from Proposition 4.7 and `ChartProps` at every smooth
  point
  for each piece `F_λ` in the strong bundle `K_λ → O_λ` of the uniformizer `Ψ̄_λ`.
* `chartProps_scOperator_open`, `prop_4_7_section_scOperator_open`: `x ↦ (x, T₀ x)` over an open
  `U ⊆ E₀` (the uniformizer domains `O_c = {ξ : ‖P ξ − c‖ < r}` of the torus), at every smooth
  point; `torusLift_chartProps_open`, `torusLift_prop_4_7_open` for `D = ∂̄_{J₀}` on `sphere3`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongBundle

universe u

section Sigma

variable {ι : Type*} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, ParacompactSpace (X i)] {PX : ∀ i, MPolyfold (X i)}
  {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
  [∀ i, ParacompactSpace (Y i)] {p : ∀ i, Y i → X i}
  [∀ i x, AddCommGroup (p i ⁻¹' {x})] [∀ i x, Module ℝ (p i ⁻¹' {x})]
  {B : ∀ i, StrongBundle (PX i) (p i)}

/-- The principal part of `sigmaSection g` in a pushed chart is that of `g i` in the chart. -/
theorem principal_sigmaPush (g : ∀ i, X i → Y i) {i : ι} (c : StrongBundleChart (PX i) (p i))
    (hP : Continuous (p i)) :
    (c.sigmaPush hP).principal (sigmaSection g) = c.principal (g i) := by
  funext z
  change ((c.sigmaPush hP) ⟨i, g i (c.φ.symm z)⟩).2 = (c (g i (c.φ.symm z))).2
  rw [StrongBundleChart.sigmaPush_apply]

/-- **`ChartProps` in the charts of a disjoint union** (memoir Propositions 4.7, 4.23, 4.25,
pp. 102–121, in the charts of `⊔ K_λ`, 2021 §17.7): the chart data of a piece `g_i` at `x`,
pushed forward along `Sigma.mk i`, are chart data of `sigmaSection g` at `(i, x)`. -/
theorem chartProps_sigmaSection (g : ∀ i, X i → Y i) {i : ι} {x : X i}
    (h : ChartProps (B := B i) (g i) x) :
    ChartProps (B := StrongBundle.sigma B) (sigmaSection g) (⟨i, x⟩ : Σ i, X i) := by
  obtain ⟨c, hc, hxV, hφ0, h0, hUo, g', hfill, A, H, h47, h423, h425, hAH, hA, B', X', hBX, hB',
    hAB, hXH, hker, hint⟩ := h
  refine ⟨c.sigmaPush (B i).continuous, isChart_sigmaPush hc, ⟨x, hxV, rfl⟩, ?_, h0, hUo, g',
    ?_, A, H, h47, h423, h425, hAH, hA, B', X', hBX, hB', hAB, hXH, hker, hint⟩
  · change MPolyfold.sigmaChart i c.φ ⟨i, x⟩ = 0
    rw [MPolyfold.sigmaChart_apply]; exact hφ0
  · change IsFilling2021 c.relOpen c.isRetraction h0
      ((c.sigmaPush (B i).continuous).principal (sigmaSection g)) g'
    rw [principal_sigmaPush]; exact hfill

/-- **Memoir Proposition 4.7 for a disjoint union** (p. 102): sc-smooth and regularizing pieces
give an sc-smooth regularizing `sigmaSection g`. -/
theorem prop_4_7_section_sigmaSection (g : ∀ i, X i → Y i)
    (h : ∀ i, Prop_4_7_section (B i) (g i)) :
    Prop_4_7_section (StrongBundle.sigma B) (sigmaSection g) :=
  ⟨(isScSmoothSection_sigma_iff B g).2 fun i => (h i).1,
    regularizing_sigmaSection B (fun i => (h i).1.1) fun i => (h i).2⟩

/-- **`ChartProps` at every smooth point of a disjoint union** from those of the pieces. -/
theorem chartProps_sigmaSection_all (g : ∀ i, X i → Y i)
    (h : ∀ i, ∀ x ∈ (PX i).smoothSet, ChartProps (B := B i) (g i) x) :
    ∀ x ∈ (MPolyfold.sigma PX).smoothSet,
      ChartProps (B := StrongBundle.sigma B) (sigmaSection g) x := by
  rintro ⟨i, x⟩ hx
  exact chartProps_sigmaSection g (h i x ((MPolyfold.mem_smoothSet_sigma_iff PX x).1 hx))

/-- The piece `O_i → K_i` of a section of `⊔ K_λ → ⊔ O_λ`. -/
def sectionPiece (f : (Σ i, X i) → Σ i, Y i) (hf : IsSection (sigmaBundleProj p) f) (i : ι)
    (x : X i) : Y i :=
  sigmaLift i (f ⟨i, x⟩) (congrArg Sigma.fst (hf ⟨i, x⟩))

/-- **Every section of `⊔ K_λ → ⊔ O_λ` is `sigmaSection` of its pieces.** -/
theorem eq_sigmaSection_pieces (f : (Σ i, X i) → Σ i, Y i)
    (hf : IsSection (sigmaBundleProj p) f) : f = sigmaSection (sectionPiece f hf) := by
  funext ⟨i, x⟩
  exact (mk_sigmaLift i (f ⟨i, x⟩) (congrArg Sigma.fst (hf ⟨i, x⟩))).symm

/-- The pieces of a section are sections. -/
theorem isSection_sectionPiece (f : (Σ i, X i) → Σ i, Y i)
    (hf : IsSection (sigmaBundleProj p) f) (i : ι) : IsSection (p i) (sectionPiece f hf i) := by
  intro x
  have h := hf ⟨i, x⟩
  rw [eq_sigmaSection_pieces f hf] at h
  exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

end Sigma

/-! ### `CRProps` from the pieces -/

section Model

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q} {k' : ℕ} {δ' : ℝ}

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel om m k δ C}
  {ιV : FibreRepresentation om m k δ L V.toBanachFunctor J k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

variable (Fb h339 ιV hd c) in
/-- The piece `F_λ : O_λ → K_λ` of the model functor `F = ∂̄_J` (memoir p. 101) on the
uniformizer `Ψ̄_λ` of the covering family. -/
abbrev dbarPiece :=
  sectionPiece (p := fun i => (c.Ψ i).1.p) (dbarFunctor Fb h339 ιV hd c)
    (isSection_modelSection (ofProposition_3_39 Fb h339) c.Ψ (ιV.dbar hd))

/-- **`chartProps_modelSEP_of_local`**: the chart data of `F = ∂̄_J` at every smooth point of
the model `X_Ψ = ⊔ O_λ`, in the charts of `W_Ψ̄ = ⊔ K_λ`, from those of the pieces. -/
theorem chartProps_modelSEP_of_local
    (hch : ∀ i, ∀ x ∈ (c.Ψ i).1.base.P.smoothSet,
      ChartProps (B := (c.Ψ i).1.B) (dbarPiece Fb h339 ιV hd c i) x) :
    ∀ x₀ ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet,
      ChartProps (B := ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).B)
        (dbarFunctor Fb h339 ιV hd c) x₀ := by
  rw [eq_sigmaSection_pieces (p := fun i => (c.Ψ i).1.p) (dbarFunctor Fb h339 ιV hd c)
    (isSection_modelSection (ofProposition_3_39 Fb h339) c.Ψ (ιV.dbar hd))]
  exact chartProps_sigmaSection_all (B := fun i => (c.Ψ i).1.B) _ hch

/-- **`CRProps` from the strong bundle uniformizers** (memoir
Proposition 4.7 and Propositions 4.7, 4.23, 4.25, pp. 102–121, in the charts of the model
`W_Ψ̄ → X_Ψ` of 2021 §17.7): if on every uniformizer `Ψ̄_λ` of the covering family the piece
`F_λ : O_λ → K_λ` of `F = ∂̄_J` is sc-smooth and regularizing, with the chart data at every smooth
point of `O_λ`, then `CRProps` holds. -/
theorem crProps_of_pieces
    (h47 : ∀ i, Prop_4_7_section (c.Ψ i).1.B (dbarPiece Fb h339 ιV hd c i))
    (hch : ∀ i, ∀ x ∈ (c.Ψ i).1.base.P.smoothSet,
      ChartProps (B := (c.Ψ i).1.B) (dbarPiece Fb h339 ιV hd c i) x) :
    CRProps Fb h339 ιV hd c := by
  have he := eq_sigmaSection_pieces (p := fun i => (c.Ψ i).1.p) (dbarFunctor Fb h339 ιV hd c)
    (isSection_modelSection (ofProposition_3_39 Fb h339) c.Ψ (ιV.dbar hd))
  refine ⟨?_, ?_⟩
  · rw [he]
    exact prop_4_7_section_sigmaSection (B := fun i => (c.Ψ i).1.B) _ h47
  · exact chartProps_modelSEP_of_local hch

end Model

/-! ### Linear sc-Fredholm sections over an open subset -/

section OpenLinear

open StrongRetr

variable {E F : ScBanach} (T : ScOperator E F) {U : Set (E 0)} (hUo : IsOpen U) (u₀ : U)

/-- **Memoir Proposition 4.7 for `x ↦ (x, T₀ x)` over an open `U ⊆ E₀`** (p. 102). -/
theorem prop_4_7_section_scOperator_open (hreg : T.IsRegularizing) :
    Prop_4_7_section (LocalBundle.bundle F (relOpen_of_isOpen hUo) u₀)
      (LocalBundle.sec (T 0)) := by
  have hU := relOpen_of_isOpen hUo
  have h47 := prop_4_7_scOperator T hUo hreg
  refine ⟨LocalBundle.isScSmoothSection_sec hU u₀ (T.isScSmooth hU.isScDomain),
    fun m x hx hfx => ?_⟩
  rw [LocalBundle.mem_levelSet_iff] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  have h2 := ((LocalBundle.mem_doubleLevel_iff hU u₀).1 hfx).2
  have hyU : y ∈ E.lvlSet U m := by
    change E.toBase m y ∈ U; rw [hy]; exact x.2
  have h3 := h47.2 m y hyU (by rw [hy]; exact h2)
  rwa [hy] at h3

/-- **Propositions 4.7, 4.23, 4.25 in the chart centred at every smooth point of an open
`U ⊆ E₀`** (memoir pp. 102–121), for `x ↦ (x, T₀ x)` with `T` sc-Fredholm: the chart domain is
`U − x`, the filling the principal part `v ↦ T₀(v + x)`, `A = 0`, `H = E₀`, `B' = ker T`. -/
theorem chartProps_scOperator_open (hT : IsScFredholm T) (x : U)
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen hUo) u₀).smoothSet) :
    ChartProps (B := LocalBundle.bundle F (relOpen_of_isOpen hUo) u₀)
      (LocalBundle.sec (T 0)) x := by
  classical
  have hU := relOpen_of_isOpen hUo
  have he : (x : E 0) ∈ E.smooth := (LocalBundle.mem_smoothSet_iff hU u₀).1 hx
  have hTq := TrivialBundle.univ_eq_univPres E
  set c := LocalBundle.centred (F := F) hU u₀ hTq he with hcdef
  have hcU : c.U = (fun v => v + (x : E 0)) ⁻¹' U := by
    ext v
    exact ⟨fun hv => hv.1.1, fun hv => ⟨⟨hv, fun i => i.elim0⟩, fun i => i.elim0⟩⟩
  have hC : c.φ.model.C = univ := ia_partialQuadrantAtWith_eq hTq _
  have h0c : (0 : E 0) ∈ c.U := LocalBundle.zero_mem_centred_U hU u₀ hTq he x.2
  have hUo' : IsOpen c.U := by rw [hcU]; exact hUo.preimage (continuous_id.add continuous_const)
  have hdom : IsScDomain c.φ.model.E c.U := c.relOpen.isScDomain
  have hmem := scOperator_mem T
  have hcd := scOperator_contDiff T
  have hf := ncMap_isScSmooth_of hmem hcd
  have hg := ncMap_isScSmooth_shift he hmem hcd
  have hprinc : ∀ v ∈ c.U, c.principal (LocalBundle.sec (T 0)) v = ncMap_shift (T 0) (x : E 0) v :=
    fun v hv => LocalBundle.principal_centred hU u₀ hTq he (T 0) hv
  have hgU : IsScSmooth c.U (ncMap_shift (T 0) (x : E 0)) := hg.of_subset hdom (subset_univ _)
  have hfill : IsFilling2021 c.relOpen c.isRetraction h0c (c.principal (LocalBundle.sec (T 0)))
      (ncMap_shift (T 0) (x : E 0)) := by
    have h := isFilling2021_of_R_eq_self c.relOpen c.isRetraction
      (LocalBundle.centred_R_apply hU u₀ hTq he) h0c hgU
    obtain ⟨hr, hgerm⟩ := isFilling2021_iff.1 h
    exact isFilling2021_iff.2 ⟨hr, hgerm.congr c.relOpen c.isRetraction h0c
      (fun v hv => (hprinc v (mem_U_of_mem_O c.isRetraction hv)).symm) fun _ _ => rfl⟩
  have h47u : Prop_4_7 univ (ncMap_shift (T 0) (x : E 0)) :=
    ncMap_prop_4_7_shift he hmem hcd (prop_4_7_scOperator T isOpen_univ hT.isRegularizing)
  have h47 : Prop_4_7 c.U (ncMap_shift (T 0) (x : E 0)) := h47u.of_subset hdom (subset_univ _)
  have h423 : Prop_4_23 c.U (ncMap_shift (T 0) (x : E 0)) ⊥ ⊤ h47.1 :=
    (ncMap_prop_4_23_shift he hmem hcd hf (prop_4_23_scOperator T isOpen_univ hT) hg).of_subset
      hdom (subset_univ _) hg
  have h425 : Prop_4_25 c.U (ncMap_shift (T 0) (x : E 0)) ⊥ ⊤ :=
    (ncMap_prop_4_25_shift he hmem hcd).of_subset hdom (subset_univ _) hg.isSc1
  obtain ⟨s⟩ := id hT
  have := s.finite_K
  have hbot : FiniteDimensional ℝ (⊥ : Submodule ℝ (c.φ.model.E 0)) := by
    change FiniteDimensional ℝ (⊥ : Submodule ℝ (E 0)); infer_instance
  have hK : FiniteDimensional ℝ ↥(show Submodule ℝ (c.φ.model.E 0) from s.K) := this
  refine ⟨c, LocalBundle.isChart_centred hU u₀ hTq he,
    LocalBundle.mem_centred_source hU u₀ hTq he rfl,
    LocalBundle.centred_apply_self hU u₀ hTq he rfl, h0c, hUo', ncMap_shift (T 0) (x : E 0),
    hfill, ⊥, ⊤, h47, h423, h425, E.isScSplitting_bot_top, hbot,
    (show Submodule ℝ (c.φ.model.E 0) from s.K), s.X, s.splitE, hK, bot_le, le_top, ?_, ?_⟩
  · have key : ∀ {U' : Set (E 0)} (_ : U' = (fun v => v + (x : E 0)) ⁻¹' U),
        scDeriv U' (ncMap_shift (T 0) (x : E 0)) (0 : E 1) = T 0 := by
      rintro _ rfl
      have hd' : IsScDomain E ((fun v => v + (x : E 0)) ⁻¹' U) :=
        (relOpen_of_isOpen (hUo.preimage (continuous_id.add continuous_const))).isScDomain
      have h0l : (0 : E 1) ∈ E.lvlSet ((fun v => v + (x : E 0)) ⁻¹' U) 1 := by
        change E.toBase 1 0 + (x : E 0) ∈ U; rw [map_zero, zero_add]; exact x.2
      exact (scDeriv_eqOn_of_subset hd' (subset_univ _) hg.isSc1 h0l).trans
        ((ncMap_scDeriv_shift he hmem hcd 0).trans (scDeriv_scOperator T isOpen_univ (mem_univ _)))
    change LinearMap.ker ((scDeriv (c.U : Set (E 0)) (ncMap_shift (T 0) (x : E 0)) (0 : E 1) :
      E 0 →L[ℝ] F 0) : E 0 →ₗ[ℝ] F 0) ≤ s.K
    rw [key hcU, s.ker_eq]
  · rw [hC, interior_univ]; exact mem_univ _

end OpenLinear

/-! ### The lifted `∂̄_{J₀}` over an open subset -/

section TorusOpen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {O : Set ((secSc A δ h0 hmono) 0)} (hO : IsOpen O) (u₀ : O)

/-- **Memoir Proposition 4.7 for the lifted `∂̄_{J₀}` over an open `O`** (p. 102). -/
theorem torusLift_prop_4_7_open (hδ : 0 < δ 0) :
    Prop_4_7_section (LocalBundle.bundle (fibSc J A δ h0 hmono) (relOpen_of_isOpen hO) u₀)
      (LocalBundle.sec (crSc J G δ h0 hmono 0)) :=
  prop_4_7_section_scOperator_open _ hO u₀
    (crSc_isScFredholm_uncond J G δ h0 hmono hδ).isRegularizing

/-- **`ChartProps` at every smooth point of an open `O` for the lifted `∂̄_{J₀}`** (memoir
Propositions 4.7, 4.23, 4.25, pp. 102–121). -/
theorem torusLift_chartProps_open (hδ : 0 < δ 0) (x : O)
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen hO) u₀).smoothSet) :
    ChartProps (B := LocalBundle.bundle (fibSc J A δ h0 hmono) (relOpen_of_isOpen hO) u₀)
      (LocalBundle.sec (crSc J G δ h0 hmono 0)) x :=
  chartProps_scOperator_open _ hO u₀ (crSc_isScFredholm_uncond J G δ h0 hmono hδ) x hx

end TorusOpen

end GWMemoir
