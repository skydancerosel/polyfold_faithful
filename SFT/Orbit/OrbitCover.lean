import SFT.Orbit.OrbitSpaceManifold
import SFT.Orbit.FamilyTools
import SFT.Orbit.RotationTerms

/-!
# The covering `ℝ⁴ × H^{3,δ} → Z_D`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.1.2; tools for Propositions 3.9 and 3.10.

The phases `m`, `ϑ` of a standard map are points of `S¹`.  The composition of a map `h` on a half-cylinder
with a translation of `S¹` or with a map depending on the phase is studied for real phases.
So we use the covering `ℝ → S¹`:

* **`orbitCover hγ₀ x̂₀ ŷ₀ : ℝ⁴ × H^{3,δ} → Z_D`** maps `(c^x, c^y, m, ϑ, h)` to the element with standard map
  `Ξ(c^x, c^y, m, ϑ)` and difference `h`; `orbitCover_fst`, `orbitCover_snd`, `orbitCover_angle`: its formulas.
* **`isLocalScDiffeo_orbitCover`**: it is a surjective local sc-diffeomorphism from the sc-Banach space
  `ℝ⁴ ⊕ H^{3,δ}` to `Z_D`; `isScSmoothMap_iff_cover`: a map out of `Z_D` is sc-smooth if and only if its composition
  with `orbitCover` is.  `orbitCover_eq_iff`: two points have the same image if and only if the first two
  components agree, the phases agree modulo `ℤ`, and the differences agree.
* General facts: `isScSmoothMap_of_isScSmooth` (sc-smooth maps between sc-Banach spaces),
  `isScSmoothOn_of_contMDiffOn`, `isLocalScDiffeo_of_isLocalDiffeomorph` (manifolds),
  `isScDiffeoOn_prod_id` (the sc-Banach space `E ⊕ F` as a product), `isScSmoothMap_of_cover` (descent along
  a surjective local sc-diffeomorphism).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. sc-smooth maps between sc-Banach spaces, and between manifolds -/

section Tools

/-- An sc-smooth map between sc-Banach spaces is sc-smooth between the M-polyfolds. -/
lemma isScSmoothMap_of_isScSmooth {E F : ScBanach} {N : E 0 → F 0}
    (h : IsScSmooth (E := E) (F := F) univ N) : (scPolyfold E).IsScSmoothMap (scPolyfold F) N := by
  have hr : IsScSmoothRetractMap E univ univ F univ univ N :=
    (isScSmoothRetractMap_iff_exists (relOpen_univ_univ E).isScRetract).2
      ⟨mapsTo_univ _ _, ScRetraction.id (relOpen_univ_univ E), image_id _, h⟩
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ
    (hr.continuousOn (relOpen_univ_univ E).isScRetract)
    fun x _ => ⟨scChart E, scChart F, univ, isChart_scChart E, isChart_scChart F, isOpen_univ,
      mem_univ x, fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  rw [scChart_image_univ]
  exact hr

/-- The sc-Banach space `E ⊕ F` is the product of the M-polyfolds `E` and `F`. -/
theorem isScDiffeoOn_prod_id (E F : ScBanach) :
    haveI : ParacompactSpace (E 0 × F 0) := inferInstanceAs (ParacompactSpace ((E.prod F) 0))
    (scPolyfold (E.prod F)).IsScDiffeoOn ((scPolyfold E).prod (scPolyfold F)) (id : E 0 × F 0 → _)
      id univ univ := by
  have : ParacompactSpace (E 0 × F 0) := inferInstanceAs (ParacompactSpace ((E.prod F) 0))
  refine ⟨?_, ?_, mapsTo_univ _ _, mapsTo_univ _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact (isScSmoothMap_op (fstSc E F)).prodMk (isScSmoothMap_op (sndSc E F))
  · refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ continuous_id.continuousOn
      fun x _ => ⟨(scChart E).prod (scChart F), scChart (E.prod F), univ,
        (isChart_scChart E).prod (isChart_scChart F), isChart_scChart _, isOpen_univ,
        mem_univ x, fun _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
    have hr : IsScSmoothRetractMap (E.prod F) univ univ (E.prod F) univ univ id :=
      (ScOperator.id (E.prod F)).isScSmoothRetractMap (relOpen_univ_univ _).isScRetract
        fun _ _ => mem_univ _
    have e1 : ((scChart E).prod (scChart F)) '' univ = univ :=
      image_univ_of_surjective fun x => ⟨x, rfl⟩
    rw [e1]
    have e2 : ((scChart E).prod (scChart F)).model.C = univ := univ_prod_univ
    rw [e2]
    exact hr

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ParacompactSpace M]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [T2Space M'] [ParacompactSpace M']

variable (I M) in
/-- A finite-dimensional manifold as an M-polyfold. -/
abbrev mfdPolyfold : MPolyfold M := manifoldMPolyfold I M (Homeomorph.refl M)

/-- **A map which is `C^∞` on an open set is sc-smooth there.** -/
theorem isScSmoothOn_of_contMDiffOn {f : M → M'} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I I' ∞ f U) : (mfdPolyfold I M).IsScSmoothOn (mfdPolyfold I' M') f U := by
  refine MPolyfold.IsScSmoothOn.of_exists_charts hU hf.continuousOn fun x hx => ?_
  set e := chartAt H x
  set e' := chartAt H' (f x)
  set φ := manifoldChart I (Homeomorph.refl M) e
  set ψ := manifoldChart I' (Homeomorph.refl M') e'
  set V : Set M := (U ∩ e.source) ∩ f ⁻¹' e'.source
  have hVo : IsOpen V := (hf.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hU.inter e.open_source) e'.open_source
  have hVφ : V ⊆ φ.source := fun y hy => hy.1.2
  have hψ : (mfdPolyfold I' M').IsChart ψ :=
    isChart_manifoldChart _ (IsManifold.subset_maximalAtlas (chart_mem_atlas H' _))
  refine ⟨φ, ψ, V, isChart_manifoldChart_chartAt _ x, hψ, hVo,
    ⟨⟨hx, mem_chart_source H x⟩, mem_chart_source H' _⟩, fun y hy => ⟨hy.1.1, hy.1.2⟩,
    fun y hy => hy.2, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hS : IsOpen (φ '' V) := by
    rw [hWeq]
    exact (e.isOpen_extend_target (I := I)).inter hW
  have hc := (contMDiffOn_iff.1 hf).2 x (f x)
  refine isScSmoothRetractMap_const_of_contDiffOn (V := F) (V' := F') hS ((hc.mono ?_).congr ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(extChartAt I x).map_source (by rw [extChartAt_source]; exact hy.1.2), ?_⟩
    change (extChartAt I x).symm (extChartAt I x y) ∈ U ∩ f ⁻¹' (extChartAt I' (f x)).source
    rw [(extChartAt I x).left_inv (by rw [extChartAt_source]; exact hy.1.2), extChartAt_source]
    exact ⟨hy.1.1, hy.2⟩
  · rintro _ ⟨y, hy, rfl⟩
    rfl
  · rintro _ ⟨y, hy, rfl⟩
    change ψ (f (φ.symm (φ y))) ∈ ψ.model.O
    rw [φ.symm_apply_apply (hVφ hy)]
    exact ψ.mapsTo_model _ hy.2

/-- **A local diffeomorphism is a local sc-diffeomorphism.** -/
theorem isLocalScDiffeo_of_isLocalDiffeomorph {f : M → M'} (hf : IsLocalDiffeomorph I I' ∞ f) :
    (mfdPolyfold I M).IsLocalScDiffeo (mfdPolyfold I' M') f := fun x => by
  obtain ⟨Φ, hx, hΦ⟩ := hf x
  exact ⟨Φ.source, Φ.target, Φ.invFun, hx,
    (isScSmoothOn_of_contMDiffOn Φ.open_source Φ.contMDiffOn_toFun).congr fun y hy => (hΦ hy).symm,
    isScSmoothOn_of_contMDiffOn Φ.open_target Φ.contMDiffOn_invFun,
    fun y hy => by rw [hΦ hy]; exact Φ.map_source' hy, fun y hy => Φ.map_target' hy,
    fun y hy => by rw [hΦ hy]; exact Φ.left_inv' hy,
    fun y hy => (hΦ (Φ.map_target' hy)).trans (Φ.right_inv' hy)⟩

/-- A finite-dimensional vector space with the constant sc-structure, as an sc-Banach space and as a
manifold. -/
theorem isScDiffeoOn_const_id (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : (scPolyfold (ScBanach.const V)).IsScDiffeoOn (mfdPolyfold 𝓘(ℝ, V) V)
      (id : V → V) id univ univ := by
  let ψ := manifoldChart 𝓘(ℝ, V) (Homeomorph.refl V) (chartAt V (0 : V))
  have hψ : (mfdPolyfold 𝓘(ℝ, V) V).IsChart ψ := isChart_manifoldChart_chartAt _ 0
  have hs : ∀ y, y ∈ ψ.source := fun y => mem_univ y
  have e1 : (scChart (ScBanach.const V)) '' univ = (univ : Set V) :=
    image_univ_of_surjective fun x => ⟨x, rfl⟩
  have e2 : ψ '' univ = (univ : Set V) := image_univ_of_surjective fun x => ⟨x, rfl⟩
  refine ⟨?_, ?_, mapsTo_univ _ _, mapsTo_univ _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  · refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ continuous_id.continuousOn
      fun x _ => ⟨scChart _, ψ, univ, isChart_scChart _, hψ, isOpen_univ, mem_univ x,
        fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun y _ => hs y, ?_⟩
    rw [e1]
    exact isScSmoothRetractMap_const_of_contDiffOn (V := V) (V' := V) isOpen_univ
      contDiffOn_id fun y _ => ψ.mapsTo_model _ (hs y)
  · refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ continuous_id.continuousOn
      fun x _ => ⟨ψ, scChart _, univ, hψ, isChart_scChart _, isOpen_univ, mem_univ x,
        fun y _ => ⟨mem_univ _, hs y⟩, fun _ _ => mem_univ _, ?_⟩
    rw [e2]
    exact isScSmoothRetractMap_const_of_contDiffOn (V := V) (V' := V) isOpen_univ
      contDiffOn_id fun y _ => mem_univ _

end Tools

section Descent

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y] [T2Space Z] [ParacompactSpace Z]
  {P : MPolyfold X} {Q : MPolyfold Y} {S : MPolyfold Z}

lemma isLocalScDiffeo_of_isScDiffeoOn {f : X → Y} {g : Y → X} (h : P.IsScDiffeoOn Q f g univ univ) :
    P.IsLocalScDiffeo Q f := fun x => ⟨univ, univ, g, mem_univ x, h⟩

/-- **Descent**: a map `f` is sc-smooth if `f ∘ π` is, for a surjective local sc-diffeomorphism `π`. -/
theorem isScSmoothMap_of_cover {π : X → Y} (hπ : P.IsLocalScDiffeo Q π) (hs : Surjective π)
    {f : Y → Z} (hf : P.IsScSmoothMap S (f ∘ π)) : Q.IsScSmoothMap S f := by
  refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun y _ => ?_
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨U, V, g, hx, h⟩ := hπ x
  refine ⟨V, h.isOpen_target, h.mapsTo hx, subset_univ _, ?_⟩
  refine (MPolyfold.IsScSmoothOn.comp hf h.isScSmoothOn_inv (mapsTo_univ _ _)).congr fun z hz => ?_
  exact congrArg f (h.right_inv z hz)

end Descent

/-! ## 2. The covering of `S_γ` -/

section Cover

/-- `ℝ⁴`, the space of `(c^x, c^y, m, ϑ)` with real phases. -/
abbrev Par4 := ℝ × ℝ × ℝ × ℝ

/-- `(c^x, c^y, m, ϑ) ↦ (c^x, c^y, [m], [ϑ])`. -/
def parMk (p : Par4) : ℝ × ℝ × S1 × S1 := (p.1, p.2.1, (p.2.2.1 : S1), (p.2.2.2 : S1))

lemma parMk_surjective : Surjective parMk := by
  rintro ⟨a, b, m, ϑ⟩
  obtain ⟨m, rfl⟩ := coeCircle_surj m
  obtain ⟨ϑ, rfl⟩ := coeCircle_surj ϑ
  exact ⟨(a, b, m, ϑ), rfl⟩

lemma isLocalDiffeomorph_parMk : IsLocalDiffeomorph I4 I4 ∞ parMk := by
  have hid : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  exact isLocalDiffeomorph_prodMap hid (isLocalDiffeomorph_prodMap hid
    (isLocalDiffeomorph_prodMap isLocalDiffeomorph_coeCircle isLocalDiffeomorph_coeCircle))

lemma isLocalScDiffeo_par4 : (scPolyfold (ScBanach.const Par4)).IsLocalScDiffeo
    (mfdPolyfold I4 Par4) (id : Par4 → Par4) := by
  have h1 := isLocalScDiffeo_of_isScDiffeoOn (isScDiffeoOn_const_id Par4)
  have h2 : IsLocalDiffeomorph 𝓘(ℝ, Par4) I4 ∞ (id : Par4 → Par4) := by
    have a1 : ContMDiff 𝓘(ℝ, Par4) 𝓘(ℝ, ℝ) ∞ fun u : Par4 => u.1 := contDiff_fst.contMDiff
    have a2 : ContMDiff 𝓘(ℝ, Par4) 𝓘(ℝ, ℝ) ∞ fun u : Par4 => u.2.1 :=
      (contDiff_fst.comp contDiff_snd).contMDiff
    have a3 : ContMDiff 𝓘(ℝ, Par4) 𝓘(ℝ, ℝ) ∞ fun u : Par4 => u.2.2.1 :=
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contMDiff
    have a4 : ContMDiff 𝓘(ℝ, Par4) 𝓘(ℝ, ℝ) ∞ fun u : Par4 => u.2.2.2 :=
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contMDiff
    have b1 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun u : Par4 => u.1 := contMDiff_fst
    have b2 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun u : Par4 => u.2.1 := contMDiff_fst.comp contMDiff_snd
    have b3 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun u : Par4 => u.2.2.1 :=
      contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)
    have b4 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun u : Par4 => u.2.2.2 :=
      contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)
    exact Diffeomorph.isLocalDiffeomorph
      { toEquiv := Equiv.refl Par4
        contMDiff_toFun := a1.prodMk (a2.prodMk (a3.prodMk a4))
        contMDiff_invFun := b1.prodMk_space (b2.prodMk_space (b3.prodMk_space b4)) }
  exact (isLocalScDiffeo_of_isLocalDiffeomorph h2).comp h1

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

lemma isLocalScDiffeo_stdCover : (scPolyfold (ScBanach.const Par4)).IsLocalScDiffeo
    (stdPolyfold D o.toEmbeddedOrbit) (xi hγ₀ x₀ y₀ ∘ parMk) := by
  have h1 := isLocalDiffeomorph_comp (xiDiffeo hγ₀ x₀ y₀).isLocalDiffeomorph
    isLocalDiffeomorph_parMk
  rw [coe_xiDiffeo] at h1
  exact (isLocalScDiffeo_of_isLocalDiffeomorph h1).comp isLocalScDiffeo_par4

variable (o) in
/-- The sc-Banach space `ℝ⁴ ⊕ H^{3,δ}(D, ℝ × ℝᴺ)`. -/
abbrev coverSc : ScBanach := (ScBanach.const Par4).prod (WeightedOrbit.sc o)

/-- **The covering `ℝ⁴ × H^{3,δ} → Z_D`**: `(c^x, c^y, m, ϑ, h) ↦ Ψ(Ξ(c^x, c^y, m, ϑ), h)`. -/
def orbitCover (a : (coverSc o) 0) : ZD D o := (zdCoord x₀ y₀).symm (xi hγ₀ x₀ y₀ (parMk a.1), a.2)

lemma orbitCover_surjective : Surjective (orbitCover hγ₀ x₀ y₀) := fun u => by
  obtain ⟨⟨q, w⟩, rfl⟩ := (zdCoord x₀ y₀).symm.surjective u
  obtain ⟨b, rfl⟩ := (xi hγ₀ x₀ y₀).surjective q
  obtain ⟨p, rfl⟩ := parMk_surjective b
  exact ⟨(p, w), rfl⟩

/-- **The covering is a local sc-diffeomorphism.** -/
theorem isLocalScDiffeo_orbitCover :
    (scPolyfold (coverSc o)).IsLocalScDiffeo (zdPolyfold D o) (orbitCover hγ₀ x₀ y₀) := by
  have : ParacompactSpace ((ScBanach.const Par4) 0 × (WeightedOrbit.sc o) 0) :=
    inferInstanceAs (ParacompactSpace ((coverSc o) 0))
  have h1 := isLocalScDiffeo_of_isScDiffeoOn
    (isScDiffeoOn_prod_id (ScBanach.const Par4) (WeightedOrbit.sc o))
  have h2 := (isLocalScDiffeo_stdCover hγ₀ x₀ y₀).prodMap
    (MPolyfold.isLocalScDiffeo_id (P := scPolyfold (WeightedOrbit.sc o)))
  have h3 := isLocalScDiffeo_of_isScDiffeoOn (proposition_3_8 (o := o) x₀ y₀).symm
  exact h3.comp (h2.comp h1)

/-- **Maps out of `Z_D`**: `f` is sc-smooth if and only if `f ∘ orbitCover` is. -/
theorem isScSmoothMap_iff_cover {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z]
    {S : MPolyfold Z} {f : ZD D o → Z} : (zdPolyfold D o).IsScSmoothMap S f ↔
      (scPolyfold (coverSc o)).IsScSmoothMap S (f ∘ orbitCover hγ₀ x₀ y₀) :=
  ⟨fun h => MPolyfold.IsScSmoothMap.comp h (isLocalScDiffeo_orbitCover hγ₀ x₀ y₀).isScSmoothMap,
    fun h => isScSmoothMap_of_cover (isLocalScDiffeo_orbitCover hγ₀ x₀ y₀)
      (orbitCover_surjective hγ₀ x₀ y₀) h⟩

/-! ### The formulas -/

lemma coe_orbitCover (a : (coverSc o) 0) : (orbitCover hγ₀ x₀ y₀ a).1 =
    psiT (xi hγ₀ x₀ y₀ (parMk a.1)).1 (diskFun x₀ y₀ a.2) := rfl

/-- `ũ^x ∘ σ⁺_x̂₀(s,t) = (Ts + c^x, γ₀(kt + m)) + h^x(s,t)`. -/
theorem orbitCover_fst (p : Par4) (w : (WeightedOrbit.sc o) 0) (z : HalfP) :
    (orbitCover hγ₀ x₀ y₀ (p, w)).1.1 (sigmaP x₀ z) =
      (o.T * z.1 + p.1, γ₀ (o.k • z.2 + (p.2.2.1 : S1))) + valP w z := by
  exact congrArg₂ (· + ·) (xi_fst hγ₀ x₀ y₀ p.1 p.2.1 _ _ z) (diskFun_fst x₀ y₀ w z)

/-- `ũ^y ∘ σ⁻_ŷ₀(s',t') = (Ts' + c^y, γ₀(kt' + m + kϑ)) + h^y(s',t')`. -/
theorem orbitCover_snd (p : Par4) (w : (WeightedOrbit.sc o) 0) (z : HalfN) :
    (orbitCover hγ₀ x₀ y₀ (p, w)).1.2.2 (sigmaN y₀ z) =
      (o.T * z.1 + p.2.1, γ₀ (o.k • z.2 + (p.2.2.1 : S1) + o.k • (p.2.2.2 : S1))) + valN w z := by
  exact congrArg₂ (· + ·) (xi_snd hγ₀ x₀ y₀ p.1 p.2.1 _ _ z) (diskFun_snd x₀ y₀ w z)

/-- The angle is `[x̂₀, (-ϑ) ∗ ŷ₀]`. -/
theorem orbitCover_angle (p : Par4) (w : (WeightedOrbit.sc o) 0) :
    (orbitCover hγ₀ x₀ y₀ (p, w)).1.2.1 = ang x₀ ((-(p.2.2.2 : S1)) +ᵥ y₀) := rfl

/-- An element of `Z_D` is determined by its values in the coordinates `σ⁺_x̂₀`, `σ⁻_ŷ₀` and its
angle. -/
lemma zd_ext {u v : ZD D o} (h1 : ∀ z : HalfP, u.1.1 (sigmaP x₀ z) = v.1.1 (sigmaP x₀ z))
    (h2 : u.1.2.1 = v.1.2.1) (h3 : ∀ z : HalfN, u.1.2.2 (sigmaN y₀ z) = v.1.2.2 (sigmaN y₀ z)) :
    u = v := by
  refine Subtype.ext (Prod.ext (funext fun z => ?_) (Prod.ext h2 (funext fun z => ?_)))
  · obtain ⟨z, rfl⟩ := (sigmaP x₀).surjective z; exact h1 z
  · obtain ⟨z, rfl⟩ := (sigmaN y₀).surjective z; exact h3 z

/-- **The fibres of the covering.** -/
theorem orbitCover_eq_iff (p p' : Par4) (w w' : (WeightedOrbit.sc o) 0) :
    orbitCover hγ₀ x₀ y₀ (p, w) = orbitCover hγ₀ x₀ y₀ (p', w') ↔
      p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ (p.2.2.1 : S1) = p'.2.2.1 ∧ (p.2.2.2 : S1) = p'.2.2.2 ∧ w = w' := by
  rw [orbitCover, orbitCover, (zdCoord x₀ y₀).symm.injective.eq_iff, Prod.mk.injEq,
    (xi hγ₀ x₀ y₀).injective.eq_iff, parMk, parMk]
  simp only [Prod.mk.injEq, and_assoc]

end Cover

end SFT
