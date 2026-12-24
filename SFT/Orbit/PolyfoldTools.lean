import SFT.Orbit.OrbitSpaceManifold
import GWMemoir.ScSmoothHatAllFam

/-!
# Sc-smooth maps between sc-Banach spaces, manifolds and intervals, as maps of M-polyfolds

Tools for the gluing at a periodic orbit (Fish–Hofer, *Polyfold and SFT Notes II*, arXiv 1808.04939,
Section 3).

* `isScSmoothOn_sc`: an sc-smooth map between sc-Banach spaces, on an open set, is sc-smooth for
  the M-polyfolds `scPolyfold`; `isScSmoothOn_sc_pair`: maps into a direct sum.
* `isScSmoothOn_to_const`, `isScSmoothOn_of_const`: `C^∞` maps from and to manifolds, on open sets.
* **`icoPolyfold`**: `[0,1)` as an M-polyfold with boundary; `icoPolyfold_degIndex`.
  **`iooPolyfold`**: `(0,1)`.  `isScSmoothOn_ico_iff`, `isScSmoothOn_ioo_iff`: a map into one of them is
  sc-smooth if it is so as a map into `ℝ`.
* **Lifts at `Z_D`**: `zdLift : (ℝ × ℝ × ℝ × ℝ) ⊕ H^{3,δ} → Z_D`, `(c^x, c^y, m, ϑ, h) ↦ Ξ(c^x, c^y, [m], [ϑ]) + h`;
  it is sc-smooth and has sc-smooth local sections through every point (`exists_zdLift_section`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open Polyfold Polyfold.MPolyfold GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. Sc-Banach spaces -/

section Sc

variable {E F G : ScBanach}

lemma scChart_image (U : Set (E 0)) : scChart E '' U = U := image_id U

/-- An sc-smooth map on an open set is sc-smooth as a map of M-polyfolds. -/
theorem isScSmoothOn_sc {f : E 0 → F 0} {U : Set (E 0)} (hU : IsOpen U)
    (hf : IsScSmooth (E := E) (F := F) U f) : (scPolyfold E).IsScSmoothOn (scPolyfold F) f U := by
  have hrel : IsRelOpenInQuadrant E univ U :=
    ⟨isPartialQuadrant_univ E, U, hU, (inter_univ U).symm⟩
  refine IsScSmoothOn.of_exists_charts hU (hf 0).continuousOn_base fun x hx =>
    ⟨scChart E, scChart F, U, isChart_scChart E, isChart_scChart F, hU, hx,
      fun _ hy => ⟨hy, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  rw [scChart_image]
  exact (isScSmoothRetractMap_iff_exists hrel.isScRetract).2
    ⟨mapsTo_univ _ _, ScRetraction.id hrel, image_id _, hf.congr hrel.isScDomain fun _ _ => rfl⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

instance : ParacompactSpace (E 0 × F 0) :=
  (scPolyfold E).paracompactSpace_prod (scPolyfold F)

/-- The identity `E × F → E ⊕ F`. -/
theorem isScSmoothMap_prod_sc : ((scPolyfold E).prod (scPolyfold F)).IsScSmoothMap
    (scPolyfold (E.prod F)) (fun p : E 0 × F 0 => (p : (E.prod F) 0)) := by
  refine IsScSmoothOn.of_exists_charts isOpen_univ continuousOn_id fun x _ =>
    ⟨(scChart E).prod (scChart F), scChart (E.prod F), univ,
      (isChart_scChart E).prod (isChart_scChart F), isChart_scChart _, isOpen_univ, mem_univ x,
      fun _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  have h : ((scChart E).prod (scChart F)).model.C = (univ : Set ((E.prod F) 0)) := univ_prod_univ
  refine ⟨fun _ _ => mem_univ _, fun R _ => ?_⟩
  exact R.isScSmooth.congr R.isScDomain fun _ _ => rfl

/-- **Maps into a direct sum.** -/
theorem isScSmoothOn_sc_pair {f : X → E 0} {g : X → F 0} {U : Set X}
    (hf : P.IsScSmoothOn (scPolyfold E) f U) (hg : P.IsScSmoothOn (scPolyfold F) g U) :
    P.IsScSmoothOn (scPolyfold (E.prod F)) (fun x => ((f x, g x) : (E.prod F) 0)) U :=
  IsScSmoothOn.comp isScSmoothMap_prod_sc (hf.prodMk hg) (mapsTo_univ _ _)

theorem isScSmoothMap_sc_fst : (scPolyfold (E.prod F)).IsScSmoothMap (scPolyfold E)
    (fun p : (E.prod F) 0 => p.1) := isScSmoothMap_op (fstSc E F)

theorem isScSmoothMap_sc_snd : (scPolyfold (E.prod F)).IsScSmoothMap (scPolyfold F)
    (fun p : (E.prod F) 0 => p.2) := isScSmoothMap_op (sndSc E F)

end Sc

/-! ## 2. Manifolds -/

section Mfd

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [ParacompactSpace M] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A `C^∞` map from an open subset of a manifold to a finite-dimensional space is sc-smooth. -/
theorem isScSmoothOn_to_const {f : M → W} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, W) ∞ f U) :
    (manifoldMPolyfold I M (Homeomorph.refl M)).IsScSmoothOn (scPolyfold (ScBanach.const W)) f U := by
  refine IsScSmoothOn.of_exists_charts hU hf.continuousOn fun x hx => ?_
  set e := chartAt H x
  set φ := manifoldChart I (Homeomorph.refl M) e
  have hVo : IsOpen (U ∩ e.source) := hU.inter e.open_source
  have hVφ : U ∩ e.source ⊆ φ.source := fun y hy => hy.2
  refine ⟨φ, scChart _, U ∩ e.source, isChart_manifoldChart_chartAt _ x, isChart_scChart _, hVo,
    ⟨hx, mem_chart_source H x⟩, fun y hy => hy, fun y hy => mem_univ _, ?_⟩
  obtain ⟨S, hS, hSeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hO : IsOpen (φ '' (U ∩ e.source)) := by
    rw [hSeq]; exact (e.isOpen_extend_target (I := I)).inter hS
  refine isScSmoothRetractMap_const_of_contDiffOn (V := F) (V' := W) hO ?_ (mapsTo_univ _ _)
  have h1 : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, W) ∞ (f ∘ (extChartAt I x).symm)
      (φ '' (U ∩ e.source)) := by
    refine hf.comp ((contMDiffOn_extChartAt_symm x).mono ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (extChartAt I x).map_source (by rw [extChartAt_source]; exact hy.2)
    · rintro _ ⟨y, hy, rfl⟩
      change (extChartAt I x).symm (extChartAt I x y) ∈ U
      rw [(extChartAt I x).left_inv (by rw [extChartAt_source]; exact hy.2)]
      exact hy.1
  exact contMDiffOn_iff_contDiffOn.1 h1

/-- A `C^∞` map from an open subset of a finite-dimensional space to a manifold is sc-smooth. -/
theorem isScSmoothOn_of_const {f : W → M} {U : Set W} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, W) I ∞ f U) :
    (scPolyfold (ScBanach.const W)).IsScSmoothOn (manifoldMPolyfold I M (Homeomorph.refl M)) f U := by
  refine IsScSmoothOn.of_exists_charts hU hf.continuousOn fun x hx => ?_
  set e := chartAt H (f x)
  set ψ := manifoldChart I (Homeomorph.refl M) e
  have hVo : IsOpen (U ∩ f ⁻¹' e.source) :=
    hf.continuousOn.isOpen_inter_preimage hU e.open_source
  refine ⟨scChart _, ψ, U ∩ f ⁻¹' e.source, isChart_scChart _, isChart_manifoldChart_chartAt _ (f x),
    hVo, ⟨hx, mem_chart_source H (f x)⟩, fun y hy => ⟨hy.1, mem_univ _⟩, fun y hy => hy.2, ?_⟩
  rw [scChart_image]
  refine isScSmoothRetractMap_const_of_contDiffOn (V := W) (V' := F) hVo ?_
    fun y hy => ψ.mapsTo_model _ hy.2
  have h1 : ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, F) ∞ (extChartAt I (f x) ∘ f) (U ∩ f ⁻¹' e.source) :=
    (contMDiffOn_extChartAt (x := f x)).comp (hf.mono inter_subset_left) fun y hy => hy.2
  exact contMDiffOn_iff_contDiffOn.1 h1

end Mfd

/-! ## 3. Intervals -/

section Interval

/-- `ℝ ≅ ℝ¹ ⊕ 0`. -/
def lineIso : ScIso (ScBanach.const ℝ)
    ((ScBanach.const (Fin 1 → ℝ)).prod (ScBanach.const (Fin 0 → ℝ))) where
  lvl _ := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (ContinuousLinearEquiv.prodUnique ℝ (Fin 1 → ℝ) (Fin 0 → ℝ)).symm
  incl_comm _ _ := Prod.ext rfl (funext fun i => i.elim0)

theorem isPartialQuadrant_Ici : IsPartialQuadrant (ScBanach.const ℝ) (Ici (0 : ℝ)) := by
  refine ⟨1, ScBanach.const (Fin 0 → ℝ), lineIso, ?_⟩
  ext v
  exact ⟨fun h _ => h, fun h => h 0⟩

theorem isRelOpen_Ico : IsRelOpenInQuadrant (ScBanach.const ℝ) (Ici (0 : ℝ)) (Ico (0 : ℝ) 1) :=
  ⟨isPartialQuadrant_Ici, Iio (1 : ℝ), isOpen_Iio, by rw [inter_comm]; rfl⟩

theorem isRelOpen_Ioo : IsRelOpenInQuadrant (ScBanach.const ℝ) univ (Ioo (0 : ℝ) 1) :=
  ⟨isPartialQuadrant_univ _, Ioo (0 : ℝ) 1, isOpen_Ioo, (inter_univ _).symm⟩

lemma nonempty_Ico : (Ico (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, one_pos⟩

lemma nonempty_Ioo : (Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩

/-- **`[0,1)` as an M-polyfold with boundary.** -/
def icoPolyfold : MPolyfold (Ico (0 : ℝ) 1) := isRelOpen_Ico.toMPolyfold nonempty_Ico

/-- **`(0,1)` as an M-polyfold.** -/
def iooPolyfold : MPolyfold (Ioo (0 : ℝ) 1) := isRelOpen_Ioo.toMPolyfold nonempty_Ioo

variable {E : ScBanach} {C U : Set (E 0)}

/-- The inclusion of a relatively open subset of a partial quadrant is sc-smooth. -/
theorem isScSmoothMap_val (hU : IsRelOpenInQuadrant E C U) (hne : U.Nonempty) :
    (hU.toMPolyfold hne).IsScSmoothMap (scPolyfold E) (fun x : U => (x : E 0)) := by
  refine IsScSmoothOn.of_exists_charts isOpen_univ continuous_subtype_val.continuousOn fun x _ =>
    ⟨(LocalModel.ofRelOpen hU).selfChart hne, scChart E, univ,
      (hU.toMPolyfold hne).isChart_of_mem (mem_singleton _), isChart_scChart _, isOpen_univ,
      mem_univ x, fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  refine ⟨mapsTo_univ _ _, ((isScSmoothRetractMap_id _).congr ?_).comp_isScSmooth⟩
  rintro _ ⟨y, -, rfl⟩
  exact (congrArg Subtype.val (((LocalModel.ofRelOpen hU).selfChart hne).symm_apply_apply
    (mem_univ y))).symm

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

/-- **Maps into a relatively open subset of a partial quadrant** are sc-smooth if they are so as maps
into the sc-Banach space. -/
theorem isScSmoothOn_relOpen_iff (hU : IsRelOpenInQuadrant E C U) (hne : U.Nonempty) {f : X → U}
    {S : Set X} : P.IsScSmoothOn (hU.toMPolyfold hne) f S ↔
      P.IsScSmoothOn (scPolyfold E) (fun x => (f x : E 0)) S := by
  refine ⟨fun h => IsScSmoothOn.comp (isScSmoothMap_val hU hne) h (mapsTo_univ _ _), fun h => ?_⟩
  refine IsScSmoothOn.of_exists_charts h.isOpen
    (continuousOn_iff_continuous_domRestrict.2 (Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.1 h.continuousOn) _)) fun x hx => ?_
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isChart_mem_source x
  have hS := h.isOpen.inter φ.isOpen_source
  refine ⟨φ, (LocalModel.ofRelOpen hU).selfChart hne, S ∩ φ.source, hφ,
    (hU.toMPolyfold hne).isChart_of_mem (mem_singleton _), hS, ⟨hx, hxφ⟩, subset_rfl,
    fun _ _ => mem_univ _, ?_⟩
  have h1 := h.smooth φ (scChart E) hφ (isChart_scChart E) _ hS subset_rfl fun _ _ => mem_univ _
  exact ⟨fun z _ => (f (φ.symm z)).2, h1.comp_isScSmooth⟩

/-- The inclusion `[0,1) → ℝ` is sc-smooth. -/
theorem isScSmoothMap_ico_val : icoPolyfold.IsScSmoothMap (scPolyfold (ScBanach.const ℝ))
    (fun r : Ico (0 : ℝ) 1 => (r : ℝ)) := isScSmoothMap_val isRelOpen_Ico nonempty_Ico

/-- The inclusion `(0,1) → ℝ` is sc-smooth. -/
theorem isScSmoothMap_ioo_val : iooPolyfold.IsScSmoothMap (scPolyfold (ScBanach.const ℝ))
    (fun r : Ioo (0 : ℝ) 1 => (r : ℝ)) := isScSmoothMap_val isRelOpen_Ioo nonempty_Ioo

theorem isScSmoothOn_ico_iff {f : X → Ico (0 : ℝ) 1} {S : Set X} :
    P.IsScSmoothOn icoPolyfold f S ↔
      P.IsScSmoothOn (scPolyfold (ScBanach.const ℝ)) (fun x => (f x : ℝ)) S :=
  isScSmoothOn_relOpen_iff isRelOpen_Ico nonempty_Ico

theorem isScSmoothOn_ioo_iff {f : X → Ioo (0 : ℝ) 1} {S : Set X} :
    P.IsScSmoothOn iooPolyfold f S ↔
      P.IsScSmoothOn (scPolyfold (ScBanach.const ℝ)) (fun x => (f x : ℝ)) S :=
  isScSmoothOn_relOpen_iff isRelOpen_Ioo nonempty_Ioo

/-- **The boundary of `[0,1)` is `{0}`**: the degeneracy index is `1` at `0` and `0` elsewhere. -/
theorem icoPolyfold_degIndex (r : Ico (0 : ℝ) 1) :
    icoPolyfold.degIndex r = if (r : ℝ) = 0 then 1 else 0 := by
  have h1 : icoPolyfold.degIndex r = degIndex (ScBanach.const ℝ) (Ici (0 : ℝ)) r :=
    corollary_2_4_13 isRelOpen_Ico nonempty_Ico r
  have h2 : degIndex (ScBanach.const ℝ) (Ici (0 : ℝ)) r = degIndexWith lineIso (r : ℝ) :=
    degIndex_eq lineIso (by ext v; exact ⟨fun h _ => h, fun h => h 0⟩) r.2.1
  rw [h1, h2, degIndexWith]
  unfold quadrantDeg
  split_ifs with h <;> simp [lineIso, h]

end Interval

/-! ## 4. Lifts at `Z_D` -/

section Lift

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N}

/-- The parameters `(c^x, c^y, m, ϑ) ∈ ℝ⁴`. -/
abbrev W4 : Type := ℝ × ℝ × ℝ × ℝ

/-- `(c^x, c^y, m, ϑ) ↦ Ξ(c^x, c^y, [m], [ϑ])`. -/
def stdLift {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (w : W4) :
    StdMaps D o.toEmbeddedOrbit :=
  xi hγ₀ x₀ y₀ (w.1, w.2.1, (w.2.2.1 : S1), (w.2.2.2 : S1))

variable (o) in
/-- The sc-Banach space `ℝ⁴ ⊕ H^{3,δ}`. -/
abbrev zdSc : ScBanach := (ScBanach.const W4).prod (WeightedOrbit.sc o)

/-- `(c^x, c^y, m, ϑ, h) ↦ Ξ(c^x, c^y, [m], [ϑ]) + h`. -/
def zdLift {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (p : (zdSc o) 0) :
    ZD D o := (zdCoord x₀ y₀).symm (stdLift hγ₀ x₀ y₀ p.1, p.2)

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

theorem contMDiff_stdLift : ContMDiff 𝓘(ℝ, W4) I4 ∞ (stdLift (D := D) hγ₀ x₀ y₀) := by
  have h : ContMDiff 𝓘(ℝ, W4) I4 ∞
      (fun w : W4 => (w.1, w.2.1, (w.2.2.1 : S1), (w.2.2.2 : S1))) := by
    have h1 : ContMDiff 𝓘(ℝ, W4) 𝓘(ℝ, ℝ) ∞ (fun w : W4 => w.1) := contDiff_fst.contMDiff
    have h2 : ContMDiff 𝓘(ℝ, W4) 𝓘(ℝ, ℝ) ∞ (fun w : W4 => w.2.1) :=
      (contDiff_fst.comp contDiff_snd).contMDiff
    have h3 : ContMDiff 𝓘(ℝ, W4) 𝓘(ℝ, ℝ) ∞ (fun w : W4 => w.2.2.1) :=
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contMDiff
    have h4 : ContMDiff 𝓘(ℝ, W4) 𝓘(ℝ, ℝ) ∞ (fun w : W4 => w.2.2.2) :=
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contMDiff
    exact h1.prodMk (h2.prodMk ((contMDiff_coeCircle.comp h3).prodMk (contMDiff_coeCircle.comp h4)))
  have h2 := (xiDiffeo (D := D) hγ₀ x₀ y₀).contMDiff.comp h
  rwa [coe_xiDiffeo] at h2

/-- **`zdLift` is sc-smooth.** -/
theorem isScSmoothMap_zdLift :
    (scPolyfold (zdSc o)).IsScSmoothMap (zdPolyfold D o) (zdLift hγ₀ x₀ y₀) := by
  have h0 : (scPolyfold (ScBanach.const W4)).IsScSmoothOn (stdPolyfold D o.toEmbeddedOrbit)
      (stdLift hγ₀ x₀ y₀) univ :=
    isScSmoothOn_of_const (W := W4) isOpen_univ (contMDiff_stdLift hγ₀ x₀ y₀).contMDiffOn
  have h1 : (scPolyfold (zdSc o)).IsScSmoothMap (stdPolyfold D o.toEmbeddedOrbit)
      (fun p => stdLift hγ₀ x₀ y₀ p.1) :=
    IsScSmoothOn.comp (f := fun p : (zdSc o) 0 => p.1) (g := stdLift hγ₀ x₀ y₀) h0
      isScSmoothMap_sc_fst (mapsTo_univ _ _)
  exact IsScSmoothOn.comp (proposition_3_8 (o := o) x₀ y₀).isScSmoothOn_inv
    (IsScSmoothOn.prodMk h1 isScSmoothMap_sc_snd) (mapsTo_univ _ _)

/-- **`zdLift` has sc-smooth local sections**: near every point `(c^x, c^y, m, ϑ, h)` are sc-smooth functions of
the element of `Z_D`. -/
theorem exists_zdLift_section (u₀ : ZD D o) : ∃ (U : Set (ZD D o)) (k : ZD D o → (zdSc o) 0),
    u₀ ∈ U ∧ (zdPolyfold D o).IsScSmoothOn (scPolyfold (zdSc o)) k U ∧
      ∀ u ∈ U, zdLift hγ₀ x₀ y₀ (k u) = u := by
  set q₀ := (zdCoord x₀ y₀ u₀).1
  set Φ := (xiDiffeo (D := D) hγ₀ x₀ y₀).symm
  set e := chartAt ℝ (Φ q₀).2.2.1
  set e' := chartAt ℝ (Φ q₀).2.2.2
  set V : Set (StdMaps D o.toEmbeddedOrbit) :=
    {q | (Φ q).2.2.1 ∈ e.source ∧ (Φ q).2.2.2 ∈ e'.source}
  have hΦ : ContMDiff I4 I4 ∞ Φ := Φ.contMDiff
  have h1 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun q => (Φ q).1 := contMDiff_fst.comp hΦ
  have h2 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun q => (Φ q).2.1 :=
    contMDiff_fst.comp (contMDiff_snd.comp hΦ)
  have h3 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun q => (Φ q).2.2.1 :=
    contMDiff_fst.comp (contMDiff_snd.comp (contMDiff_snd.comp hΦ))
  have h4 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun q => (Φ q).2.2.2 :=
    contMDiff_snd.comp (contMDiff_snd.comp (contMDiff_snd.comp hΦ))
  have hV : IsOpen V := (e.open_source.preimage h3.continuous).inter
    (e'.open_source.preimage h4.continuous)
  set l : StdMaps D o.toEmbeddedOrbit → W4 := fun q =>
    ((Φ q).1, (Φ q).2.1, e (Φ q).2.2.1, e' (Φ q).2.2.2)
  have hl : ContMDiffOn I4 𝓘(ℝ, W4) ∞ l V := by
    have h3' : ContMDiffOn I4 𝓘(ℝ, ℝ) ∞ (fun q => e (Φ q).2.2.1) V :=
      contMDiffOn_chart.comp h3.contMDiffOn fun q hq => hq.1
    have h4' : ContMDiffOn I4 𝓘(ℝ, ℝ) ∞ (fun q => e' (Φ q).2.2.2) V :=
      contMDiffOn_chart.comp h4.contMDiffOn fun q hq => hq.2
    exact h1.contMDiffOn.prodMk_space (h2.contMDiffOn.prodMk_space (h3'.prodMk_space h4'))
  have hlift : ∀ q ∈ V, stdLift hγ₀ x₀ y₀ (l q) = q := fun q hq => by
    have h5 : ((e (Φ q).2.2.1 : ℝ) : S1) = (Φ q).2.2.1 := coe_chart_apply (chart_mem_atlas ℝ _) hq.1
    have h6 : ((e' (Φ q).2.2.2 : ℝ) : S1) = (Φ q).2.2.2 := coe_chart_apply (chart_mem_atlas ℝ _) hq.2
    change xi hγ₀ x₀ y₀ ((Φ q).1, (Φ q).2.1, ((e (Φ q).2.2.1 : ℝ) : S1), ((e' (Φ q).2.2.2 : ℝ) : S1)) = q
    rw [h5, h6, ← xiDiffeo_apply]
    exact (xiDiffeo (D := D) hγ₀ x₀ y₀).apply_symm_apply q
  have hc := (proposition_3_8 (o := o) x₀ y₀).isScSmoothOn
  have hfst : (zdPolyfold D o).IsScSmoothMap (stdPolyfold D o.toEmbeddedOrbit)
      (fun u => (zdCoord x₀ y₀ u).1) := IsScSmoothOn.comp (isScSmoothMap_fst _ _) hc (mapsTo_univ _ _)
  have hsnd : (zdPolyfold D o).IsScSmoothMap (scPolyfold (WeightedOrbit.sc o))
      (fun u => (zdCoord x₀ y₀ u).2) := IsScSmoothOn.comp (isScSmoothMap_snd _ _) hc (mapsTo_univ _ _)
  have hU : IsOpen ((fun u => (zdCoord x₀ y₀ u).1) ⁻¹' V) :=
    hV.preimage (continuousOn_univ.1 hfst.continuousOn)
  refine ⟨_, fun u => (l (zdCoord x₀ y₀ u).1, (zdCoord x₀ y₀ u).2),
    (⟨mem_chart_source ℝ _, mem_chart_source ℝ _⟩ : q₀ ∈ V),
    isScSmoothOn_sc_pair (IsScSmoothOn.comp (isScSmoothOn_to_const hV hl)
      (hfst.mono hU (subset_univ _)) fun _ hu => hu) (hsnd.mono hU (subset_univ _)), fun u hu => ?_⟩
  change (zdCoord x₀ y₀).symm (stdLift hγ₀ x₀ y₀ (l (zdCoord x₀ y₀ u).1), (zdCoord x₀ y₀ u).2) = u
  rw [hlift _ hu]
  exact (zdCoord x₀ y₀).symm_apply_apply u

end Lift

end SFT
