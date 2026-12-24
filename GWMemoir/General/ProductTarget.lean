import GWMemoir.General.HolomorphicEnergy
import GWMemoir.S2QProd

/-!
# The product of two symplectic manifolds with a structure depending on the second factor

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 1.1: the closed symplectic manifold `(Q, ω)` with
a compatible almost complex structure `J`.

Let `J_s`, `s ∈ Q'`, be almost complex structures on `Q` which depend smoothly on `s`, and let `J'` be an almost complex
structure on `Q'`.  Then `(q, s) ↦ J_s(q) ⊕ J'(s)` is one almost complex structure on `Q × Q'`, and a map `(u, s)` with
constant second component is holomorphic for it if and only if `u` is `J_s`-holomorphic.

## Main results

* `ProductTarget Q Q'`: the manifold `Q × Q'`, modelled on the Euclidean product; `ProductTarget.fst`, `snd`, `mk` and their
  derivatives `fstL`, `sndL`; `prodChart_mem`: the products of charts of the maximal atlases;
* **`SymplecticForm.prod`**: `ω ⊕ ω'`;
* `SmoothStructures J`: `J_s` depends smoothly on `s`; **`productJ`**: `J_s ⊕ J'`;
* **`isCompatible_productJ`**: it is compatible with `ω ⊕ ω'`, if all `J_s` and `J'` are compatible;
* **`IsJHol.prodMk`**, **`IsJHol.of_prod`**: holomorphic maps with constant second component.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']

/-! ## 1. The product manifold -/

variable (Q Q') in
/-- **The product `Q × Q'`**, with charts in the Euclidean product of the models. -/
def ProductTarget : Type := Q × Q'

namespace ProductTarget

instance : TopologicalSpace (ProductTarget Q Q') := inferInstanceAs (TopologicalSpace (Q × Q'))
instance [CompactSpace Q] [CompactSpace Q'] : CompactSpace (ProductTarget Q Q') := inferInstanceAs (CompactSpace (Q × Q'))
instance [T2Space Q] [T2Space Q'] : T2Space (ProductTarget Q Q') := inferInstanceAs (T2Space (Q × Q'))

/-- The first component. -/
def fst (x : ProductTarget Q Q') : Q := Prod.fst x

/-- The second component. -/
def snd (x : ProductTarget Q Q') : Q' := Prod.snd x

/-- The point `(q, s)`. -/
def mk (q : Q) (s : Q') : ProductTarget Q Q' := (q, s)

@[simp] lemma fst_mk (q : Q) (s : Q') : fst (mk q s) = q := rfl
@[simp] lemma snd_mk (q : Q) (s : Q') : snd (mk q s) = s := rfl
lemma mk_fst_snd (x : ProductTarget Q Q') : mk (fst x) (snd x) = x := rfl

lemma continuous_fst : Continuous (fst : ProductTarget Q Q' → Q) := _root_.continuous_fst
lemma continuous_snd : Continuous (snd : ProductTarget Q Q' → Q') := _root_.continuous_snd

variable (E E') in
/-- The passage from `E × E'` to the Euclidean product. -/
def pairL : (E × E') ≃L[ℝ] WithLp 2 (E × E') := (WithLp.prodContinuousLinearEquiv 2 ℝ E E').symm

variable (E E') in
/-- The first component in the model. -/
def fstL : WithLp 2 (E × E') →L[ℝ] E := (ContinuousLinearMap.fst ℝ E E').comp (pairL E E').symm.toContinuousLinearMap

variable (E E') in
/-- The second component in the model. -/
def sndL : WithLp 2 (E × E') →L[ℝ] E' := (ContinuousLinearMap.snd ℝ E E').comp (pairL E E').symm.toContinuousLinearMap

@[simp] lemma fstL_pairL (v : E × E') : fstL E E' (pairL E E' v) = v.1 := rfl
@[simp] lemma sndL_pairL (v : E × E') : sndL E E' (pairL E E' v) = v.2 := rfl
@[simp] lemma pairL_fstL_sndL (v : WithLp 2 (E × E')) : pairL E E' (fstL E E' v, sndL E E' v) = v := rfl

lemma ext_model {v w : WithLp 2 (E × E')} (h : fstL E E' v = fstL E E' w) (h' : sndL E E' v = sndL E E' w) : v = w := by
  rw [← pairL_fstL_sndL v, h, h', pairL_fstL_sndL]

/-- The product of two charts. -/
def prodChart (e : OpenPartialHomeomorph Q E) (e' : OpenPartialHomeomorph Q' E') :
    OpenPartialHomeomorph (ProductTarget Q Q') (WithLp 2 (E × E')) :=
  (e.prod e').transHomeomorph (pairL E E').toHomeomorph

lemma prodChart_apply (e : OpenPartialHomeomorph Q E) (e' : OpenPartialHomeomorph Q' E') (x : ProductTarget Q Q') :
    prodChart e e' x = pairL E E' (e (fst x), e' (snd x)) := rfl

lemma prodChart_symm_apply (e : OpenPartialHomeomorph Q E) (e' : OpenPartialHomeomorph Q' E') (y : WithLp 2 (E × E')) :
    (prodChart e e').symm y = mk (e.symm (fstL E E' y)) (e'.symm (sndL E E' y)) := rfl

lemma mem_prodChart_source {e : OpenPartialHomeomorph Q E} {e' : OpenPartialHomeomorph Q' E'} {x : ProductTarget Q Q'} :
    x ∈ (prodChart e e').source ↔ fst x ∈ e.source ∧ snd x ∈ e'.source := Iff.rfl

lemma mem_prodChart_target {e : OpenPartialHomeomorph Q E} {e' : OpenPartialHomeomorph Q' E'} {y : WithLp 2 (E × E')} :
    y ∈ (prodChart e e').target ↔ fstL E E' y ∈ e.target ∧ sndL E E' y ∈ e'.target := Iff.rfl

instance : ChartedSpace (WithLp 2 (E × E')) (ProductTarget Q Q') where
  atlas := {c | ∃ e ∈ atlas E Q, ∃ e' ∈ atlas E' Q', c = prodChart e e'}
  chartAt x := prodChart (chartAt E (fst x)) (chartAt E' (snd x))
  mem_chart_source x := ⟨mem_chart_source E (fst x), mem_chart_source E' (snd x)⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas E (fst x), _, chart_mem_atlas E' (snd x), rfl⟩

lemma chartAt_eq (x : ProductTarget Q Q') :
    chartAt (WithLp 2 (E × E')) x = prodChart (chartAt E (fst x)) (chartAt E' (snd x)) := rfl

/-- Changes between products of charts are smooth. -/
private lemma contDiffOn_change {a b : OpenPartialHomeomorph Q E} {a' b' : OpenPartialHomeomorph Q' E'}
    (h : ContDiffOn ℝ ∞ (b ∘ a.symm) (a.symm ≫ₕ b).source) (h' : ContDiffOn ℝ ∞ (b' ∘ a'.symm) (a'.symm ≫ₕ b').source) :
    ContDiffOn ℝ ∞ (prodChart b b' ∘ (prodChart a a').symm) ((prodChart a a').symm ≫ₕ prodChart b b').source := by
  have h1 : ContDiffOn ℝ ∞ (fun y : WithLp 2 (E × E') => b (a.symm (fstL E E' y))) ((prodChart a a').symm ≫ₕ prodChart b b').source :=
    h.comp (fstL E E').contDiff.contDiffOn fun y hy => ⟨hy.1.1, hy.2.1⟩
  have h2 : ContDiffOn ℝ ∞ (fun y : WithLp 2 (E × E') => b' (a'.symm (sndL E E' y))) ((prodChart a a').symm ≫ₕ prodChart b b').source :=
    h'.comp (sndL E E').contDiff.contDiffOn fun y hy => ⟨hy.1.2, hy.2.2⟩
  exact (pairL E E').contDiff.comp_contDiffOn (h1.prodMk h2)

private lemma contDiffOn_of_maximal {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, F) ∞ M] {a b : OpenPartialHomeomorph M F} (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ M)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ M) : ContDiffOn ℝ ∞ (b ∘ a.symm) (a.symm ≫ₕ b).source := by
  intro y hy
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas ha).contMDiffAt (a.open_target.mem_nhds hy.1)
  have h2 := (contMDiffOn_of_mem_maximalAtlas hb).contMDiffAt (b.open_source.mem_nhds hy.2)
  exact (h2.comp y h1).contDiffAt.contDiffWithinAt

private lemma mem_contDiffGroupoid {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
    {a b : OpenPartialHomeomorph M F} (h : ContDiffOn ℝ ∞ (b ∘ a.symm) (a.symm ≫ₕ b).source)
    (h' : ContDiffOn ℝ ∞ (a ∘ b.symm) (b.symm ≫ₕ a).source) : a.symm ≫ₕ b ∈ contDiffGroupoid ∞ 𝓘(ℝ, F) := by
  have e : (a.symm ≫ₕ b).target = (b.symm ≫ₕ a).source := by
    rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.id_comp, Function.comp_id]
  exact ⟨h, by rw [e]; exact h'⟩

instance : IsManifold 𝓘(ℝ, WithLp 2 (E × E')) ∞ (ProductTarget Q Q') := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, ha, a', ha', rfl⟩ ⟨b, hb, b', hb', rfl⟩
  have h := contDiffOn_change
    (contDiffOn_of_maximal (IsManifold.subset_maximalAtlas ha) (IsManifold.subset_maximalAtlas hb))
    (contDiffOn_of_maximal (IsManifold.subset_maximalAtlas ha') (IsManifold.subset_maximalAtlas hb'))
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ, preimage_id, Function.id_comp,
    Function.comp_id]
  exact h

/-- **Products of charts of the maximal atlases** belong to the maximal atlas of the product. -/
theorem prodChart_mem {e : OpenPartialHomeomorph Q E} {e' : OpenPartialHomeomorph Q' E'}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ Q') :
    prodChart e e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, WithLp 2 (E × E')) ∞ (ProductTarget Q Q') := by
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  rintro _ ⟨a, ha, a', ha', rfl⟩
  have h1 := contDiffOn_change (contDiffOn_of_maximal he (IsManifold.subset_maximalAtlas ha))
    (contDiffOn_of_maximal he' (IsManifold.subset_maximalAtlas ha'))
  have h2 := contDiffOn_change (contDiffOn_of_maximal (IsManifold.subset_maximalAtlas ha) he)
    (contDiffOn_of_maximal (IsManifold.subset_maximalAtlas ha') he')
  exact ⟨mem_contDiffGroupoid h1 h2, mem_contDiffGroupoid h2 h1⟩

/-! ## 2. The projections -/

lemma extChartAt_apply (x y : ProductTarget Q Q') : extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x y =
    pairL E E' (extChartAt 𝓘(ℝ, E) (fst x) (fst y), extChartAt 𝓘(ℝ, E') (snd x) (snd y)) := rfl

lemma extChartAt_symm_apply (x : ProductTarget Q Q') (y : WithLp 2 (E × E')) : (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x).symm y =
    mk ((extChartAt 𝓘(ℝ, E) (fst x)).symm (fstL E E' y)) ((extChartAt 𝓘(ℝ, E') (snd x)).symm (sndL E E' y)) := rfl

lemma mem_extChartAt_target {x : ProductTarget Q Q'} {y : WithLp 2 (E × E')} :
    y ∈ (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x).target ↔ fstL E E' y ∈ (extChartAt 𝓘(ℝ, E) (fst x)).target ∧
      sndL E E' y ∈ (extChartAt 𝓘(ℝ, E') (snd x)).target := by
  simp only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ]
  exact mem_prodChart_target

theorem contMDiff_fst : ContMDiff 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, E) ∞ (fst : ProductTarget Q Q' → Q) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_fst.continuousAt, (fstL E E').contDiff.contDiffWithinAt.congr_of_eventuallyEq_insert ?_⟩
  refine mem_nhdsWithin_of_mem_nhds ?_
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, WithLp 2 (E × E'))) x] with z hz
  exact (extChartAt 𝓘(ℝ, E) (fst x)).right_inv (mem_extChartAt_target.1 hz).1

theorem contMDiff_snd : ContMDiff 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, E') ∞ (snd : ProductTarget Q Q' → Q') := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_snd.continuousAt, (sndL E E').contDiff.contDiffWithinAt.congr_of_eventuallyEq_insert ?_⟩
  refine mem_nhdsWithin_of_mem_nhds ?_
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, WithLp 2 (E × E'))) x] with z hz
  exact (extChartAt 𝓘(ℝ, E') (snd x)).right_inv (mem_extChartAt_target.1 hz).2

theorem mfderiv_fst (x : ProductTarget Q Q') : mfderiv 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, E) (fst : ProductTarget Q Q' → Q) x =
    fstL E E' := by
  rw [((contMDiff_fst x).mdifferentiableAt (by simp)).mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have h : writtenInExtChartAt 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, E) x (fst : ProductTarget Q Q' → Q)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x x)] fstL E E' := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, WithLp 2 (E × E'))) x] with z hz
    exact (extChartAt 𝓘(ℝ, E) (fst x)).right_inv (mem_extChartAt_target.1 hz).1
  rw [h.fderiv_eq, (fstL E E').fderiv]

theorem mfderiv_snd (x : ProductTarget Q Q') : mfderiv 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, E') (snd : ProductTarget Q Q' → Q') x =
    sndL E E' := by
  rw [((contMDiff_snd x).mdifferentiableAt (by simp)).mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have h : writtenInExtChartAt 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, E') x (snd : ProductTarget Q Q' → Q')
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x x)] sndL E E' := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, WithLp 2 (E × E'))) x] with z hz
    exact (extChartAt 𝓘(ℝ, E') (snd x)).right_inv (mem_extChartAt_target.1 hz).2
  rw [h.fderiv_eq, (sndL E E').fderiv]

section Maps

variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  {f : M → Q} {g : M → Q'} {x : M}

theorem contMDiffAt_mk (hf : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f x) (hg : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ g x) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (E × E')) ∞ (fun y => mk (f y) (g y)) x := by
  rw [contMDiffAt_iff] at hf hg ⊢
  exact ⟨hf.1.prodMk hg.1, (pairL E E').contDiff.contDiffAt.comp_contDiffWithinAt _ (hf.2.prodMk hg.2)⟩

variable {h : M → ProductTarget Q Q'}

lemma mfderiv_fst_comp (hh : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (E × E')) h x) (v : F) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (fun y => fst (h y)) x : F →L[ℝ] E) v =
      fstL E E' ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (E × E')) h x : F →L[ℝ] WithLp 2 (E × E')) v) := by
  have h1 := mfderiv_comp x ((contMDiff_fst (h x)).mdifferentiableAt (by simp)) hh
  rw [mfderiv_fst] at h1
  exact congrArg (fun T : F →L[ℝ] E => T v) h1

lemma mfderiv_snd_comp (hh : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (E × E')) h x) (v : F) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') (fun y => snd (h y)) x : F →L[ℝ] E') v =
      sndL E E' ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (E × E')) h x : F →L[ℝ] WithLp 2 (E × E')) v) := by
  have h1 := mfderiv_comp x ((contMDiff_snd (h x)).mdifferentiableAt (by simp)) hh
  rw [mfderiv_snd] at h1
  exact congrArg (fun T : F →L[ℝ] E' => T v) h1

/-- The differential of `y ↦ (f(y), s)`. -/
lemma mfderiv_mk_const (hf : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f x) (s : Q') (v : F) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (E × E')) (fun y => mk (f y) s) x : F →L[ℝ] WithLp 2 (E × E')) v =
      pairL E E' ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x : F →L[ℝ] E) v, 0) := by
  have h0 := (contMDiffAt_mk (E' := E') hf (contMDiffAt_const (c := s))).mdifferentiableAt (by simp)
  refine ext_model ?_ ?_
  · rw [← mfderiv_fst_comp h0]; rfl
  · rw [← mfderiv_snd_comp h0]
    have h1 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') (fun _ : M => s) x = 0 := mfderiv_const
    exact congrArg (fun T : F →L[ℝ] E' => T v) h1

end Maps

/-- The changes of the tangent coordinates are those of the factors. -/
lemma tangentCoordChange_apply {x y z : ProductTarget Q Q'} (hx : z ∈ (chartAt (WithLp 2 (E × E')) x).source)
    (hy : z ∈ (chartAt (WithLp 2 (E × E')) y).source) (v : WithLp 2 (E × E')) :
    tangentCoordChange 𝓘(ℝ, WithLp 2 (E × E')) x y z v =
      pairL E E' (tangentCoordChange 𝓘(ℝ, E) (fst x) (fst y) (fst z) (fstL E E' v),
        tangentCoordChange 𝓘(ℝ, E') (snd x) (snd y) (snd z) (sndL E E' v)) := by
  have hd : ∀ {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
      [IsManifold 𝓘(ℝ, F) ∞ M] {a b c : M}, c ∈ (chartAt F a).source → c ∈ (chartAt F b).source →
      HasFDerivAt (extChartAt 𝓘(ℝ, F) b ∘ (extChartAt 𝓘(ℝ, F) a).symm)
        (tangentCoordChange 𝓘(ℝ, F) a b c) (extChartAt 𝓘(ℝ, F) a c) := by
    intro F M _ _ _ _ _ a b c ha hb
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, F))
      (show c ∈ (extChartAt 𝓘(ℝ, F) a).source ∩ (extChartAt 𝓘(ℝ, F) b).source by
        rw [extChartAt_source, extChartAt_source]; exact ⟨ha, hb⟩)
    rw [ModelWithCorners.range_eq_univ] at h
    exact hasFDerivWithinAt_univ.1 h
  have h0 := hd hx hy
  have h1 := hd (F := E) (a := fst x) (b := fst y) (c := fst z) hx.1 hy.1
  have h2 := hd (F := E') (a := snd x) (b := snd y) (c := snd z) hx.2 hy.2
  have k1 := HasFDerivAt.comp (g := extChartAt 𝓘(ℝ, E) (fst y) ∘ (extChartAt 𝓘(ℝ, E) (fst x)).symm) (f := fstL E E')
    (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x z) h1 (fstL E E').hasFDerivAt
  have k2 := HasFDerivAt.comp (g := extChartAt 𝓘(ℝ, E') (snd y) ∘ (extChartAt 𝓘(ℝ, E') (snd x)).symm) (f := sndL E E')
    (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x z) h2 (sndL E E').hasFDerivAt
  exact congrArg (fun T : WithLp 2 (E × E') →L[ℝ] WithLp 2 (E × E') => T v)
    (h0.unique ((pairL E E').hasFDerivAt.comp _ (k1.prodMk k2)))

end ProductTarget

open ProductTarget

/-! ## 3. The symplectic form -/

/-- The field of forms `ω ⊕ ω'`. -/
def prodFormMap (om : SymplecticForm E Q) (om' : SymplecticForm E' Q') (x : ProductTarget Q Q') :
    WithLp 2 (E × E') →L[ℝ] WithLp 2 (E × E') →L[ℝ] ℝ :=
  (om.form (fst x)).bilinearComp (fstL E E') (fstL E E') + (om'.form (snd x)).bilinearComp (sndL E E') (sndL E E')

lemma prodFormMap_apply (om : SymplecticForm E Q) (om' : SymplecticForm E' Q') (x : ProductTarget Q Q')
    (v w : WithLp 2 (E × E')) : prodFormMap om om' x v w =
      om.form (fst x) (fstL E E' v) (fstL E E' w) + om'.form (snd x) (sndL E E' v) (sndL E E' w) := rfl

private lemma inChart_prodFormMap (om : SymplecticForm E Q) (om' : SymplecticForm E' Q') (x : ProductTarget Q Q')
    {y : WithLp 2 (E × E')} (hy : y ∈ (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x).target) :
    inChart (prodFormMap om om') x y =
      (inChart om.form (fst x) (fstL E E' y)).bilinearComp (fstL E E') (fstL E E') +
        (inChart om'.form (snd x) (sndL E E' y)).bilinearComp (sndL E E') (sndL E E') := by
  have hz := (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x).map_target hy
  rw [extChartAt_source] at hz
  have key : ∀ v, _ := fun v => tangentCoordChange_apply hz (mem_chart_source (WithLp 2 (E × E')) _) v
  ext v w
  simp only [inChart, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.add_apply, prodFormMap_apply]
  erw [key v, key w]
  rfl

private lemma contDiffOn_prodFormMap (om : SymplecticForm E Q) (om' : SymplecticForm E' Q') (x : ProductTarget Q Q') :
    ContDiffOn ℝ ∞ (inChart (prodFormMap om om') x) (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x).target := by
  refine ContDiffOn.congr ?_ fun y hy => inChart_prodFormMap om om' x hy
  have h1 := (om.smooth (fst x)).comp (fstL E E').contDiff.contDiffOn
    (s := (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x).target) fun y hy => (mem_extChartAt_target.1 hy).1
  have h2 := (om'.smooth (snd x)).comp (sndL E E').contDiff.contDiffOn
    (s := (extChartAt 𝓘(ℝ, WithLp 2 (E × E')) x).target) fun y hy => (mem_extChartAt_target.1 hy).2
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  exact ((h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add
    ((h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

private lemma hasFDerivAt_apply₂ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {σ : F → G →L[ℝ] G →L[ℝ] ℝ} {y : F} (h : DifferentiableAt ℝ σ y) (b c : G) :
    HasFDerivAt (fun y => σ y b c) (((fderiv ℝ σ y).flip b).flip c) y := by
  have h1 := (h.hasFDerivAt.clm_apply (hasFDerivAt_const b y)).clm_apply (hasFDerivAt_const c y)
  refine h1.congr_fderiv ?_
  ext a; simp

/-- **The symplectic form `ω ⊕ ω'`** on `Q × Q'`. -/
def _root_.GWMemoir.SymplecticForm.prod (om : SymplecticForm E Q) (om' : SymplecticForm E' Q') :
    SymplecticForm (WithLp 2 (E × E')) (ProductTarget Q Q') where
  form := prodFormMap om om'
  antisymm x v w := by
    rw [prodFormMap_apply, prodFormMap_apply, om.antisymm, om'.antisymm (snd x)]; ring
  nondeg x v h := by
    refine ext_model (om.nondeg (fst x) _ fun w => ?_) (om'.nondeg (snd x) _ fun w => ?_)
    · have h1 := h (pairL E E' (w, 0))
      rwa [prodFormMap_apply, fstL_pairL, sndL_pairL, map_zero, add_zero] at h1
    · have h1 := h (pairL E E' (0, w))
      rwa [prodFormMap_apply, fstL_pairL, sndL_pairL, map_zero, zero_add] at h1
  smooth := contDiffOn_prodFormMap om om'
  closed x y hy a b c := by
    have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, WithLp 2 (E × E'))) x
    have o1 := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (fst x)
    have o2 := isOpen_extChartAt_target (I := 𝓘(ℝ, E')) (snd x)
    have hy' := mem_extChartAt_target.1 hy
    have d0 := ((contDiffOn_prodFormMap om om' x).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    have d1 := ((om.smooth (fst x)).contDiffAt (o1.mem_nhds hy'.1)).differentiableAt (by simp)
    have d2 := ((om'.smooth (snd x)).contDiffAt (o2.mem_nhds hy'.2)).differentiableAt (by simp)
    have key : ∀ a b c, fderiv ℝ (inChart (prodFormMap om om') x) y a b c =
        fderiv ℝ (inChart om.form (fst x)) (fstL E E' y) (fstL E E' a) (fstL E E' b) (fstL E E' c) +
          fderiv ℝ (inChart om'.form (snd x)) (sndL E E' y) (sndL E E' a) (sndL E E' b) (sndL E E' c) := fun a b c => by
      have k0 := hasFDerivAt_apply₂ d0 b c
      have k1 := (hasFDerivAt_apply₂ d1 (fstL E E' b) (fstL E E' c)).comp y (fstL E E').hasFDerivAt
      have k2 := (hasFDerivAt_apply₂ d2 (sndL E E' b) (sndL E E' c)).comp y (sndL E E').hasFDerivAt
      have k3 := (k1.add k2).congr_of_eventuallyEq (f₁ := fun y => inChart (prodFormMap om om') x y b c) (by
        filter_upwards [ho.mem_nhds hy] with z hz
        rw [inChart_prodFormMap om om' x hz]; rfl)
      exact congrArg (fun T : WithLp 2 (E × E') →L[ℝ] ℝ => T a) (k0.unique k3)
    rw [key, key, key]
    have h1 := om.closed (fst x) _ hy'.1 (fstL E E' a) (fstL E E' b) (fstL E E' c)
    have h2 := om'.closed (snd x) _ hy'.2 (sndL E E' a) (sndL E E' b) (sndL E E' c)
    linarith

lemma prod_form_apply (om : SymplecticForm E Q) (om' : SymplecticForm E' Q') (x : ProductTarget Q Q')
    (v w : WithLp 2 (E × E')) : (om.prod om').form x v w =
      om.form (fst x) (fstL E E' v) (fstL E E' w) + om'.form (snd x) (sndL E E' v) (sndL E E' w) := rfl

/-! ## 4. The almost complex structure -/

variable (E') in
/-- **The structures `J_s` on `Q` depend smoothly on `s ∈ Q'`.** -/
def SmoothStructures (J : Q' → AlmostComplexStructure E Q) : Prop :=
  ∀ p₀ : Q' × Q, ContMDiffAt (𝓘(ℝ, E').prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞
    (fun p : Q' × Q => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id (J p.1).J p₀.2 p.2) p₀

/-- The field `J_s(q) ⊕ J'(s)`. -/
def productJMap (J : Q' → AlmostComplexStructure E Q) (J' : AlmostComplexStructure E' Q') (x : ProductTarget Q Q') :
    WithLp 2 (E × E') →L[ℝ] WithLp 2 (E × E') :=
  (pairL E E').toContinuousLinearMap.comp ((((J (snd x)).J (fst x)).prodMap (J'.J (snd x))).comp
    (pairL E E').symm.toContinuousLinearMap)

lemma productJMap_apply (J : Q' → AlmostComplexStructure E Q) (J' : AlmostComplexStructure E' Q')
    (x : ProductTarget Q Q') (v : WithLp 2 (E × E')) :
    productJMap J J' x v = pairL E E' ((J (snd x)).J (fst x) (fstL E E' v), J'.J (snd x) (sndL E E' v)) := rfl

private lemma productJMap_smooth {J : Q' → AlmostComplexStructure E Q} (hJ : SmoothStructures E' J)
    (J' : AlmostComplexStructure E' Q') (x₀ : ProductTarget Q Q') :
    ContMDiffAt 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, WithLp 2 (E × E') →L[ℝ] WithLp 2 (E × E')) ∞
      (inTangentCoordinates 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, WithLp 2 (E × E')) id id (productJMap J J') x₀) x₀ := by
  set A1 : ProductTarget Q Q' → E →L[ℝ] E := fun x =>
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id (J (snd x)).J (fst x₀) (fst x) with hA1d
  set A2 : ProductTarget Q Q' → E' →L[ℝ] E' := fun x =>
    inTangentCoordinates 𝓘(ℝ, E') 𝓘(ℝ, E') id id J'.J (snd x₀) (snd x) with hA2d
  have hA1 : ContMDiffAt 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, E →L[ℝ] E) ∞ A1 x₀ :=
    ContMDiffAt.comp (g := fun p : Q' × Q => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id (J p.1).J (fst x₀) p.2)
      (f := fun x : ProductTarget Q Q' => (snd x, fst x)) x₀ (hJ (snd x₀, fst x₀))
      ((ProductTarget.contMDiff_snd x₀).prodMk (ProductTarget.contMDiff_fst x₀))
  have hA2 : ContMDiffAt 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, E' →L[ℝ] E') ∞ A2 x₀ :=
    (J'.smooth (snd x₀)).comp x₀ (ProductTarget.contMDiff_snd x₀)
  have hR : ContMDiffAt 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, WithLp 2 (E × E') →L[ℝ] WithLp 2 (E × E')) ∞
      (fun x => (pairL E E').toContinuousLinearMap.comp (((A1 x).prodMap (A2 x)).comp
        (pairL E E').symm.toContinuousLinearMap)) x₀ :=
    contMDiffAt_const.clm_comp ((hA1.clm_prodMap hA2).clm_comp contMDiffAt_const)
  refine hR.congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds (WithLp 2 (E × E')) x₀] with x hx
  have e0 : inTangentCoordinates 𝓘(ℝ, WithLp 2 (E × E')) 𝓘(ℝ, WithLp 2 (E × E')) id id (productJMap J J') x₀ x =
      (tangentCoordChange 𝓘(ℝ, WithLp 2 (E × E')) x x₀ x).comp ((productJMap J J' x).comp
        (tangentCoordChange 𝓘(ℝ, WithLp 2 (E × E')) x₀ x x)) :=
    inTangentCoordinates_eq id id (productJMap J J') hx hx
  have e1 : A1 x = (tangentCoordChange 𝓘(ℝ, E) (fst x) (fst x₀) (fst x)).comp
      (((J (snd x)).J (fst x)).comp (tangentCoordChange 𝓘(ℝ, E) (fst x₀) (fst x) (fst x))) :=
    inTangentCoordinates_eq id id (J (snd x)).J hx.1 hx.1
  have e2 : A2 x = (tangentCoordChange 𝓘(ℝ, E') (snd x) (snd x₀) (snd x)).comp
      ((J'.J (snd x)).comp (tangentCoordChange 𝓘(ℝ, E') (snd x₀) (snd x) (snd x))) :=
    inTangentCoordinates_eq id id J'.J hx.2 hx.2
  rw [e0, e1, e2]
  refine ContinuousLinearMap.ext fun v => ?_
  change tangentCoordChange 𝓘(ℝ, WithLp 2 (E × E')) x x₀ x (productJMap J J' x
    (tangentCoordChange 𝓘(ℝ, WithLp 2 (E × E')) x₀ x x v)) = _
  rw [tangentCoordChange_apply hx (mem_chart_source _ x), tangentCoordChange_apply (mem_chart_source _ x) hx,
    productJMap_apply]
  rfl

/-- **The almost complex structure `J_s ⊕ J'`** on `Q × Q'`. -/
def productJ {J : Q' → AlmostComplexStructure E Q} (hJ : SmoothStructures E' J) (J' : AlmostComplexStructure E' Q') :
    AlmostComplexStructure (WithLp 2 (E × E')) (ProductTarget Q Q') where
  J := productJMap J J'
  sq x := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.comp_apply, productJMap_apply, productJMap_apply, fstL_pairL, sndL_pairL,
      AlmostComplexStructure.sq_apply, AlmostComplexStructure.sq_apply]
    change pairL E E' (-(fstL E E' v, sndL E E' v)) = -v
    rw [map_neg, pairL_fstL_sndL]
  smooth := productJMap_smooth hJ J'

section Structure

variable {J : Q' → AlmostComplexStructure E Q} (hJ : SmoothStructures E' J) (J' : AlmostComplexStructure E' Q')
  {om : SymplecticForm E Q} {om' : SymplecticForm E' Q'}

lemma fstL_productJ (x : ProductTarget Q Q') (v : WithLp 2 (E × E')) :
    fstL E E' ((productJ hJ J').J x v) = (J (snd x)).J (fst x) (fstL E E' v) := rfl

lemma sndL_productJ (x : ProductTarget Q Q') (v : WithLp 2 (E × E')) :
    sndL E E' ((productJ hJ J').J x v) = J'.J (snd x) (sndL E E' v) := rfl

lemma sqNorm_prod (x : ProductTarget Q Q') (v : WithLp 2 (E × E')) : sqNorm (om.prod om') (productJ hJ J') x v =
    sqNorm om (J (snd x)) (fst x) (fstL E E' v) + sqNorm om' J' (snd x) (sndL E E' v) := rfl

variable {J'}

theorem isTame_productJ (h : ∀ s, IsTame om (J s)) (h' : IsTame om' J') : IsTame (om.prod om') (productJ hJ J') := by
  intro x v hv
  change 0 < sqNorm (om.prod om') (productJ hJ J') x v
  rw [sqNorm_prod]
  by_cases h1 : fstL E E' v = 0
  · have h2 : sndL E E' v ≠ 0 := fun h2 => hv (ext_model (by rw [h1, map_zero]) (by rw [h2, map_zero]))
    exact add_pos_of_nonneg_of_pos ((h _).sqNorm_nonneg _ _) (h' _ _ h2)
  · exact add_pos_of_pos_of_nonneg (h _ _ _ h1) (h'.sqNorm_nonneg _ _)

/-- **`J_s ⊕ J'` is compatible with `ω ⊕ ω'`.** -/
theorem isCompatible_productJ (h : ∀ s, IsCompatible om (J s)) (h' : IsCompatible om' J') :
    IsCompatible (om.prod om') (productJ hJ J') := by
  refine ⟨fun x v w => ?_, isTame_productJ hJ (fun s => (h s).isTame) h'.isTame⟩
  rw [prod_form_apply, prod_form_apply, fstL_productJ, fstL_productJ, sndL_productJ, sndL_productJ,
    (h _).1, h'.1]

/-! ## 5. Holomorphic maps -/

variable (J') {u : ℂ → Q} {O : Set ℂ}

/-- **A `J_s`-holomorphic map `u` gives the holomorphic map `(u, s)`.** -/
theorem IsJHol.prodMk {s : Q'} (h : IsJHol (J s) u O) (hO : IsOpen O) :
    IsJHol (productJ hJ J') (fun z => ProductTarget.mk (u z) s) O := by
  have hu : ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u z := fun z hz => h.smooth.contMDiffAt (hO.mem_nhds hz)
  refine ⟨fun z hz => (contMDiffAt_mk (E' := E') (hu z hz) contMDiffAt_const).contMDiffWithinAt, fun z hz => ?_⟩
  have e : ∀ w, du (WithLp 2 (E × E')) (fun z => ProductTarget.mk (u z) s) z w = pairL E E' (du E u z w, 0) :=
    mfderiv_mk_const (hu z hz) s
  rw [e, e, h.holo z hz]
  refine ext_model rfl ?_
  rw [sndL_productJ, sndL_pairL, sndL_pairL, map_zero]

/-- **The first component of a holomorphic map with constant second component `s`** is `J_s`-holomorphic. -/
theorem IsJHol.of_prod {U : ℂ → ProductTarget Q Q'} {s : Q'} (h : IsJHol (productJ hJ J') U O) (hO : IsOpen O)
    (hs : ∀ z ∈ O, snd (U z) = s) : IsJHol (J s) (fun z => fst (U z)) O := by
  refine ⟨ProductTarget.contMDiff_fst.comp_contMDiffOn h.smooth, fun z hz => ?_⟩
  have e : ∀ w, du E (fun z => fst (U z)) z w = fstL E E' (du (WithLp 2 (E × E')) U z w) := mfderiv_fst_comp (h.mdiff hO hz)
  rw [e, e, h.holo z hz, fstL_productJ, hs z hz]

end Structure

end GWMemoir.General
