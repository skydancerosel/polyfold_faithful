import GWMemoir.S2QWit

/-!
# The target `Q = S² × S²`: the section at `u = (id, c)` in memoir form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Propositions 4.23 (2) (p. 118) and 4.25 (p. 121), on `sphere3`, for the four-dimensional target
`Q = S² × S²`, at the centre `u(y) = (y, c)`, whose image lies in no chart.

Mathlib's product `S² × S²` is modelled on `ℝ² × ℝ²` with the sup norm; the results of
`GWMemoir.S2Q` ask for a model with an inner product, so `Q4` is `S² × S²` with the product
charts followed by `hE : ℝ² × ℝ² ≃L E4 = WithLp 2 (ℝ² × ℝ²)`.

* `Q4`, its charts and `IsManifold 𝓘(ℝ, E4) ∞ Q4`; `toQ4`, `ofQ4` are smooth in both directions,
  with derivatives `hE` and `hE⁻¹` (`mfderiv_toQ4`, `mfderiv_ofQ4`);
* `tcc_Q4`: the tangent coordinate changes of `Q4` are those of the factors, side by side;
* **`q4LocalAddition`**: the radial local addition of `S²` in each factor, on all of `TQ4`;
* **`q4J`**: the almost complex structure `j ⊕ j`;
* `u4 c`, `contMDiff_u4`, **`dbar_u4`**: the centre `y ↦ (y, c)` is smooth and
  `(j ⊕ j)`-holomorphic; **`u4_range_not_chart`**: its image lies in no chart domain of `Q4`;
* **`q_section_memoir_Q4`**: for every `c`, the atlas with discs in the charts and the glue data
  exist, and on a ball of positive radius the map represents `f_u`, is sc-smooth, satisfies
  Propositions 4.25 and 4.23 (2), and vanishes at `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

/-- The model `ℝ⁴ = ℝ² × ℝ²` with the Euclidean norm. -/
abbrev E4 := WithLp 2 (E2 × E2)

instance : ContinuousSMul ℝ E4 := inferInstance

/-- The linear isometry `ℝ² × ℝ² → E4`. -/
def hE : (E2 × E2) ≃L[ℝ] E4 := (WithLp.prodContinuousLinearEquiv 2 ℝ E2 E2).symm

/-- `hE` on the model of the product manifold. -/
def hH : ModelProd E2 E2 ≃ₜ E4 := hE.toHomeomorph

/-- **`S² × S²`** with charts in `E4`. -/
def Q4 : Type := S2 × S2

instance : TopologicalSpace Q4 := inferInstanceAs (TopologicalSpace (S2 × S2))

/-- `S² × S² → Q4`. -/
def toQ4 (p : S2 × S2) : Q4 := p

/-- `Q4 → S² × S²`. -/
def ofQ4 (p : Q4) : S2 × S2 := p

instance : ChartedSpace E4 Q4 where
  atlas := (fun e => e.transHomeomorph hH) '' atlas (ModelProd E2 E2) (S2 × S2)
  chartAt x := (chartAt (ModelProd E2 E2) (ofQ4 x)).transHomeomorph hH
  mem_chart_source x := mem_chart_source (ModelProd E2 E2) (ofQ4 x)
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ (ofQ4 x), rfl⟩

theorem chartAt_Q4 (x : Q4) :
    chartAt E4 x = (chartAt (ModelProd E2 E2) (ofQ4 x)).transHomeomorph hH := rfl

theorem hH_apply (z : ModelProd E2 E2) : hH z = hE z := rfl

theorem hH_symm_apply (z : E4) : hH.symm z = hE.symm z := rfl

instance : IsManifold 𝓘(ℝ, E4) ∞ Q4 := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have hab := (contDiffGroupoid ∞ (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))).compatible ha hb
  have h1 := (mem_groupoid_of_pregroupoid.1 hab).1
  simp only [contDiffPregroupoid, ← modelWithCornersSelf_prod, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, inter_univ, preimage_id, Function.id_comp,
    Function.comp_id] at h1
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.id_comp, Function.comp_id]
  have h2 : ContDiffOn ℝ ∞ (fun x : E4 => hE ((a.symm ≫ₕ b) (hE.symm x)))
      (hE.symm ⁻¹' (a.symm ≫ₕ b).source) :=
    hE.contDiff.comp_contDiffOn (h1.comp hE.symm.contDiff.contDiffOn fun _ h => h)
  refine h2.mono fun x hx => ?_
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage] at hx ⊢
  exact hx

/-- The model of the product manifold `S² × S²` in Mathlib. -/
abbrev IP : ModelWithCorners ℝ (E2 × E2) (ModelProd E2 E2) := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2)

theorem extChartAt_Q4 (x y : Q4) :
    extChartAt 𝓘(ℝ, E4) x y = hE (extChartAt IP (ofQ4 x) (ofQ4 y)) := rfl

theorem extChartAt_Q4_symm (x : Q4) (z : E4) :
    (extChartAt 𝓘(ℝ, E4) x).symm z = toQ4 ((extChartAt IP (ofQ4 x)).symm (hE.symm z)) := rfl

theorem chartAt_Q4_source (x : Q4) :
    (chartAt E4 x).source = (chartAt (ModelProd E2 E2) (ofQ4 x)).source := rfl

theorem range_IP : range IP = univ := ModelWithCorners.range_eq_univ IP

theorem extChartAt_Q4_target (x : Q4) {z : E4} (hz : z ∈ (extChartAt 𝓘(ℝ, E4) x).target) :
    hE.symm z ∈ (extChartAt IP (ofQ4 x)).target := by
  rw [extChartAt_target] at hz ⊢
  exact ⟨hz.1, by rw [range_IP]; trivial⟩

/-- **`S² × S² → Q4` is smooth.** -/
theorem contMDiff_toQ4 : ContMDiff IP 𝓘(ℝ, E4) ∞ toQ4 := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_id.continuousAt, ?_⟩
  refine hE.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := IP) x] with z hz
    exact congrArg hE ((extChartAt IP x).right_inv hz)
  · exact congrArg hE ((extChartAt IP x).right_inv (mem_extChartAt_target (I := IP) x))

/-- **`Q4 → S² × S²` is smooth.** -/
theorem contMDiff_ofQ4 : ContMDiff 𝓘(ℝ, E4) IP ∞ ofQ4 := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_id.continuousAt, ?_⟩
  refine hE.symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(ℝ, E4)) x] with z hz
    change extChartAt IP (ofQ4 x) ((extChartAt IP (ofQ4 x)).symm (hE.symm z)) = hE.symm z
    exact (extChartAt IP (ofQ4 x)).right_inv (extChartAt_Q4_target x hz)
  · change extChartAt IP (ofQ4 x) ((extChartAt IP (ofQ4 x)).symm
      (hE.symm (extChartAt 𝓘(ℝ, E4) x x))) = hE.symm (extChartAt 𝓘(ℝ, E4) x x)
    exact (extChartAt IP (ofQ4 x)).right_inv
      (extChartAt_Q4_target x (mem_extChartAt_target (I := 𝓘(ℝ, E4)) x))

theorem mfderiv_toQ4 (x : S2 × S2) :
    mfderiv IP 𝓘(ℝ, E4) toQ4 x = (hE : E2 × E2 →L[ℝ] E4) := by
  rw [((contMDiff_toQ4 x).mdifferentiableAt (by simp)).mfderiv, range_IP, fderivWithin_univ]
  have h : writtenInExtChartAt IP 𝓘(ℝ, E4) x toQ4 =ᶠ[𝓝 (extChartAt IP x x)] hE := by
    filter_upwards [extChartAt_target_mem_nhds (I := IP) x] with z hz
    exact congrArg hE ((extChartAt IP x).right_inv hz)
  rw [h.fderiv_eq, hE.fderiv]

theorem mfderiv_ofQ4 (x : Q4) :
    mfderiv 𝓘(ℝ, E4) IP ofQ4 x = (hE.symm : E4 →L[ℝ] E2 × E2) := by
  rw [((contMDiff_ofQ4 x).mdifferentiableAt (by simp)).mfderiv,
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have h : writtenInExtChartAt 𝓘(ℝ, E4) IP x ofQ4 =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E4) x x)] hE.symm := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E4)) x] with z hz
    change extChartAt IP (ofQ4 x) ((extChartAt IP (ofQ4 x)).symm (hE.symm z)) = hE.symm z
    exact (extChartAt IP (ofQ4 x)).right_inv (extChartAt_Q4_target x hz)
  rw [h.fderiv_eq, hE.symm.fderiv]

/-! ## The projections -/

/-- The first factor. -/
def p1 (x : Q4) : S2 := (ofQ4 x).1

/-- The second factor. -/
def p2 (x : Q4) : S2 := (ofQ4 x).2

theorem contMDiff_p1 : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E2) ∞ p1 := contMDiff_fst.comp contMDiff_ofQ4

theorem contMDiff_p2 : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E2) ∞ p2 := contMDiff_snd.comp contMDiff_ofQ4

theorem mfderiv_p1 (x : Q4) :
    mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E2) p1 x = (ContinuousLinearMap.fst ℝ E2 E2).comp
      (hE.symm : E4 →L[ℝ] E2 × E2) := by
  change mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E2) (Prod.fst ∘ ofQ4) x = _
  rw [mfderiv_comp x mdifferentiableAt_fst ((contMDiff_ofQ4 x).mdifferentiableAt (by simp)),
    mfderiv_fst, mfderiv_ofQ4]
  rfl

theorem mfderiv_p2 (x : Q4) :
    mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E2) p2 x = (ContinuousLinearMap.snd ℝ E2 E2).comp
      (hE.symm : E4 →L[ℝ] E2 × E2) := by
  change mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E2) (Prod.snd ∘ ofQ4) x = _
  rw [mfderiv_comp x mdifferentiableAt_snd ((contMDiff_ofQ4 x).mdifferentiableAt (by simp)),
    mfderiv_snd, mfderiv_ofQ4]
  rfl

/-! ## The local addition -/

/-- The radial local addition in each factor: `ex((p, q), v) = (ex_p v₁, ex_q v₂)`. -/
def q4Ex (p : TangentBundle 𝓘(ℝ, E4) Q4) : Q4 :=
  toQ4 (ncM_ex ⟨p1 p.proj, (hE.symm p.2).1⟩, ncM_ex ⟨p2 p.proj, (hE.symm p.2).2⟩)

theorem q4Ex_eq : q4Ex = toQ4 ∘ Prod.map ncM_ex ncM_ex ∘
    fun p => (_root_.tangentMap 𝓘(ℝ, E4) 𝓘(ℝ, E2) p1 p,
      _root_.tangentMap 𝓘(ℝ, E4) 𝓘(ℝ, E2) p2 p) := by
  funext p
  simp only [Function.comp, _root_.tangentMap, mfderiv_p1, mfderiv_p2]
  rfl

theorem contMDiff_q4Ex : ContMDiff 𝓘(ℝ, E4).tangent 𝓘(ℝ, E4) ∞ q4Ex := by
  rw [q4Ex_eq]
  refine contMDiff_toQ4.comp ((contMDiff_ncM_ex.prodMap contMDiff_ncM_ex).comp ?_)
  exact (contMDiff_p1.contMDiff_tangentMap (by simp)).prodMk
    (contMDiff_p2.contMDiff_tangentMap (by simp))

theorem q4Ex_zero (q : Q4) : q4Ex ⟨q, 0⟩ = q := by
  change toQ4 (ncM_ex ⟨p1 q, (hE.symm (0 : E4)).1⟩, ncM_ex ⟨p2 q, (hE.symm (0 : E4)).2⟩) = q
  rw [map_zero, Prod.fst_zero, Prod.snd_zero]
  exact congrArg toQ4 (Prod.ext (ncM_ex_zero (p1 q)) (ncM_ex_zero (p2 q)))

theorem mdifferentiableAt_ncM_ex (q : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => ncM_ex ⟨q, v⟩) 0 := by
  by_contra h
  have h1 := ncM_deriv_zero q
  rw [mfderiv_zero_of_not_mdifferentiableAt h] at h1
  obtain ⟨v, hv⟩ := exists_ne (0 : E2)
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T v) h1
  simp only [ContinuousLinearMap.id_apply] at h2
  exact hv h2.symm

/-- The first component of `E4`. -/
def l1 : E4 →L[ℝ] E2 := (ContinuousLinearMap.fst ℝ E2 E2).comp (hE.symm : E4 →L[ℝ] E2 × E2)

/-- The second component of `E4`. -/
def l2 : E4 →L[ℝ] E2 := (ContinuousLinearMap.snd ℝ E2 E2).comp (hE.symm : E4 →L[ℝ] E2 × E2)

theorem mdiff_clm (l : E4 →L[ℝ] E2) : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E2) l 0 :=
  l.mdifferentiableAt

theorem mfderiv_clm (l : E4 →L[ℝ] E2) : mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E2) l 0 = l :=
  l.mfderiv_eq

theorem q4Ex_deriv_zero (q : Q4) :
    mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (fun v : E4 => q4Ex ⟨q, v⟩) 0 = ContinuousLinearMap.id ℝ E4 := by
  have hl : ∀ l : E4 →L[ℝ] E2, MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E2) l 0 ∧
      mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E2) l 0 = l := fun l => ⟨mdiff_clm l, mfderiv_clm l⟩
  have hg : ∀ (r : S2) (l : E4 →L[ℝ] E2),
      MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E2) (fun v : E4 => ncM_ex ⟨r, l v⟩) 0 ∧
      mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E2) (fun v : E4 => ncM_ex ⟨r, l v⟩) 0 = l := by
    intro r l
    have h0 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => ncM_ex ⟨r, v⟩) (l 0) := by
      rw [map_zero]; exact mdifferentiableAt_ncM_ex r
    refine ⟨h0.comp (I' := 𝓘(ℝ, E2)) 0 (hl l).1, ?_⟩
    change mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E2) ((fun v : E2 => ncM_ex ⟨r, v⟩) ∘ l) 0 = l
    rw [mfderiv_comp 0 h0 (hl l).1, (hl l).2, map_zero, ncM_deriv_zero]
    rfl
  have hpair : MDifferentiableAt 𝓘(ℝ, E4) IP
      (fun v : E4 => (ncM_ex ⟨p1 q, l1 v⟩, ncM_ex ⟨p2 q, l2 v⟩)) 0 :=
    (hg _ l1).1.prodMk (hg _ l2).1
  change mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4)
    (toQ4 ∘ fun v : E4 => (ncM_ex ⟨p1 q, l1 v⟩, ncM_ex ⟨p2 q, l2 v⟩)) 0 = _
  rw [mfderiv_comp 0 ((contMDiff_toQ4 _).mdifferentiableAt (by simp)) hpair, mfderiv_toQ4,
    mfderiv_prodMk (hg _ l1).1 (hg _ l2).1, (hg _ l1).2, (hg _ l2).2]
  ext1 v
  change hE ((hE.symm v).1, (hE.symm v).2) = v
  exact hE.apply_symm_apply v

theorem isEmbedding_ncM_ex (r : S2) : Topology.IsEmbedding (fun v : E2 => ncM_ex ⟨r, v⟩) := by
  have hk : Topology.IsEmbedding (fun v : E2 => (⟨v, trivial⟩ : {v : TangentSpace 𝓘(ℝ, E2) r //
      (⟨r, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ (univ : Set (TangentBundle 𝓘(ℝ, E2) S2))})) :=
    Topology.IsEmbedding.id.codRestrict
      {v : E2 | (⟨r, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ (univ : Set (TangentBundle 𝓘(ℝ, E2) S2))}
      fun _ => trivial
  exact (ncM_embedding r).comp hk

theorem q4Ex_embedding (q : Q4) : Topology.IsEmbedding
    (fun v : {v : TangentSpace 𝓘(ℝ, E4) q //
      (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E4) Q4) ∈ (univ : Set (TangentBundle 𝓘(ℝ, E4) Q4))} =>
        q4Ex ⟨q, v.1⟩) := by
  have h1 : Topology.IsEmbedding
      (Prod.map (fun v : E2 => ncM_ex ⟨p1 q, v⟩) (fun v : E2 => ncM_ex ⟨p2 q, v⟩)) :=
    (isEmbedding_ncM_ex _).prodMap (isEmbedding_ncM_ex _)
  have h2 : Topology.IsEmbedding toQ4 := Topology.IsEmbedding.id
  have h3 : Topology.IsEmbedding (hE.symm : E4 → E2 × E2) := hE.symm.toHomeomorph.isEmbedding
  exact ((h2.comp h1).comp h3).comp Topology.IsEmbedding.subtypeVal

/-- **The local addition of `S² × S²`**, the radial one in each factor, on all of `T(S² × S²)`. -/
def q4LocalAddition : LocalAddition E4 Q4 where
  O := univ
  isOpen := isOpen_univ
  zero_mem _ := trivial
  convex _ := fun _ _ _ _ _ _ _ _ _ => trivial
  ex := q4Ex
  smooth := contMDiff_q4Ex.contMDiffOn
  ex_zero := q4Ex_zero
  deriv_zero := q4Ex_deriv_zero
  embedding := q4Ex_embedding

/-! ## The almost complex structure -/

theorem chartAt_Q4_source_mem {x z : Q4} (h : z ∈ (chartAt E4 x).source) :
    p1 z ∈ (chartAt E2 (p1 x)).source ∧ p2 z ∈ (chartAt E2 (p2 x)).source := h

/-- **The tangent coordinate changes of `Q4`** are those of the factors, side by side. -/
theorem tcc_Q4 {x y z : Q4} (hx : z ∈ (chartAt E4 x).source) (hy : z ∈ (chartAt E4 y).source) :
    tangentCoordChange 𝓘(ℝ, E4) x y z =
      (hE : E2 × E2 →L[ℝ] E4).comp (((tangentCoordChange 𝓘(ℝ, E2) (p1 x) (p1 y) (p1 z)).prodMap
        (tangentCoordChange 𝓘(ℝ, E2) (p2 x) (p2 y) (p2 z))).comp
          (hE.symm : E4 →L[ℝ] E2 × E2)) := by
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have hd : ∀ (a b c : S2), c ∈ (chartAt E2 a).source → c ∈ (chartAt E2 b).source →
      HasFDerivAt (extChartAt 𝓘(ℝ, E2) b ∘ (extChartAt 𝓘(ℝ, E2) a).symm)
        (tangentCoordChange 𝓘(ℝ, E2) a b c) (extChartAt 𝓘(ℝ, E2) a c) := by
    intro a b c ha hb
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E2))
      (show c ∈ (extChartAt 𝓘(ℝ, E2) a).source ∩ (extChartAt 𝓘(ℝ, E2) b).source by
        rw [extChartAt_source, extChartAt_source]; exact ⟨ha, hb⟩)
    rw [ModelWithCorners.range_eq_univ] at h
    exact hasFDerivWithinAt_univ.1 h
  have h1 := hd _ _ _ (chartAt_Q4_source_mem hx).1 (chartAt_Q4_source_mem hy).1
  have h2 := hd _ _ _ (chartAt_Q4_source_mem hx).2 (chartAt_Q4_source_mem hy).2
  have hpt : hE.symm (extChartAt 𝓘(ℝ, E4) x z) =
      (extChartAt 𝓘(ℝ, E2) (p1 x) (p1 z), extChartAt 𝓘(ℝ, E2) (p2 x) (p2 z)) := by
    rw [extChartAt_Q4, ContinuousLinearEquiv.symm_apply_apply, extChartAt_prod]
    rfl
  have he : extChartAt 𝓘(ℝ, E4) y ∘ (extChartAt 𝓘(ℝ, E4) x).symm =
      (hE ∘ Prod.map (extChartAt 𝓘(ℝ, E2) (p1 y) ∘ (extChartAt 𝓘(ℝ, E2) (p1 x)).symm)
        (extChartAt 𝓘(ℝ, E2) (p2 y) ∘ (extChartAt 𝓘(ℝ, E2) (p2 x)).symm)) ∘ hE.symm := by
    funext w
    rw [Function.comp_apply, extChartAt_Q4_symm, extChartAt_Q4]
    change hE _ = hE _
    rw [extChartAt_prod, extChartAt_prod]
    rfl
  have hp : HasFDerivAt (Prod.map (extChartAt 𝓘(ℝ, E2) (p1 y) ∘ (extChartAt 𝓘(ℝ, E2) (p1 x)).symm)
      (extChartAt 𝓘(ℝ, E2) (p2 y) ∘ (extChartAt 𝓘(ℝ, E2) (p2 x)).symm))
      ((tangentCoordChange 𝓘(ℝ, E2) (p1 x) (p1 y) (p1 z)).prodMap
        (tangentCoordChange 𝓘(ℝ, E2) (p2 x) (p2 y) (p2 z)))
      (hE.symm (extChartAt 𝓘(ℝ, E4) x z)) := by
    rw [hpt]
    exact HasFDerivAt.prodMap _ h1 h2
  rw [he]
  exact ((hE.hasFDerivAt.comp _ hp).comp _ hE.symm.hasFDerivAt).fderiv

/-- The structure `j ⊕ j` on `S² × S²`. -/
def q4JMap (x : Q4) : E4 →L[ℝ] E4 :=
  (hE : E2 × E2 →L[ℝ] E4).comp (((jStdMap (p1 x)).prodMap (jStdMap (p2 x))).comp
    (hE.symm : E4 →L[ℝ] E2 × E2))

theorem q4JMap_apply (x : Q4) (v : E4) :
    q4JMap x v = hE (jStdMap (p1 x) (hE.symm v).1, jStdMap (p2 x) (hE.symm v).2) := rfl

theorem q4JMap_sq (x : Q4) : (q4JMap x).comp (q4JMap x) = -ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T (hE.symm v).1) (jStdMap_sq (p1 x))
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T (hE.symm v).2) (jStdMap_sq (p2 x))
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [ContinuousLinearMap.comp_apply, q4JMap_apply, q4JMap_apply,
    ContinuousLinearEquiv.symm_apply_apply, h1, h2]
  change hE (-(hE.symm v).1, -(hE.symm v).2) = -v
  rw [← Prod.neg_mk, Prod.mk.eta, map_neg, hE.apply_symm_apply]

theorem q4JMap_smooth (x₀ : Q4) : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞
    (inTangentCoordinates 𝓘(ℝ, E4) 𝓘(ℝ, E4) id id q4JMap x₀) x₀ := by
  set A1 := inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id jStdMap (p1 x₀)
  set A2 := inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id jStdMap (p2 x₀)
  have hA1 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (fun x => A1 (p1 x)) x₀ :=
    (jStdMap_smooth (p1 x₀)).comp x₀ (contMDiff_p1 x₀)
  have hA2 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (fun x => A2 (p2 x)) x₀ :=
    (jStdMap_smooth (p2 x₀)).comp x₀ (contMDiff_p2 x₀)
  have hR : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞
      (fun x => (hE : E2 × E2 →L[ℝ] E4).comp (((A1 (p1 x)).prodMap (A2 (p2 x))).comp
        (hE.symm : E4 →L[ℝ] E2 × E2))) x₀ :=
    contMDiffAt_const.clm_comp ((hA1.clm_prodMap hA2).clm_comp contMDiffAt_const)
  refine hR.congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds E4 x₀] with x hx
  have hx' := chartAt_Q4_source_mem hx
  have e0 : inTangentCoordinates 𝓘(ℝ, E4) 𝓘(ℝ, E4) id id q4JMap x₀ x =
      (tangentCoordChange 𝓘(ℝ, E4) x x₀ x).comp ((q4JMap x).comp
        (tangentCoordChange 𝓘(ℝ, E4) x₀ x x)) := inTangentCoordinates_eq id id q4JMap hx hx
  have e1 : A1 (p1 x) = (tangentCoordChange 𝓘(ℝ, E2) (p1 x) (p1 x₀) (p1 x)).comp
      ((jStdMap (p1 x)).comp (tangentCoordChange 𝓘(ℝ, E2) (p1 x₀) (p1 x) (p1 x))) :=
    inTangentCoordinates_eq id id jStdMap hx'.1 hx'.1
  have e2 : A2 (p2 x) = (tangentCoordChange 𝓘(ℝ, E2) (p2 x) (p2 x₀) (p2 x)).comp
      ((jStdMap (p2 x)).comp (tangentCoordChange 𝓘(ℝ, E2) (p2 x₀) (p2 x) (p2 x))) :=
    inTangentCoordinates_eq id id jStdMap hx'.2 hx'.2
  rw [e0, e1, e2, tcc_Q4 (mem_chart_source E4 x) hx, tcc_Q4 hx (mem_chart_source E4 x)]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, q4JMap_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_prodMap']
  rfl

/-- **The almost complex structure `j ⊕ j` of `S² × S²`.** -/
def q4J : AlmostComplexStructure E4 Q4 := ⟨q4JMap, q4JMap_sq, q4JMap_smooth⟩

/-! ## The centre `u(y) = (y, c)` -/

/-- **The centre** `u(y) = (y, c)`. -/
def u4 (c : S2) (y : sphere3.S) : Q4 := toQ4 (ncMU y, c)

theorem contMDiff_u4 (c : S2) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E4) ∞ (u4 c) :=
  contMDiff_toQ4.comp (contMDiff_ncMU.prodMk contMDiff_const)

theorem mfderiv_u4 (c : S2) (y : sphere3.S) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) (u4 c) y = (hE : E2 × E2 →L[ℝ] E4).comp
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ncMU y).prod 0) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ncMU y :=
    (contMDiff_ncMU y).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun _ : sphere3.S => c) y :=
    mdifferentiableAt_const
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) (toQ4 ∘ fun y => (ncMU y, c)) y = _
  rw [mfderiv_comp y ((contMDiff_toQ4 _).mdifferentiableAt (by simp)) (h1.prodMk h2),
    mfderiv_toQ4, mfderiv_prodMk h1 h2, mfderiv_const]
  rfl

/-- **`u = (id, c)` is holomorphic** for `j ⊕ j`. -/
theorem dbar_u4 (c : S2) : sphere3.dbar q4J (u4 c) = 0 := by
  funext y
  have h0 := congrFun dbar_ncMU y
  have hT : sphere3.Tu (u4 c) y =
      (hE : E2 × E2 →L[ℝ] E4).comp ((sphere3.Tu ncMU y).prod 0) := mfderiv_u4 c y
  unfold NodalSurface.dbar at h0 ⊢
  rw [hT]
  refine ContinuousLinearMap.ext fun w => ?_
  have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T w) h0
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, Pi.zero_apply,
    zero_apply] at h1 ⊢
  simp only [q4J, q4JMap_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, zero_apply, map_zero]
  rw [← map_add, ← map_smul, Prod.mk_add_mk, Prod.smul_mk, add_zero, smul_zero]
  change hE ((1 / 2 : ℝ) • (sphere3.Tu ncMU y w + jStdMap (ncMU y)
    (sphere3.Tu ncMU y (sphere3.j.J y w))), 0) = 0
  rw [show jStdMap (ncMU y) = jStd.J (ncMU y) from rfl, h1, Prod.mk_zero_zero, map_zero]

/-- The chart domains of `Q4` are products. -/
theorem p1_mem_of_chart {x z : Q4} (h : z ∈ (chartAt E4 x).source) :
    p1 z ∈ (chartAt E2 (p1 x)).source := (chartAt_Q4_source_mem h).1

/-- **No chart domain of `Q4` contains the image of `u = (id, c)`.** -/
theorem u4_range_not_chart (c : S2) (x : Q4) : ¬ range (u4 c) ⊆ (chartAt E4 x).source := by
  intro h
  exact ncM_neg_not_mem_chart (p1 x) (p1_mem_of_chart (h ⟨-(p1 x), rfl⟩))

/-- **The case `Q = S² × S²`**: for the structure `j ⊕ j`, the radial local addition in each
factor and the centre `u(y) = (y, c)`, whose image lies in no chart of `S² × S²`, there are an
atlas with discs in the charts and glue data such that, for every weight sequence, on a ball of
positive radius the map represents `f_u`, is sc-smooth, satisfies Proposition 4.25 and bullet
(2) of Proposition 4.23, and vanishes at `0`. -/
theorem q_section_memoir_Q4 (c : S2) :
    (∀ x : Q4, ¬ range (u4 c) ⊆ (chartAt E4 x).source) ∧
    ∃ (A : SectionAtlas (E := E4) sphere3 (u4 c)) (hA : DiscsInCharts A) (_ : GlueData A),
      ∃ r > 0, ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        ∃ F : (qSecSc (contMDiff_u4 c) hA δ h0 hmono) 0 →
            (qFibSc q4J (contMDiff_u4 c) hA δ h0 hmono) 0,
          F 0 = 0 ∧
          (∀ x ∈ ball (0 : (qSecSc (contMDiff_u4 c) hA δ h0 hmono) 0) r,
            ∃ η : Section E4 sphere3, IsContSection (u4 c) η ∧ IsRep η x.1 ∧
              IsFormRep (qFu q4J q4LocalAddition (u4 c) η) (F x).1) ∧
          IsScSmooth (ball 0 r) F ∧ Prop_4_25 (ball 0 r) F ⊥ ⊤ ∧
          ∀ m : ℕ, ∃ r' > 0, ∀ a : (qSecSc (contMDiff_u4 c) hA δ h0 hmono) m,
            (qSecSc (contMDiff_u4 c) hA δ h0 hmono).toBase m a ∈
              (⊥ : Submodule ℝ ((qSecSc (contMDiff_u4 c) hA δ h0 hmono) 0)) →
            ‖(qSecSc (contMDiff_u4 c) hA δ h0 hmono).toBase m a‖ < r' →
            ContDiffOn ℝ 1 (fun η : (qSecSc (contMDiff_u4 c) hA δ h0 hmono).levelSub ⊤ m =>
              levelMap F m (a + η))
              {η | a + (η : (qSecSc (contMDiff_u4 c) hA δ h0 hmono) m) ∈
                (qSecSc (contMDiff_u4 c) hA δ h0 hmono).lvlSet (ball 0 r) m} :=
  ⟨u4_range_not_chart c,
    q_section_memoir_zero (contMDiff_u4 c) q4J q4LocalAddition (dbar_u4 c)⟩

end S2Q
end GWMemoir
