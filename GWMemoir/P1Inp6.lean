import GWMemoir.P1Mob2
import GWMemoir.P1OrSm4Gen

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the chart `χ̂³` of the smooth summand

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
the polyfold of a family `D : P1GData2` with `P1GBNodal` and `P1GBTrans` (`GWMemoir.P1Inp2`);
read through the 2021 book, §9.5 (the graph charts of a sheet, pp. 435–439).

The family of solutions `obj y = (sm, (χ̂⁻¹ ∘ y, 0))` is read in the chart `χ̂³` of `Conf₃(S²)`
(the restriction of `χ̂ × χ̂ × χ̂` to `Conf₃`, a chart of the maximal atlas), times the chart of
the ball of `H₀`.  In this product chart `obj y` reads `(y₀, y₁, y₂, 0)`.

## Main results

* `p1inr_subtypeRestr_mem` (generic): a chart of the maximal atlas of `M` restricted to an open
  subset `s` is a chart of the maximal atlas of `s`;
* `p1inrConfE`, `p1inrConfE_mem`: the chart `χ̂³` of `Conf₃(S²)`;
* `p1inrSmChart`, `p1inrSmChart_isChart`: the product chart `χ̂³ × B_r` of `O_sm`;
* `p1inrOrC`, `p1inrMChart`: the chart `χ̂³ × B_r` of the strong bundle of the model on the
  smooth summand; **`p1inrMChart_linKer`**: at every point over `(sm, (p, 0))` the kernel of the
  linearization is `ker S` (`p1KerS`);
* `p1inr_chartVec_tangent` (generic): at every chart point of a kernel sheet with
  finite-dimensional `ker`, the chart vectors of the tangent space are the kernel;
* `p1inrMChart_obj`: `obj p` reads `((p₀, p₁, p₂), 0)`; `p1inrL`, `p1inrP`: the parametrization
  `u ↦ (p1Coord⁻¹ u, 0)` of `ker S` and its left inverse;
* **`p1inrGraphChart`**: the graph chart of `Z ∩ U` for `U ⊆ W(y₀, r)`, with coordinates
  `p1Coord p` at `obj p` (`p1inrGraphChart_coord`);
* **`p1inr_frame`**: `T(ev)` sends the frame vector `j` at `obj p` to `(Dχ̂³)⁻¹ Bⱼ`;
* **`p1inr_smChartAt`**, **`p1inr_smChart`**: `P1InpSmChart` holds; **`p1inr_smLoc`**:
  `P1InpSmLoc` holds;
* **`memoir_theorem_1_12_p1_inr`**: `memoir_theorem_1_12_p1_mob` without the hypothesis
  `P1InpSmLoc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Charts of the maximal atlas restricted to an open subset -/

section Restr

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : StructureGroupoid H} [HasGroupoid M G] [ClosedUnderRestriction G]

/-- **A chart of the maximal atlas restricted to an open subset `s`** is a chart of the maximal
atlas of `s` (`StructureGroupoid.subtypeRestr_mem_maximalAtlas` for the maximal atlas). -/
theorem p1inr_subtypeRestr_mem {e : OpenPartialHomeomorph M H} (he : e ∈ G.maximalAtlas M)
    {s : Opens M} (hs : Nonempty s) : e.subtypeRestr hs ∈ G.maximalAtlas s := by
  intro e' he'
  obtain ⟨x, hx⟩ := Opens.chart_eq hs he'
  rw [hx]
  have hc := he _ (chart_mem_atlas H (x : M))
  exact ⟨G.mem_of_eqOnSource (closedUnderRestriction' hc.1 (e.isOpen_inter_preimage_symm s.2))
      (e.subtypeRestr_symm_trans_subtypeRestr hs _),
    G.mem_of_eqOnSource (closedUnderRestriction' hc.2
      ((chartAt H (x : M)).isOpen_inter_preimage_symm s.2))
      ((chartAt H (x : M)).subtypeRestr_symm_trans_subtypeRestr hs e)⟩

end Restr

/-! ## 2. The chart `χ̂³` of `Conf₃(S²)` -/

section Conf

/-- `χ̂ × χ̂ × χ̂` on `S² × S² × S²`. -/
def p1inrChi3 : OpenPartialHomeomorph (S2 × S2 × S2) (ModelProd E2 (ModelProd E2 E2)) :=
  t4fChi.prod (t4fChi.prod t4fChi)

theorem p1inrChi3_mem : p1inrChi3 ∈ IsManifold.maximalAtlas p1I3 ∞ (S2 × S2 × S2) :=
  IsManifold.mem_maximalAtlas_prod t4fChi_mem (IsManifold.mem_maximalAtlas_prod t4fChi_mem
    t4fChi_mem)

/-- **The chart `χ̂³` of `Conf₃(S²)`**: `χ̂ × χ̂ × χ̂` restricted to `Conf₃`. -/
def p1inrConfE : OpenPartialHomeomorph p1Conf3 (ModelProd E2 (ModelProd E2 E2)) :=
  p1inrChi3.subtypeRestr ⟨p1Std⟩

theorem p1inrConfE_mem : p1inrConfE ∈ IsManifold.maximalAtlas p1I3 ∞ p1Conf3 :=
  p1inr_subtypeRestr_mem p1inrChi3_mem _

lemma p1inrConfE_apply (p : p1Conf3) :
    p1inrConfE p = (t4fChi (p1Pt p 0), t4fChi (p1Pt p 1), t4fChi (p1Pt p 2)) := rfl

lemma mem_p1inrConfE_source {p : p1Conf3} :
    p ∈ p1inrConfE.source ↔ ∀ i, p1Pt p i ∈ t4fChi.source := by
  rw [p1inrConfE, OpenPartialHomeomorph.subtypeRestr_source]
  change (p.1.1 ∈ t4fChi.source ∧ p.1.2.1 ∈ t4fChi.source ∧ p.1.2.2 ∈ t4fChi.source) ↔ _
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    exacts [h0, h1, h2]
  · intro h
    exact ⟨h 0, h 1, h 2⟩

/-- **The chart `χ̂³` as an M-polyfold chart of `Conf₃(S²)`.** -/
abbrev p1inrConfChart : MChart p1Conf3 :=
  manifoldChart p1I3 (Homeomorph.refl p1Conf3) p1inrConfE

/-- `(y₀, y₁, y₂) ↦ ![y₀, y₁, y₂]` inverted: `(ℝ²)³ → ℝ² × ℝ² × ℝ²`. -/
def p1inrTriInv : (Fin 3 → E2) →L[ℝ] (E2 × E2 × E2) :=
  (ContinuousLinearMap.proj 0).prod ((ContinuousLinearMap.proj 1).prod (ContinuousLinearMap.proj 2))

@[simp] lemma p1inrTriInv_apply (y : Fin 3 → E2) : p1inrTriInv y = (y 0, y 1, y 2) := rfl

lemma p1Tri_p1inrTriInv (y : Fin 3 → E2) : p1Tri (p1inrTriInv y) = y := by
  funext i
  fin_cases i <;> rfl

lemma p1inrTriInv_p1Tri (v : E2 × E2 × E2) : p1inrTriInv (p1Tri v) = v := rfl

/-- **`χ̂³` reads `χ̂⁻¹ ∘ y` as `y`**, for `y` a triple of distinct points. -/
theorem p1inrConfChart_conf {y : Fin 3 → E2} (hy : Injective y) :
    p1inrConfChart (p1inpConf y) = p1inrTriInv y := by
  have h := p1inpConf_pt hy
  change p1inrConfE (p1inpConf y) = _
  rw [p1inrConfE_apply, h]
  have e : ∀ v, t4fChi (t4fChi.symm v) = v := fun v =>
    t4fChi.right_inv (by rw [t4fChi_target]; exact mem_univ _)
  simp only [e]
  rfl

lemma p1inpConf_mem_source {y : Fin 3 → E2} (hy : Injective y) :
    p1inpConf y ∈ p1inrConfChart.source := by
  change p1inpConf y ∈ p1inrConfE.source
  rw [mem_p1inrConfE_source, p1inpConf_pt hy]
  exact fun i => t4fChi_symm_mem_source _

end Conf

/-! ## 3. The product chart `χ̂³ × B_r` of `O_sm` -/

section SmChart

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)

/-- **The product chart `χ̂³ × B_r` of `O_sm`.** -/
abbrev p1inrSmChart : MChart (p1SmO hA δ h0 hmono r) :=
  p1inrConfChart.prod
    (saURetractChart (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, Metric.mem_ball_self hr⟩)

theorem p1inrSmChart_isChart :
    (p1SmPoly hA δ h0 hmono hr).IsChart (p1inrSmChart hA δ h0 hmono hr) := by
  have := p1SmO_paracompact hA δ h0 hmono hr
  exact (isChart_manifoldChart (Homeomorph.refl p1Conf3) p1inrConfE_mem).prod
    ((saUPolyR (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, Metric.mem_ball_self hr⟩).isChart_of_mem
      (mem_singleton _))

lemma p1inrSmChart_model_C : (p1inrSmChart hA δ h0 hmono hr).model.C = univ :=
  univ_prod_univ

lemma p1inrSmChart_isOpen_O : IsOpen (p1inrSmChart hA δ h0 hmono hr).model.O := by
  rw [MChart.prod_model_O]
  exact p1inrConfE.isOpen_extend_target.prod isOpen_ball

lemma p1inrSmChart_relOpen :
    IsRelOpenInQuadrant (p1inrSmChart hA δ h0 hmono hr).model.E
      (p1inrSmChart hA δ h0 hmono hr).model.C (p1inrSmChart hA δ h0 hmono hr).model.O := by
  rw [p1inrSmChart_model_C]
  exact relOpen_of_isOpen (p1inrSmChart_isOpen_O hA δ h0 hmono hr)

lemma p1inrSmChart_E : (p1inrSmChart hA δ h0 hmono hr).model.E = p1SmX hA δ h0 hmono := rfl

/-- **`(p, ξ)` reads `(χ̂ p₀, χ̂ p₁, χ̂ p₂, ξ)` in `χ̂³ × B_r`.** -/
lemma p1inrSmChart_apply (z : p1SmO hA δ h0 hmono r) :
    (p1inrSmChart hA δ h0 hmono hr z : (p1SmX hA δ h0 hmono) 0) =
      ((t4fChi (p1Pt z.1 0), t4fChi (p1Pt z.1 1), t4fChi (p1Pt z.1 2)), z.2.down.1) := rfl

lemma mem_p1inrSmChart_source {z : p1SmO hA δ h0 hmono r} :
    z ∈ (p1inrSmChart hA δ h0 hmono hr).source ↔ ∀ i, p1Pt z.1 i ∈ t4fChi.source := by
  change (z.1 ∈ p1inrConfE.source ∧ z.2 ∈ (univ : Set _)) ↔ _
  rw [mem_p1inrConfE_source]
  simp

end SmChart

/-! ## 4. The strong bundle chart over `χ̂³ × B_r` and the kernel at `(p, 0)` -/

section Bun

open MPolyfold StrongRetr StrongBundle

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

/-- **The strong bundle chart of `O_sm × F₀` over `χ̂³ × B_r`.** -/
abbrev p1inrOrC :=
  cpDChart (ΨS) (p1SmX hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)
    (p1inrSmChart hA δ h0 hmono hr) (p1inrSmChart_isChart hA δ h0 hmono hr)
    (p1inrSmChart_relOpen hA δ h0 hmono hr)
    (cpSec (ΨS) (p1SmX hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) (fun _ => 0)
      (p1Mz hA δ h0 hmono hr p1Std))

theorem p1inrOrC_isChart :
    (p1OrBun hA δ h0 hmono hr hrR d).IsChart (p1inrOrC hA δ h0 hmono hr hrR d) :=
  cpDChart_isChart _ _ _

/-- In `χ̂³ × B_r`, `p1BunK` reads `p1SmF`. -/
lemma p1inr_bunK_chart (v : (p1SmX hA δ h0 hmono) 0)
    (hv : v ∈ (p1inrSmChart hA δ h0 hmono hr).model.O) :
    p1BunK hA G δ h0 hmono ((p1inrSmChart hA δ h0 hmono hr).symm v) =
      p1SmF hA G δ h0 hmono v := by
  have h2 : v.2 ∈ p1SmB hA δ h0 hmono r := hv.2
  have e2 : (saURetractChart (p1sm_isScRetract_ball hA δ h0 hmono r)
      ⟨0, mem_ball_self hr⟩).symm v.2 = ULift.up ⟨v.2, h2⟩ :=
    (saURetractChart (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, mem_ball_self hr⟩).symm_apply_apply
      (x := ULift.up ⟨v.2, h2⟩) (mem_univ _)
  change s2F jStd hA G δ h0 hmono ((saURetractChart (p1sm_isScRetract_ball hA δ h0 hmono r)
      ⟨0, mem_ball_self hr⟩).symm v.2).down.1.1 = _
  rw [e2]
  rfl

/-- In `p1inrOrC` the section reads `p1SmF` on the model. -/
theorem p1inrOrC_principal {v : (p1SmX hA δ h0 hmono) 0}
    (hv : v ∈ (p1inrSmChart hA δ h0 hmono hr).model.O) :
    (p1inrOrC hA δ h0 hmono hr hrR d).principal (p1OrSec hA G δ h0 hmono hr hrR d) v =
      p1SmF hA G δ h0 hmono v := by
  have h := p1_sec_sm hA G δ h0 hmono hr hrR d
  change (p1inrOrC hA δ h0 hmono hr hrR d).principal
    (fun z => (p1BunData_sm hA δ h0 hmono (ΨS)).lift z (p1G_sm hA G δ h0 hmono hr hrR d z)) v = _
  rw [h]
  exact p1inr_bunK_chart hA G δ h0 hmono hr v hv

lemma p1inrOrC_isScSmooth :
    IsScSmooth (p1inrOrC hA δ h0 hmono hr hrR d).U (p1SmF hA G δ h0 hmono) :=
  IsScSmooth.of_subset (p1inrOrC hA δ h0 hmono hr hrR d).relOpen.isScDomain (subset_univ _)
    (p1SmF_isScSmooth_univ hA G δ h0 hmono)

lemma p1inrOrC_mem_T {z : (p1inrOrC hA δ h0 hmono hr hrR d).φ.model.E 1}
    (hzU : z ∈ (p1inrOrC hA δ h0 hmono hr hrR d).φ.model.E.lvlSet
      (p1inrOrC hA δ h0 hmono hr hrR d).U 1) (v : (p1SmX hA δ h0 hmono) 0) :
    v ∈ rangeS (scDeriv (p1inrOrC hA δ h0 hmono hr hrR d).U
      (StrongRetr.r (p1inrOrC hA δ h0 hmono hr hrR d).R) z) := by
  have hdom := (p1inrOrC hA δ h0 hmono hr hrR d).relOpen.isScDomain
  have hDr : scDeriv (p1inrOrC hA δ h0 hmono hr hrR d).U
      (StrongRetr.r (p1inrOrC hA δ h0 hmono hr hrR d).R) z =
      ContinuousLinearMap.id ℝ ((p1SmX hA δ h0 hmono) 0) :=
    scDeriv_eq_of_hasFDerivAt (p1inrOrC hA δ h0 hmono hr hrR d).relOpen
      (isScSmooth_id hdom 1).isSc1 hzU (hasFDerivAt_id _)
  exact ⟨v, by rw [hDr]; rfl⟩

/-- **The linearization at a solution, read in `p1inrOrC`, is `S`.** -/
theorem p1inrOrC_linAt {z : (p1inrOrC hA δ h0 hmono hr hrR d).φ.model.E 1}
    (hzU : z ∈ (p1inrOrC hA δ h0 hmono hr hrR d).φ.model.E.lvlSet
      (p1inrOrC hA δ h0 hmono hr hrR d).U 1)
    (hs : z ∈ (p1SmX hA δ h0 hmono).smoothLvl 1) (hP : p1SmP hA δ h0 hmono 1 z = 0)
    (v : rangeS (scDeriv (p1inrOrC hA δ h0 hmono hr hrR d).U
      (StrongRetr.r (p1inrOrC hA δ h0 hmono hr hrR d).R) z)) :
    linAt (p1inrOrC hA δ h0 hmono hr hrR d).U (p1inrOrC hA δ h0 hmono hr hrR d).R
        ((p1inrOrC hA δ h0 hmono hr hrR d).principal (p1OrSec hA G δ h0 hmono hr hrR d)) z v =
      p1S hA G δ h0 hmono 0 v.1 := by
  have hgs := p1inrOrC_isScSmooth hA G δ h0 hmono hr hrR d
  have heq : EqOn (p1SmF hA G δ h0 hmono)
      ((p1inrOrC hA δ h0 hmono hr hrR d).principal (p1OrSec hA G δ h0 hmono hr hrR d) ∘
        StrongRetr.r (p1inrOrC hA δ h0 hmono hr hrR d).R)
      (p1inrOrC hA δ h0 hmono hr hrR d).U := fun u hu =>
    (p1inrOrC_principal hA G δ h0 hmono hr hrR d hu).symm
  have h1 : IsSc1 (p1inrOrC hA δ h0 hmono hr hrR d).U
      ((p1inrOrC hA δ h0 hmono hr hrR d).principal (p1OrSec hA G δ h0 hmono hr hrR d) ∘
        StrongRetr.r (p1inrOrC hA δ h0 hmono hr hrR d).R) :=
    (hgs 1).isSc1.congr heq
  have key : scDeriv (p1inrOrC hA δ h0 hmono hr hrR d).U
      ((p1inrOrC hA δ h0 hmono hr hrR d).principal (p1OrSec hA G δ h0 hmono hr hrR d) ∘
        StrongRetr.r (p1inrOrC hA δ h0 hmono hr hrR d).R) z =
      scDeriv (p1inrOrC hA δ h0 hmono hr hrR d).U (p1SmF hA G δ h0 hmono) z :=
    scDeriv_eq_of_eqOn_relOpen (p1inrOrC hA δ h0 hmono hr hrR d).relOpen h1 (hgs 1).isSc1
      subset_rfl subset_rfl (fun u hu => (heq hu).symm) hzU
  have hD := p1SmF_derivOpAt_eq hA G δ h0 hmono (p1inrSmChart_isOpen_O hA δ h0 hmono hr) hgs
    hzU hs hP
  rw [linAt_apply, key, ← derivOpAt_zero hgs hzU hs]
  exact DFunLike.congr_fun (congrArg (fun T : ScOperator (p1SmX hA δ h0 hmono)
    (s2FibSc jStd hA δ h0 hmono) => T 0) hD) v.1

/-- **`ker f'(p, 0) = ker S` in `p1inrOrC`.** -/
theorem p1inrOrC_linKer {z : (p1inrOrC hA δ h0 hmono hr hrR d).φ.model.E 1}
    (hzU : z ∈ (p1inrOrC hA δ h0 hmono hr hrR d).φ.model.E.lvlSet
      (p1inrOrC hA δ h0 hmono hr hrR d).U 1)
    (hs : z ∈ (p1SmX hA δ h0 hmono).smoothLvl 1) (hP : p1SmP hA δ h0 hmono 1 z = 0) :
    (p1inrOrC hA δ h0 hmono hr hrR d).linKer (p1OrSec hA G δ h0 hmono hr hrR d) z =
      p1KerS hA G δ h0 hmono := by
  ext w
  simp only [StrongBundleChart.linKer, Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, hv, rfl⟩
    change (p1S hA G δ h0 hmono 0) v.1 = 0
    rw [← p1inrOrC_linAt hA G δ h0 hmono hr hrR d hzU hs hP v]
    exact hv
  · intro hw
    refine ⟨⟨w, p1inrOrC_mem_T hA δ h0 hmono hr hrR d hzU w⟩, ?_, rfl⟩
    change linAt _ _ _ z _ = 0
    rw [p1inrOrC_linAt hA G δ h0 hmono hr hrR d hzU hs hP]
    exact hw

/-- **The level-`1` lifts of `(p, 0)` in `χ̂³ × B_r`** lie over the model, are smooth, and have
`P z = 0`. -/
lemma p1inr_mz_lift (p : p1Conf3)
    (hp : p1Mz hA δ h0 hmono hr p ∈ (p1inrSmChart hA δ h0 hmono hr).source)
    {z : (p1SmX hA δ h0 hmono) 1}
    (hz : (p1SmX hA δ h0 hmono).toBase 1 z =
      p1inrSmChart hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p)) :
    z ∈ (p1SmX hA δ h0 hmono).lvlSet (p1inrSmChart hA δ h0 hmono hr).model.O 1 ∧
      z ∈ (p1SmX hA δ h0 hmono).smoothLvl 1 ∧ p1SmP hA δ h0 hmono 1 z = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change (p1SmX hA δ h0 hmono).toBase 1 z ∈ (p1inrSmChart hA δ h0 hmono hr).model.O
    rw [hz]
    exact (p1inrSmChart hA δ h0 hmono hr).mapsTo_model _ hp
  · change (p1SmX hA δ h0 hmono).toBase 1 z ∈ (p1SmX hA δ h0 hmono).smooth
    rw [hz]
    exact (MPolyfold.mem_smoothSet_iff (p1inrSmChart_isChart hA δ h0 hmono hr) hp).1
      (p1Mz_mem_smoothSet hA δ h0 hmono hr p)
  · apply (s2SecSc hA δ h0 hmono).toBase_injective 1
    refine ((p1SmP hA δ h0 hmono).toBase_comm 1 z).trans ?_
    rw [hz, map_zero]
    rfl

end Bun

/-! ## 5. Tangent spaces of the sheets of a structure described by kernels (generic) -/

section Kernel

open MPolyfold Module

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.Obj}

/-- In a chart point whose chart lies in the domain `O` of the structure, the chart vectors of
`T_yMᵢ` are `ker f'(y)` (`tangent_eq`). -/
theorem p1inr_chartVec_tangent_restr (hf : A.B.IsScFredholmSection f)
    (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i)
    (p : ChartPoint A.B y) (hsub : p.c.φ.source ⊆ K.O) :
    chartVec p.c.isChart '' A.X.PObj.submanifoldTangent (K.M i) y =
      (p.c.linKer f p.z : Set (p.c.φ.model.E 0)) := by
  have h := (kerSet_eq_coe_map_ker hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hy)).symm.trans
    (K.tangent_eq i y hy p.c p.isChart hsub p.mem_source p.z p.toBase_z).symm
  rw [p1k_subOp_eq hf K hy p hsub, p.map_ker_linZero hf (p1k_isZeroAt K hy)] at h
  exact h.symm

/-- `dim ker f'(y) = dim Mᵢ` in every chart point at `y ∈ Mᵢ`. -/
theorem p1inr_finrank_linKer (hf : A.B.IsScFredholmSection f)
    (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i)
    (q : ChartPoint A.B y) : finrank ℝ (q.c.linKer f q.z) = K.dim i := by
  set p := q.restr K.isOpen_O (K.mem_O hy) with hp
  have h1 := p1inr_chartVec_tangent_restr hf K hy p (q.restr_source_subset K.isOpen_O (K.mem_O hy))
  obtain ⟨N', hN', -, hn⟩ := exists_submodule_chartVec_image p.c.isChart
    (K.isSubmanifoldOfDim i).1 ((K.isSubmanifoldOfDim i).2 y hy) p.mem_source
  have h2 : p.c.linKer f p.z = N' := SetLike.coe_injective (h1.symm.trans hN'.symm)
  rw [← p1o4_linKer_restr hf (p1k_isZeroAt K hy) q K.isOpen_O (K.mem_O hy)]
  change finrank ℝ (p.c.linKer f p.z) = _
  rw [h2, hn]

/-- **The chart vectors of `T_yMᵢ` are `ker f'(y)` in every chart point at `y`** (for a
finite-dimensional kernel): they lie in the kernel (`p1o4_chartVec_mem_linKer`) and have its
dimension. -/
theorem p1inr_chartVec_tangent (hf : A.B.IsScFredholmSection f)
    (K : KernelBranching A f (zeroMultisection A) x) {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i)
    (q : ChartPoint A.B y) [FiniteDimensional ℝ (q.c.linKer f q.z)] :
    chartVec q.c.isChart '' A.X.PObj.submanifoldTangent (K.M i) y =
      (q.c.linKer f q.z : Set (q.c.φ.model.E 0)) := by
  obtain ⟨N', hN', -, hn⟩ := exists_submodule_chartVec_image q.c.isChart
    (K.isSubmanifoldOfDim i).1 ((K.isSubmanifoldOfDim i).2 y hy) q.mem_source
  have hle : N' ≤ q.c.linKer f q.z := by
    intro v hv
    have hv' : v ∈ chartVec q.c.isChart '' A.X.PObj.submanifoldTangent (K.M i) y := by
      rw [← hN']; exact hv
    obtain ⟨α, hα, rfl⟩ := hv'
    exact p1o4_chartVec_mem_linKer hf K hy q hα
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (hn.trans (p1inr_finrank_linKer hf K hy q).symm)
  rw [← hN', heq]

end Kernel

/-! ## 6. The model chart at the points `(sm, (p, ξ))` -/

section Model

open MPolyfold StrongRetr StrongBundle

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT (C0) k' δ'
local notation "SA" => p1inpA hT
local notation "FF" => dbarFunctor (FB) (H39) (IV) (HD) (CV)
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)

/-- `F` is the family of its pieces on `X_Ψ = Σ_i O_i`. -/
theorem p1inr_F_eq :
    FF = StrongBundle.sigmaSection fun i => dbarPiece (FB) (H39) (IV) (HD) (CV) i :=
  eq_sigmaSection_pieces (p := fun i => ((CV).Ψ i).1.p) (FF)
    (isSection_modelSection (ofProposition_3_39 (FB) (H39)) (CV).Ψ ((IV).dbar (HD)))

/-- **The piece of `F` on `Ψ_sm`** is the section `(p, ξ) ↦ s2F ξ` of `O_sm × F₀`. -/
theorem p1inr_piece_sm :
    dbarPiece (FB) (H39) (IV) (HD) (CV) (ULift.up .sm) =
      p1OrSec D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d :=
  mb_dbarPiece_eq (p1gb_hcov D In h322) hT.choose (p1gb_hG D In h322) (p1gb_memS D In h322)
    hT.choose_spec.1 (p1gbLabel D) (p1gbAllG N) hT.choose_spec.2 (C0).hz0 (C0).hz1 k' δ'
    (ULift.up .sm)

/-- **The model chart `χ̂³ × B_r`** of the summand of `Ψ_sm`, pushed into `X_Ψ = Σ_i O_i`. -/
abbrev p1inrMChart : StrongBundleChart (SA).X.PObj (SA).P :=
  StrongBundleChart.sigmaPush (i := (ULift.up .sm : (CV).ι)) (p := fun i => ((CV).Ψ i).1.p)
    (p1inrOrC D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
    ((CV).Ψ (ULift.up .sm)).1.B.continuous

theorem p1inrMChart_isChart : (SA).B.IsChart (p1inrMChart D In h322 N hT) :=
  isChart_sigmaPush (B := fun i => ((CV).Ψ i).1.B)
    (p1inrOrC_isChart D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)

lemma p1inrMChart_apply (z : (p1g2Psi D .sm).O) :
    (p1inrMChart D In h322 N hT).φ ⟨ULift.up .sm, z⟩ =
      p1inrSmChart D.hAs D.δs D.h0s D.hmonos D.rSm_pos z :=
  MPolyfold.sigmaChart_apply _ _ _

lemma p1inrMChart_mem_source {z : (p1g2Psi D .sm).O}
    (hz : ∀ i, p1Pt z.1 i ∈ t4fChi.source) :
    (⟨ULift.up .sm, z⟩ : (SA).Obj) ∈ (p1inrMChart D In h322 N hT).φ.source :=
  ⟨z, (mem_p1inrSmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos).2 hz, rfl⟩

lemma p1inrMChart_isOpen_O : IsOpen (p1inrMChart D In h322 N hT).φ.model.O :=
  p1inrSmChart_isOpen_O D.hAs D.δs D.h0s D.hmonos D.rSm_pos

/-- **`ker f'(sm, (p, 0)) = ker S` in the model chart.** -/
theorem p1inrMChart_linKer (p : p1Conf3) (hp : ∀ i, p1Pt p i ∈ t4fChi.source)
    {z : (p1inrMChart D In h322 N hT).φ.model.E 1}
    (hz : (p1inrMChart D In h322 N hT).φ.model.E.toBase 1 z =
      (p1inrMChart D In h322 N hT).φ ⟨ULift.up .sm, p1inpSm D p⟩) :
    (p1inrMChart D In h322 N hT).linKer (FF) z =
      p1KerS D.hAs D.GS D.δs D.h0s D.hmonos := by
  have hsrc : p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p ∈
      (p1inrSmChart D.hAs D.δs D.h0s D.hmonos D.rSm_pos).source :=
    (mem_p1inrSmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos).2 hp
  obtain ⟨hzU, hs, hP⟩ := p1inr_mz_lift D.hAs D.δs D.h0s D.hmonos D.rSm_pos p hsrc
    (z := z) (hz.trans (p1inrMChart_apply D In h322 N hT _))
  have e : (p1inrMChart D In h322 N hT).linKer (FF) z =
      (p1inrOrC D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).linKer
        (p1OrSec D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d) z := by
    unfold StrongBundleChart.linKer
    rw [p1inr_F_eq D In h322 N hT k' δ']
    erw [principal_sigmaPush]
    rw [p1inr_piece_sm D In h322 N hT k' δ']
    rfl
  rw [e]
  exact p1inrOrC_linKer D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d hzU hs hP

end Model

/-! ## 7. The derivative of `χ̂⁻¹` in the charts of `S²` -/

section Deriv

/-- **`D(chartAt w ∘ χ̂⁻¹)(χ̂ w) = (Dχ̂)⁻¹`**, `dchiInv w`. -/
theorem p1inr_hasFDerivAt_chi {w : S2} (hw : w ∈ t4fChi.source) :
    HasFDerivAt (fun v : E2 => chartAt E2 w (t4fChi.symm v)) (P1DiscData.dchiInv w)
      (t4fChi w) := by
  have he' : chartAt E2 w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ S2 :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas E2 w)
  have hx : t4fChi.extend 𝓘(ℝ, E2) w ∈
      (𝓘(ℝ, E2).extendCoordChange t4fChi (chartAt E2 w)).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨w, ⟨hw, mem_chart_source E2 w⟩, rfl⟩
  have hc := 𝓘(ℝ, E2).contDiffWithinAt_extendCoordChange t4fChi_mem he' hx
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hc
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt
  have e1 : P1DiscData.dchiInv w = fderiv ℝ (𝓘(ℝ, E2).extendCoordChange t4fChi (chartAt E2 w))
      (t4fChi.extend 𝓘(ℝ, E2) w) := by
    change fderivWithin ℝ _ (range 𝓘(ℝ, E2)) _ = _
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [e1]
  exact hd

/-- The points of `χ̂³⁻¹(v)` are `χ̂⁻¹(vᵢ)`. -/
lemma p1inrConfE_symm_pt {v : E2 × E2 × E2} (hv : v ∈ p1inrConfE.target) (i : Fin 3) :
    p1Pt (p1inrConfE.symm v) i = t4fChi.symm (p1Tri v i) := by
  have hs := p1inrConfE.map_target hv
  set c := p1inrConfE.symm v with hc
  have he : p1inrConfE c = v := p1inrConfE.right_inv hv
  rw [p1inrConfE_apply] at he
  have hχ : t4fChi (p1Pt c i) = p1Tri v i := by
    rw [← he]
    fin_cases i <;> rfl
  rw [← hχ, t4fChi.left_inv (mem_p1inrConfE_source.1 hs i)]

end Deriv

/-! ## 8. The linear maps of the graph chart -/

section Lin

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The projection of the graph chart**: `(c, ξ) ↦ p1Coord (c₀, c₁, c₂)`. -/
def p1inrP : (p1SmX hA δ h0 hmono) 0 →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  p1Coord.toContinuousLinearMap.comp
    (p1Tri.comp (ContinuousLinearMap.fst ℝ (E2 × E2 × E2) ((p1H0 hA δ h0 hmono) 0)))

/-- **The derivative of the parametrization**: `u ↦ (p1Coord⁻¹ u, 0)`. -/
def p1inrL : EuclideanSpace ℝ (Fin 6) →L[ℝ] (p1SmX hA δ h0 hmono) 0 :=
  (ContinuousLinearMap.inl ℝ (E2 × E2 × E2) ((p1H0 hA δ h0 hmono) 0)).comp
    (p1inrTriInv.comp p1Coord.symm.toContinuousLinearMap)

lemma p1inrP_L (v : EuclideanSpace ℝ (Fin 6)) :
    p1inrP hA δ h0 hmono (p1inrL hA δ h0 hmono v) = v := by
  change p1Coord (p1Tri (p1inrTriInv (p1Coord.symm v))) = v
  rw [p1Tri_p1inrTriInv, ContinuousLinearEquiv.apply_symm_apply]

lemma p1inrL_coord (y : Fin 3 → E2) :
    p1inrL hA δ h0 hmono (p1Coord y) = ((p1inrTriInv y, 0) : (p1SmX hA δ h0 hmono) 0) := by
  change ((p1inrTriInv (p1Coord.symm (p1Coord y)), 0) : (p1SmX hA δ h0 hmono) 0) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

lemma p1inrL_single (j : Fin 6) :
    p1inrL hA δ h0 hmono (EuclideanSpace.single j 1) =
      ((p1inrTriInv (p1Basis j), 0) : (p1SmX hA δ h0 hmono) 0) := by
  change ((p1inrTriInv (p1Coord.symm (EuclideanSpace.single j 1)), 0) :
    (p1SmX hA δ h0 hmono) 0) = _
  rw [p1Coord_symm_single]

/-- **`ker S` is the range of the derivative of the parametrization.** -/
theorem p1inr_kerS_eq_range :
    (p1KerS hA G δ h0 hmono : Set ((p1SmX hA δ h0 hmono) 0)) = range (p1inrL hA δ h0 hmono) := by
  ext v
  rw [SetLike.mem_coe, p1_mem_kerS_iff]
  constructor
  · intro hv
    refine ⟨p1Coord (p1Tri v.1), ?_⟩
    rw [p1inrL_coord, p1inrTriInv_p1Tri]
    exact Prod.ext rfl hv.symm
  · rintro ⟨u, rfl⟩
    rfl

end Lin

/-! ## 9. The graph charts of the sheet near `obj y₀` -/

section Graph

open MPolyfold StrongRetr StrongBundle Module

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT (C0) k' δ'
local notation "SA" => p1inpA hT
local notation "SS" => p1inpS hT
local notation "FF" => dbarFunctor (FB) (H39) (IV) (HD) (CV)
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "EV" => p1inp_evaluation D In h322
local notation "EVF" => p1EvF (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
local notation "hEV" => p1EvF_isScSmoothMap (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV) (EV)

/-- **`obj p` reads `(p₀, p₁, p₂, 0)` in the model chart.** -/
theorem p1inrMChart_obj {p : Fin 3 → E2} (hp : Injective p) :
    (p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p) =
      p1inrL D.hAs D.δs D.h0s D.hmonos (p1Coord p) := by
  rw [p1inrL_coord]
  change (p1inrMChart D In h322 N hT).φ ⟨ULift.up .sm, p1inpSm D (p1inpConf p)⟩ = _
  rw [p1inrMChart_apply]
  change ((p1inrConfChart (p1inpConf p), 0) : (p1SmX D.hAs D.δs D.h0s D.hmonos) 0) = _
  rw [p1inrConfChart_conf hp]

/-- The points of `W(y₀, r)` lie in the domain of the model chart. -/
lemma p1inr_W_subset_source (y₀ : Fin 3 → E2) (r : ℝ) :
    p1inpW D In h322 N hT y₀ r ⊆ (p1inrMChart D In h322 N hT).φ.source := by
  rintro _ ⟨z, ⟨-, hsrc, -⟩, rfl⟩
  exact p1inrMChart_mem_source D In h322 N hT hsrc

/-- `p ↦ obj p` is continuous on the triples of distinct points. -/
lemma p1inr_obj_continuousOn :
    ContinuousOn (p1inpObj D In h322 N hT) {y | Injective y} := by
  have h1 : Continuous fun p : p1Conf3 => (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj) :=
    continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)
  exact h1.comp_continuousOn p1inpConf_continuousOn

/-- The triples of distinct points form an open set. -/
lemma p1inr_isOpen_inj : IsOpen {y : Fin 3 → E2 | Injective y} := by
  have e : {y : Fin 3 → E2 | Injective y} =
      (fun y : Fin 3 → E2 => (t4fChi.symm (y 0), t4fChi.symm (y 1), t4fChi.symm (y 2))) ⁻¹'
        (p1Conf3 : Set (S2 × S2 × S2)) := by
    ext y
    exact (p1inp_mem_conf_iff y).symm
  rw [e]
  have hc := p1inp_continuous_chi_symm
  exact p1Conf3.isOpen.preimage ((hc.comp (continuous_apply 0)).prodMk
    ((hc.comp (continuous_apply 1)).prodMk (hc.comp (continuous_apply 2))))

end Graph

/-! ## 10. The graph chart and its frame -/

section Chart

open MPolyfold StrongRetr StrongBundle Module

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT (C0) k' δ'
local notation "SA" => p1inpA hT
local notation "SS" => p1inpS hT
local notation "FF" => dbarFunctor (FB) (H39) (IV) (HD) (CV)
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "EV" => p1inp_evaluation D In h322
local notation "EVF" => p1EvF (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
local notation "hEV" => p1EvF_isScSmoothMap (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV) (EV)

/-- `F = ∂̄_J` is an sc-Fredholm section of the model. -/
theorem p1inr_isScFredholm : (SA).B.IsScFredholmSection (FF) :=
  (dbarFunctor_mem_fredholm (CR)).2

lemma p1inr_obj_mem_source {p : Fin 3 → E2} (hp : Injective p) :
    p1inpObj D In h322 N hT p ∈ (p1inrMChart D In h322 N hT).φ.source := by
  refine p1inrMChart_mem_source D In h322 N hT (z := p1inpSm D (p1inpConf p)) fun i => ?_
  change p1Pt (p1inpConf p) i ∈ _
  rw [p1inpConf_pt hp]
  exact t4fChi_symm_mem_source _

/-- **The chart vectors of the tangent spaces of the sheets at `obj p` are `ℝ⁶ × {0}`**, the range
of the derivative of the parametrization (`ker S`, `p1inr_chartVec_tangent`). -/
theorem p1inr_chartTangent {x : (SA).Obj}
    (K : KernelBranching (SA) (FF) (zeroMultisection (SA)) x) {j : K.ι} {p : Fin 3 → E2}
    (hp : Injective p) (hyj : p1inpObj D In h322 N hT p ∈ K.M j) :
    chartVec (p1inrMChart D In h322 N hT).isChart ''
        (SA).X.PObj.submanifoldTangent (K.M j) (p1inpObj D In h322 N hT p) =
      range (p1inrL D.hAs D.δs D.h0s D.hmonos) := by
  have hx := p1inr_obj_mem_source D In h322 N hT hp
  set q := chartPtOf (p1inrMChart D In h322 N hT) (p1inrMChart_isChart D In h322 N hT) hx
    (K.smooth j _ hyj) with hq
  have hsrc : ∀ i, p1Pt (p1inpConf p) i ∈ t4fChi.source := fun i => by
    rw [p1inpConf_pt hp]; exact t4fChi_symm_mem_source _
  have e : q.c.linKer (FF) q.z = p1KerS D.hAs D.GS D.δs D.h0s D.hmonos :=
    p1inrMChart_linKer D In h322 N hT k' δ' (p1inpConf p) hsrc q.toBase_z
  have hfd : FiniteDimensional ℝ (p1KerS D.hAs D.GS D.δs D.h0s D.hmonos) :=
    p1o2KerS_fd D.hAs D.GS D.δs D.h0s D.hmonos
  have : FiniteDimensional ℝ (q.c.linKer (FF) q.z) := e ▸ hfd
  rw [← p1inr_kerS_eq_range D.hAs D.GS D.δs D.h0s D.hmonos, ← e]
  exact p1inr_chartVec_tangent (p1inr_isScFredholm D In h322 N hT k' δ') K hyj q

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The frame of `Conf₃ × {0}` given by `χ̂³` is sent by `T(ev)` to `(Dχ̂³)⁻¹ B_j`**: a tangent
vector at `obj p` with chart vector `(p1Coord⁻¹ eⱼ, 0) = (Bⱼ, 0)` in the model chart reads
`(Dχ̂³)⁻¹ Bⱼ` in the chart of `(S²)³` at `ev(obj p)` (`t4zl_tangentChartMap_of_hasFDerivAt`,
`p1inr_hasFDerivAt_chi`). -/
theorem p1inr_frame {p : Fin 3 → E2} (hp : Injective p) {α : (SA).X.PObj.TangentSpace} (j : Fin 6)
    (hαb : (SA).X.PObj.levelVal 1 ((SA).X.PObj.tangentProj α) = p1inpObj D In h322 N hT p)
    (hαv : chartVec (p1inrMChart D In h322 N hT).isChart α =
      p1inrL D.hAs D.δs D.h0s D.hmonos (EuclideanSpace.single j 1))
    (y' : (powMPolyfold E2 S2 3).Level 1)
    (hy' : (powMPolyfold E2 S2 3).levelVal 1 y' = EVF (p1inpObj D In h322 N hT p)) :
    (tangentChartMap (isChart_baseChart Homeomorph.ulift y') (tangentMap (hEV) α)).2 =
      ContinuousLinearMap.piMap
        (fun i => P1DiscData.dchiInv ((EVF (p1inpObj D In h322 N hT p)).down i)) (p1Basis j) := by
  set w := (EVF (p1inpObj D In h322 N hT p)).down with hw
  have hwv : w = fun i => t4fChi.symm (p i) := p1inp_obj_ev D In h322 N hT hp
  have hwsrc : ∀ i, w i ∈ t4fChi.source := by
    rw [hwv]; exact fun i => t4fChi_symm_mem_source _
  have hχw : ∀ i, t4fChi (w i) = p i := by
    rw [hwv]; intro i
    exact t4fChi.right_inv (by rw [t4fChi_target]; exact mem_univ _)
  have hx := p1inr_obj_mem_source D In h322 N hT hp
  have hpt : Homeomorph.ulift ((powMPolyfold E2 S2 3).levelVal 1 y') = w := by
    rw [hy']; rfl
  have hfx : EVF (p1inpObj D In h322 N hT p) ∈ (baseChart Homeomorph.ulift y').source := by
    change Homeomorph.ulift (EVF (p1inpObj D In h322 N hT p)) ∈
      (chartAt (ModelPi fun _ : Fin 3 => E2)
        (Homeomorph.ulift ((powMPolyfold E2 S2 3).levelVal 1 y'))).source
    rw [hpt]; exact mem_chart_source _ _
  set Dm : (p1SmX D.hAs D.δs D.h0s D.hmonos) 0 →L[ℝ] (Fin 3 → E2) :=
    (ContinuousLinearMap.piMap fun i => P1DiscData.dchiInv (w i)).comp
      (p1Tri.comp (ContinuousLinearMap.fst ℝ (E2 × E2 × E2)
        ((p1H0 D.hAs D.δs D.h0s D.hmonos) 0))) with hDm
  have hv0 : (p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p) =
      p1inrL D.hAs D.δs D.h0s D.hmonos (p1Coord p) := p1inrMChart_obj D In h322 N hT hp
  have hg : HasFDerivAt (fun v : (p1SmX D.hAs D.δs D.h0s D.hmonos) 0 =>
      fun i => chartAt E2 (w i) (t4fChi.symm (p1Tri v.1 i))) Dm
      ((p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p)) := by
    refine hasFDerivAt_pi'' fun i => ?_
    have h1 := p1inr_hasFDerivAt_chi (hwsrc i)
    have h3 : p1Tri ((p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p)).1 i =
        t4fChi (w i) := by
      rw [hv0, p1inrL_coord, hχw i]
      exact congrFun (p1Tri_p1inrTriInv p) i
    rw [← h3] at h1
    have h2 : HasFDerivAt (fun v : (p1SmX D.hAs D.δs D.h0s D.hmonos) 0 => p1Tri v.1 i)
        ((ContinuousLinearMap.proj i).comp (p1Tri.comp (ContinuousLinearMap.fst ℝ (E2 × E2 × E2)
          ((p1H0 D.hAs D.δs D.h0s D.hmonos) 0))))
        ((p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p)) :=
      ((ContinuousLinearMap.proj i).comp (p1Tri.comp (ContinuousLinearMap.fst ℝ (E2 × E2 × E2)
          ((p1H0 D.hAs D.δs D.h0s D.hmonos) 0)))).hasFDerivAt
    have h4 := h1.comp ((p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p)) h2
    have h5 : (ContinuousLinearMap.proj i).comp Dm = (P1DiscData.dchiInv (w i)).comp
        ((ContinuousLinearMap.proj i).comp (p1Tri.comp (ContinuousLinearMap.fst ℝ (E2 × E2 × E2)
          ((p1H0 D.hAs D.δs D.h0s D.hmonos) 0)))) :=
      ContinuousLinearMap.ext fun v => rfl
    rw [h5]
    exact h4
  have hD : HasFDerivAt ((baseChart Homeomorph.ulift y') ∘ EVF ∘
      (p1inrMChart D In h322 N hT).φ.symm) Dm
      ((p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p)) := by
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [(p1inrMChart_isOpen_O D In h322 N hT).mem_nhds
      ((p1inrMChart D In h322 N hT).φ.mapsTo_model _ hx)] with v hv
    have hv1 : v.1 ∈ p1inrConfE.target := hv.1.2
    have hev : (EVF ((p1inrMChart D In h322 N hT).φ.symm v)).down =
        fun i => t4fChi.symm (p1Tri v.1 i) := by
      refine (p1inp_ev_sm D In h322 N hT
        ((p1inrSmChart D.hAs D.δs D.h0s D.hmonos D.rSm_pos).symm v)).trans (funext fun i => ?_)
      exact p1inrConfE_symm_pt hv1 i
    change manifoldChart (powModel E2 3) Homeomorph.ulift
      (chartAt (ModelPi fun _ : Fin 3 => E2)
        (Homeomorph.ulift ((powMPolyfold E2 S2 3).levelVal 1 y')))
      (EVF ((p1inrMChart D In h322 N hT).φ.symm v)) = _
    rw [hpt]
    funext i
    change chartAt E2 (w i) ((EVF ((p1inrMChart D In h322 N hT).φ.symm v)).down i) = _
    rw [hev]
  rw [t4zl_tangentChartMap_of_hasFDerivAt (hEV) (p1inrMChart D In h322 N hT).isChart
    (p1inrMChart_isOpen_O D In h322 N hT)
    (p1inrSmChart_relOpen D.hAs D.δs D.h0s D.hmonos D.rSm_pos)
    (isChart_baseChart Homeomorph.ulift y') hαb hx hfx hD]
  refine (congrArg Dm hαv).trans ?_
  rw [p1inrL_single]
  change ContinuousLinearMap.piMap _ (p1Tri (p1inrTriInv (p1Basis j))) = _
  rw [p1Tri_p1inrTriInv]

variable {y₀ : Fin 3 → E2} {r : ℝ} (hr : ∀ p ∈ ball y₀ r, Injective p)
  {U : Set (p1inpA hT).Obj} (hU : IsOpen U) (hUW : U ⊆ p1inpW D In h322 N hT y₀ r)
  (hTan : ∀ y ∈ p1Zeros (p1g2TF D) (p1g2LF D) (p1gbFb D In h322 hT)
      (p1gb_proposition_3_39 D In h322 hT) (p1gbLabel D)
      (p1gbFibRep D In h322 hT (p1gbAll_chartCR N) k' δ')
      (p1gbFibRep_dbarInDom D In h322 hT (p1gbAll_chartCR N) k' δ') (p1gbCover D In h322 hT) ∩ U,
    (p1inpA hT).X.PObj.chartTangent (p1inrMChart D In h322 N hT).isChart
      (p1Zeros (p1g2TF D) (p1g2LF D) (p1gbFb D In h322 hT)
      (p1gb_proposition_3_39 D In h322 hT) (p1gbLabel D)
      (p1gbFibRep D In h322 hT (p1gbAll_chartCR N) k' δ')
      (p1gbFibRep_dbarInDom D In h322 hT (p1gbAll_chartCR N) k' δ') (p1gbCover D In h322 hT) ∩ U)
      y = range (p1inrL D.hAs D.δs D.h0s D.hmonos))

include hr hUW in
lemma p1inr_zeros_U : ∀ y ∈ ZS ∩ U, ∃ p ∈ ball y₀ r, Injective p ∧
    p1inpObj D In h322 N hT p = y := fun y hy => by
  obtain ⟨p, hp, rfl⟩ := p1inp_zeros_W D In h322 N hT k' δ' y₀ r y ⟨hy.1, hUW hy.2⟩
  exact ⟨p, hp, hr p hp, rfl⟩

include hr hUW in
lemma p1inr_image_coord :
    (fun y => p1inrP D.hAs D.δs D.h0s D.hmonos ((p1inrMChart D In h322 N hT).φ y)) ''
        (ZS ∩ U) =
      p1Coord '' (ball y₀ r ∩ p1inpObj D In h322 N hT ⁻¹' U) := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, hp, hpi, rfl⟩ := p1inr_zeros_U D In h322 N hT k' δ' hr hUW y hy
    refine ⟨p, ⟨hp, hy.2⟩, ?_⟩
    change p1Coord p = p1inrP D.hAs D.δs D.h0s D.hmonos
      ((p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p))
    rw [p1inrMChart_obj D In h322 N hT hpi, p1inrP_L]
  · rintro ⟨p, ⟨hp, hpU⟩, rfl⟩
    refine ⟨p1inpObj D In h322 N hT p, ⟨p1inp_obj_mem_zeros D In h322 N hT k' δ' p, hpU⟩, ?_⟩
    change p1inrP D.hAs D.δs D.h0s D.hmonos
      ((p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p)) = p1Coord p
    rw [p1inrMChart_obj D In h322 N hT (hr p hp), p1inrP_L]

include hr hU hUW hTan in
/-- **The graph chart of the sheet `Z ∩ U`** (2021 §9.5, pp. 435–439): for `U ⊆ W(y₀, r)` open
whose zeros have the chart tangent spaces `ℝ⁶ × {0}`: the model chart `χ̂³ × B_r`, the projection
`(c, ξ) ↦ p1Coord c`, the parametrization `u ↦ obj (p1Coord⁻¹ u)` and the constant derivative
`u ↦ (p1Coord⁻¹ u, 0)`. -/
def p1inrGraphChart : (SA).X.PObj.GraphChart (5 + 1) (ZS ∩ U) where
  φ := (p1inrMChart D In h322 N hT).φ
  isChart := (p1inrMChart D In h322 N hT).isChart
  subset_source := fun _ hy => p1inr_W_subset_source D In h322 N hT y₀ r (hUW hy.2)
  p := p1inrP D.hAs D.δs D.h0s D.hmonos
  q u := p1inpObj D In h322 N hT (p1Coord.symm u)
  q_coord := by
    intro y hy
    obtain ⟨p, -, hpi, rfl⟩ := p1inr_zeros_U D In h322 N hT k' δ' hr hUW y hy
    change p1inpObj D In h322 N hT (p1Coord.symm (p1inrP D.hAs D.δs D.h0s D.hmonos
      ((p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p)))) = _
    rw [p1inrMChart_obj D In h322 N hT hpi, p1inrP_L, ContinuousLinearEquiv.symm_apply_apply]
  L _ := p1inrL D.hAs D.δs D.h0s D.hmonos
  measurableSet_dom := by
    refine (congrArg MeasurableSet (p1inr_image_coord D In h322 N hT k' δ' hr hUW)).mpr ?_
    have hc : ContinuousOn (p1inpObj D In h322 N hT) (ball y₀ r) :=
      (p1inr_obj_continuousOn D In h322 N hT).mono fun p hp => hr p hp
    exact (p1Coord.toHomeomorph.isOpenMap _
      (hc.isOpen_inter_preimage isOpen_ball hU)).measurableSet
  p_L := fun _ _ v => p1inrP_L D.hAs D.δs D.h0s D.hmonos v
  range_L := fun y hy => (hTan y hy).symm
  hasFDerivWithinAt := fun y hy => by
    have key : ∀ y' ∈ ZS ∩ U,
        (p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT (p1Coord.symm
          (p1inrP D.hAs D.δs D.h0s D.hmonos ((p1inrMChart D In h322 N hT).φ y')))) =
        p1inrL D.hAs D.δs D.h0s D.hmonos
          (p1inrP D.hAs D.δs D.h0s D.hmonos ((p1inrMChart D In h322 N hT).φ y')) := by
      intro y' hy'
      obtain ⟨p, -, hpi, rfl⟩ := p1inr_zeros_U D In h322 N hT k' δ' hr hUW y' hy'
      rw [p1inrMChart_obj D In h322 N hT hpi, p1inrP_L, ContinuousLinearEquiv.symm_apply_apply,
        p1inrMChart_obj D In h322 N hT hpi]
    refine (p1inrL D.hAs D.δs D.h0s D.hmonos).hasFDerivAt.hasFDerivWithinAt.congr
      (fun u hu => ?_) (key y hy)
    obtain ⟨y', hy', rfl⟩ := hu
    exact key y' hy'
  continuousOn_L := continuousOn_const

/-- The coordinate of `obj p` in the graph chart is `p1Coord p`. -/
theorem p1inrGraphChart_coord {p : Fin 3 → E2} (hp : p ∈ ball y₀ r) :
    (p1inrGraphChart D In h322 N hT k' δ' hr hU hUW hTan).coord (p1inpObj D In h322 N hT p) =
      p1Coord p := by
  change p1inrP D.hAs D.δs D.h0s D.hmonos
    ((p1inrMChart D In h322 N hT).φ (p1inpObj D In h322 N hT p)) = _
  rw [p1inrMChart_obj D In h322 N hT (hr p hp), p1inrP_L]

/-- **The graph charts `P1SmChartAt` at `obj y₀` on `W(y₀, r)`**, for `r` with the ball
`B(y₀, r)` inside the triples of distinct points. -/
theorem p1inr_smChartAt {y₀ : Fin 3 → E2} {r : ℝ} (hr : ∀ p ∈ ball y₀ r, Injective p) :
    P1SmChartAt (SS) (hEV) (FF) (zeroMultisection (SA)) (ZS) (p1inpObj D In h322 N hT) y₀ r
      (p1inpW D In h322 N hT y₀ r) := by
  intro K U hU _ hUW _ htan
  have hTan : ∀ y ∈ ZS ∩ U, (SA).X.PObj.chartTangent (p1inrMChart D In h322 N hT).isChart
      (ZS ∩ U) y = range (p1inrL D.hAs D.δs D.h0s D.hmonos) := by
    intro y hy
    obtain ⟨j, hyj, hTj⟩ := htan y hy
    obtain ⟨p, -, hpi, rfl⟩ := p1inr_zeros_U D In h322 N hT k' δ' hr hUW _ hy
    change chartVec _ '' _ = _
    rw [hTj]
    exact p1inr_chartTangent D In h322 N hT k' δ' K hpi hyj
  refine ⟨p1inrGraphChart D In h322 N hT k' δ' hr hU hUW hTan, fun p hp _ =>
    p1inrGraphChart_coord D In h322 N hT k' δ' hr hU hUW hTan hp, fun p hp hpU j y' hy' => ?_⟩
  have hyN : p1inpObj D In h322 N hT p ∈ ZS ∩ U :=
    ⟨p1inp_obj_mem_zeros D In h322 N hT k' δ' p, hpU⟩
  exact p1inr_frame D In h322 N hT (hr p hp) j
    (levelVal_tangentProj_of_mem
      ((p1inrGraphChart D In h322 N hT k' δ' hr hU hUW hTan).tvec_mem hyN j))
    ((p1inrGraphChart D In h322 N hT k' δ' hr hU hUW hTan).chartVec_tvec hyN j) y' hy'

/-- **`P1InpSmChart` holds**: the graph charts of the sheet near every `obj y₀`, for every
`ε > 0`, with `r = min(ε, r₀)`, `B(y₀, r₀)` inside the triples of distinct points, and
`W₀ = X_Ψ`. -/
theorem p1inr_smChart : P1InpSmChart D In h322 N hT k' δ' := by
  intro y₀ hy₀ ε hε
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 p1inr_isOpen_inj y₀ hy₀
  refine ⟨min ε r₀, lt_min hε hr₀, min_le_left _ _, univ, isOpen_univ, mem_univ _, ?_⟩
  rw [univ_inter]
  exact p1inr_smChartAt D In h322 N hT k' δ'
    fun p hp => hball (ball_subset_ball (min_le_right _ _) hp)

/-- **`P1InpSmLoc` holds** (`p1inp_smLoc`, `p1inr_smChart`). -/
theorem p1inr_smLoc : P1InpSmLoc D In h322 N hT k' δ' :=
  p1inp_smLoc D In h322 N hT k' δ' (p1inr_smChart D In h322 N hT k' δ')

end Chart

/-! ## 11. Theorem 1.12 without the hypothesis on the charts of the smooth sheet -/

section FinalInr

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
  (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e)
  (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
  (offNN : ∀ s j j', j < j' →
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)))
  (offNC : ∀ s j s' j',
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.N s j)))
  (offTT : ∀ j j', j < j' →
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j)))
  (offTC : ∀ j s j', P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j)))
  (offCC : ∀ s j s' j', P1g2CLt s j s' j' →
    P1gScLocOff (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.C s j)))
  (smAt : ∀ i, i ≠ .sm → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ∃ U : Set (p1g2Psi D i).O,
    IsOpen U ∧ o ∈ U ∧ T4gClosedAt (p1g2Psi D i) (p1g2Psi D .sm) U)
  (nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U)

local notation "IN" => p1g2fin_transIn D hσ offNN offNC offTT offTC offCC
local notation "H322" => p1g2_theorem_3_22 D (IN) (p1g2fin_proper D hmid smAt nodal)

variable
  (N : P1GBNodal D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
    (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2fin_proper D hmid smAt nodal)))
  (hT : P1GBTrans D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
    (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2fin_proper D hmid smAt nodal)) (p1gbAllB N) (p1gbAllG N))
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 D (IN) (H322) hT
local notation "IV" => p1gbFibRep D (IN) (H322) hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D (IN) (H322) hT (C0) k' δ'
local notation "CV" => p1gbCover D (IN) (H322) hT
local notation "CR" => p1gb_crProps D (IN) (H322) hT (C0) k' δ'
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
local notation "EV" => p1inp_evaluation D (IN) (H322)

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of a covering family `D : P1GData2` of `p1g2fin_exists_cover`:
`memoir_theorem_1_12_p1_mob` with the graph charts of the smooth sheet `P1InpSmLoc` discharged
(`p1inr_smLoc`, from the chart `χ̂³ × B_r`). -/
theorem memoir_theorem_1_12_p1_inr (τD : P1DiscData)
    (Θn : Fin 3 → Fin 3 → S2 × S2 × ℂ → (SA).X.OrbitSpace)
    (Θt : Fin 3 → Fin 3 → ℂ → S2 × ℂ × ℂ → (SA).X.OrbitSpace)
    (Θc : Fin 3 → Fin 3 → Fin 3 → S2 × ℂ × ℂ → (SA).X.OrbitSpace)
    (cont_n : ∀ s m, ContinuousOn (Θn s m) {z | P1cmNDom m z})
    (cont_t : ∀ i j l, ContinuousOn (Θt i j l) {z | P1cmTDom i j l z})
    (cont_c : ∀ m i j, ContinuousOn (Θc m i j) {z | P1cmCDom i j z})
    (sol_n : ∀ s m z, P1cmNDom m z → ∃ x ∈ ZS, (SA).X.π x = Θn s m z ∧
        p1cptNP s (EVc x) = p1cmNTrip m z)
    (sol_t : ∀ i j l z, P1cmTDom i j l z → ∃ x ∈ ZS, (SA).X.π x = Θt i j l z ∧
        EVc x = p1cmTCfg i j l z)
    (sol_c : ∀ m i j z, P1cmCDom i j z → ∃ x ∈ ZS, (SA).X.π x = Θc m i j z ∧
        p1cptCP m (EVc x) = p1cmCTrip i j z)
    (hTn : ∀ (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ)),
      ∃ y : (SA).Obj, (SA).X.π y = Θt i j l (q, 0, κ) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b)
    (hCn : ∀ (m i j : Fin 3) (q : S2) (a₂ : ℂ), P1cmCDom i j (q, 0, a₂) →
      ∃ y : (SA).Obj, (SA).X.π y = Θc m i j (q, 0, a₂) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b)
    (hnod : P1InqNodalNF D (IN) (H322) N hT k' δ')
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)) rfl _
      (dbarFunctor_mem_fredholm (CR)).1)
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A)
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg (CR) o (p1inpObj D (IN) (H322) N hT)) :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) o (gwEv (EV) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_mob D hσ hmid offNN offNC offTT offTC offCC smAt nodal N hT k' δ' τD
    Θn Θt Θc cont_n cont_t cont_c sol_n sol_t sol_c hTn hCn hnod o ho htr hgp
    (p1inr_smLoc D (IN) (H322) N hT k' δ') hcar

end FinalInr

end GWMemoir
