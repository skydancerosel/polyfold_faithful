import GWMemoir.General.SectionSpace
import GWMemoir.General.Charts
import GWMemoir.CompletenessNodes

/-!
# Sections along a map read in charts of the target

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1: a section `η` along
`u : S → Q` is read, over the preimage of the domain of a chart `ψ` of `Q`, as the function
`y ↦ Tψ(u(y)) η(y)` with values in the model space.

* `rd_trans`: `Tψ'(q) = D(ψ' ∘ ψ⁻¹)(ψ(q)) ∘ Tψ(q)`; `contDiffAt_chg`: the matrix of the change of
  charts is smooth.
* `rdInv`: the inverse of `Tψ(q)`.
* **`IsContSection.continuousAt_rd`**, `continuousAt_tcc_of_rd`, `isContSection_of_rd`: a section
  is continuous at `y` if and only if one of its readings (every reading) is.
* `HolAtlas.continuousAt_discPt`, `HolAtlas.continuousAt_neckPt`,
  **`HolAtlas.continuousOn_discRep`**, **`HolAtlas.continuousOn_neckRep`**: the local
  representatives of a continuous section are continuous.
* `HolAtlas.eq_discPt`, `HolAtlas.eq_neckPt`: the points of a disc and of a coordinate disc at a
  nodal point in the strip coordinates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

/-! ## 1. The change of the chart of `Q` -/

section Rd

variable {ψ ψ' : OpenPartialHomeomorph Q E}

lemma rd_eq_dAt (ψ : OpenPartialHomeomorph Q E) (q : Q) : rd ψ q = dAt ψ q := rfl

/-- The matrix `D(ψ' ∘ ψ⁻¹)(w)` of the change of charts. -/
def chg (ψ ψ' : OpenPartialHomeomorph Q E) (w : E) : E →L[ℝ] E :=
  fderiv ℝ (fun z => ψ' (ψ.symm z)) w

/-- The inverse of `Tψ(q)`. -/
def rdInv (ψ : OpenPartialHomeomorph Q E) (q : Q) : E →L[ℝ] E := dAt ψ.symm (ψ q)

lemma rdInv_rd (h : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} (hq : q ∈ ψ.source) (v : E) :
    rdInv ψ q (rd ψ q v) = v := (isSmoothChart_of_mem_maximalAtlas h).dAt_symm_dAt hq v

lemma rd_rdInv (h : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} (hq : q ∈ ψ.source) (v : E) :
    rd ψ q (rdInv ψ q v) = v := (isSmoothChart_of_mem_maximalAtlas h).dAt_dAt_symm hq v

lemma rd_injective (h : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} (hq : q ∈ ψ.source) :
    Injective (rd ψ q) := LeftInverse.injective (rdInv_rd h hq)

/-- `Tψ'(q) = D(ψ' ∘ ψ⁻¹)(ψ(q)) ∘ Tψ(q)`. -/
theorem rd_trans (h : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (h' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} (hq : q ∈ ψ.source)
    (hq' : q ∈ ψ'.source) (v : E) : rd ψ' q v = chg ψ ψ' (ψ q) (rd ψ q v) := by
  have k := isSmoothChart_of_mem_maximalAtlas h
  have k' := isSmoothChart_of_mem_maximalAtlas h'
  have hs : ψ.symm (ψ q) = q := ψ.left_inv hq
  have h1 := dAt_comp (x := ψ q) (f := ψ.symm) (g := ψ') (by rw [hs]; exact k'.mdiff hq')
    (k.mdiff_symm (ψ.map_source hq))
  rw [dAt_eq_fderiv, hs] at h1
  change dAt ψ' q v = fderiv ℝ (fun z => ψ' (ψ.symm z)) (ψ q) (dAt ψ q v)
  rw [h1, ContinuousLinearMap.comp_apply, k.dAt_symm_dAt hq]

theorem contDiffAt_trans (h : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (h' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {w : E} (hw : w ∈ ψ.target)
    (hw' : ψ.symm w ∈ ψ'.source) : ContDiffAt ℝ ∞ (fun z => ψ' (ψ.symm z)) w := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact ((isSmoothChart_of_mem_maximalAtlas h').contMDiffAt hw').comp w
    ((isSmoothChart_of_mem_maximalAtlas h).contMDiffAt_symm hw)

/-- The matrix of the change of charts is smooth. -/
theorem contDiffAt_chg (h : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (h' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {w : E} (hw : w ∈ ψ.target)
    (hw' : ψ.symm w ∈ ψ'.source) : ContDiffAt ℝ ∞ (chg ψ ψ') w :=
  (contDiffAt_trans h h' hw hw').fderiv_right (m := ∞) (by simp)

lemma continuousAt_chg (h : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (h' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} (hq : q ∈ ψ.source)
    (hq' : q ∈ ψ'.source) : ContinuousAt (fun q => chg ψ ψ' (ψ q)) q :=
  ContinuousAt.comp (g := chg ψ ψ') (contDiffAt_chg h h' (ψ.map_source hq)
    (by rwa [ψ.left_inv hq])).continuousAt (ψ.continuousAt hq)

lemma chartAt_mem (b : Q) : chartAt E b ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q :=
  IsManifold.chart_mem_maximalAtlas b

/-- The coordinate change of the tangent bundle is the differential of the chart. -/
lemma tcc_eq_rd {b q : Q} (hq : q ∈ (chartAt E b).source) (v : E) :
    tangentCoordChange 𝓘(ℝ, E) q b q v = rd (chartAt E b) q v := by
  rw [← mfderiv_chartAt_eq_tangentCoordChange hq]; rfl

end Rd

/-! ## 2. Continuity of a section in a chart -/

section Cont

variable {ψ ψ' : OpenPartialHomeomorph Q E}

/-- Changing the chart of `Q` preserves the continuity of a reading. -/
lemma continuousAt_rd_change (hu : Continuous u) (h : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (h' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {η : X.S → E} {y : X.S} (hy : u y ∈ ψ.source)
    (hy' : u y ∈ ψ'.source) (hc : ContinuousAt (fun z => rd ψ (u z) (η z)) y) :
    ContinuousAt (fun z => rd ψ' (u z) (η z)) y := by
  have hev : (fun z => chg ψ ψ' (ψ (u z)) (rd ψ (u z) (η z))) =ᶠ[𝓝 y]
      fun z => rd ψ' (u z) (η z) := by
    filter_upwards [hu.continuousAt.preimage_mem_nhds ((ψ.open_source.inter
      ψ'.open_source).mem_nhds ⟨hy, hy'⟩)] with z hz
    exact (rd_trans h h' hz.1 hz.2 _).symm
  exact (((continuousAt_chg h h' hy hy').comp (f := u) hu.continuousAt).clm_apply hc).congr hev

/-- **The readings of a continuous section are continuous.** -/
theorem _root_.GWMemoir.IsContSection.continuousAt_rd (hu : Continuous u) {η : Section E X}
    (hη : IsContSection u η) (h : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S}
    (hy : u y ∈ ψ.source) : ContinuousAt (fun z => rd ψ (u z) (η z)) y := by
  refine continuousAt_rd_change hu (chartAt_mem (u y)) h (mem_chart_source E (u y)) hy ?_
  refine (hη y).congr ?_
  filter_upwards [hu.continuousAt.preimage_mem_nhds ((chartAt E (u y)).open_source.mem_nhds
    (mem_chart_source E (u y)))] with z hz
  exact tcc_eq_rd hz _

/-- **A section with a continuous reading at `y` is continuous at `y`.** -/
theorem continuousAt_tcc_of_rd (hu : Continuous u) {η : Section E X}
    (h : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source)
    (hc : ContinuousAt (fun z => rd ψ (u z) (η z)) y) :
    ContinuousAt (fun z => tangentCoordChange 𝓘(ℝ, E) (u z) (u y) (u z) (η z)) y := by
  refine (continuousAt_rd_change hu h (chartAt_mem (u y)) hy (mem_chart_source E (u y)) hc).congr ?_
  filter_upwards [hu.continuousAt.preimage_mem_nhds ((chartAt E (u y)).open_source.mem_nhds
    (mem_chart_source E (u y)))] with z hz
  exact (tcc_eq_rd hz _).symm

/-- Continuity of a section from one continuous reading at each point. -/
theorem isContSection_of_rd (hu : Continuous u) {η : Section E X}
    (h : ∀ y, ∃ ψ : OpenPartialHomeomorph Q E, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧
      u y ∈ ψ.source ∧ ContinuousAt (fun z => rd ψ (u z) (η z)) y) : IsContSection u η := by
  intro y
  obtain ⟨ψ, h1, h2, h3⟩ := h y
  exact continuousAt_tcc_of_rd hu h1 h2 h3

/-- A function with continuous coordinates is continuous. -/
lemma continuousAt_of_crd {α : Type*} [TopologicalSpace α] {f : α → E} {a : α}
    (h : ∀ k, ContinuousAt (fun x => crd k (f x)) a) : ContinuousAt f a := by
  rw [show f = fun x => ∑ k, crd k (f x) • Module.finBasis ℝ E k from
    funext fun x => (crd_basis_sum _).symm]
  exact tendsto_finsetSum _ fun k _ => (h k).smul_const _

lemma continuous_crd (k : Fin (finrank ℝ E)) : Continuous (crd k : E → ℝ) :=
  (crd k).continuous_of_finiteDimensional

end Cont

/-! ## 3. The parametrizations of the discs and of the necks -/

variable (A : HolAtlas (E := E) X u)

lemma contDiff_stripDisc : ContDiff ℝ ∞ stripDisc := by
  unfold stripDisc
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)).mul contDiff_const))

/-- The strip coordinate of the disc coordinate `z`. -/
def discStrip (z : ℂ) : ℝ × ℝ := (z.re / 4, z.im / 4 + 1 / 2)

lemma stripDisc_discStrip (z : ℂ) : stripDisc (discStrip z) = z := by
  apply Complex.ext <;> simp [stripDisc, discStrip] <;> ring

lemma discStrip_stripDisc (p : ℝ × ℝ) : discStrip (stripDisc p) = p := by
  ext <;> simp [stripDisc, discStrip]

lemma contDiff_discStrip : ContDiff ℝ ∞ discStrip :=
  (Complex.reCLM.contDiff.div_const _).prodMk
    ((Complex.imCLM.contDiff.div_const _).add contDiff_const)

lemma mem_disc_target {i : A.ι} {p : ℝ × ℝ} (hp : p ∈ discD) : stripDisc p ∈ (A.disc i).target :=
  A.disc_target i (mem_closedBall_zero_iff.2 (norm_stripDisc_le_two (by
    simp only [discD, mem_ofPred_eq] at hp; linarith)))

lemma mem_disc_target' {i : A.ι} {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4) :
    stripDisc p ∈ (A.disc i).target :=
  A.disc_target i (mem_closedBall_zero_iff.2 (norm_stripDisc_le_two hp))

lemma discPt_mem {i : A.ι} {p : ℝ × ℝ} (hp : p ∈ discD) : A.discPt i p ∈ (A.disc i).source :=
  (A.disc i).map_target (A.mem_disc_target hp)

lemma continuousAt_discPt {i : A.ι} {p : ℝ × ℝ} (hp : p ∈ discD) :
    ContinuousAt (A.discPt i) p :=
  ContinuousAt.comp (g := (A.disc i).symm) ((A.disc i).continuousAt_symm (A.mem_disc_target hp))
    contDiff_stripDisc.continuous.continuousAt

/-- A point of the source of the disc `i` in the strip coordinate. -/
lemma eq_discPt {i : A.ι} {y : X.S} (hy : y ∈ (A.disc i).source) :
    A.discPt i (discStrip (A.disc i y)) = y := by
  rw [discPt, stripDisc_discStrip, (A.disc i).left_inv hy]

lemma discStrip_core {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (discStrip z).1 ^ 2 + ((discStrip z).2 - 1 / 2) ^ 2 ≤ 1 / 16 := by
  have h := norm_stripDisc_sq (discStrip z)
  rw [stripDisc_discStrip] at h
  nlinarith [norm_nonneg z]

lemma mem_neck_target {x : nodalPts X} {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    expPolar p ∈ (A.neck x).target := by
  refine A.neck_target x (mem_closedBall_zero_iff.2 ?_)
  rw [norm_expPolar]
  exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])

lemma neckPt_mem {x : nodalPts X} {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.neckPt x p ∈ (A.neck x).source := (A.neck x).map_target (A.mem_neck_target hp)

lemma continuousAt_neckPt {x : nodalPts X} {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ContinuousAt (A.neckPt x) p :=
  ContinuousAt.comp (g := (A.neck x).symm) ((A.neck x).continuousAt_symm (A.mem_neck_target hp))
    continuous_expPolar.continuousAt

lemma neckPt_add_one (x : nodalPts X) (s t : ℝ) : A.neckPt x (s, t + 1) = A.neckPt x (s, t) := by
  rw [neckPt, expPolar_add_one]; rfl

/-- A point of the coordinate disc of the nodal point `x`, other than `x`, in polar coordinates. -/
lemma eq_neckPt {x : nodalPts X} {y : X.S} (hy : y ∈ (A.neck x).source) (hyx : y ≠ x.1) :
    ∃ p : ℝ × ℝ, A.neckPt x p = y ∧ expPolar p = A.neck x y ∧
      p.1 = -Real.log ‖A.neck x y‖ / (2 * Real.pi) := by
  have h : A.neck x y ≠ 0 := fun h => hyx ((A.neck x).injOn hy (A.neck_mem x)
    (h.trans (A.neck_zero x).symm))
  obtain ⟨p, hp, hp1⟩ := exists_expPolar_eq h
  exact ⟨p, by rw [neckPt, hp, (A.neck x).left_inv hy], hp, hp1⟩

/-- `s > T` for the points with `|φ(y)| < e^{-2πT}`. -/
lemma lt_of_norm_expPolar_lt {p : ℝ × ℝ} {T : ℝ} (h : ‖expPolar p‖ < Real.exp (-2 * Real.pi * T)) :
    T < p.1 := by
  rw [norm_expPolar, Real.exp_lt_exp] at h
  nlinarith [Real.pi_pos]

lemma le_of_norm_expPolar_le {p : ℝ × ℝ} {T : ℝ} (h : ‖expPolar p‖ ≤ Real.exp (-2 * Real.pi * T)) :
    T ≤ p.1 := by
  rw [norm_expPolar, Real.exp_le_exp] at h
  nlinarith [Real.pi_pos]

lemma neckPt_ne {x : nodalPts X} {p : ℝ × ℝ} (hp : 0 ≤ p.1) : A.neckPt x p ≠ x.1 := fun h => by
  have h1 := (A.neck x).right_inv (A.mem_neck_target (x := x) hp)
  change A.neck x (A.neckPt x p) = _ at h1
  rw [h, A.neck_zero] at h1
  exact expPolar_ne_zero p h1.symm

/-! ## 4. Continuity of the representatives -/

variable {A}

/-- **The disc representatives of a continuous section are continuous on the disc.** -/
theorem continuousOn_discRep (hu : Continuous u) {η : Section E X} (hη : IsContSection u η)
    (i : A.ι) (k : Fin (finrank ℝ E)) : ContinuousOn (A.discRep i k η) discD := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have h1 := hη.continuousAt_rd hu (A.discQ_mem i) (A.disc_image i _ (A.discPt_mem hp))
  have h2 := ContinuousAt.comp (f := A.discPt i) (x := p) h1 (A.continuousAt_discPt hp)
  exact continuous_discCut.continuousAt.mul ((continuous_crd k).continuousAt.comp h2)

/-- **The neck representatives of a continuous section are continuous on `s > 0`.** -/
theorem continuousOn_neckRep (hu : Continuous u) {η : Section E X} (hη : IsContSection u η)
    (x : nodalPts X) (k : Fin (finrank ℝ E)) :
    ContinuousOn (A.neckRep x k η) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have hp0 : 0 ≤ p.1 := le_of_lt hp.1
  refine ContinuousAt.continuousWithinAt ?_
  have h1 := hη.continuousAt_rd hu (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem hp0))
  have h2 := ContinuousAt.comp (f := A.neckPt x) (x := p) h1 (A.continuousAt_neckPt hp0)
  exact (Real.smoothTransition.continuous.continuousAt.comp continuous_fst.continuousAt).mul
    (((continuous_crd k).continuousAt.comp h2).sub continuousAt_const)

lemma neckRep_add_one (x : nodalPts X) (k : Fin (finrank ℝ E)) (η : Section E X) (s t : ℝ) :
    A.neckRep x k η (s, t + 1) = A.neckRep x k η (s, t) := by
  simp only [neckRep_apply, neckPt_add_one]

end HolAtlas

end GWMemoir.General
