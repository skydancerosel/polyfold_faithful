import GWMemoir.P1OrjL1

/-!
# Forms along a smooth map `u : S² → S²` as forms with values in `ℝ³`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), Theorem 2.55 and
Lemma 3.17.

The inclusion `ζ ↦ Tι(u) ζ` of the `(0,1)`-forms along `u` into the forms with values in `ℝ³` and
the projection `ζ ↦ T retr(u) ζ` back are sc-operators on the blocks, for every smooth `u` and all
atlases and weights.

* `p1oll_cut_smooth`; **`p1oll_inc_op`**, **`p1oll_ret_op`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- A function which is smooth at the points of `KP`, cut off by `chiP`. -/
lemma p1oll_cut_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    (hf : ∀ p ∈ KP, ContDiffAt ℝ ∞ f p) : ContDiff ℝ ∞ fun p => chiP p • f p := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p ∈ tsupport chiP
  · exact contDiff_chiP.contDiffAt.smul (hf p (tsupport_chiP hp))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport chiP).isOpen_compl.mem_nhds hp] with q hq
    rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]

/-- `ι` in the chart at `z`. -/
lemma p1oll_incD_chart (z y : S2) (hs : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (b : E2) :
    incD y b = fderiv ℝ (chartInv z) (extChartAt 𝓘(ℝ, E2) z y)
      (tangentCoordChange 𝓘(ℝ, E2) y z y b) := by
  have h : ∀ (w : E2) (y' : S2), (extChartAt 𝓘(ℝ, E2) z).symm w = y' → ∀ a,
      incD y' (tangentCoordChange 𝓘(ℝ, E2) z y' y' a) = fderiv ℝ (chartInv z) w a := by
    rintro w _ rfl a
    exact incD_tcc z w a
  rw [← h _ y ((extChartAt 𝓘(ℝ, E2) z).left_inv hs), s2_tcc_inv z y hs]

section Ops

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (A : SectionAtlas (E := E2) sphere3 u) (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- The value `u(y)` at the disc point of `p`. -/
def p1ollU (i : Fin A.nd) (p : ℝ × ℝ) : S2 := u (sphere3.discPt (A.center i) (A.ε i) p)

include hu in
lemma p1ollU_smooth (i : Fin A.nd) (p : ℝ × ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (p1ollU A i) p :=
  (hu.comp (contMDiff_discPt sphere3_chartsOnto _ _)).contMDiffAt

include hA in
lemma p1ollU_mem (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ KP) :
    p1ollU A i p ∈ (extChartAt 𝓘(ℝ, E2) (u (A.center i))).source := hA i p hp

/-- The inclusion read in the disc chart `i`. -/
def p1ollCi (i : Fin A.nd) (q : ℂ × (ℝ × ℝ)) : E2 →L[ℝ] E3 :=
  chiP q.2 • fderiv ℝ (chartInv (u (A.center i)))
    (extChartAt 𝓘(ℝ, E2) (u (A.center i)) (p1ollU A i q.2))

/-- The projection read in the disc chart `i`. -/
def p1ollCr (i : Fin A.nd) (q : ℂ × (ℝ × ℝ)) : E3 →L[ℝ] E2 :=
  chiP q.2 • fderiv ℝ (p1bt9fR (u (A.center i))) (p1ollU A i q.2 : E3)

include hu hA in
lemma p1ollCi_smooth (i : Fin A.nd) : ContDiff ℝ ∞ (p1ollCi A i) := by
  refine (p1oll_cut_smooth (f := fun p => fderiv ℝ (chartInv (u (A.center i)))
    (extChartAt 𝓘(ℝ, E2) (u (A.center i)) (p1ollU A i p))) fun p hp => ?_).comp contDiff_snd
  have h1 : ContDiffAt ℝ ∞ (fun p => extChartAt 𝓘(ℝ, E2) (u (A.center i)) (p1ollU A i p)) p := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) p
      (contMDiffAt_extChartAt' ?_) (p1ollU_smooth hu A i p))
    rw [← extChartAt_source 𝓘(ℝ, E2)]
    exact p1ollU_mem A hA i hp
  exact (((contDiff_chartInv _).fderiv_right (m := ∞) (by simp)).contDiffAt).comp p h1

include hu hA in
lemma p1ollCr_smooth (i : Fin A.nd) : ContDiff ℝ ∞ (p1ollCr A i) := by
  refine (p1oll_cut_smooth (f := fun p => fderiv ℝ (p1bt9fR (u (A.center i)))
    (p1ollU A i p : E3)) fun p hp => ?_).comp contDiff_snd
  have h1 : ContDiffAt ℝ ∞ (fun p => (p1ollU A i p : E3)) p :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiff_coe_sphere (n := 2) (m := ∞)).contMDiffAt.comp p
      (p1ollU_smooth hu A i p))
  exact ((p1bt9_contDiffAt_fR _ _ (p1ollU_mem A hA i hp)).fderiv_right (m := ∞)
    (by simp)).comp (f := fun p => (p1ollU A i p : E3)) p h1

include hu hA in
/-- **`ζ ↦ Tι(u) ζ`**, with a change of atlas and weights. -/
theorem p1oll_inc_op :
    ∃ T : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks (p1nsCst E3 As) δs h0s hmonos),
      ∀ (ζ : Form E2 sphere3) (v : (fibreBlocks A δ h0 hmono) 0), IsFormRep (A := A) ζ v →
        IsFormRep (A := p1nsCst E3 As) (p1bvMl (fun y => incD (u y)) ζ) (T 0 v) := by
  obtain ⟨G, hG⟩ := p1bv_exists_transfer (p1nsCst E3 A) δ h0 hmono (p1nsCst E3 As) δs h0s hmonos
  refine ⟨G.comp (p1bt9Cu.fam A (p1nsCst E3 A) δ h0 hmono id (p1ollCi A) 0), fun ζ v hv => ?_⟩
  refine hG _ _ (p1bt9Cu.isFormRep (A' := p1nsCst E3 A) isOpen_univ
    (fun i => (p1ollCi_smooth hu A hA i).contDiffOn)
    (isEmpty_neck_of_nodes_empty rfl (p1nsCst E3 A)) (mem_univ 0) (fun i p hp w => ?_) hv)
  rw [p1bt8_formAt_const (fun _ => rfl)]
  have hs := p1ollU_mem A hA i (closedDisc_sub_KP hp)
  set z : S2 := u (A.center i)
  set y : S2 := p1ollU A i p
  change incD y (ζ (sphere3.discPt (A.center i) (A.ε i) p) _) =
    (chiP p • fderiv ℝ (chartInv z) (extChartAt 𝓘(ℝ, E2) z y)) (tangentCoordChange 𝓘(ℝ, E2) y z y
      (ζ (sphere3.discPt (A.center i) (A.ε i) p) _))
  rw [chiP_eq_one hp, one_smul]
  exact p1oll_incD_chart z y hs _

include hu hA in
/-- **`ζ ↦ T retr(u) ζ`**, with a change of atlas and weights. -/
theorem p1oll_ret_op :
    ∃ T : ScOperator (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) (fibreBlocks A δ h0 hmono),
      ∀ (ζ : Form E3 sphere3) (v : (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) 0),
        IsFormRep (A := p1nsCst E3 As) ζ v →
          IsFormRep (A := A) (p1bvMl (fun y => retrD (u y)) ζ) (T 0 v) := by
  obtain ⟨G, hG⟩ := p1bv_exists_transfer (p1nsCst E3 As) δs h0s hmonos (p1nsCst E3 A) δ h0 hmono
  refine ⟨(p1bt9Cu.fam (p1nsCst E3 A) A δ h0 hmono id (p1ollCr A) 0).comp G, fun ζ v hv => ?_⟩
  refine p1bt9Cu.isFormRep isOpen_univ (fun i => (p1ollCr_smooth hu A hA i).contDiffOn)
    (isEmpty_neck_of_nodes_empty rfl A) (mem_univ 0) (fun i p hp w => ?_) (hG _ _ hv)
  refine Eq.trans ?_ (congrArg (p1ollCr A i (0, p)) (p1bt8_formAt_const (u := fun _ : sphere3.S =>
    (0 : E3)) (fun _ => rfl) (A.center i) ζ (sphere3.discPt (A.center i) (A.ε i) p) w).symm)
  have hs := p1ollU_mem A hA i (closedDisc_sub_KP hp)
  change _ = (chiP p • fderiv ℝ (p1bt9fR (u (A.center i))) (p1ollU A i p : E3)) _
  rw [chiP_eq_one hp, one_smul, p1bt9_fderiv_fR _ _ hs]
  rfl

end Ops

end GWMemoir
