import GWMemoir.General.ContractionFormJets

/-!
# The filled section and its derivative on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, formulas (4.4), (4.5) and §4.5, pp. 113–121.

* `FillData.base`: the form of the filled section `f̂(a, v, k)`.
* **`FillData.exists_isJet`**: it is given by coefficients in the blocks of the atlas, for all sections `k ∈ G`.
* `FillData.lin p ζ`: the derivative `D₃ f̂(p) ζ`, for all sections `ζ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

open HolAtlas

namespace FillData

variable {h : IsCentre A δ} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (D : FillData h J L W)

/-- **The form of the filled section** `f̂(a, v, k)`. -/
def base (p : D.par 0) : Form E X :=
  A.filledCR J L D.β (D.aOf p) D.JJ (D.j (D.vOf p)) (h.sec (D.kOf p))

/-- **The derivative `D₃ f̂(p) ζ`** of the filled section in the direction of the section `ζ`. -/
def lin (p : D.par 0) (ζ : h.sections 0) : Form E X := D.jetDer (fun p _ => D.base p) p ζ

/-- The complex structure at the nodal value, in the chart. -/
def nodeJ (_ : FillData h J L W) (x : nodalPts X) : E →L[ℝ] E := readJ J (A.neckQ x) (A.neckQ x (u x.1))

/-- **The filled section is given by coefficients** in the blocks of the atlas. -/
theorem exists_isJet : ∃ Φ₁ Φ₂ : nodalPts X → E × E → E × E →L[ℝ] E,
    (∀ x, ∃ N, IsOpen N ∧ D.K x ⊆ N ∧ EqOn (Φ₁ x) (crFst J L (A.neckQ x)) N ∧
      EqOn (Φ₂ x) (crSnd J L (A.neckQ x)) N) ∧
    D.IsJet (fun p _ => D.base p) (fun i => discDom u J L (A.disc i) (A.discQ i) D.V)
      (fun i => discCoef u J L (A.disc i) (A.discQ i) D.j) (ContinuousLinearMap.fst ℝ E E) Φ₁ Φ₂
      (fun _ => ContinuousLinearMap.snd ℝ E E)
      (fun x => (D.nodeJ x).comp (ContinuousLinearMap.snd ℝ E E))
      (ContinuousLinearMap.fst ℝ (E × E) (E × E)) := by
  have hu := h.smooth
  have h0 := h.nonneg 0
  have h1 := h.lt 0
  have hcl : ∀ q, SecClass 3 (δ 0) u (h.sec q) := fun q => h.secClass_sec _
  choose Ψ₁ hΨ₁ N₁ hN₁ hKN₁ _ e₁ using fun x => exists_smooth_eqOn_nhds_vec
    (isOpen_crDom (J := J) (L := L) (A.neckQ_mem x)) (D.range.compact x)
    ((D.range.sub x).trans inter_subset_right) (contDiffOn_crFst (A.neckQ_mem x))
  choose Ψ₂ hΨ₂ N₂ hN₂ hKN₂ _ e₂ using fun x => exists_smooth_eqOn_nhds_vec
    (isOpen_crDom (J := J) (L := L) (A.neckQ_mem x)) (D.range.compact x)
    ((D.range.sub x).trans inter_subset_right) (contDiffOn_crSnd (A.neckQ_mem x))
  refine ⟨Ψ₁, Ψ₂, fun x => ⟨N₁ x ∩ N₂ x, (hN₁ x).inter (hN₂ x), subset_inter (hKN₁ x) (hKN₂ x),
    (e₁ x).mono inter_subset_left, (e₂ x).mono inter_subset_right⟩, ?_⟩
  exact
  { isOpen := fun i => isOpen_discDom (J := J) (L := L) hu (A.disc_hol i) (A.discQ_mem i)
      (A.disc_image i) D.isOpen_V
    smooth := fun i => contDiffOn_discCoef hu (A.disc_hol i) (A.discQ_mem i) (A.disc_image i)
      D.smooth_j D.isUnit
    mem := fun p hp ζ i q hq => by
      have hq8 : q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hq
      have ht := A.mem_disc_target' (i := i) (p := q) (by linarith)
      refine ⟨hp.2.1, ht, ?_⟩
      have := mem_crDom_of (J := J) (L := L) (A.discQ_mem i) (A.disc_image i _ ((A.disc i).map_target ht))
        (D.transport _ hp.2.2 (A.discPt i q))
      change (mapAt u (A.disc i) (A.discQ i) (stripDisc q), A.discSec (h.sec (D.kOf p)) i q) ∈ _
      rw [discSec, chiP_eq_one_of hq8, one_smul]; exact this
    smooth₁ := hΨ₁
    smooth₂ := hΨ₂
    anti := fun p hp ζ z hz => isAnti_filledCR D.disjoint hu hz
    node := fun p hp ζ z hz => (isForm_filledCR hu h.matching h0 h1 (hcl _) h.sep D.disjoint
      D.isCutoff (norm_a hp) (crAdmissible hp)).node z hz
    disc := fun p hp ζ i q hq => by
      have e := filledCR_disc hu h.matching h0 h1 (hcl (D.kOf p)) h.sep D.disjoint D.isCutoff D.deep
        (smallFor hp) (crAdmissible hp) i (discCut_pos hq).ne'
      have e2 := crSection_disc (J := J) (L := L) hu h0 h1 (hcl (D.kOf p)) D.j (D.vOf p) i
        (fun z => (D.transport _ hp.2.2 z).1) hq
      refine Eq.trans ?_ e2
      unfold discPt at e
      rw [paramRead, paramRead]
      exact congrArg _ (congrArg (fun T : E2 →L[ℝ] E => T _) e)
    neck := fun p hp ζ x q hq => by
      refine (formVal_filledCR_eq_neckFill hu h0 h1 (hcl _) h.sep D.disjoint D.isCutoff D.JJ
        (norm_a hp) (crAdmissible hp) x hq).trans ?_
      exact neckFill_congr_of_mem D.isCutoff (norm_a hp _) _ _ (D.range.convex x)
        (fun z hz => (e₁ x (hKN₁ x hz)).symm) (fun z hz => (e₂ x (hKN₂ x hz)).symm)
        (fun q hq => D.neck _ hp.2.2 x q hq)
        (fun q hq => D.range.pair x ▸ D.neck _ hp.2.2 (partner x) q hq) hq }

end FillData

end GWMemoir.General
