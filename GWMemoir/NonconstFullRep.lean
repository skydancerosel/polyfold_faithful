import GWMemoir.NonconstBlockSc1
import GWMemoir.NonconstProps

/-!
# The sc-derivative of the section at a nonconstant complex structure, at smooth points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and (4.29) (p. 124), in the instance of `GWMemoir.NonconstSection`: `sphere3`,
`Q = ℝ⁴` with the non-integrable `J = jR4`, `u ≡ 0`, `ex = +`, and
`f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)` (`ncF`), with its block representative `ncBlock_F`
(`GWMemoir.NonconstBlock`) and the derivative `ncBlock_DFL` of its level maps
(`GWMemoir.NonconstBlockSc1`).

* `ncFull_isFormRep_of_tendsto`: the representatives are closed under limits: if `w_n → w` in the
  fibre blocks, `w_n` represents `ξ_n` and `ξ_n(y) → ξ(y)` for every `y`, then `w` represents `ξ`
  (a common a.e. subsequence, `exists_subseq_ae_fintype`).
* **`ncFull_isFormRep_DFL`**: for smooth `η`, `ξ`, `DF_0(v_η) v_ξ` represents `D₃f(η)ξ`
  (`ncLin`), the derivative `d/ds f(η + sξ)|_{s=0}` (`hasDerivAt_ncF`).  The difference quotients
  of `F` along `v_η + s v_ξ` represent those of `f` along `η + sξ`, and the limit is taken on
  both sides.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Limits of representatives -/

section Limit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The disc representative depends continuously on the value of the form at each point. -/
lemma ncFull_tendsto_formDiscRep {ξs : ℕ → Form E X} {ξ : Form E X}
    (h : ∀ y, Tendsto (fun n => ξs n y) atTop (𝓝 (ξ y))) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    Tendsto (fun n => formDiscRep A i d k (ξs n) x) atTop (𝓝 (formDiscRep A i d k ξ x)) := by
  unfold formDiscRep formAt
  set y := X.discPt (A.center i) (A.ε i) x
  have hc : Continuous fun L : E2 →L[ℝ] E => discCut x * crd k
      (((tangentCoordChange 𝓘(ℝ, E) (u y) (u (A.center i)) (u y)).comp
        (L.comp (tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y))) (EuclideanSpace.single d 1)) :=
    continuous_const.mul ((crd k).continuous_of_finiteDimensional.comp
      ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).clm_apply
        continuous_const))
  exact (hc.tendsto _).comp (h y)

/-- **The representatives are closed under limits**: if `w_n → w` in the fibre blocks, `w_n`
represents `ξ_n`, and `ξ_n(y) → ξ(y)` for every `y`, then `w` represents `ξ`. -/
theorem ncFull_isFormRep_of_tendsto (hnn : IsEmpty (Fin A.nn))
    {ws : ℕ → (fibreBlocks A δ h0 hmono) 0} {w : (fibreBlocks A δ h0 hmono) 0}
    (hw : Tendsto ws atTop (𝓝 w)) {ξs : ℕ → Form E X} {ξ : Form E X}
    (hr : ∀ n, IsFormRep (ξs n) (ws n)) (h : ∀ y, Tendsto (fun n => ξs n y) atTop (𝓝 (ξ y))) :
    IsFormRep ξ w := by
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  have hL : ∀ o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E),
      Tendsto (fun n => H.val ((ws n).1 o)) atTop (𝓝 (H.val (w.1 o))) := fun o =>
    ((valCLM 2 (Neck.δ_nonneg δ h0 hmono 0)).continuous.tendsto _).comp
      ((((continuous_apply o).comp continuous_fst).tendsto w).comp hw)
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_fintype hL
  filter_upwards [hae, ae_all_iff.2 fun n => (hr (ns n)).1 i d k] with x hx1 hx2
  have hF := (ncFull_tendsto_formDiscRep (A := A) h i d k x).comp hns.tendsto_atTop
  exact tendsto_nhds_unique (hx1 (i, d, k)) (hF.congr fun n => (hx2 n).symm)

end Limit

/-! ## 2. The derivative at the blocks of a smooth section -/

section Smooth

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {η : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)

lemma ncFull_isContSection {ξ : Section Euc4 sphere3} (hξ : Continuous ξ) :
    IsContSection (fun _ : sphere3.S => (0 : Euc4)) ξ := fun x => by
  simp only [tangentCoordChange_self (mem_extChartAt_source (0 : Euc4))]
  exact hξ.continuousAt

include hη in
/-- **The sc-derivative represents the linearization at smooth points**: for smooth `η`, `ξ`,
`DF_0(v_η) v_ξ` represents `D₃f(η)ξ = d/ds f(η + sξ)|_{s=0}` (`ncLin`, Memoir (4.29)). -/
theorem ncFull_isFormRep_DFL {ξ : Section Euc4 sphere3}
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) :
    IsFormRep (ncLin η ξ) (ncBlock_DFL G δ h0 hmono 0 (smoothBlocks A δ h0 hmono hη)
      (smoothBlocks A δ h0 hmono hξ)) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  set v := smoothBlocks A δ h0 hmono hη
  set w := smoothBlocks A δ h0 hmono hξ
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs_def
  have hs0 : ∀ n, s n ≠ 0 := fun n => by positivity
  have hs : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hs0⟩
  have hl : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hF : HasFDerivAt (ncBlock_FL G δ h0 hmono 0) (ncBlock_DFL G δ h0 hmono 0 v)
      (v + (0 : ℝ) • w) := by
    simpa using ncBlock_hasFDerivAt_FL G δ h0 hmono 0 v
  have hW := ((hF.comp_hasDerivAt (0 : ℝ) hl).tendsto_slope_zero).comp hs
  simp only [Function.comp_def, zero_add, zero_smul, add_zero] at hW
  refine ncFull_isFormRep_of_tendsto hnn hW
    (ξs := fun n => (s n)⁻¹ • (ncF (η + s n • ξ) - ncF η)) (fun n => ?_) (fun y => ?_)
  · have hrv := isRep_smoothBlocks A δ h0 hmono hη
    have hrw := isRep_smoothBlocks A δ h0 hmono hξ
    have h1 := ncBlock_isFormRep G δ h0 hmono
      (ncFull_isContSection (hη.continuous.add (hξ.continuous.const_smul (s n))))
      (hrv.add (hrw.smul (s n)))
    have h2 := ncBlock_isFormRep G δ h0 hmono (ncFull_isContSection hη.continuous) hrv
    exact (h1.sub h2).smul (s n)⁻¹
  · have hd := ((hasDerivAt_ncF hη hξ y).tendsto_slope_zero).comp hs
    simp only [Function.comp_def, zero_add, zero_smul, add_zero] at hd
    refine hd.congr fun n => ?_
    simp only [Pi.smul_apply, Pi.sub_apply]

end Smooth

end GWMemoir
