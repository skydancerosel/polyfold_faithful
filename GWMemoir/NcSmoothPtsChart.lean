import GWMemoir.SobolevAlgebraH
import GWMemoir.LinearCRKernel

/-!
# Elements of `⋂_m H^{3+m,δ_m}(ℝ × S¹)` are smooth on the open strip

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: the smooth points of
`H^{3,δ₀}_c(S², u*TQ)` are smooth sections.  This file is the chart-level step, a Sobolev
embedding `⋂_m H^{3+m,δ_m} ⊂ C^∞` on the open strip `ℝ × (0,1)` that carries the disc charts.

* `ncSP_contDiff_of_embedding`: from the data of `SobAlg.sobolev_embedding` for `H^{k,δ}`
  (continuous representatives `g a b` of the weak derivatives of order `≤ k - 2`, each of order
  `≤ k - 3` with partial derivatives `g (a+1) b`, `g a (b+1)`), `g a b` is `C^n` for
  `a + b + n + 2 ≤ k`.
* **`ncSP_exists_smooth_rep`**: if `u ∈ H^{3,δ₀}` has, for every `m`, an element of
  `H^{3+m,δ_m}` with the same `L²` class, then `u` has a continuous representative which is
  `C^∞` on the open strip.  The representatives of the different levels agree on the open strip
  (`eqOn_strip_of_ae`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- **From the Sobolev embedding data to `C^n`**: if `g a b` is continuous for `a + b + 2 ≤ k` and
has partial derivatives `g (a+1) b`, `g a (b+1)` for `a + b + 3 ≤ k`, then `g a b` is `C^n` for
`a + b + n + 2 ≤ k`. -/
lemma ncSP_contDiff_of_embedding {k : ℕ} (g : ℕ → ℕ → ℝ × ℝ → ℝ)
    (hc : ∀ a b, a + b + 2 ≤ k → Continuous (g a b))
    (hd : ∀ a b, a + b + 3 ≤ k → ∀ x, HasFDerivAt (g a b)
      (g (a + 1) b x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        g a (b + 1) x • ContinuousLinearMap.snd ℝ ℝ ℝ) x) :
    ∀ n : ℕ, ∀ a b, a + b + n + 2 ≤ k → ContDiff ℝ n (g a b) := by
  intro n
  induction n with
  | zero =>
    intro a b h
    exact contDiff_zero.2 (hc a b (by omega))
  | succ n ih =>
    intro a b h
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun x => g (a + 1) b x • ContinuousLinearMap.fst ℝ ℝ ℝ +
      g a (b + 1) x • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, hd a b (by omega)⟩
    exact ((ih (a + 1) b (by omega)).smul contDiff_const).add
      ((ih a (b + 1) (by omega)).smul contDiff_const)

/-- The continuous representative of the embedding is a representative of `u`. -/
lemma ncSP_val_ae_of_embedding {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (u : H k hδ) (hk : 2 ≤ k)
    {g : ℝ × ℝ → ℝ}
    (hg : dv (H.toSub u) ⟨(0, 0), mem_idx.2 (by omega)⟩ =ᵐ[cyl] g) :
    (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g :=
  (dv_idx0 (H.toSub u)).symm.trans hg

/-- **Chart-level Sobolev embedding `⋂_m H^{3+m,δ_m} ⊂ C^∞` on the open strip.**  If
`u ∈ H^{3,δ₀}` has, on every level `m`, an element of `H^{3+m,δ_m}` with the same `L²` class,
then `u` has a continuous representative which is `C^∞` on `ℝ × (0,1)`. -/
theorem ncSP_exists_smooth_rep {δ : ℕ → ℝ} (hδ : ∀ m, 0 ≤ δ m) (u : H 3 (hδ 0))
    (hu : ∀ m, ∃ w : H (3 + m) (hδ m), H.val w = H.val u) :
    ∃ φ : ℝ × ℝ → ℝ, Continuous φ ∧ ContDiffOn ℝ ∞ φ openStrip ∧
      (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] φ := by
  obtain ⟨g, hg, -⟩ := SobAlg.sobolev_embedding (hδ 0) u
  obtain ⟨hgc, hgae, -⟩ := hg 0 0 (by norm_num)
  have hae : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g 0 0 :=
    ncSP_val_ae_of_embedding u (by norm_num) hgae
  refine ⟨g 0 0, hgc, contDiffOn_infty.2 fun n => ?_, hae⟩
  obtain ⟨w, hw⟩ := hu n
  obtain ⟨g', hg', hd'⟩ := SobAlg.sobolev_embedding (hδ n) w
  have hc' : ∀ a b, a + b + 2 ≤ 3 + n → Continuous (g' a b) := fun a b h => (hg' a b h).1
  have hsm : ContDiff ℝ n (g' 0 0) :=
    ncSP_contDiff_of_embedding g' hc' hd' n 0 0 (by omega)
  have hae' : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] g' 0 0 :=
    ncSP_val_ae_of_embedding w (by omega) (hg' 0 0 (by omega)).2.1
  rw [hw] at hae'
  have heq : EqOn (g 0 0) (g' 0 0) openStrip :=
    eqOn_strip_of_ae hgc (hc' 0 0 (by omega)) (hae.symm.trans hae')
  exact hsm.contDiffOn.congr heq

end GWMemoir
