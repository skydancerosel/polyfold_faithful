import GWMemoir.NcQMain
import GWMemoir.NcGenProps

/-!
# A witness with a target manifold that is not a vector space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), for `sphere3` and the target manifold

  `Q = ℝ⁴ ∖ {e₃}`  (`qV`),

an open subset of `ℝ⁴` which is not convex (`qV_not_convex`), with:

* the restriction to `Q` of the almost complex structure `jR4` of `GWMemoir.ComplexTransport`,
  `J(y) = Φ J₀ Φ⁻¹` with `Φ = (1 0; y₂σ 1)`: compatible with `ω₀`, not constant, and not
  integrable at the point `0` of `Q` (`qV_nijenhuis`: its Nijenhuis tensor there, in the chart of
  `Q`, which is the identity, does not vanish);
* the local addition `ex(q, v) = q + v` on `‖v‖ < dist(q, e₃)` (`GWMemoir.ncQ_localAddition`);
* the centre `u(y) = y₀ e₂` of `GWMemoir.NcGenProps`, with values in `Q` (`qU`), whose component
  `u₂`, the one `J` depends on, is not constant.

**`ncQ_witness`**: an atlas and gluing data exist, and for them and `δ_n = n + 1` the conclusion
`GWMemoir.NcQProps` holds, with index `dim ℝ⁴ = 4`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- **The target `Q = ℝ⁴ ∖ {e₃}`.** -/
def qV : TopologicalSpace.Opens Euc4 :=
  ⟨{EuclideanSpace.single 3 1}ᶜ, isOpen_compl_singleton⟩

lemma mem_qV {w : Euc4} : w ∈ qV ↔ w ≠ EuclideanSpace.single 3 1 := Iff.rfl

lemma qV_compl_nonempty : ((qV : Set Euc4)ᶜ).Nonempty :=
  ⟨EuclideanSpace.single 3 1, fun h => h rfl⟩

/-- **`Q` is not convex**: `0, 2e₃ ∈ Q`, and their midpoint is `e₃`. -/
theorem qV_not_convex : ¬ Convex ℝ (qV : Set Euc4) := by
  intro h
  have h0 : (0 : Euc4) ∈ qV := mem_qV.2 fun e => by
    have := congrArg (fun v : Euc4 => v 3) e
    simp at this
  have h2 : (EuclideanSpace.single 3 2 : Euc4) ∈ qV := mem_qV.2 fun e => by
    have := congrArg (fun v : Euc4 => v 3) e
    norm_num at this
  have hm := h h0 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  apply mem_qV.1 hm
  ext i
  fin_cases i <;> simp

/-- **`J` is not integrable at the point `0` of `Q`**: on `Q` it is `jR4` (`ncQ_restrict_J`),
and the Nijenhuis tensor of `jR4` at `0` does not vanish. -/
theorem qV_nijenhuis :
    ∃ q : qV, (q : Euc4) = 0 ∧ (∀ w : qV, (ncQ_restrict jR4).J w = jR4.J w) ∧
      nijenhuisFlat jR4.J 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ≠ 0 :=
  ⟨⟨0, mem_qV.2 fun e => by
      have := congrArg (fun v : Euc4 => v 3) e
      simp at this⟩, rfl, fun _ => rfl, nijenhuisFlat_jR4_ne_zero⟩

/-- **The centre** `u(y) = y₀ e₂`, with values in `Q`. -/
def qU (y : sphere3.S) : qV :=
  ⟨ncGenU y, mem_qV.2 fun e => by
    have := congrArg (fun v : Euc4 => v 3) e
    simp [ncGenU] at this⟩

theorem contMDiff_qU : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ qU := fun y => by
  rw [ncQ_contMDiffAt_iff]
  exact contMDiff_ncGenU y

/-- The component `u₂` of the centre is not constant. -/
theorem qU_two_nonconst :
    (qU (show sphere3.S from pt 0) : Euc4) 2 ≠ (qU (show sphere3.S from pt 1) : Euc4) 2 :=
  ncGenU_two_nonconst

lemma finrank_euc4_q : Module.finrank ℝ Euc4 = 4 := finrank_euclideanSpace_fin

/-- **Witness**: for `Q = ℝ⁴ ∖ {e₃}` (open, not convex), the restriction of `jR4` (not integrable
at `0 ∈ Q`), `ex = +` and the centre `u(y) = y₀ e₂` (with `u₂` not constant), an atlas and gluing
data exist, and for them and `δ_n = n + 1` Propositions 4.7, 4.25, 4.23 and 4.8 hold in memoir
form on a ball, for `f_u(η) = Γ(ex_u η, u)⁻¹ ∂̄_J(ex_u η)`, with linearizations at the smooth
points sc-Fredholm of index `dim ℝ⁴ = 4` and regularizing (`GWMemoir.NcQProps`). -/
theorem ncQ_witness :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (_ : GlueData A),
      ¬ Convex ℝ (qV : Set Euc4) ∧
      (qU (show sphere3.S from pt 0) : Euc4) 2 ≠ (qU (show sphere3.S from pt 1) : Euc4) 2 ∧
      NcQProps qV qV_compl_nonempty (ncQ_restrict jR4) qU A ncFull_δ ncFull_δ_nonneg
        ncFull_δ_mono ∧
      Module.finrank ℝ Euc4 = 4 := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := Euc4) (0 : Euc4)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, G, qV_not_convex, qU_two_nonconst,
    ncQ_memoir_props_restrict G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_qU
      qV_compl_nonempty jR4 ncFull_δ_pos, finrank_euc4_q⟩

end GWMemoir
