import GWMemoir.P1BunG7
import Polyfold.Chapter2.TangentSpaceChartIndependent

/-!
# The Cauchy–Riemann section of a tree chart on `sphTree2` read on the parameter space
`ℂ ⊕ E_{u₀}` of the ghost-bubble chart of `twoSpheres`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (the bundle and
the filled Cauchy–Riemann section over a chart, Propositions 4.7, 4.23, 4.25, Theorem 4.6,
pp. 101–121) and the splicing of p. 31 with Definition 3.9 (p. 70: the set `O`), read through
the 2021 book, Definitions 3.1.4 and 3.1.16.

For a tree chart `C : NTChart sphTree2 ntCentre2` with `E_c = E_{u₀}` (all stabilization points
`e₁` of the first sphere, `GWMemoir.p1nb_ntEu_eq`), the parameter space `ℂ ⊕ E_{u₀}` of the
ghost-bubble chart of `twoSpheres` on the atlas `ntA2 C` (`p1NO`, the set `O` of the charts
`N_{s,j}` of `GWMemoir.P1Glob2Data` when `D.A = ntA2 C`) and the parameter space
`(Fin 1 → ℂ) ⊕ E_c` of the tree chart (`p1b3O`) are related by

* `p1gb8ℓ : ℂ ≃ (Fin 1 → ℂ)`, `a ↦ (a)`, norm preserving, and `p1gb8ι : E_{u₀} ≃ E_c`, the
  identity on the blocks (`ScBanach.subspaceIso`), norm preserving; `L = ℓ ⊕ ι`;
* **`p1gb8_mem_iff`**: on the ball `‖a‖ < α` with `α ≤ saA1` (the bound of `p1NO`) and
  `α ≤ p1b3A C` (the bound of `p1b3O`), `(a, η) ∈ p1NO r` exactly when `L(a, η) ∈ p1b3O C r`
  (`GWMemoir.p1nb_proj_fix_iff`: the two splicings have the same fixed points there).

The Cauchy–Riemann section of `GWMemoir.P1BunN4` (`f′ = ntFillG C hcap e` with the forms family
`ρ_a = p1b3Fam C`) composed with `L` is then a section of `p1bgBundle` over
`p1NO r ∩ {‖a‖ < α}`:

* **`p1gb8_fredholm`**: under the hypotheses of `GWMemoir.p1b4_tree_fredholm`, `E_c = E_{u₀}`
  and `0 < α ≤ min(saA1, p1b3A C)`, this section is sc-Fredholm with tame germs;
* **`p1gb8_sphTree2`**: on the chart of `GWMemoir.nt_mainG_sphTree2` (`E_c = E_{u₀}` holds
  there), for every smooth `e` with `NTDeNear C e 1`, every `0 < r ≤ ntIdxRad` and every such
  `α`.

On the atlas `ntA2 C` the bound `saA1` of `p1NO` is the bound `ntSpA1 C` of the splicing of the
tree chart (`p1gb8_saA1_eq`, by definition), and `p1b3A C = min(saA1, ntA0 C)`
(`p1gb8_p1b3A_eq`), `ntA0 C ≤ 1` the least radius of the node models of the chart (the gluing
parameters on which the filled section and its index are defined).  So the identification is on
`‖a‖ < α` with `α ≤ p1b3A C`, all of `p1NO r` when `saA1 ≤ ntA0 C`; no comparison of `saA1`
with the radii of the node models is available.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff isCutoff_stdCutoff)

/-! ## 1. The linear identification -/

/-- `ℂ ≃ (Fin 1 → ℂ)`, `a ↦ (a)` on the nodes of `sphTree2`. -/
def p1gb8ℓ : ℂ ≃L[ℝ] (Fin sphTree2.k → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a _ => a
      invFun := fun b => b p1nbJ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun b => funext fun j => by rw [p1nb_fin_eq j] }

lemma p1gb8ℓ_apply (a : ℂ) : p1gb8ℓ a = fun _ => a := rfl

lemma p1gb8ℓ_norm (a : ℂ) : ‖p1gb8ℓ a‖ = ‖a‖ := by
  have : Nonempty (Fin sphTree2.k) := ⟨p1nbJ⟩
  rw [p1gb8ℓ_apply, pi_norm_const]

section Iota

variable (C : NTChart sphTree2 ntCentre2)
  (hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono)

include hE in
/-- **`E_{u₀} ≃ E_c`**, the identity on the blocks, when `E_c = E_{u₀}`. -/
def p1gb8ι :
    ScIso (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) (ntEuSc C) :=
  ScBanach.subspaceIso (E := blocks C.A C.δ C.h0 C.hmono) (F := blocks C.A C.δ C.h0 C.hmono)
    _ _ (ScOperator.id _).isScOperator (fun v hv => by rw [hE]; exact hv)
    (ScOperator.id _).isScOperator (fun v hv => by rw [← hE]; exact hv)
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma p1gb8ι_val (v : (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) 0) :
    (p1gb8ι C hE 0 v).1 = v.1 :=
  ScBanach.coe_subspaceIso_zero _ _ _ _ _ _ _ _ v

lemma p1gb8ι_norm (v : (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) 0) :
    ‖p1gb8ι C hE 0 v‖ = ‖v‖ :=
  (p1nb_norm_sub _ _).trans ((congrArg norm (p1gb8ι_val C hE v)).trans (p1nb_norm_sub _ v).symm)

end Iota

/-! ## 2. The sets `O` on the ball `‖a‖ < α` -/

section Sets

variable (C : NTChart sphTree2 ntCentre2)
  (hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono)

/-- The set `O` of the ghost-bubble chart of `twoSpheres` on the atlas `ntA2 C`. -/
abbrev p1gb8NO (r : ℝ) :
    Set ((parDom ℂ (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))) 0) :=
  p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C)
    C.hδ0 isCutoff_stdCutoff r

variable {α : ℝ} (hαs : α ≤ saA1 (p1nb_glueCharts C)) (hαt : α ≤ p1b3A C)

include hαs hαt in
/-- **The two sets `O` agree on `‖a‖ < α`** under `L = ℓ ⊕ ι`. -/
theorem p1gb8_mem_iff (r : ℝ)
    (y : (parDom ℂ (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))) 0) :
    y ∈ p1gb8NO C r ∩ p1gb6Ball α ↔
      p1gtPar p1gb8ℓ (p1gb8ι C hE) 0 y ∈ p1b3O C r ∩ p1gb6Ball α := by
  have hb : ‖(p1gtPar p1gb8ℓ (p1gb8ι C hE) 0 y).1‖ = ‖y.1‖ := p1gb8ℓ_norm y.1
  have hn : ‖(p1gtPar p1gb8ℓ (p1gb8ι C hE) 0 y).2‖ = ‖y.2‖ := p1gb8ι_norm C hE y.2
  change (y ∈ p1gb8NO C r ∧ ‖y.1‖ < α) ↔
    ((p1gtPar p1gb8ℓ (p1gb8ι C hE) 0 y ∈ (p1b3Spl C).core ∧
      ‖(p1gtPar p1gb8ℓ (p1gb8ι C hE) 0 y).2‖ < r) ∧ ‖(p1gtPar p1gb8ℓ (p1gb8ι C hE) 0 y).1‖ < α)
  rw [hb, hn, mem_p1NO]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    have ha : ‖y.1‖ < ntSpA1 C := h4.trans_le (hαt.trans (min_le_left _ _))
    refine ⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩
    · change ‖p1gb8ℓ y.1‖ < p1b3A C
      rw [p1gb8ℓ_norm]; exact h4.trans_le hαt
    · exact (p1nb_proj_fix_iff C isCutoff_stdCutoff ha h1 (p1gb8ι C hE 0 y.2) y.2
        (p1gb8ι_val C hE y.2)).2 h2
  · rintro ⟨⟨⟨-, h2⟩, h3⟩, h4⟩
    have ha : ‖y.1‖ < ntSpA1 C := h4.trans_le (hαt.trans (min_le_left _ _))
    have h1 : ‖y.1‖ < saA1 (p1nb_glueCharts C) := h4.trans_le hαs
    exact ⟨⟨h1, (p1nb_proj_fix_iff C isCutoff_stdCutoff ha h1 (p1gb8ι C hE 0 y.2) y.2
      (p1gb8ι_val C hE y.2)).1 h2, h3⟩, h4⟩

end Sets

/-! ## 3. The section on `p1NO r ∩ {‖a‖ < α}` -/

section Sec

variable (C : NTChart sphTree2 ntCentre2)
  (hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono)
  (hcap : NTNodeDiscs ntCentre2) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap)
  {α : ℝ} (hαs : α ≤ saA1 (p1nb_glueCharts C)) (hαt : α ≤ p1b3A C)

/-- **The base retraction on `p1NO r ∩ {‖a‖ < α}`**: the retraction of the tree chart on
`‖a‖ < α`, conjugated by `L = ℓ ⊕ ι`, for the family `a ↦ ρ_{(a)}`. -/
abbrev p1gb8Base :
    P1BgBase (p1gb8NO C r ∩ p1gb6Ball α) (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam C)) :=
  p1gb7Base p1gb8ℓ (p1gb8ι C hE) p1gb8ℓ_norm (p1gb8_mem_iff C hE hαs hαt r)
    (p1gb6Res (p1b3DB C hcap hrR) α)

omit hαs hαt in
/-- `p1NO r ∩ {‖a‖ < α}` is an sc-smooth retract. -/
theorem p1gb8_isScRetract (r α : ℝ) :
    IsScRetract (parDom ℂ (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)))
      (univ ×ˢ univ) (p1gb8NO C r ∩ p1gb6Ball α) :=
  p1gb6_isScRetract (p1n_isScRetract _ _ _ _ _ _ _ _ _ r) α

omit hαs hαt in
/-- The centre `(0, 0)` of `p1NO r ∩ {‖a‖ < α}`. -/
def p1gb8O0 (hr : 0 < r) (hα0 : 0 < α) : ↥(p1gb8NO C r ∩ p1gb6Ball α) :=
  ⟨(0, 0), (p1NO0 (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
    (p1nb_sigDisc C) C.hδ0 isCutoff_stdCutoff hr).2, by
      change ‖(0 : ℂ)‖ < α; rw [norm_zero]; exact hα0⟩

variable {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}
  (hb : NTCapBall C (ntPtdRad C hcap)) (hDe : NTDeNear C e 1)

include hrR hαs hαt hb hDe in
/-- **`f′ ∘ L` lies in the fibres over `p1NO r ∩ {‖a‖ < α}`.** -/
theorem p1gb8_hgK :
    ∀ y ∈ p1gb8NO C r ∩ p1gb6Ball α,
      (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam C)).P y.1 0
          ((ntFillG C hcap e ∘ p1gtPar p1gb8ℓ (p1gb8ι C hE) 0) y) =
        (ntFillG C hcap e ∘ p1gtPar p1gb8ℓ (p1gb8ι C hE) 0) y :=
  p1gb7_hgK p1gb8ℓ (ι := p1gb8ι C hE) (hℓ := p1gb8ℓ_norm) (hO := p1gb8_mem_iff C hE hαs hαt r)
    fun x hx => p1b3_hgK C (p1b4_inFib C hcap hb hDe hrR) x hx.1

/-- **The Cauchy–Riemann section of the tree chart, read on `p1NO r ∩ {‖a‖ < α}` ⊂
`ℂ ⊕ E_{u₀}`, is sc-Fredholm with tame germs**: the section `y ↦ (y, f′(L y))` of the bundle
with fibres `ρ_{(a)}(F_c)`, under `E_c = E_{u₀}`, `0 < α ≤ min(saA1, p1b3A C)` and the hypotheses
of `GWMemoir.p1b4_tree_fredholm`. -/
theorem p1gb8_fredholm (hr : 0 < r) (hα0 : 0 < α)
    (he : ∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth)
    {n : ℤ} {dk dK : ℕ} (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    (p1bgBundle (p1gb8_isScRetract C r α) (p1gb8O0 C hr hα0)
        (p1gb8Base C hE hcap hrR hαs hαt)).IsScFredholmSection
        (p1bgSec (p1gb8_hgK C hE hcap hrR hαs hαt hb hDe)) ∧
      (p1bgBundle (p1gb8_isScRetract C r α) (p1gb8O0 C hr hα0)
        (p1gb8Base C hE hcap hrR hαs hαt)).IsScFredholmSectionTame
        (p1bgSec (p1gb8_hgK C hE hcap hrR hαs hαt hb hDe)) := by
  have h47 := p1b3_h47 C hrR hmain
  have hin := p1b4_inputs C hcap hrR hb hDe (p1b4_tree_inputs C hcap hrR hb he hmain)
  refine p1gb7_fredholm p1gb8ℓ (p1gb6Res (p1b3DB C hcap hrR) α) (p1gb8_isScRetract C r α)
    (p1gb8O0 C hr hα0) (fun x hx => p1b3_hgK C (p1b4_inFib C hcap hb hDe hrR) x hx.1)
    (p1gb6_prop_4_7_res h47) fun x hx hxs => ?_
  have hxU : x ∈ (p1gb6Res (p1b3DB C hcap hrR) α).r.U := by
    have : x ∈ (p1gb6Res (p1b3DB C hcap hrR) α).r.retract := by
      rw [(p1gb6Res (p1b3DB C hcap hrR) α).retract_eq]; exact hx
    exact (p1gb6Res (p1b3DB C hcap hrR) α).r.retract_subset this
  exact p1gb6_point_res h47.1 hxs hxU (p1b3_tree_point C hrR hmain hin x hx.1 hxs)

end Sec

/-! ## 4. On the chart of `nt_mainG_sphTree2` -/

/-- **The ghost-bubble chart on `twoSpheres`, from the tree chart of `nt_mainG_sphTree2`**:
there is a tree chart `C` on `sphTree2` (weights `nodeWeights`, `C.L = p1NLoc`) with
`E_c = E_{u₀}` and `NTCapBall`, such that for every smooth `e` with `NTDeNear C e 1` (e.g.
`e = 0`, `GWMemoir.p1b4_deNear_zero`), every `0 < r ≤ ntIdxRad` and every
`0 < α ≤ min(saA1, p1b3A C)`, the Cauchy–Riemann section `y ↦ (y, f′(L y))` over
`p1NO r ∩ {‖a‖ < α}` (the parameter space `ℂ ⊕ E_{u₀}` of the ghost-bubble chart on the atlas
`ntA2 C`) is sc-Fredholm with tame germs. -/
theorem p1gb8_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      ∃ (hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono)
        (hb : NTCapBall C (ntPtdRad C ntNodeDiscs_centre2)),
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        ∀ (hDe : NTDeNear C e 1) {r : ℝ} (hr : 0 < r)
          (hrR : r ≤ ntIdxRad C ntNodeDiscs_centre2) {α : ℝ} (hα0 : 0 < α)
          (hαs : α ≤ saA1 (p1nb_glueCharts C)) (hαt : α ≤ p1b3A C),
          (p1bgBundle (p1gb8_isScRetract C r α) (p1gb8O0 C hr hα0)
              (p1gb8Base C hE ntNodeDiscs_centre2 hrR hαs hαt)).IsScFredholmSection
              (p1bgSec (p1gb8_hgK C hE ntNodeDiscs_centre2 hrR hαs hαt hb hDe)) ∧
            (p1bgBundle (p1gb8_isScRetract C r α) (p1gb8O0 C hr hα0)
              (p1gb8Base C hE ntNodeDiscs_centre2 hrR hαs hαt)).IsScFredholmSectionTame
              (p1bgSec (p1gb8_hgK C hE ntNodeDiscs_centre2 hrR hαs hαt hb hDe)) := by
  obtain ⟨C, hN, hL, -, hδ, ⟨hs, hσ⟩, hmain⟩ := nt_mainG_sphTree2
  have hσ1 : ∀ l, C.σ l = Sum.inl (pt 1) := fun l => by rw [hσ]; rfl
  have hE := p1nb_ntEu_eq C (l₀ := Fin.cast hs.symm 0) hσ1
  have hb := ntCapBall_p1NLoc C hL (ntPtdRad C ntNodeDiscs_centre2)
  exact ⟨C, hN, hL, hδ, hE, hb, fun he hDe _ hr hrR _ hα0 hαs hαt =>
    p1gb8_fredholm C hE _ hrR hαs hαt hb hDe hr hα0 he (hmain he)⟩

/-- **The bound of `p1NO` on the atlas `ntA2 C` is the bound `ntSpA1 C` of the splicing of the
tree chart**: both are `glSmall (2σ + 6)` for the same far bound. -/
theorem p1gb8_saA1_eq (C : NTChart sphTree2 ntCentre2) :
    saA1 (p1nb_glueCharts C) = ntSpA1 C := rfl

/-- **The bound of the tree chart** is `min(saA1, ntA0 C)`: the condition `α ≤ saA1` follows
from `α ≤ p1b3A C`, and the two sets `O` agree on all of `p1NO r` once `saA1 ≤ ntA0 C`. -/
theorem p1gb8_p1b3A_eq (C : NTChart sphTree2 ntCentre2) :
    p1b3A C = min (saA1 (p1nb_glueCharts C)) (ntA0 C) := rfl

lemma p1gb8_hαs {C : NTChart sphTree2 ntCentre2} {α : ℝ} (hαt : α ≤ p1b3A C) :
    α ≤ saA1 (p1nb_glueCharts C) :=
  hαt.trans (min_le_left _ _)

/-- **The admissible `α` exist**: `α = p1b3A C`. -/
theorem p1gb8_exists_alpha (C : NTChart sphTree2 ntCentre2) :
    ∃ α, 0 < α ∧ α ≤ saA1 (p1nb_glueCharts C) ∧ α ≤ p1b3A C :=
  ⟨p1b3A C, p1b3A_pos C, p1gb8_hαs le_rfl, le_rfl⟩

end GWMemoir
