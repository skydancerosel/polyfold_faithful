import GWMemoir.P1BunG8

/-!
# The radius of the node models and the ball of gluing parameters of the splicing; the
Cauchy–Riemann section of a tree chart on all of `p1NO r`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (the filled
Cauchy–Riemann section over a chart, Propositions 4.7, 4.23, 4.25, pp. 101–121) and the splicing
of p. 31 with Definition 3.9 (p. 70: the set `O`).

On a tree chart `C` the filled section is defined for gluing parameters `‖a‖ < ntA0 C`, the least
of `1` and the radii of the node models `ntFiMod C j`; the splicing of the chart lives on
`‖a‖ < ntSpA1 C`.  Both radii are `glSmall` of a bound built from the same far bound of the atlas
(`ntFarSigma T.chartsOnto C.hG`, the far bound `ntSpFar C` of the splicing) and the neck starts
`s₀`:

* the radius of the node model at every node is `glSmall (2(σ + Σ|s₀| + 3))`,
* `ntSpA1 C = glSmall (2(|σ| + Σ|s₀| + 1) + 6)`,

and `glSmall` decreases in `|ρ|` (`p1gb9_glSmall_anti`).  Hence

* **`p1gb9_ntSpA1_le_ntA0`**: `ntSpA1 C ≤ ntA0 C` on every tree chart, so
  **`p1gb9_p1b3A_eq`**: `p1b3A C = ntSpA1 C`; the ball of the splicing is contained in the ball
  on which the filled section and its index are defined.

On `sphTree2`, with `ntSpA1 C = saA1` (`GWMemoir.p1gb8_saA1_eq`), the identification
`L = ℓ ⊕ ι` of `GWMemoir.P1BunG8` holds on all of `p1NO r` (`p1gb9_mem_iff`), with no restriction
`‖a‖ < α`:

* `p1gb9Base`: the base retraction of the tree chart conjugated by `L`, onto `p1NO r`;
* **`p1gb9_fredholm`**: the Cauchy–Riemann section `y ↦ (y, f′(L y))` over `p1NO r` is
  sc-Fredholm with tame germs;
* **`p1gb9_sphTree2`**: on the chart of `GWMemoir.nt_mainG_sphTree2`, for every smooth `e` with
  `NTDeNear C e 1` and every `0 < r ≤ ntIdxRad`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff isCutoff_stdCutoff)

/-! ## 1. The radii -/

/-- **`glSmall` decreases in `|ρ|`.** -/
theorem p1gb9_glSmall_anti {ρ ρ' : ℝ} (h : |ρ| ≤ |ρ'|) : glSmall ρ' ≤ glSmall ρ := by
  unfold glSmall
  refine min_le_min le_rfl ?_
  have h1 : 1 < |ρ| + Real.exp 1 + 1 := by linarith [abs_nonneg ρ, Real.exp_pos 1]
  have hl : 0 < Real.log (|ρ| + Real.exp 1 + 1) := Real.log_pos h1
  exact inv_anti₀ hl (Real.log_le_log (by linarith) (by linarith))

section Radii

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The radius of the node model at every node** is `glSmall (2(σ + Σ|s₀| + 3))`, `σ` the far
bound `ntSpFar C` of the splicing. -/
theorem p1gb9_ntFiMod_r (j : Fin T.k) :
    (ntFiMod C j).r = glSmall (2 * (ntSpFar C + ∑ i, |C.A.s0 i| + 3)) := rfl

/-- **The ball of the splicing lies in the ball of every node model**: `ntSpA1 C ≤ r⁽ʲ⁾`. -/
theorem p1gb9_ntSpA1_le_r (j : Fin T.k) : ntSpA1 C ≤ (ntFiMod C j).r := by
  rw [p1gb9_ntFiMod_r, ntSpA1, ntSpSig]
  refine p1gb9_glSmall_anti ?_
  have hs : 0 ≤ ∑ i, |C.A.s0 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF := abs_nonneg (ntSpFar C)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (|ntSpFar C| + ∑ i, |C.A.s0 i| + 1) + 6)]
  refine (abs_le.2 ⟨?_, ?_⟩)
  · linarith [neg_abs_le (ntSpFar C)]
  · linarith [le_abs_self (ntSpFar C)]

/-- **`ntSpA1 C ≤ ntA0 C`**: the splicing of the tree chart lives on gluing parameters on which
the filled section is defined. -/
theorem p1gb9_ntSpA1_le_ntA0 : ntSpA1 C ≤ ntA0 C := by
  refine (Finset.le_min'_iff _ _).2 fun y hy => ?_
  rcases Finset.mem_insert.1 hy with h | h
  · rw [h]; exact (ntSpA1_le_half C).trans (by norm_num)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact p1gb9_ntSpA1_le_r C j

/-- **The bound of the tree chart is the bound of its splicing**: `p1b3A C = ntSpA1 C`. -/
theorem p1gb9_p1b3A_eq : p1b3A C = ntSpA1 C :=
  min_eq_left (p1gb9_ntSpA1_le_ntA0 C)

end Radii

/-! ## 2. The two sets `O` on `sphTree2` -/

section Sets

variable (C : NTChart sphTree2 ntCentre2)
  (hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono)

/-- `saA1 ≤ p1b3A C` on the atlas `ntA2 C`. -/
lemma p1gb9_saA1_le : saA1 (p1nb_glueCharts C) ≤ p1b3A C := by
  rw [p1gb9_p1b3A_eq, p1gb8_saA1_eq]

/-- **The two sets `O` agree** under `L = ℓ ⊕ ι`: `y ∈ p1NO r ↔ L y ∈ p1b3O C r`. -/
theorem p1gb9_mem_iff (r : ℝ)
    (y : (parDom ℂ (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))) 0) :
    y ∈ p1gb8NO C r ↔ p1gtPar p1gb8ℓ (p1gb8ι C hE) 0 y ∈ p1b3O C r := by
  have h := p1gb8_mem_iff C hE le_rfl (p1gb9_saA1_le C) r y
  have hb : ‖(p1gtPar p1gb8ℓ (p1gb8ι C hE) 0 y).1‖ = ‖y.1‖ := p1gb8ℓ_norm y.1
  constructor
  · intro hy
    have hy1 : ‖y.1‖ < saA1 (p1nb_glueCharts C) := ((mem_p1NO _ _ _ _ _ _ _ _ _).1 hy).1
    exact (h.1 ⟨hy, hy1⟩).1
  · intro hy
    have hy1 : ‖y.1‖ < saA1 (p1nb_glueCharts C) := by
      rw [← hb]
      have : ‖(p1gtPar p1gb8ℓ (p1gb8ι C hE) 0 y).1‖ < p1b3A C := hy.1.1
      rwa [p1gb9_p1b3A_eq, ← p1gb8_saA1_eq] at this
    exact (h.2 ⟨hy, by change ‖(p1gtPar p1gb8ℓ (p1gb8ι C hE) 0 y).1‖ < _; rwa [hb]⟩).1

end Sets

/-! ## 3. The section on all of `p1NO r` -/

section Sec

variable (C : NTChart sphTree2 ntCentre2)
  (hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono)
  (hcap : NTNodeDiscs ntCentre2) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap)

/-- **The base retraction on `p1NO r`**: the retraction of the tree chart conjugated by
`L = ℓ ⊕ ι`, for the family `a ↦ ρ_{(a)}`. -/
abbrev p1gb9Base : P1BgBase (p1gb8NO C r) (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam C)) :=
  p1gb7Base p1gb8ℓ (p1gb8ι C hE) p1gb8ℓ_norm (p1gb9_mem_iff C hE r) (p1b3DB C hcap hrR)

variable {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}
  (hb : NTCapBall C (ntPtdRad C hcap)) (hDe : NTDeNear C e 1)

include hrR hb hDe in
/-- **`f′ ∘ L` lies in the fibres over `p1NO r`.** -/
theorem p1gb9_hgK :
    ∀ y ∈ p1gb8NO C r,
      (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam C)).P y.1 0
          ((ntFillG C hcap e ∘ p1gtPar p1gb8ℓ (p1gb8ι C hE) 0) y) =
        (ntFillG C hcap e ∘ p1gtPar p1gb8ℓ (p1gb8ι C hE) 0) y :=
  p1gb7_hgK p1gb8ℓ (ι := p1gb8ι C hE) (hℓ := p1gb8ℓ_norm) (hO := p1gb9_mem_iff C hE r)
    (p1b3_hgK C (p1b4_inFib C hcap hb hDe hrR))

/-- **Proposition 4.7 for `f′ ∘ L`** on the domain of `p1gb9Base`. -/
theorem p1gb9_h47 {n : ℤ} {dk dK : ℕ} (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    Prop_4_7 (p1gb9Base C hE hcap hrR).r.U (ntFillG C hcap e ∘ p1gtPar p1gb8ℓ (p1gb8ι C hE) 0) :=
  p1gb7_prop_4_7 p1gb8ℓ (p1b3DB C hcap hrR) (p1b3_h47 C hrR hmain)

include hb hDe in
/-- **`P1BgPoint` for `f′ ∘ L`** at every smooth point of `p1NO r`. -/
theorem p1gb9_point
    (he : ∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth)
    {n : ℤ} {dk dK : ℕ} (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    ∀ y ∈ p1gb8NO C r,
      y ∈ (parDom ℂ (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))).smooth →
      P1BgPoint (p1gb9Base C hE hcap hrR) (ntFillG C hcap e ∘ p1gtPar p1gb8ℓ (p1gb8ι C hE) 0)
        y := by
  have h47 := p1b3_h47 C hrR hmain
  have hin := p1b4_inputs C hcap hrR hb hDe (p1b4_tree_inputs C hcap hrR hb he hmain)
  intro y hy hys
  exact p1gb7_point p1gb8ℓ (p1b3DB C hcap hrR) h47.1 hys hy
    (p1b3_tree_point C hrR hmain hin _ ((p1gb9_mem_iff C hE r y).1 hy)
      ((p1gt_mem_smooth (p1gtPar p1gb8ℓ (p1gb8ι C hE))).1 hys))

/-- **The Cauchy–Riemann section of the tree chart, read on `p1NO r` ⊂ `ℂ ⊕ E_{u₀}`, is
sc-Fredholm with tame germs**: the section `y ↦ (y, f′(L y))` of the bundle with fibres
`ρ_{(a)}(F_c)` over all of `p1NO r`, under `E_c = E_{u₀}` and the hypotheses of
`GWMemoir.p1b4_tree_fredholm`. -/
theorem p1gb9_fredholm (hr : 0 < r)
    (he : ∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth)
    {n : ℤ} {dk dK : ℕ} (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    (p1bgBundle (p1n_isScRetract _ _ _ _ _ _ _ _ _ r)
        (p1NO0 (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
          (p1nb_sigDisc C) C.hδ0 isCutoff_stdCutoff hr)
        (p1gb9Base C hE hcap hrR)).IsScFredholmSection
        (p1bgSec (p1gb9_hgK C hE hcap hrR hb hDe)) ∧
      (p1bgBundle (p1n_isScRetract _ _ _ _ _ _ _ _ _ r)
        (p1NO0 (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
          (p1nb_sigDisc C) C.hδ0 isCutoff_stdCutoff hr)
        (p1gb9Base C hE hcap hrR)).IsScFredholmSectionTame
        (p1bgSec (p1gb9_hgK C hE hcap hrR hb hDe)) :=
  p1bg_isScFredholmSectionTame _ _ _ _ (p1gb9_h47 C hE hcap hrR hmain)
    (p1gb9_point C hE hcap hrR hb hDe he hmain)

end Sec

/-! ## 4. On the chart of `nt_mainG_sphTree2` -/

/-- **The ghost-bubble chart on `twoSpheres`, from the tree chart of `nt_mainG_sphTree2`, on all
of `p1NO r`**: there is a tree chart `C` on `sphTree2` (weights `nodeWeights`, `C.L = p1NLoc`)
with `E_c = E_{u₀}` and `NTCapBall`, such that for every smooth `e` with `NTDeNear C e 1` and
every `0 < r ≤ ntIdxRad`, the Cauchy–Riemann section `y ↦ (y, f′(L y))` over `p1NO r` (the
parameter space `ℂ ⊕ E_{u₀}` of the ghost-bubble chart on the atlas `ntA2 C`) is sc-Fredholm with
tame germs. -/
theorem p1gb9_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      ∃ (hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono)
        (hb : NTCapBall C (ntPtdRad C ntNodeDiscs_centre2)),
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        ∀ (hDe : NTDeNear C e 1) {r : ℝ} (hr : 0 < r)
          (hrR : r ≤ ntIdxRad C ntNodeDiscs_centre2),
          (p1bgBundle (p1n_isScRetract _ _ _ _ _ _ _ _ _ r)
              (p1NO0 (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
                (p1nb_sigDisc C) C.hδ0 isCutoff_stdCutoff hr)
              (p1gb9Base C hE ntNodeDiscs_centre2 hrR)).IsScFredholmSection
              (p1bgSec (p1gb9_hgK C hE ntNodeDiscs_centre2 hrR hb hDe)) ∧
            (p1bgBundle (p1n_isScRetract _ _ _ _ _ _ _ _ _ r)
              (p1NO0 (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
                (p1nb_sigDisc C) C.hδ0 isCutoff_stdCutoff hr)
              (p1gb9Base C hE ntNodeDiscs_centre2 hrR)).IsScFredholmSectionTame
              (p1bgSec (p1gb9_hgK C hE ntNodeDiscs_centre2 hrR hb hDe)) := by
  obtain ⟨C, hN, hL, -, hδ, ⟨hs, hσ⟩, hmain⟩ := nt_mainG_sphTree2
  have hσ1 : ∀ l, C.σ l = Sum.inl (pt 1) := fun l => by rw [hσ]; rfl
  have hE := p1nb_ntEu_eq C (l₀ := Fin.cast hs.symm 0) hσ1
  have hb := ntCapBall_p1NLoc C hL (ntPtdRad C ntNodeDiscs_centre2)
  exact ⟨C, hN, hL, hδ, hE, hb, fun he hDe _ hr hrR =>
    p1gb9_fredholm C hE _ hrR hb hDe hr he (hmain he)⟩

end GWMemoir
