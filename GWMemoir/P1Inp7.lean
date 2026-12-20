import GWMemoir.P1Inp6

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the nodal families of the compactness input
from the classes of the zeros

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Remark 4.10 (compactness), for the polyfold of a family `D : P1GData2` (`GWMemoir.P1Inp2`).

The families `Θ_N`, `Θ_T`, `Θ_C` of `P1CptFamilies` are taken to be the classes of the zeros with
the prescribed marked values:

* `p1insThN s m z`: the class of a zero `x` with `p1cptNP s (ev x) = p1cmNTrip m z`;
* `p1insThT i j λ z`: the class of a zero `x` with `ev x = p1cmTCfg i j λ z` and, for `a = 0`, an
  object of the class of `x` in the normal form `P1ClsTNF` at `D₁₂₃` with this `κ`;
* `p1insThC m i j z`: the class of a zero `x` with `p1cptCP m (ev x) = p1cmCTrip i j z` and, for
  `a₁ = 0`, an object of the class of `x` in the corner normal form `P1ClsC0NF` with this `a₂`

(a fixed class when there is no such zero).  Off the nodal parameters (`a ≠ 0` for `N_s` and
`T_λ`, `a₁ a₂ ≠ 0` at the corners) the configuration has three distinct values, the zero
`(sm, (p, 0))` of the smooth chart has these values, and by the uniqueness of the classes of
zeros with given marked values off the small diagonal (`p1cls_uniq`, from the normal forms
`P1InpNF`) the family is `Θ_sm` composed with a continuous map into `Conf₃`.  So the solution
fields, the normal forms `hTn`, `hCn` and the continuity hold there, and what is left is the
nodal part `P1InsNodal`:

* zeros whose marked values have exactly two equal entries (`exN`), and zeros over the small
  diagonal in the normal forms at `D₁₂₃` (`exT`) and at the corners over `a₁ = 0` (`exC`);
* continuity of the classes at the nodal parameters (`contN`, `contT`, `contC`).

## Main results

* `p1insNPinv`, `p1insCPinv`: the inverse orders; `p1ins_NTrip_mem`, `p1ins_TCfg_mem`,
  `p1ins_CTrip_mem`: the configurations off the nodal parameters lie in `Conf₃`;
  `p1ins_continuousAt_NTrip`, `p1ins_continuousAt_TCfg`, `p1ins_continuousAt_CTrip`.
* `p1insThN`, `p1insThT`, `p1insThC`; `p1ins_thN_eq_sm`, `p1ins_thT_eq_sm`, `p1ins_thC_eq_sm`:
  off the nodal parameters they are `Θ_sm` of the configuration;
* `p1ins_uniq` (`p1cls_uniq` from `P1InpNF`), `p1ins_cls_eq_sm`; `p1ins_thN_contAt`,
  `p1ins_thT_contAt`, `p1ins_thC_contAt`: continuity off the nodal parameters;
* **`P1InsNodal`**; `p1ins_cont_n`, `p1ins_cont_t`, `p1ins_cont_c`, `p1ins_sol_n`,
  `p1ins_sol_t`, `p1ins_sol_c`, `p1ins_hTn`, `p1ins_hCn`: the fields of `P1CptFamilies`, and
  **`p1ins_cptFamilies`**: `P1CptFamilies` from `P1InsNodal` and `P1InpNF`;
* **`p1ins_nodal_of_families`**: `P1InsNodal` follows from any families with the fields of
  `P1CptFamilies` (`Θ_N`, `Θ_T`, `Θ_C`, continuity, solutions, `hTn`, `hCn`) and `P1InpNF`: the
  input is weaker than the one of `GWMemoir.memoir_theorem_1_12_p1_inr`;
* **`memoir_theorem_1_12_p1_ins`**: `memoir_theorem_1_12_p1_inr` with the families, their
  solution fields, `hTn`, `hCn` and continuity off the nodal parameters discharged; the
  compactness input is `P1InsNodal`.

## The nodal part

At a nodal parameter the class has to be read in a chart of the family `D` whose centre `c_j`
differs from the centre `Q` of the parametrization.  For `N_s`, the chart object at
`x = (a, η)` is `M_{c_j} ∘ ⊕_a exp_{u₀}(η)`, and the holomorphic object of the parameter
`(k, q, a)` is `M_Q ∘ (glued identity of S_a)` (`GWMemoir.p1cm_N_chart_cfg`).  With
`g = M_{c_j}⁻¹ ∘ M_Q` (fixing `e₁`), the section `η = π_a(ζ_g + τ_g(c(a)))` with
`ζ_g = p1ncExt (y ↦ ex_y⁻¹(g y))` (an element of `E_{u₀}` by `GWMemoir.p1nc_exists_field`) and
`τ_g` the ghost reading of `Φ_g(z) = φ(g(χ⁻¹ z))` (`GWMemoir.etaG`) has, on the neck, the same
value `g(y)` on both sides of the gluing, so `⊕_a exp_{u₀}(η) = g ∘ (glued identity)` with no
correction of the convex combination.  What this needs beyond the library: continuity of
`g ↦ ζ_g` into `E_{u₀}` (the neck block of the main side, a parametric version of
`GWMemoir.smoothBlocks2L`), the glued map of `x(a)` as the glued identity, the analogous
constructions for `T_λ` and the corners, and a covering of the nodal strata by charts of `D`
with these transports.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The inverse orders -/

/-- The inverse of the order `p1cptNP s`. -/
def p1insNPinv (s : Fin 3) (q : S2 × S2 × S2) : S2 × S2 × S2 :=
  if s = 0 then (q.2.1, q.2.2, q.1) else if s = 1 then (q.2.1, q.1, q.2.2) else q

lemma p1ins_NP_inv (s : Fin 3) (q : S2 × S2 × S2) : p1cptNP s (p1insNPinv s q) = q := by
  fin_cases s <;> rfl

lemma p1ins_continuous_NPinv (s : Fin 3) : Continuous (p1insNPinv s) := by
  fin_cases s
  · exact (continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
  · exact (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  · exact continuous_id

lemma p1ins_NP_mem (s : Fin 3) {q : S2 × S2 × S2} (hq : q ∈ p1Conf3) :
    p1cptNP s q ∈ p1Conf3 := by
  obtain ⟨h1, h2, h3⟩ := hq
  fin_cases s
  · exact ⟨fun e => h2 e.symm, fun e => h3 e.symm, h1⟩
  · exact ⟨fun e => h1 e.symm, h3, h2⟩
  · exact ⟨h1, h2, h3⟩

lemma p1ins_NPinv_mem (s : Fin 3) {q : S2 × S2 × S2} (hq : q ∈ p1Conf3) :
    p1insNPinv s q ∈ p1Conf3 := by
  obtain ⟨h1, h2, h3⟩ := hq
  fin_cases s
  · exact ⟨h3, fun e => h1 e.symm, fun e => h2 e.symm⟩
  · exact ⟨fun e => h1 e.symm, h3, h2⟩
  · exact ⟨h1, h2, h3⟩

/-- The inverse of the order `p1cptCP m`. -/
def p1insCPinv (m : Fin 3) (q : S2 × S2 × S2) : S2 × S2 × S2 :=
  if m = 0 then (q.1, q.2.2, q.2.1) else if m = 1 then (q.2.1, q.1, q.2.2) else
    (q.2.1, q.2.2, q.1)

lemma p1ins_CP_inv (m : Fin 3) (q : S2 × S2 × S2) : p1cptCP m (p1insCPinv m q) = q := by
  fin_cases m <;> rfl

lemma p1ins_continuous_CPinv (m : Fin 3) : Continuous (p1insCPinv m) := by
  fin_cases m
  · exact continuous_fst.prodMk
      ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))
  · exact (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  · exact (continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst)

lemma p1ins_CP_mem (m : Fin 3) {q : S2 × S2 × S2} (hq : q ∈ p1Conf3) :
    p1cptCP m q ∈ p1Conf3 := by
  obtain ⟨h1, h2, h3⟩ := hq
  fin_cases m
  · exact ⟨h2, h1, fun e => h3 e.symm⟩
  · exact ⟨fun e => h1 e.symm, h3, h2⟩
  · exact ⟨fun e => h2 e.symm, fun e => h3 e.symm, h1⟩

lemma p1ins_CPinv_mem (m : Fin 3) {q : S2 × S2 × S2} (hq : q ∈ p1Conf3) :
    p1insCPinv m q ∈ p1Conf3 := by
  obtain ⟨h1, h2, h3⟩ := hq
  fin_cases m
  · exact ⟨h2, h1, fun e => h3 e.symm⟩
  · exact ⟨fun e => h1 e.symm, h3, h2⟩
  · exact ⟨h3, fun e => h1 e.symm, fun e => h2 e.symm⟩

/-- The small diagonal is fixed by the orders. -/
lemma p1ins_NP_diag_iff (s : Fin 3) (p : S2 × S2 × S2) :
    P1cmDiag (p1cptNP s p) ↔ P1cmDiag p := by
  obtain ⟨a, b, c⟩ := p
  rcases p1cm_NP_cases s with h | h | h <;> rw [h] <;> simp only [P1cmDiag] <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by grind, by grind⟩

lemma p1ins_CP_diag_iff (m : Fin 3) (p : S2 × S2 × S2) :
    P1cmDiag (p1cptCP m p) ↔ P1cmDiag p := by
  obtain ⟨a, b, c⟩ := p
  rcases p1cm_CP_cases m with h | h | h <;> rw [h] <;> simp only [P1cmDiag] <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by grind, by grind⟩

/-! ## 2. The configurations off the nodal parameters -/

lemma p1ins_mob_chi_ne {x : S2 × S2 × S2} (hx : x ∈ p1Conf3) {w w' : ℂ} (h : w ≠ w') :
    p1cfMob x (nodeU_chart.symm w) ≠ p1cfMob x (nodeU_chart.symm w') := fun e =>
  h (nodeU_chart_symm_injective (p1cpt_mob_injective hx e))

lemma p1ins_norm_cc {a : ℂ} (ha : ‖a‖ < 1 / 2) : ‖nodeDef212_cc a‖ < 1 / 4 :=
  p1cpt_norm_cc_lt ha

lemma p1ins_ne_of_small {w w' : ℂ} (hw : ‖w‖ < 1 / 4) (hw' : ‖w'‖ = 1) : w ≠ w' := by
  rintro rfl; linarith

/-- **`N_s` off `a = 0`**: the configuration `p1cmNTrip m z` has three distinct values. -/
theorem p1ins_NTrip_mem {m : Fin 3} {z : S2 × S2 × ℂ} (hz : P1cmNDom m z) (ha : z.2.2 ≠ 0) :
    p1cmNTrip m z ∈ p1Conf3 := by
  obtain ⟨hQ, hn⟩ := hz
  set c := nodeDef212_cc z.2.2 with hc
  have hc0 : c ≠ 0 := nodeDef212_cc_ne_zero ha
  have hcn : ‖c‖ < 1 / 4 := p1ins_norm_cc hn
  have hk : p1cfMob (z.1, pt m, z.2.1) (nodeU_chart.symm 1) = z.1 := by
    rw [nodeSa_chi_symm_one]; exact (p1cpt_mob_pt _ hQ).1
  refine ⟨?_, ?_, ?_⟩
  · change z.1 ≠ p1cfMob (z.1, pt m, z.2.1) (nodeU_chart.symm c)
    intro e
    exact p1ins_mob_chi_ne hQ (p1ins_ne_of_small hcn norm_one).symm (hk.trans e)
  · change z.1 ≠ p1cfMob (z.1, pt m, z.2.1) (nodeU_chart.symm (-Complex.I * c))
    intro e
    refine p1ins_mob_chi_ne hQ (p1ins_ne_of_small ?_ norm_one).symm (hk.trans e)
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hcn
  · refine p1ins_mob_chi_ne hQ fun e => hc0 ?_
    have h2 : (1 + Complex.I) * c = 0 := by linear_combination e
    rcases mul_eq_zero.1 h2 with h | h
    · exfalso
      have := congrArg Complex.re h
      simp at this
    · exact h

/-- **`T_λ` off `a = 0`**: the configuration `p1cmTCfg i j λ z` has three distinct values. -/
theorem p1ins_TCfg_mem {i j : Fin 3} {l : ℂ} {z : S2 × ℂ × ℂ} (hz : P1cmTDom i j l z)
    (ha : z.2.1 ≠ 0) : p1cmTCfg i j l z ∈ p1Conf3 := by
  obtain ⟨hQ, -, hL⟩ := hz
  have hl := p1tco_lam_ne_zero hL
  have hκ0 : z.2.2 ≠ 0 := hL.1
  have hκ1 : z.2.2 ≠ 1 := hL.2.1
  set c := nodeDef212_cc z.2.1 with hc
  have hc0 : c ≠ 0 := nodeDef212_cc_ne_zero ha
  have hq : p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm 0) = z.1 := by
    rw [nodeSa_chi_symm_zero]; exact (p1cpt_mob_pt _ hQ).2.2
  refine ⟨?_, ?_, ?_⟩
  · change p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm (c / l)) ≠ z.1
    intro e
    exact p1ins_mob_chi_ne hQ (div_ne_zero hc0 hl) (e.trans hq.symm)
  · change p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm (c / l)) ≠
      p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm (c / (l * z.2.2)))
    refine p1ins_mob_chi_ne hQ fun e => hκ1 ?_
    have e' : c / l * z.2.2 = c / l := by
      calc c / l * z.2.2 = c / (l * z.2.2) * z.2.2 := by rw [e]
        _ = c / l := by field_simp
    have hcl : c / l ≠ 0 := div_ne_zero hc0 hl
    exact (mul_eq_left₀ hcl).1 e'
  · change z.1 ≠ p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm (c / (l * z.2.2)))
    intro e
    exact p1ins_mob_chi_ne hQ (div_ne_zero hc0 (mul_ne_zero hl hκ0)).symm (hq.trans e)

/-- **The corners off `a₁ a₂ = 0`**: the configuration `p1cmCTrip i j z` has three distinct
values. -/
theorem p1ins_CTrip_mem {i j : Fin 3} {z : S2 × ℂ × ℂ} (hz : P1cmCDom i j z)
    (h1 : z.2.1 ≠ 0) (h2 : z.2.2 ≠ 0) : p1cmCTrip i j z ∈ p1Conf3 := by
  obtain ⟨hQ, hn1, hn2⟩ := hz
  set c₁ := nodeDef212_cc z.2.1 with hc₁
  set c₂ := nodeDef212_cc z.2.2 with hc₂
  have hc1 : c₁ ≠ 0 := nodeDef212_cc_ne_zero h1
  have hc2 : c₂ ≠ 0 := nodeDef212_cc_ne_zero h2
  have hn : ‖c₂‖ < 1 / 4 := p1ins_norm_cc hn2
  have hc21 : c₂ ≠ 1 := p1ins_ne_of_small hn norm_one
  have hc2I : c₂ ≠ Complex.I := p1ins_ne_of_small hn Complex.norm_I
  refine ⟨?_, ?_, ?_⟩
  · refine p1ins_mob_chi_ne hQ fun e => hc21 ?_
    exact ((mul_eq_left₀ hc1).1 e.symm)
  · refine p1ins_mob_chi_ne hQ fun e => hc2I ?_
    have e' : c₁ * (-Complex.I * c₂) = c₁ * 1 := by linear_combination -e
    have := mul_left_cancel₀ hc1 e'
    have h3 : c₂ = Complex.I := by
      have h4 : -Complex.I * c₂ * Complex.I = 1 * Complex.I := by rw [this]
      have h5 : -Complex.I * c₂ * Complex.I = c₂ := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [h5, one_mul] at h4; exact h4
    exact h3
  · refine p1ins_mob_chi_ne hQ fun e => ?_
    have h2' : (1 + Complex.I) * (c₁ * c₂) = 0 := by linear_combination e
    rcases mul_eq_zero.1 h2' with h | h
    · have := congrArg Complex.re h
      simp at this
    · exact mul_ne_zero hc1 hc2 h

/-- **The corners off `a₁ = 0`** are off the small diagonal. -/
theorem p1ins_CTrip_not_diag {i j : Fin 3} {z : S2 × ℂ × ℂ} (hz : P1cmCDom i j z)
    (h1 : z.2.1 ≠ 0) : ¬ P1cmDiag (p1cmCTrip i j z) := by
  obtain ⟨hQ, -, hn2⟩ := hz
  have hc1 : nodeDef212_cc z.2.1 ≠ 0 := nodeDef212_cc_ne_zero h1
  have hn : ‖nodeDef212_cc z.2.2‖ < 1 / 4 := p1ins_norm_cc hn2
  rintro ⟨e, -⟩
  refine p1ins_mob_chi_ne hQ (fun e' => p1ins_ne_of_small hn norm_one ?_) e
  exact (mul_eq_left₀ hc1).1 e'

/-- **`N_s` is off the small diagonal** on its whole domain. -/
theorem p1ins_NTrip_not_diag {m : Fin 3} {z : S2 × S2 × ℂ} (hz : P1cmNDom m z) :
    ¬ P1cmDiag (p1cmNTrip m z) := by
  by_cases ha : z.2.2 = 0
  · obtain ⟨k, q, a⟩ := z
    change a = 0 at ha
    subst ha
    rw [p1cm_NTrip_zero m hz.1]
    rintro ⟨e, -⟩
    exact hz.1.2.1 e.symm
  · exact p1cm_not_diag_of_conf (p1ins_NTrip_mem hz ha)

/-! ## 3. Continuity of the configurations -/

lemma p1ins_continuousAt_mobChi {X : Type*} [TopologicalSpace X] {f : X → S2 × S2 × S2}
    {g : X → ℂ} {x₀ : X} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    (h : f x₀ ∈ p1Conf3) :
    ContinuousAt (fun x => p1cfMob (f x) (nodeU_chart.symm (g x))) x₀ := by
  have hm := p1cf_continuousAt_mob h (nodeU_chart.symm (g x₀))
  exact ContinuousAt.comp (g := fun q : (S2 × S2 × S2) × S2 => p1cfMob q.1 q.2)
    (f := fun x => (f x, nodeU_chart.symm (g x))) hm
    (hf.prodMk (p1cf_continuous_chiSymm.continuousAt.comp hg))

theorem p1ins_continuousAt_NTrip {m : Fin 3} {z₀ : S2 × S2 × ℂ}
    (hz : (z₀.1, pt m, z₀.2.1) ∈ p1Conf3) : ContinuousAt (p1cmNTrip m) z₀ := by
  have hf : ContinuousAt (fun z : S2 × S2 × ℂ => (z.1, (pt m : S2), z.2.1)) z₀ :=
    (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_fst.comp continuous_snd))).continuousAt
  have hc : Continuous fun z : S2 × S2 × ℂ => nodeDef212_cc z.2.2 :=
    nodeDef212_continuous_cc.comp (continuous_snd.comp continuous_snd)
  exact continuous_fst.continuousAt.prodMk
    ((p1ins_continuousAt_mobChi hf hc.continuousAt hz).prodMk
      (p1ins_continuousAt_mobChi hf (continuous_const.mul hc).continuousAt hz))

theorem p1ins_continuousAt_TCfg {i j : Fin 3} {l : ℂ} {z₀ : S2 × ℂ × ℂ}
    (hz : (pt i, pt j, z₀.1) ∈ p1Conf3) (hlk : l * z₀.2.2 ≠ 0) :
    ContinuousAt (p1cmTCfg i j l) z₀ := by
  have hf : ContinuousAt (fun z : S2 × ℂ × ℂ => ((pt i : S2), (pt j : S2), z.1)) z₀ :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_fst)).continuousAt
  have hc : Continuous fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.1 :=
    nodeDef212_continuous_cc.comp (continuous_fst.comp continuous_snd)
  have h3 : ContinuousAt (fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.1 / (l * z.2.2)) z₀ :=
    hc.continuousAt.div (continuous_const.mul (continuous_snd.comp continuous_snd)).continuousAt
      hlk
  exact (p1ins_continuousAt_mobChi hf (hc.div_const l).continuousAt hz).prodMk
    (continuous_fst.continuousAt.prodMk (p1ins_continuousAt_mobChi hf h3 hz))

theorem p1ins_continuousAt_CTrip {i j : Fin 3} {z₀ : S2 × ℂ × ℂ}
    (hz : (pt i, pt j, z₀.1) ∈ p1Conf3) : ContinuousAt (p1cmCTrip i j) z₀ := by
  have hf : ContinuousAt (fun z : S2 × ℂ × ℂ => ((pt i : S2), (pt j : S2), z.1)) z₀ :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_fst)).continuousAt
  have hc1 : Continuous fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.1 :=
    nodeDef212_continuous_cc.comp (continuous_fst.comp continuous_snd)
  have hc2 : Continuous fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.2 :=
    nodeDef212_continuous_cc.comp (continuous_snd.comp continuous_snd)
  exact (p1ins_continuousAt_mobChi hf hc1.continuousAt hz).prodMk
    ((p1ins_continuousAt_mobChi hf (hc1.mul hc2).continuousAt hz).prodMk
      (p1ins_continuousAt_mobChi hf (continuous_const.mul (hc1.mul hc2)).continuousAt hz))

/-! ## 4. The families as classes of zeros -/

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
local notation "ThS" => p1inpThetaS D In h322 N hT

/-- **The family `Θ_N`**: the class of a zero `x` with `p1cptNP s (ev x) = p1cmNTrip m z`
(`Θ_sm(p1cmNTrip m z)` when there is none). -/
def p1insThN (s m : Fin 3) (z : S2 × S2 × ℂ) : (SA).X.OrbitSpace := by
  classical
  exact if h : ∃ x ∈ ZS, p1cptNP s (EVc x) = p1cmNTrip m z then (SA).X.π h.choose
    else ThS (p1cmNTrip m z)

/-- **The family `Θ_T`**: the class of a zero `x` with `ev x = p1cmTCfg i j λ z` and, for
`a = 0`, an object of its class in the normal form at `D₁₂₃` with this `κ`. -/
def p1insThT (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ) : (SA).X.OrbitSpace := by
  classical
  exact if h : ∃ x ∈ ZS, EVc x = p1cmTCfg i j l z ∧ (z.2.1 = 0 →
      ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧ ∃ (hκ : P1TripLam l z.2.2) (b : p1Conf3),
        p1Pt b 2 = z.1 ∧ P1ClsTNF (LB y) l z.2.2 hκ b) then (SA).X.π h.choose
    else ThS (p1cmTCfg i j l z)

/-- **The family `Θ_C`**: the class of a zero `x` with `p1cptCP m (ev x) = p1cmCTrip i j z`
and, for `a₁ = 0`, an object of its class in the corner normal form over `a₁ = 0` with this
`a₂`. -/
def p1insThC (m i j : Fin 3) (z : S2 × ℂ × ℂ) : (SA).X.OrbitSpace := by
  classical
  exact if h : ∃ x ∈ ZS, p1cptCP m (EVc x) = p1cmCTrip i j z ∧ (z.2.1 = 0 →
      ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧ ∃ b : p1Conf3,
        p1Pt b 2 = z.1 ∧ P1ClsC0NF (LB y) m z.2.2 b) then (SA).X.π h.choose
    else ThS (p1cmCTrip i j z)

section Spec

variable {D In h322 N hT k' δ'}

theorem p1ins_thN_spec {s m : Fin 3} {z : S2 × S2 × ℂ}
    (h : ∃ x ∈ ZS, p1cptNP s (EVc x) = p1cmNTrip m z) :
    ∃ x ∈ ZS, (SA).X.π x = p1insThN D In h322 N hT k' δ' s m z ∧
      p1cptNP s (EVc x) = p1cmNTrip m z := by
  refine ⟨h.choose, h.choose_spec.1, ?_, h.choose_spec.2⟩
  unfold p1insThN
  rw [dif_pos h]

theorem p1ins_thT_spec {i j : Fin 3} {l : ℂ} {z : S2 × ℂ × ℂ}
    (h : ∃ x ∈ ZS, EVc x = p1cmTCfg i j l z ∧ (z.2.1 = 0 →
      ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧ ∃ (hκ : P1TripLam l z.2.2) (b : p1Conf3),
        p1Pt b 2 = z.1 ∧ P1ClsTNF (LB y) l z.2.2 hκ b)) :
    ∃ x ∈ ZS, (SA).X.π x = p1insThT D In h322 N hT k' δ' i j l z ∧
      EVc x = p1cmTCfg i j l z ∧ (z.2.1 = 0 →
      ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧ ∃ (hκ : P1TripLam l z.2.2) (b : p1Conf3),
        p1Pt b 2 = z.1 ∧ P1ClsTNF (LB y) l z.2.2 hκ b) := by
  refine ⟨h.choose, h.choose_spec.1, ?_, h.choose_spec.2⟩
  unfold p1insThT
  rw [dif_pos h]

theorem p1ins_thC_spec {m i j : Fin 3} {z : S2 × ℂ × ℂ}
    (h : ∃ x ∈ ZS, p1cptCP m (EVc x) = p1cmCTrip i j z ∧ (z.2.1 = 0 →
      ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧ ∃ b : p1Conf3,
        p1Pt b 2 = z.1 ∧ P1ClsC0NF (LB y) m z.2.2 b)) :
    ∃ x ∈ ZS, (SA).X.π x = p1insThC D In h322 N hT k' δ' m i j z ∧
      p1cptCP m (EVc x) = p1cmCTrip i j z ∧ (z.2.1 = 0 →
      ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧ ∃ b : p1Conf3,
        p1Pt b 2 = z.1 ∧ P1ClsC0NF (LB y) m z.2.2 b) := by
  refine ⟨h.choose, h.choose_spec.1, ?_, h.choose_spec.2⟩
  unfold p1insThC
  rw [dif_pos h]

end Spec

/-! ## 5. Uniqueness and the smooth zeros -/

/-- **Two zeros with the same marked values off the small diagonal have the same class**, from
the normal forms of the zeros (`p1cls_uniq`). -/
theorem p1ins_uniq (hnf : P1InpNF D In h322 N hT k' δ') :
    ∀ x ∈ ZS, ∀ y ∈ ZS, EVc x = EVc y → ¬ P1cmDiag (EVc x) → (SA).X.π x = (SA).X.π y :=
  p1cls_uniq (p1inp_labelReflIso D)
    (fun x hx => (hnf x hx).imp_right fun h => (p1cls_ev_eq x).symm ▸ p1cls_DNF_diag h)

/-- **A zero with values `p ∈ Conf₃` has the class `Θ_sm(p)`.** -/
theorem p1ins_cls_eq_sm (hnf : P1InpNF D In h322 N hT k' δ') {x : (SA).Obj} (hx : x ∈ ZS)
    {p : S2 × S2 × S2} (hp : p ∈ p1Conf3) (hev : EVc x = p) : (SA).X.π x = ThS p := by
  obtain ⟨y, hy, hπ, hev'⟩ := p1inpThetaS_sol D In h322 N hT k' δ' p hp
  rw [← hπ]
  exact p1ins_uniq D In h322 N hT k' δ' hnf x hx y hy (hev.trans hev'.symm)
    (hev ▸ p1cm_not_diag_of_conf hp)

/-- **`Θ_N` off `a = 0`** is `Θ_sm` of the configuration in the order `(p1cptNP s)⁻¹`. -/
theorem p1ins_thN_eq_sm (hnf : P1InpNF D In h322 N hT k' δ') {s m : Fin 3}
    {z : S2 × S2 × ℂ} (hz : P1cmNDom m z) (ha : z.2.2 ≠ 0) :
    p1insThN D In h322 N hT k' δ' s m z = ThS (p1insNPinv s (p1cmNTrip m z)) := by
  have hP := p1ins_NPinv_mem s (p1ins_NTrip_mem hz ha)
  obtain ⟨y, hy, -, hev⟩ := p1inpThetaS_sol D In h322 N hT k' δ' _ hP
  obtain ⟨x, hx, hπ, hevx⟩ := p1ins_thN_spec (D := D) (In := In) (h322 := h322) (N := N)
    (hT := hT) (k' := k') (δ' := δ') (s := s) ⟨y, hy, by rw [hev, p1ins_NP_inv]⟩
  rw [← hπ]
  refine p1ins_cls_eq_sm D In h322 N hT k' δ' hnf hx hP ?_
  exact p1cm_NP_injective s (hevx.trans (p1ins_NP_inv s _).symm)

/-- **`Θ_T` off `a = 0`** is `Θ_sm` of the configuration. -/
theorem p1ins_thT_eq_sm (hnf : P1InpNF D In h322 N hT k' δ') {i j : Fin 3} {l : ℂ}
    {z : S2 × ℂ × ℂ} (hz : P1cmTDom i j l z) (ha : z.2.1 ≠ 0) :
    p1insThT D In h322 N hT k' δ' i j l z = ThS (p1cmTCfg i j l z) := by
  have hP := p1ins_TCfg_mem hz ha
  obtain ⟨y, hy, -, hev⟩ := p1inpThetaS_sol D In h322 N hT k' δ' _ hP
  obtain ⟨x, hx, hπ, hevx, -⟩ := p1ins_thT_spec (D := D) (In := In) (h322 := h322) (N := N)
    (hT := hT) (k' := k') (δ' := δ') ⟨y, hy, hev, fun h => absurd h ha⟩
  rw [← hπ]
  exact p1ins_cls_eq_sm D In h322 N hT k' δ' hnf hx hP hevx

/-- **`Θ_C` off `a₁ a₂ = 0`** is `Θ_sm` of the configuration in the order `(p1cptCP m)⁻¹`. -/
theorem p1ins_thC_eq_sm (hnf : P1InpNF D In h322 N hT k' δ') {m i j : Fin 3}
    {z : S2 × ℂ × ℂ} (hz : P1cmCDom i j z) (h1 : z.2.1 ≠ 0) (h2 : z.2.2 ≠ 0) :
    p1insThC D In h322 N hT k' δ' m i j z = ThS (p1insCPinv m (p1cmCTrip i j z)) := by
  have hP := p1ins_CPinv_mem m (p1ins_CTrip_mem hz h1 h2)
  obtain ⟨y, hy, -, hev⟩ := p1inpThetaS_sol D In h322 N hT k' δ' _ hP
  obtain ⟨x, hx, hπ, hevx, -⟩ := p1ins_thC_spec (D := D) (In := In) (h322 := h322) (N := N)
    (hT := hT) (k' := k') (δ' := δ') (m := m)
    ⟨y, hy, by rw [hev, p1ins_CP_inv], fun h => absurd h h1⟩
  rw [← hπ]
  refine p1ins_cls_eq_sm D In h322 N hT k' δ' hnf hx hP ?_
  exact p1cm_CP_injective m (hevx.trans (p1ins_CP_inv m _).symm)

/-! ## 6. Continuity off the nodal parameters -/

lemma p1ins_continuousAt_thS {X : Type*} [TopologicalSpace X] {g : X → S2 × S2 × S2} {x₀ : X}
    (hg : ContinuousAt g x₀) (h : g x₀ ∈ p1Conf3) :
    ContinuousAt (fun x => ThS (g x)) x₀ :=
  ContinuousAt.comp (g := ThS)
    ((p1inpThetaS_continuousOn D In h322 N hT).continuousAt (p1Conf3.isOpen.mem_nhds h)) hg

theorem p1ins_thN_contAt (hnf : P1InpNF D In h322 N hT k' δ') {s m : Fin 3}
    {z₀ : S2 × S2 × ℂ} (hz : P1cmNDom m z₀) (ha : z₀.2.2 ≠ 0) :
    ContinuousWithinAt (p1insThN D In h322 N hT k' δ' s m) {z | P1cmNDom m z} z₀ := by
  have hc : ContinuousAt (fun z => ThS (p1insNPinv s (p1cmNTrip m z))) z₀ :=
    p1ins_continuousAt_thS D In h322 N hT
      ((p1ins_continuous_NPinv s).continuousAt.comp (p1ins_continuousAt_NTrip hz.1))
      (p1ins_NPinv_mem s (p1ins_NTrip_mem hz ha))
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (p1ins_thN_eq_sm D In h322 N hT k' δ'
    hnf hz ha)
  have hne : ∀ᶠ z in 𝓝 z₀, z.2.2 ≠ 0 :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually_ne ha
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne] with z hz' hne'
  exact p1ins_thN_eq_sm D In h322 N hT k' δ' hnf hz' hne'

theorem p1ins_thT_contAt (hnf : P1InpNF D In h322 N hT k' δ') {i j : Fin 3} {l : ℂ}
    {z₀ : S2 × ℂ × ℂ} (hz : P1cmTDom i j l z₀) (ha : z₀.2.1 ≠ 0) :
    ContinuousWithinAt (p1insThT D In h322 N hT k' δ' i j l) {z | P1cmTDom i j l z} z₀ := by
  have hlk : l * z₀.2.2 ≠ 0 := mul_ne_zero (p1tco_lam_ne_zero hz.2.2) hz.2.2.1
  have hc : ContinuousAt (fun z => ThS (p1cmTCfg i j l z)) z₀ :=
    p1ins_continuousAt_thS D In h322 N hT (p1ins_continuousAt_TCfg hz.1 hlk)
      (p1ins_TCfg_mem hz ha)
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (p1ins_thT_eq_sm D In h322 N hT k' δ'
    hnf hz ha)
  have hne : ∀ᶠ z in 𝓝 z₀, z.2.1 ≠ 0 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually_ne ha
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne] with z hz' hne'
  exact p1ins_thT_eq_sm D In h322 N hT k' δ' hnf hz' hne'

theorem p1ins_thC_contAt (hnf : P1InpNF D In h322 N hT k' δ') {m i j : Fin 3}
    {z₀ : S2 × ℂ × ℂ} (hz : P1cmCDom i j z₀) (h1 : z₀.2.1 ≠ 0) (h2 : z₀.2.2 ≠ 0) :
    ContinuousWithinAt (p1insThC D In h322 N hT k' δ' m i j) {z | P1cmCDom i j z} z₀ := by
  have hc : ContinuousAt (fun z => ThS (p1insCPinv m (p1cmCTrip i j z))) z₀ :=
    p1ins_continuousAt_thS D In h322 N hT
      ((p1ins_continuous_CPinv m).continuousAt.comp (p1ins_continuousAt_CTrip hz.1))
      (p1ins_CPinv_mem m (p1ins_CTrip_mem hz h1 h2))
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (p1ins_thC_eq_sm D In h322 N hT k' δ'
    hnf hz h1 h2)
  have hne1 : ∀ᶠ z in 𝓝 z₀, z.2.1 ≠ 0 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually_ne h1
  have hne2 : ∀ᶠ z in 𝓝 z₀, z.2.2 ≠ 0 :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually_ne h2
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne1, nhdsWithin_le_nhds hne2]
    with z hz' hne1' hne2'
  exact p1ins_thC_eq_sm D In h322 N hT k' δ' hnf hz' hne1' hne2'

/-! ## 7. The nodal part of the input -/

/-- **The nodal part of the compactness input**: zeros with two equal marked values (`exN`), zeros
over the small diagonal in the normal form at `D₁₂₃` (`exT`) and in the corner normal form over
`a₁ = 0` (`exC`), and continuity of the classes `p1insThN`, `p1insThT`, `p1insThC` at the
nodal parameters (`a = 0` for `N_s` and `T_λ`, `a₁ = 0` or `a₂ = 0` at the corners). -/
structure P1InsNodal : Prop where
  exN : ∀ p : S2 × S2 × S2, p ∉ p1Conf3 → ¬ P1cmDiag p → ∃ x ∈ ZS, EVc x = p
  exT : ∀ (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ)),
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
      ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b
  exC : ∀ (m i j : Fin 3) (q : S2) (a₂ : ℂ), P1cmCDom i j (q, 0, a₂) →
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧
      ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b
  contN : ∀ (s m : Fin 3) (z : S2 × S2 × ℂ), P1cmNDom m z → z.2.2 = 0 →
    ContinuousWithinAt (p1insThN D In h322 N hT k' δ' s m) {z | P1cmNDom m z} z
  contT : ∀ (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ), P1cmTDom i j l z → z.2.1 = 0 →
    ContinuousWithinAt (p1insThT D In h322 N hT k' δ' i j l) {z | P1cmTDom i j l z} z
  contC : ∀ (m i j : Fin 3) (z : S2 × ℂ × ℂ), P1cmCDom i j z → (z.2.1 = 0 ∨ z.2.2 = 0) →
    ContinuousWithinAt (p1insThC D In h322 N hT k' δ' m i j) {z | P1cmCDom i j z} z

variable {D In h322 N hT k' δ'}

/-- A zero with every configuration off the small diagonal, in the order `p1cptNP s`. -/
theorem P1InsNodal.exNP (H : P1InsNodal D In h322 N hT k' δ') (s : Fin 3)
    {c : S2 × S2 × S2} (hc : ¬ P1cmDiag c) : ∃ x ∈ ZS, p1cptNP s (EVc x) = c := by
  by_cases h : p1insNPinv s c ∈ p1Conf3
  · obtain ⟨x, hx, -, hev⟩ := p1inpThetaS_sol D In h322 N hT k' δ' _ h
    exact ⟨x, hx, by rw [hev, p1ins_NP_inv]⟩
  · have hd : ¬ P1cmDiag (p1insNPinv s c) := fun hd' =>
      hc ((p1ins_NP_inv s c) ▸ (p1ins_NP_diag_iff s _).2 hd')
    obtain ⟨x, hx, hev⟩ := H.exN _ h hd
    exact ⟨x, hx, by rw [hev, p1ins_NP_inv]⟩

/-- The same in the order `p1cptCP m`. -/
theorem P1InsNodal.exCP (H : P1InsNodal D In h322 N hT k' δ') (m : Fin 3)
    {c : S2 × S2 × S2} (hc : ¬ P1cmDiag c) : ∃ x ∈ ZS, p1cptCP m (EVc x) = c := by
  by_cases h : p1insCPinv m c ∈ p1Conf3
  · obtain ⟨x, hx, -, hev⟩ := p1inpThetaS_sol D In h322 N hT k' δ' _ h
    exact ⟨x, hx, by rw [hev, p1ins_CP_inv]⟩
  · have hd : ¬ P1cmDiag (p1insCPinv m c) := fun hd' =>
      hc ((p1ins_CP_inv m c) ▸ (p1ins_CP_diag_iff m _).2 hd')
    obtain ⟨x, hx, hev⟩ := H.exN _ h hd
    exact ⟨x, hx, by rw [hev, p1ins_CP_inv]⟩

/-- **The existence condition of `Θ_N`** on its whole domain. -/
theorem P1InsNodal.exThN (H : P1InsNodal D In h322 N hT k' δ') (s m : Fin 3)
    {z : S2 × S2 × ℂ} (hz : P1cmNDom m z) :
    ∃ x ∈ ZS, p1cptNP s (EVc x) = p1cmNTrip m z :=
  H.exNP s (p1ins_NTrip_not_diag hz)

/-- **The existence condition of `Θ_T`** on its whole domain. -/
theorem P1InsNodal.exThT (H : P1InsNodal D In h322 N hT k' δ') (i j : Fin 3) (l : ℂ)
    {z : S2 × ℂ × ℂ} (hz : P1cmTDom i j l z) :
    ∃ x ∈ ZS, EVc x = p1cmTCfg i j l z ∧ (z.2.1 = 0 →
      ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧ ∃ (hκ : P1TripLam l z.2.2) (b : p1Conf3),
        p1Pt b 2 = z.1 ∧ P1ClsTNF (LB y) l z.2.2 hκ b) := by
  obtain ⟨q, a, κ⟩ := z
  by_cases ha : a = 0
  · subst ha
    obtain ⟨x, hx, hev, y, hy, b, hb, hn⟩ := H.exT i j l q κ hz
    exact ⟨x, hx, by rw [hev, p1cm_TCfg_zero i j l hz.1 κ], fun _ => ⟨y, hy, hz.2.2, b, hb, hn⟩⟩
  · obtain ⟨x, hx, -, hev⟩ := p1inpThetaS_sol D In h322 N hT k' δ' _ (p1ins_TCfg_mem hz ha)
    exact ⟨x, hx, hev, fun h => absurd h ha⟩

/-- **The existence condition of `Θ_C`** on its whole domain. -/
theorem P1InsNodal.exThC (H : P1InsNodal D In h322 N hT k' δ') (m i j : Fin 3)
    {z : S2 × ℂ × ℂ} (hz : P1cmCDom i j z) :
    ∃ x ∈ ZS, p1cptCP m (EVc x) = p1cmCTrip i j z ∧ (z.2.1 = 0 →
      ∃ y : (SA).Obj, (SA).X.π y = (SA).X.π x ∧ ∃ b : p1Conf3,
        p1Pt b 2 = z.1 ∧ P1ClsC0NF (LB y) m z.2.2 b) := by
  obtain ⟨q, a₁, a₂⟩ := z
  by_cases ha : a₁ = 0
  · subst ha
    obtain ⟨x, hx, hev, y, hy, b, hb, hn⟩ := H.exC m i j q a₂ hz
    exact ⟨x, hx, by rw [hev, p1cm_CP_diag, p1cm_CTrip_zero i j hz.1 a₂],
      fun _ => ⟨y, hy, b, hb, hn⟩⟩
  · obtain ⟨x, hx, hev⟩ := H.exCP m (p1ins_CTrip_not_diag hz ha)
    exact ⟨x, hx, hev, fun h => absurd h ha⟩

variable (D In h322 N hT k' δ')

/-- **The continuity fields** of `P1CptFamilies` for `p1insThN`, `p1insThT`, `p1insThC`. -/
theorem p1ins_cont_n (hnf : P1InpNF D In h322 N hT k' δ') (H : P1InsNodal D In h322 N hT k' δ')
    (s m : Fin 3) : ContinuousOn (p1insThN D In h322 N hT k' δ' s m) {z | P1cmNDom m z} :=
  fun z hz => by
    by_cases ha : z.2.2 = 0
    · exact H.contN s m z hz ha
    · exact p1ins_thN_contAt D In h322 N hT k' δ' hnf hz ha

theorem p1ins_cont_t (hnf : P1InpNF D In h322 N hT k' δ') (H : P1InsNodal D In h322 N hT k' δ')
    (i j : Fin 3) (l : ℂ) :
    ContinuousOn (p1insThT D In h322 N hT k' δ' i j l) {z | P1cmTDom i j l z} := fun z hz => by
  by_cases ha : z.2.1 = 0
  · exact H.contT i j l z hz ha
  · exact p1ins_thT_contAt D In h322 N hT k' δ' hnf hz ha

theorem p1ins_cont_c (hnf : P1InpNF D In h322 N hT k' δ') (H : P1InsNodal D In h322 N hT k' δ')
    (m i j : Fin 3) :
    ContinuousOn (p1insThC D In h322 N hT k' δ' m i j) {z | P1cmCDom i j z} := fun z hz => by
  by_cases ha : z.2.1 = 0 ∨ z.2.2 = 0
  · exact H.contC m i j z hz ha
  · exact p1ins_thC_contAt D In h322 N hT k' δ' hnf hz (not_or.1 ha).1 (not_or.1 ha).2

/-- **The solution fields** of `P1CptFamilies` for `p1insThN`, `p1insThT`, `p1insThC`. -/
theorem p1ins_sol_n (H : P1InsNodal D In h322 N hT k' δ') (s m : Fin 3) (z : S2 × S2 × ℂ)
    (hz : P1cmNDom m z) : ∃ x ∈ ZS, (SA).X.π x = p1insThN D In h322 N hT k' δ' s m z ∧
      p1cptNP s (EVc x) = p1cmNTrip m z :=
  p1ins_thN_spec (H.exThN s m hz)

theorem p1ins_sol_t (H : P1InsNodal D In h322 N hT k' δ') (i j : Fin 3) (l : ℂ)
    (z : S2 × ℂ × ℂ) (hz : P1cmTDom i j l z) :
    ∃ x ∈ ZS, (SA).X.π x = p1insThT D In h322 N hT k' δ' i j l z ∧
      EVc x = p1cmTCfg i j l z := by
  obtain ⟨x, hx, hπ, hev, -⟩ := p1ins_thT_spec (H.exThT i j l hz)
  exact ⟨x, hx, hπ, hev⟩

theorem p1ins_sol_c (H : P1InsNodal D In h322 N hT k' δ') (m i j : Fin 3) (z : S2 × ℂ × ℂ)
    (hz : P1cmCDom i j z) : ∃ x ∈ ZS, (SA).X.π x = p1insThC D In h322 N hT k' δ' m i j z ∧
      p1cptCP m (EVc x) = p1cmCTrip i j z := by
  obtain ⟨x, hx, hπ, hev, -⟩ := p1ins_thC_spec (m := m) (H.exThC m i j hz)
  exact ⟨x, hx, hπ, hev⟩

/-- **The normal forms `hTn`** of `Θ_T(q, 0, κ)`. -/
theorem p1ins_hTn (H : P1InsNodal D In h322 N hT k' δ') (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ)
    (hz : P1cmTDom i j l (q, 0, κ)) : ∃ y : (SA).Obj,
      (SA).X.π y = p1insThT D In h322 N hT k' δ' i j l (q, 0, κ) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b := by
  obtain ⟨x, -, hπ, -, hn⟩ := p1ins_thT_spec (H.exThT i j l hz)
  obtain ⟨y, hy, _hκ, b, hb, hn'⟩ := hn rfl
  exact ⟨y, hy.trans hπ, b, hb, hn'⟩

/-- **The normal forms `hCn`** of `Θ_C(q, 0, a₂)`. -/
theorem p1ins_hCn (H : P1InsNodal D In h322 N hT k' δ') (m i j : Fin 3) (q : S2) (a₂ : ℂ)
    (hz : P1cmCDom i j (q, 0, a₂)) : ∃ y : (SA).Obj,
      (SA).X.π y = p1insThC D In h322 N hT k' δ' m i j (q, 0, a₂) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b := by
  obtain ⟨x, -, hπ, -, hn⟩ := p1ins_thC_spec (m := m) (H.exThC m i j hz)
  obtain ⟨y, hy, b, hb, hn'⟩ := hn rfl
  exact ⟨y, hy.trans hπ, b, hb, hn'⟩

/-- **`P1CptFamilies` from the nodal part of the input** (`p1inp_cptFamilies`): the families
`p1insThN`, `p1insThT`, `p1insThC`, their solution fields and the normal forms `hTn`, `hCn` from
the existence conditions, continuity off the nodal parameters from `Θ_sm`
(`p1ins_thN_contAt`, `p1ins_thT_contAt`, `p1ins_thC_contAt`) and at them from `P1InsNodal`. -/
def p1ins_cptFamilies (hnf : P1InpNF D In h322 N hT k' δ')
    (H : P1InsNodal D In h322 N hT k' δ') :
    P1CptFamilies (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV) :=
  p1inp_cptFamilies D In h322 N hT k' δ' (p1insThN D In h322 N hT k' δ')
    (p1insThT D In h322 N hT k' δ') (p1insThC D In h322 N hT k' δ')
    (p1ins_cont_n D In h322 N hT k' δ' hnf H) (p1ins_cont_t D In h322 N hT k' δ' hnf H)
    (p1ins_cont_c D In h322 N hT k' δ' hnf H) (p1ins_sol_n D In h322 N hT k' δ' H)
    (p1ins_sol_t D In h322 N hT k' δ' H) (p1ins_sol_c D In h322 N hT k' δ' H)
    (p1ins_hTn D In h322 N hT k' δ' H) (p1ins_hCn D In h322 N hT k' δ' H) hnf

/-! ## 8. The nodal part from any families with the fields of `P1CptFamilies` -/

section Rel

variable (hnf : P1InpNF D In h322 N hT k' δ')
  (Θn : Fin 3 → Fin 3 → S2 × S2 × ℂ → (p1inpA hT).X.OrbitSpace)
  (Θt : Fin 3 → Fin 3 → ℂ → S2 × ℂ × ℂ → (p1inpA hT).X.OrbitSpace)
  (Θc : Fin 3 → Fin 3 → Fin 3 → S2 × ℂ × ℂ → (p1inpA hT).X.OrbitSpace)

include hnf in
/-- Families with the solution fields are `p1insThN` on the domain of `N_s`. -/
theorem p1ins_thN_eq_of
    (sol_n : ∀ s m z, P1cmNDom m z → ∃ x ∈ ZS, (SA).X.π x = Θn s m z ∧
        p1cptNP s (EVc x) = p1cmNTrip m z)
    (s m : Fin 3) (z : S2 × S2 × ℂ) (hz : P1cmNDom m z) :
    p1insThN D In h322 N hT k' δ' s m z = Θn s m z := by
  obtain ⟨x', hx', hπ', hev'⟩ := sol_n s m z hz
  obtain ⟨x, hx, hπ, hev⟩ := p1ins_thN_spec (D := D) (In := In) (h322 := h322) (N := N)
    (hT := hT) (k' := k') (δ' := δ') ⟨x', hx', hev'⟩
  rw [← hπ, ← hπ']
  refine p1ins_uniq D In h322 N hT k' δ' hnf x hx x' hx'
    (p1cm_NP_injective s (hev.trans hev'.symm)) fun hd => p1ins_NTrip_not_diag hz ?_
  rw [← hev]; exact (p1ins_NP_diag_iff s _).2 hd

include hnf in
/-- Families with the solution fields and `hTn` are `p1insThT` on the domain of `T_λ`. -/
theorem p1ins_thT_eq_of
    (sol_t : ∀ i j l z, P1cmTDom i j l z → ∃ x ∈ ZS, (SA).X.π x = Θt i j l z ∧
        EVc x = p1cmTCfg i j l z)
    (hTn : ∀ (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ)),
      ∃ y : (SA).Obj, (SA).X.π y = Θt i j l (q, 0, κ) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b)
    (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ) (hz : P1cmTDom i j l z) :
    p1insThT D In h322 N hT k' δ' i j l z = Θt i j l z := by
  obtain ⟨q, a, κ⟩ := z
  obtain ⟨x', hx', hπ', hev'⟩ := sol_t i j l _ hz
  by_cases ha : a = 0
  · subst ha
    obtain ⟨y', hy', b', hb', hn'⟩ := hTn i j l q κ hz
    obtain ⟨x, -, hπ, -, hn⟩ := p1ins_thT_spec (D := D) (In := In) (h322 := h322) (N := N)
      (hT := hT) (k' := k') (δ' := δ')
      ⟨x', hx', hev', fun _ => ⟨y', hy'.trans hπ'.symm, hz.2.2, b', hb', hn'⟩⟩
    obtain ⟨y, hy, _hκ, b, hb, hn''⟩ := hn rfl
    rw [← hπ, ← hy, ← hy']
    exact p1cls_pi_eq_of_iso (p1inp_labelReflIso D) (p1cls_iso_T hn'' hn' (hb.trans hb'.symm))
  · obtain ⟨x, hx, hπ, hev, -⟩ := p1ins_thT_spec (D := D) (In := In) (h322 := h322) (N := N)
      (hT := hT) (k' := k') (δ' := δ') ⟨x', hx', hev', fun h => absurd h ha⟩
    rw [← hπ, ← hπ']
    refine p1ins_uniq D In h322 N hT k' δ' hnf x hx x' hx' (hev.trans hev'.symm) ?_
    rw [hev]; exact p1cm_not_diag_of_conf (p1ins_TCfg_mem hz ha)

include hnf in
/-- Families with the solution fields and `hCn` are `p1insThC` on the domain of the corners. -/
theorem p1ins_thC_eq_of
    (sol_c : ∀ m i j z, P1cmCDom i j z → ∃ x ∈ ZS, (SA).X.π x = Θc m i j z ∧
        p1cptCP m (EVc x) = p1cmCTrip i j z)
    (hCn : ∀ (m i j : Fin 3) (q : S2) (a₂ : ℂ), P1cmCDom i j (q, 0, a₂) →
      ∃ y : (SA).Obj, (SA).X.π y = Θc m i j (q, 0, a₂) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b)
    (m i j : Fin 3) (z : S2 × ℂ × ℂ) (hz : P1cmCDom i j z) :
    p1insThC D In h322 N hT k' δ' m i j z = Θc m i j z := by
  obtain ⟨q, a₁, a₂⟩ := z
  obtain ⟨x', hx', hπ', hev'⟩ := sol_c m i j _ hz
  by_cases ha : a₁ = 0
  · subst ha
    obtain ⟨y', hy', b', hb', hn'⟩ := hCn m i j q a₂ hz
    obtain ⟨x, -, hπ, -, hn⟩ := p1ins_thC_spec (D := D) (In := In) (h322 := h322) (N := N)
      (hT := hT) (k' := k') (δ' := δ') (m := m)
      ⟨x', hx', hev', fun _ => ⟨y', hy'.trans hπ'.symm, b', hb', hn'⟩⟩
    obtain ⟨y, hy, b, hb, hn''⟩ := hn rfl
    rw [← hπ, ← hy, ← hy']
    exact p1cls_pi_eq_of_iso (p1inp_labelReflIso D) (p1cls_iso_C0 hn'' hn' (hb.trans hb'.symm))
  · obtain ⟨x, hx, hπ, hev, -⟩ := p1ins_thC_spec (D := D) (In := In) (h322 := h322) (N := N)
      (hT := hT) (k' := k') (δ' := δ') (m := m) ⟨x', hx', hev', fun h => absurd h ha⟩
    rw [← hπ, ← hπ']
    refine p1ins_uniq D In h322 N hT k' δ' hnf x hx x' hx'
      (p1cm_CP_injective m (hev.trans hev'.symm)) fun hd => p1ins_CTrip_not_diag hz ha ?_
    rw [← hev]; exact (p1ins_CP_diag_iff m _).2 hd

include hnf in
/-- **`P1InsNodal` from any families with the fields of `P1CptFamilies`** (continuity, solutions,
`hTn`, `hCn`, as asked by `GWMemoir.memoir_theorem_1_12_p1_inr`): the nodal input is weaker than
the input it replaces.  The existence conditions are the solution fields at the nodal
parameters (`p1cm_N_nbhd`, `p1cm_N_cfg` for the configurations with two equal values), and the
families agree with `p1insThN`, `p1insThT`, `p1insThC` on their domains (`p1ins_uniq` off the
small diagonal, `p1cls_iso_T`, `p1cls_iso_C0` over it). -/
theorem p1ins_nodal_of_families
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
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b) :
    P1InsNodal D In h322 N hT k' δ' where
  exN p h1 h2 := by
    obtain ⟨s, m, ε, hε, HN⟩ := p1cm_N_nbhd h1 h2
    obtain ⟨hdom, hcfg⟩ := p1cm_N_cfg m (HN p (mem_closedBall_self hε.le)).1
    obtain ⟨x, hx, -, hev⟩ := sol_n s m _ hdom
    exact ⟨x, hx, p1cm_NP_injective s (hev.trans hcfg)⟩
  exT i j l q κ hz := by
    obtain ⟨x, hx, hπ, hev⟩ := sol_t i j l _ hz
    obtain ⟨y, hy, b, hb, hn⟩ := hTn i j l q κ hz
    exact ⟨x, hx, hev.trans (p1cm_TCfg_zero i j l hz.1 κ), y, hy.trans hπ.symm, b, hb, hn⟩
  exC m i j q a₂ hz := by
    obtain ⟨x, hx, hπ, hev⟩ := sol_c m i j _ hz
    obtain ⟨y, hy, b, hb, hn⟩ := hCn m i j q a₂ hz
    refine ⟨x, hx, ?_, y, hy.trans hπ.symm, b, hb, hn⟩
    exact p1cm_CP_injective m (hev.trans ((p1cm_CTrip_zero i j hz.1 a₂).trans
      (p1cm_CP_diag m q).symm))
  contN s m z hz _ := (cont_n s m z hz).congr
    (fun y hy => p1ins_thN_eq_of D In h322 N hT k' δ' hnf Θn sol_n s m y hy)
    (p1ins_thN_eq_of D In h322 N hT k' δ' hnf Θn sol_n s m z hz)
  contT i j l z hz _ := (cont_t i j l z hz).congr
    (fun y hy => p1ins_thT_eq_of D In h322 N hT k' δ' hnf Θt sol_t hTn i j l y hy)
    (p1ins_thT_eq_of D In h322 N hT k' δ' hnf Θt sol_t hTn i j l z hz)
  contC m i j z hz _ := (cont_c m i j z hz).congr
    (fun y hy => p1ins_thC_eq_of D In h322 N hT k' δ' hnf Θc sol_c hCn m i j y hy)
    (p1ins_thC_eq_of D In h322 N hT k' δ' hnf Θc sol_c hCn m i j z hz)

end Rel

end Fam


/-! ## 9. Theorem 1.12 with the nodal part of the compactness input -/

section FinalIns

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

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold of a covering family `D : P1GData2` of `p1g2fin_exists_cover`:
`memoir_theorem_1_12_p1_inr` with the families of the compactness input taken to be the classes of
the zeros (`p1insThN`, `p1insThT`, `p1insThC`); their solution fields, the normal forms `hTn`,
`hCn` and continuity off the nodal parameters are proved (`p1ins_cptFamilies`), and the input is
the nodal part `P1InsNodal` (zeros with two equal values and over the small diagonal, continuity
at the nodal parameters), which follows from the families asked by
`memoir_theorem_1_12_p1_inr` (`p1ins_nodal_of_families`). -/
theorem memoir_theorem_1_12_p1_ins (τD : P1DiscData)
    (hnod : P1InqNodalNF D (IN) (H322) N hT k' δ')
    (hN : P1InsNodal D (IN) (H322) N hT k' δ')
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
    P1Value (CR) o (gwEv (p1inp_evaluation D (IN) (H322)) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 := by
  have hnf : P1InpNF D (IN) (H322) N hT k' δ' :=
    (p1inq_nf_iff D (IN) (H322) N hT k' δ').2 ⟨p1mob_smNear D (IN) (H322) N hT k' δ', hnod⟩
  exact memoir_theorem_1_12_p1_inr D hσ hmid offNN offNC offTT offTC offCC smAt nodal N hT k' δ'
    τD (p1insThN D (IN) (H322) N hT k' δ') (p1insThT D (IN) (H322) N hT k' δ')
    (p1insThC D (IN) (H322) N hT k' δ') (p1ins_cont_n D (IN) (H322) N hT k' δ' hnf hN)
    (p1ins_cont_t D (IN) (H322) N hT k' δ' hnf hN) (p1ins_cont_c D (IN) (H322) N hT k' δ' hnf hN)
    (p1ins_sol_n D (IN) (H322) N hT k' δ' hN) (p1ins_sol_t D (IN) (H322) N hT k' δ' hN)
    (p1ins_sol_c D (IN) (H322) N hT k' δ' hN) (p1ins_hTn D (IN) (H322) N hT k' δ' hN)
    (p1ins_hCn D (IN) (H322) N hT k' δ' hN) hnod o ho htr hgp hcar

end FinalIns

end GWMemoir
