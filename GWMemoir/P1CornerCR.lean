import GWMemoir.NTFinEx
import GWMemoir.P1CornerCRRe
import GWMemoir.P1CornerCRTree

/-!
# The Cauchy–Riemann side of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23, 4.25 (pp. 102–121) and Theorem 1.12 (p. 9), for `M̄₀,₃(ℙ¹, 1)` at the corner strata: the
nodal domain is the chain `chain3` (`GWMemoir.P1CornerCRTree`: the main sphere with `σ₁, σ₂`,
the ghost `gA` with `z_k` and the nodal points `±e₂`, the ghost `gB` with `z_i, z_j`), the centre
is `ntCentre3`, and the gluing parameters are `(a₁, a₂) ∈ ℂ × ℂ`, as in `GWMemoir.NodeTwoSurf`:
`a₁` at the main–ghost node `e₂ ∈ 0 ∼ e₂ ∈ 1`, `a₂` at the ghost–ghost node
`-e₂ ∈ 1 ∼ e₂ ∈ 2`.

The tree layer works with `a ∈ Fin chain3.k → ℂ`; `p1ccrPar : ℂ × ℂ ≃ Fin chain3.k → ℂ`,
`(a₁, a₂) ↦ ![a₁, a₂]`, is a linear isometry (sup norms), and the filled section of the corner
chart is `f̃_C((a₁, a₂), x) = ntFill C hcap e (![a₁, a₂], x)` on
`{|a₁|, |a₂| < ntA0 C} × {‖x‖ < ntIdxRad C hcap}`.

## Main results

* `p1ccrPar`, `p1ccrPar_apply`, `p1ccrPar_mg`, `p1ccrPar_gg`: the parameters;
  `p1ccr_finrank_par`: `dim_ℝ (ℂ × ℂ) = 4`;
* `p1ccrFill`, `p1ccrDom`, `p1ccr_mem_dom`: the filled section of the corner chart and its
  domain;
* **`p1ccrFill_eq`**: `f̃_C((a₁, a₂), x) = ntN x + Θ⁺₀(T⁽⁰⁾_{a₁} − T⁽⁰⁾_0)(e₀ + Θ⁻₀ x) +
  Θ⁺₁(T⁽¹⁾_{a₂} − T⁽¹⁾_0)(e₁ + Θ⁻₁ x)`, with the node models `ntFiMod C p1ccrMG` at the necks
  `ntNodeX`, `ntNodeY` of the main–ghost node and `ntFiMod C p1ccrGG` at those of the
  ghost–ghost node (`GWMemoir.p1ccr_nodeX_zero`, …): `a₁` enters only through the main–ghost
  node, `a₂` only through the ghost–ghost node;
* `P1CornerCRMain C hcap e n dk dK`: the conclusions of `GWMemoir.nt_main` for `f̃_C`;
  **`p1ccr_of_ntFinMain`**: `GWMemoir.NTFinMain` gives them;
* **`p1ccr_main`**: the corner chart at `ntCentre3` with `σ = (e₀, e₁)` on the main sphere:
  `f̃_C(0) = 0`, Propositions 4.7, 4.8, 4.23, 4.25 with index `6 = 4 + (6 − 4)`, at the centre
  the linearization is sc-Fredholm of index `6`, onto, with kernel `ℂ² ⊕ ker D'` of dimension
  `4 + 2`, and the zeros near the centre on `a = 0` are transversal.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The gluing parameters `(a₁, a₂)` -/

lemma p1ccr_norm_pi (a : ℂ × ℂ) :
    ‖(LinearEquiv.piFinTwo ℝ (fun _ : Fin 2 => ℂ)).symm a‖ = ‖a‖ := by
  set f := (LinearEquiv.piFinTwo ℝ (fun _ : Fin 2 => ℂ)).symm a with hf
  have h0 : f 0 = a.1 := rfl
  have h1 : f 1 = a.2 := rfl
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) ?_
  · fin_cases i
    · change ‖f 0‖ ≤ _; rw [h0]; exact le_max_left _ _
    · change ‖f 1‖ ≤ _; rw [h1]; exact le_max_right _ _
  · rw [Prod.norm_def, ← h0, ← h1]
    exact max_le (norm_le_pi_norm f 0) (norm_le_pi_norm f 1)

/-- **The gluing parameters of the corner chart**: `(a₁, a₂) ↦ ![a₁, a₂]`, a linear isometry
from `ℂ × ℂ` onto `ℂ^{chain3.k}` (both with the sup norm). -/
def p1ccrPar : (ℂ × ℂ) ≃ₗᵢ[ℝ] (Fin chain3.k → ℂ) where
  toLinearEquiv := (LinearEquiv.piFinTwo ℝ (fun _ : Fin 2 => ℂ)).symm
  norm_map' := p1ccr_norm_pi

lemma p1ccrPar_apply (a₁ a₂ : ℂ) : p1ccrPar (a₁, a₂) = ![a₁, a₂] := by
  funext i
  fin_cases i <;> rfl

/-- `a₁` is the parameter of the main–ghost node. -/
lemma p1ccrPar_mg (a : ℂ × ℂ) : p1ccrPar a p1ccrMG = a.1 := rfl

/-- `a₂` is the parameter of the ghost–ghost node. -/
lemma p1ccrPar_gg (a : ℂ × ℂ) : p1ccrPar a p1ccrGG = a.2 := rfl

/-- `dim_ℝ (ℂ × ℂ) = 4`. -/
lemma p1ccr_finrank_par : finrank ℝ (ℂ × ℂ) = 4 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]

/-! ## 2. `NTFinMain` as `P1CCRConcl` -/

section General

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

/-- **`GWMemoir.NTFinMain` is `P1CCRConcl`** with `V = Fin T.k → ℂ`, the domain
`{‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}` and the kernel `K = ker D'`. -/
theorem p1ccr_ntFinMain_iff
    {e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0} {n : ℤ}
    {dk dK : ℕ} :
    NTFinMain C hcap e n dk dK ↔
      P1CCRConcl (Fin T.k → ℂ)
        (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap})
        (ntFill C hcap e) (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) n dk dK
        (ntFin_zero_mem_lvl C hcap) :=
  Iff.rfl

/-- The part `ntGlJ C e j` of the node `j` depends on the parameters only through `aⱼ`. -/
lemma p1ccr_glJ_congr (e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0)
    (j : Fin T.k) {a a' : Fin T.k → ℂ} (h : a j = a' j) (x : (ntEuSc C) 0) :
    ntGlJ C e j (a, x) = ntGlJ C e j (a', x) := by
  unfold ntGlJ
  dsimp only
  rw [h]

end General

/-- `P1CCRConcl` on equal domains. -/
lemma p1ccr_concl_congr_set {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {E F : ScBanach} {U U' : Set ((parDom V E) 0)}
    {f : (parDom V E) 0 → F 0} {K : Submodule ℝ (E 0)} {n : ℤ} {dk dK : ℕ}
    {hx0 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U 1}
    {hx0' : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U' 1} (hUU : U = U')
    (h : P1CCRConcl V U f K n dk dK hx0) : P1CCRConcl V U' f K n dk dK hx0' := by
  subst hUU
  exact h

/-! ## 3. The filled section of the corner chart -/

section Corner

variable {c : NTCentre chain3} (C : NTChart chain3 c) (hcap : NTNodeDiscs c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)

/-- **The filled section of the corner chart** on `(ℂ × ℂ) ⊕ E_c`:
`f̃_C((a₁, a₂), x) = ntFill C hcap e (![a₁, a₂], x)`. -/
def p1ccrFill (e : Fin chain3.k → SC 0) : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntFib C) 0 :=
  ntFill C hcap e ∘ p1ccrRe p1ccrPar (ntEuSc C) 0

lemma p1ccrFill_apply (e : Fin chain3.k → SC 0) (a₁ a₂ : ℂ) (x : (ntEuSc C) 0) :
    p1ccrFill C hcap e ((a₁, a₂), x) = ntFill C hcap e (p1ccrPar (a₁, a₂), x) := rfl

/-- **The filled section of the corner chart, node by node**: `a₁` enters only through the
node model `ntFiMod C p1ccrMG` of the main–ghost node, `a₂` only through `ntFiMod C p1ccrGG`
of the ghost–ghost node. -/
theorem p1ccrFill_eq (e : Fin chain3.k → SC 0) (a₁ a₂ : ℂ) (x : (ntEuSc C) 0) :
    p1ccrFill C hcap e ((a₁, a₂), x) = ntN C hcap x +
      (ntGlJ C e p1ccrMG (p1ccrPar (a₁, 0), x) + ntGlJ C e p1ccrGG (p1ccrPar (0, a₂), x)) := by
  rw [p1ccrFill_apply]
  change ntN C hcap x + ∑ j : Fin 2, ntGlJ C e j (p1ccrPar (a₁, a₂), x) = _
  rw [Fin.sum_univ_two, p1ccr_glJ_congr C e p1ccrMG (a' := p1ccrPar (a₁, 0)) rfl x,
    p1ccr_glJ_congr C e p1ccrGG (a' := p1ccrPar (0, a₂)) rfl x]
  rfl

/-- **The domain of the corner chart**: `{|a₁|, |a₂| < ntA0 C} × {‖x‖ < ntIdxRad C hcap}`. -/
def p1ccrDom : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0) :=
  ppDom (ℂ × ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap}

lemma p1ccr_mem_dom (a₁ a₂ : ℂ) (x : (ntEuSc C) 0) :
    (((a₁, a₂), x) : (parDom (ℂ × ℂ) (ntEuSc C)) 0) ∈ p1ccrDom C hcap ↔
      ‖a₁‖ < ntA0 C ∧ ‖a₂‖ < ntA0 C ∧ ‖x‖ < ntIdxRad C hcap := by
  change ‖(a₁, a₂)‖ < ntA0 C ∧ ‖x‖ < ntIdxRad C hcap ↔ _
  rw [Prod.norm_def, max_lt_iff, and_assoc]

lemma p1ccrDom_eq : p1ccrDom C hcap = (p1ccrRe p1ccrPar (ntEuSc C) 0) ⁻¹'
    ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap} := by
  ext p
  change ‖p.1‖ < ntA0 C ∧ ‖p.2‖ < ntIdxRad C hcap ↔
    ‖p1ccrPar p.1‖ < ntA0 C ∧ ‖p.2‖ < ntIdxRad C hcap
  rw [LinearIsometryEquiv.norm_map]

lemma p1ccr_zero_mem_lvl :
    (0 : (parDom (ℂ × ℂ) (ntEuSc C)) 1) ∈ (parDom (ℂ × ℂ) (ntEuSc C)).lvlSet
      (p1ccrDom C hcap) 1 := by
  rw [p1ccrDom_eq]
  exact p1ccr_zero_mem_lvl_re p1ccrPar (ntFin_zero_mem_lvl C hcap)

/-- **The conclusions of step 7 for the filled section of a corner chart**, with the index
`n`, the dimension `dk` of the kernel of the linearization at the centre and the dimension `dK`
of `ker D'`: `f̃_C(0) = 0`; Propositions 4.7, 4.8, 4.23, 4.25 with index `n` on
`{|a₁|, |a₂| < ntA0 C} × {‖x‖ < ntIdxRad C hcap}`; at the centre the linearization is
sc-Fredholm of index `n`, onto, with kernel `(ℂ × ℂ) ⊕ ker D'` of dimension `dk`; near the
centre every zero of `f̃_C` on `a = 0` is a smooth point at which the linearization is onto with
kernel of dimension `dk`. -/
def P1CornerCRMain (e : Fin chain3.k → SC 0) (n : ℤ) (dk dK : ℕ) : Prop :=
  P1CCRConcl (ℂ × ℂ) (p1ccrDom C hcap) (p1ccrFill C hcap e)
    (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) n dk dK
    (p1ccr_zero_mem_lvl C hcap)

variable {C hcap} in
/-- **`NTFinMain` gives the conclusions for the corner chart**: the change of parameters
`(a₁, a₂) ↦ ![a₁, a₂]` keeps the index, the kernel and the transversality. -/
theorem p1ccr_of_ntFinMain {e : Fin chain3.k → SC 0} {n : ℤ} {dk dK : ℕ}
    (h : NTFinMain C hcap e n dk dK) : P1CornerCRMain C hcap e n dk dK :=
  p1ccr_concl_congr_set (p1ccrDom_eq C hcap).symm
    (((p1ccr_ntFinMain_iff C hcap).1 h).reparam p1ccrPar (ntFin_isOpen C hcap))

end Corner

/-! ## 4. The corner chart -/

/-- **The Cauchy–Riemann side of the corner chart**: the chart of `GWMemoir.nt_main_chain3`
at `ntCentre3` (the identity on the main sphere, `e₂` on the ghosts `gA`, `gB`) with the
stabilization points `σ = (e₀, e₁)` of the main sphere, the local addition `p1NLoc` and the
weights `nodeWeights`.  For every smooth point `e` the filled section
`f̃_C((a₁, a₂), x) = ntFill C hcap e (![a₁, a₂], x)` on `(ℂ × ℂ) ⊕ E_c` satisfies
`P1CornerCRMain` with the index `6 = 4 + (6 − 4)`, the kernel at the centre
`(ℂ × ℂ) ⊕ ker D'` of dimension `6 = 4 + 2`, and `dim ker D' = 2`. -/
theorem p1ccr_main :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧
      ∀ {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        P1CornerCRMain C ntNodeDiscs_centre3 e 6 6 2 := by
  obtain ⟨C, hN, hL, hρ, hδ, hσ, H⟩ := nt_main_chain3
  exact ⟨C, hN, hL, hρ, hδ, hσ, fun he => p1ccr_of_ntFinMain (H he)⟩

/-- The numbers of `p1ccr_main`: the index and the dimension of the kernel at the centre are
`dim_ℝ (ℂ × ℂ) + dim ker D' = 4 + 2`. -/
theorem p1ccr_main_numbers : 6 = finrank ℝ (ℂ × ℂ) + 2 := by
  rw [p1ccr_finrank_par]

/-- `e = 0` is a smooth point: the hypothesis of `p1ccr_main` on `e` is met. -/
example : ∃ C : NTChart chain3 ntCentre3,
    P1CornerCRMain C ntNodeDiscs_centre3 (fun _ => 0) 6 6 2 := by
  obtain ⟨C, -, -, -, -, -, H⟩ := p1ccr_main
  exact ⟨C, H fun _ => Submodule.zero_mem _⟩

end GWMemoir
