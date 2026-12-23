import GWMemoir.P1Hf6
import GWMemoir.P1Hd6
import GWMemoir.P1CornerUnifO
import GWMemoir.P1Cls8C

/-!
# The charts at a twisted centre on the chain of three spheres: the maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12, for the chain `A – B – C`: the main sphere `A` of degree one, the middle sphere
`B` with the two nodes `e₂`, `-e₂`, and the end sphere `C`, both of degree zero.  The centre is
`y ↦ M_{A(y)}(u₀(y))` with `u₀ = id` on `A`, `u₀ = e₂` on `B` and `C`, and a smooth family `A` of
Möbius maps on the chain, constant near each node.  The two constants may differ, so that the
middle map need not be constant.

At each node the family gives a family on two spheres with one node: `p1hhT1 = (A_A, A_B)` and
`p1hhT2 = (A_B ∘ r, A_C)`, `r(-e₂) = e₂`.  The maps of the chart are

* over `a₁ = a₂ = 0`: `A.act u`;
* over `a₁ ≠ 0 = a₂`: `y ↦ M_{C₁₀(y)}(⊕_{a₁} u (y))` (`p1hhMap10`);
* over `a₁ = 0 ≠ a₂`: `y ↦ M_{C₀₁(y)}(⊕_{a₂} u (y))` (`p1hhMap01`);
* over `a₁, a₂ ≠ 0`: `y ↦ M_{C₁₁(y)}(⊕_{a₂}⊕_{a₁} u (y))` (`p1hhMap11`),

with one cut of the family in the middle of each neck.

## Main statements

* `P1hhFlat A ρ`: `A` is constant on the discs `|χ| ≤ ρ` at the two points of each node;
  `p1hh_exists_flat`;
* `p1hhT10`, `p1hhT01`: the families over `a₂ = 0` and `a₁ = 0` on two spheres with one node;
  `p1hh_flat10`, `p1hh_flat01`: they are constant on the discs at the remaining node;
* `p1hhC11_eq`, **`p1hhC11_smooth`**: the family over `a₁, a₂ ≠ 0` is the cut of `p1hhT10`, and
  it is smooth;
* **`p1hh_reg00`**, **`p1hh_reg10`**, **`p1hh_reg01`**, **`p1hh_reg11`**: the twisted maps have the
  regularity of the objects, if the untwisted maps have.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The families at the two nodes -/

section Nodes

/-- A family on two spheres with one node from its restrictions. -/
def p1hhTw2 (f g : S2 → p1Conf3) (hf : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ g)
    (h : ∃ c₀, (∀ᶠ y in 𝓝 (pt 2 : S2), f y = c₀) ∧ ∀ᶠ y in 𝓝 (pt 2 : S2), g y = c₀) :
    P1hdTw twoSpheres where
  c := (Sum.elim f g : S22 → p1Conf3)
  smooth := by
    rintro (y | y)
    · exact contMDiffAt_inl_iff.2 (hf y)
    · exact contMDiffAt_inr_iff.2 (hg y)
  const p hp := by
    obtain ⟨c₀, h1, h2⟩ := h
    have hp' : p = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hp
    refine ⟨c₀, fun z hz => ?_⟩
    rw [hp'] at hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · have h3 : ∀ᶠ y in map (Sum.inl : S2 → S22) (𝓝 (pt 2)), (Sum.elim f g : S22 → _) y = c₀ := h1
      rwa [Topology.IsOpenEmbedding.inl.map_nhds_eq] at h3
    · have h3 : ∀ᶠ y in map (Sum.inr : S2 → S22) (𝓝 (pt 2)), (Sum.elim f g : S22 → _) y = c₀ := h2
      rwa [Topology.IsOpenEmbedding.inr.map_nhds_eq] at h3

@[simp] lemma p1hhTw2_inl (f g : S2 → p1Conf3) (hf hg h) (y : S2) :
    (p1hhTw2 f g hf hg h).c (Sum.inl y) = f y := rfl

@[simp] lemma p1hhTw2_inr (f g : S2 → p1Conf3) (hf hg h) (y : S2) :
    (p1hhTw2 f g hf hg h).c (Sum.inr y) = g y := rfl

/-- The family on the component `v` of the chain. -/
def p1hhCmp (A : P1hdTw chain3.X) (v : Fin (chain3.k + 1)) (y : S2) : p1Conf3 :=
  A.c (NTSph.comp chain3.k v y)

variable (A : P1hdTw chain3.X)

lemma p1hhCmp_smooth (v : Fin (chain3.k + 1)) :
    ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (p1hhCmp A v) := fun y =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (M' := chain3.X.S) y (A.smooth _)
    (NTSph.contMDiff_comp chain3.k v y)

lemma p1hh_node0 : ∃ c₀, (∀ᶠ y in 𝓝 (pt 2 : S2), p1hhCmp A 0 y = c₀) ∧
    ∀ᶠ y in 𝓝 (pt 2 : S2), p1hhCmp A 1 y = c₀ := by
  obtain ⟨c₀, h⟩ := A.const _ p1cd00_node0
  exact ⟨c₀, (NTSph.continuous_comp 2 0).continuousAt.eventually (h _ (Sym2.mem_mk_left _ _)),
    (NTSph.continuous_comp 2 1).continuousAt.eventually (h _ (Sym2.mem_mk_right _ _))⟩

lemma p1hh_flip_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (rotS ntFlip) := contMDiff_rotS ntFlip

lemma p1hh_node1 : ∃ c₀, (∀ᶠ y in 𝓝 (pt 2 : S2), p1hhCmp A 1 (rotS ntFlip y) = c₀) ∧
    ∀ᶠ y in 𝓝 (pt 2 : S2), p1hhCmp A 2 y = c₀ := by
  obtain ⟨c₀, h⟩ := A.const _ p1cd00_node1
  have h1 : ∀ᶠ y in 𝓝 (-pt 2 : S2), p1hhCmp A 1 y = c₀ :=
    (NTSph.continuous_comp 2 1).continuousAt.eventually (h _ (Sym2.mem_mk_left _ _))
  refine ⟨c₀, ?_,
    (NTSph.continuous_comp 2 2).continuousAt.eventually (h _ (Sym2.mem_mk_right _ _))⟩
  have h2 := (p1cg_continuous_flip.tendsto (pt 2 : S2))
  rw [p1cd_flip_pt2] at h2
  exact h2.eventually h1

lemma p1hhCmp_flip_smooth :
    ContMDiff 𝓘(ℝ, E2) p1I3 ∞ fun y => p1hhCmp A 1 (rotS ntFlip y) := fun y =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := p1hhCmp A 1) y (p1hhCmp_smooth A 1 _)
    (p1hh_flip_smooth y)

/-- **The family at the node `A ∼ B`.** -/
def p1hhT1 : P1hdTw twoSpheres :=
  p1hhTw2 (p1hhCmp A 0) (p1hhCmp A 1) (p1hhCmp_smooth A 0) (p1hhCmp_smooth A 1) (p1hh_node0 A)

/-- **The family at the node `B ∼ C`**, the middle sphere turned by `r`. -/
def p1hhT2 : P1hdTw twoSpheres :=
  p1hhTw2 (fun y => p1hhCmp A 1 (rotS ntFlip y)) (p1hhCmp A 2) (p1hhCmp_flip_smooth A)
    (p1hhCmp_smooth A 2) (p1hh_node1 A)

@[simp] lemma p1hhT1_inl (y : S2) : (p1hhT1 A).c (Sum.inl y) = p1hhCmp A 0 y := rfl
@[simp] lemma p1hhT1_inr (y : S2) : (p1hhT1 A).c (Sum.inr y) = p1hhCmp A 1 y := rfl
@[simp] lemma p1hhT2_inl (y : S2) : (p1hhT2 A).c (Sum.inl y) = p1hhCmp A 1 (rotS ntFlip y) := rfl
@[simp] lemma p1hhT2_inr (y : S2) : (p1hhT2 A).c (Sum.inr y) = p1hhCmp A 2 y := rfl

/-- **The family is constant on the discs `|χ| ≤ ρ`** at the two points of each node. -/
structure P1hhFlat (ρ : ℝ) : Prop where
  fst : P1hfFlat (p1hhT1 A) ρ
  snd : P1hfFlat (p1hhT2 A) ρ

variable {A}

lemma P1hhFlat.pos {ρ : ℝ} (h : P1hhFlat A ρ) : 0 < ρ := h.fst.pos

lemma P1hhFlat.mono {ρ ρ' : ℝ} (h : P1hhFlat A ρ) (h0 : 0 < ρ') (hle : ρ' ≤ ρ) :
    P1hhFlat A ρ' := ⟨h.fst.mono h0 hle, h.snd.mono h0 hle⟩

variable (A) in
/-- **Every family is constant on small discs at the nodes.** -/
theorem p1hh_exists_flat : ∃ ρ, P1hhFlat A ρ := by
  obtain ⟨ρ₁, h₁⟩ := p1hf_exists_flat (p1hhT1 A)
  obtain ⟨ρ₂, h₂⟩ := p1hf_exists_flat (p1hhT2 A)
  exact ⟨min ρ₁ ρ₂, h₁.mono (lt_min h₁.pos h₂.pos) (min_le_left _ _),
    h₂.mono (lt_min h₁.pos h₂.pos) (min_le_right _ _)⟩

end Nodes

/-! ## 2. The families on the glued surfaces -/

section Glue

variable (A : P1hdTw chain3.X) (a₁ a₂ : ℂ)

/-- **The family over `a₁ ≠ 0 = a₂`**: the cut of `(A_A, A_B)` in the middle of the first neck,
read through the scaling, on the first sphere, and `A_C` on the second. -/
def p1hhC10 : twoSpheres.S → p1Conf3 :=
  (Sum.elim (fun y => p1hfC (p1hhT1 A) a₁ (p1cgSc a₁ y)) (p1hhCmp A 2) : S22 → p1Conf3)

/-- **The family over `a₁ = 0 ≠ a₂`**: `A_A` on the first sphere, the cut of `(A_B ∘ r, A_C)` in
the middle of the second neck on the second. -/
def p1hhC01 : twoSpheres.S → p1Conf3 :=
  (Sum.elim (p1hhCmp A 0) (fun y => p1hfC (p1hhT2 A) a₂ (gwIso_R y)) : S22 → p1Conf3)

open Classical in
/-- **The family over `a₁, a₂ ≠ 0`**: one cut in the middle of each neck. -/
def p1hhC11 (y : S2) : p1Conf3 :=
  if y = -pt 2 ∨ ‖nodeSa_c a₂‖ ≤ ‖nodeU_chart y‖ ^ 2 then
    p1hfC (p1hhT1 A) a₁ (p1cgSc a₁ y)
  else p1hhCmp A 2 (p1cgTheta a₂ y)

@[simp] lemma p1hhC10_inl (y : S2) :
    p1hhC10 A a₁ (Sum.inl y) = p1hfC (p1hhT1 A) a₁ (p1cgSc a₁ y) := rfl
@[simp] lemma p1hhC10_inr (y : S2) : p1hhC10 A a₁ (Sum.inr y) = p1hhCmp A 2 y := rfl
@[simp] lemma p1hhC01_inl (y : S2) : p1hhC01 A a₂ (Sum.inl y) = p1hhCmp A 0 y := rfl
@[simp] lemma p1hhC01_inr (y : S2) :
    p1hhC01 A a₂ (Sum.inr y) = p1hfC (p1hhT2 A) a₂ (gwIso_R y) := rfl

variable {A a₁ a₂} {ρ : ℝ} (hA : P1hhFlat A ρ)

lemma p1hh_Sc_smooth (a : ℂ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1cgSc a) := (p1c8ScAut a).smooth_φ

lemma p1hh_norm_Sc (a : ℂ) {y : S2} (hy : y ≠ -pt 2) :
    ‖nodeU_chart (p1cgSc a y)‖ = ‖nodeSa_c a‖ * ‖nodeU_chart y‖ := by
  rw [p1cgSc_chi_apply a hy, norm_mul]

/-- `|χ(R y)| = 1/|χ(y)|`. -/
lemma p1hh_norm_R {y : S2} (hy : y ≠ -pt 2) (h2 : y ≠ pt 2) :
    ‖nodeU_chart (gwIso_R y)‖ = ‖nodeU_chart y‖⁻¹ := by
  have h0 : nodeU_chart y ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hy).1 h)
  conv_lhs => rw [← nodeSa_chi_symm_chi hy, p1cg_R_chi h0, nodeSa_chi_chi_symm, norm_inv]

lemma p1hh_flip_R (y : S2) : rotS ntFlip (gwIso_R y) = y := by
  rw [← p1cg_R_eq_flip, gwIso_R_R]

lemma p1hh_norm_c_pos (a : ℂ) : 0 < ‖nodeSa_c a‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a)

include hA

/-- Over `a₁ ≠ 0`, near the node `B ∼ C` the family is the one of the middle sphere. -/
lemma p1hhC10_near {y : S2} (hy : y ≠ -pt 2) (h : ‖nodeSa_c a₁‖ * ‖nodeU_chart y‖ ≤ ρ) :
    p1hhC10 A a₁ (Sum.inl y) = p1hhCmp A 1 (rotS ntFlip y) := by
  rw [p1hhC10_inl, p1hfC_ghost hA.fst (p1cgSc_ne a₁ hy) (by rwa [p1hh_norm_Sc a₁ hy]),
    p1cgTheta_Sc, p1hhT1_inr, p1cg_R_eq_flip]

/-- Over `a₁ ≠ 0`, near `-e₂` the family is the one of the main sphere. -/
lemma p1hhC10_far (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) {y : S2}
    (h : y = -pt 2 ∨ 1 / ρ ≤ ‖nodeU_chart y‖) :
    p1hhC10 A a₁ (Sum.inl y) = p1hhCmp A 0 (p1cgSc a₁ y) := by
  rw [p1hhC10_inl, p1hfC_main hA.fst hρ₁, p1hhT1_inl]
  by_cases hy : y = -pt 2
  · exact Or.inl (by rw [hy, p1cgSc_neg])
  · refine Or.inr ?_
    rw [p1hh_norm_Sc a₁ hy, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (h.resolve_left hy) (norm_nonneg _)

/-- Over `a₂ ≠ 0`, near the node `A ∼ B` the family is the one of the middle sphere. -/
lemma p1hhC01_near (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) {y : S2} (hy : y ≠ -pt 2)
    (h : ‖nodeSa_c a₂‖ * ‖nodeU_chart y‖ ≤ ρ) :
    p1hhC01 A a₂ (Sum.inr y) = p1hhCmp A 1 y := by
  rw [p1hhC01_inr, p1hfC_main hA.snd hρ₂, p1hhT2_inl, p1hh_flip_R]
  by_cases h2 : y = pt 2
  · exact Or.inl (by rw [h2, gwIso_R_pt2])
  · refine Or.inr ?_
    have h0 : 0 < ‖nodeU_chart y‖ :=
      norm_pos_iff.2 fun h => h2 ((nodeSa_chi_eq_zero_iff hy).1 h)
    rw [p1hh_norm_R hy h2, div_le_iff₀ hA.pos, inv_mul_eq_div, le_div_iff₀ h0]
    exact h

/-- **The family over `a₁ ≠ 0 = a₂`** as a twist of two spheres with one node. -/
def p1hhT10 (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) : P1hdTw twoSpheres :=
  p1hhTw2 (fun y => p1hfC (p1hhT1 A) a₁ (p1cgSc a₁ y)) (p1hhCmp A 2)
    (fun y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := p1hfC (p1hhT1 A) a₁) y
      (p1hfC_smooth hA.fst hρ₁ _) (p1hh_Sc_smooth a₁ y)) (p1hhCmp_smooth A 2) (by
    obtain ⟨c₀, h1, h2⟩ := p1hh_node1 A
    refine ⟨c₀, ?_, h2⟩
    have hU : (pt 2 : S2) ∈ {y : S2 | y ≠ -pt 2 ∧ ‖nodeU_chart y‖ < ρ / ‖nodeSa_c a₁‖} :=
      ⟨pt_ne_neg 2, by
        rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, norm_zero]
        exact div_pos hA.pos (p1hh_norm_c_pos a₁)⟩
    filter_upwards [h1, (p1hf_isOpen_disc _).mem_nhds hU] with y hy hy'
    refine (p1hhC10_near hA hy'.1 ?_).trans hy
    have := hy'.2.le
    rwa [le_div_iff₀ (p1hh_norm_c_pos a₁), mul_comm] at this)

lemma p1hhT10_c (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) :
    (p1hhT10 hA hρ₁).c = p1hhC10 A a₁ := rfl

/-- **The family over `a₁ = 0 ≠ a₂`** as a twist of two spheres with one node. -/
def p1hhT01 (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) : P1hdTw twoSpheres :=
  p1hhTw2 (p1hhCmp A 0) (fun y => p1hfC (p1hhT2 A) a₂ (gwIso_R y)) (p1hhCmp_smooth A 0)
    (fun y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := p1hfC (p1hhT2 A) a₂) y
      (p1hfC_smooth hA.snd hρ₂ _) (gwIso_R.contMDiff y)) (by
    obtain ⟨c₀, h1, h2⟩ := p1hh_node0 A
    refine ⟨c₀, h1, ?_⟩
    have hU : (pt 2 : S2) ∈ {y : S2 | y ≠ -pt 2 ∧ ‖nodeU_chart y‖ < ρ / ‖nodeSa_c a₂‖} :=
      ⟨pt_ne_neg 2, by
        rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, norm_zero]
        exact div_pos hA.pos (p1hh_norm_c_pos a₂)⟩
    filter_upwards [h2, (p1hf_isOpen_disc _).mem_nhds hU] with y hy hy'
    refine (p1hhC01_near hA hρ₂ hy'.1 ?_).trans hy
    have := hy'.2.le
    rwa [le_div_iff₀ (p1hh_norm_c_pos a₂), mul_comm] at this)

lemma p1hhT01_c (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) :
    (p1hhT01 hA hρ₂).c = p1hhC01 A a₂ := rfl

/-- **The family over `a₁ ≠ 0` is constant on the discs at the remaining node.** -/
theorem p1hh_flat10 (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (h1 : ‖nodeSa_c a₁‖ ≤ 1) :
    P1hfFlat (p1hhT10 hA hρ₁) ρ := by
  have key : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ ρ →
      p1hhC10 A a₁ (Sum.inl y) = (p1hhT2 A).c (Sum.inl y) := fun y hy hyρ => by
    refine p1hhC10_near hA hy (le_trans ?_ hyρ)
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have e2 : p1hhC10 A a₁ (Sum.inl (pt 2)) = (p1hhT2 A).c (Sum.inl (pt 2)) :=
    key _ (pt_ne_neg 2) (by
      rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, norm_zero]; exact hA.pos.le)
  exact ⟨hA.pos, fun y hy hyρ => (key y hy hyρ).trans ((hA.snd.main y hy hyρ).trans e2.symm),
    fun y hy hyρ => (hA.snd.ghost y hy hyρ).trans e2.symm⟩

/-- **The family over `a₂ ≠ 0` is constant on the discs at the remaining node.** -/
theorem p1hh_flat01 (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) (h1 : ‖nodeSa_c a₂‖ ≤ 1) :
    P1hfFlat (p1hhT01 hA hρ₂) ρ :=
  ⟨hA.pos, fun y hy hyρ => hA.fst.main y hy hyρ, fun y hy hyρ =>
    (p1hhC01_near hA hρ₂ hy ((mul_le_of_le_one_left (norm_nonneg _) h1).trans hyρ)).trans
      (hA.fst.ghost y hy hyρ)⟩

/-- **The family over `a₁, a₂ ≠ 0` is the cut of the family over `a₂ = 0`.** -/
lemma p1hhC11_eq (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) :
    p1hhC11 A a₁ a₂ = p1hfC (p1hhT10 hA hρ₁) a₂ := rfl

/-- **The family over `a₁, a₂ ≠ 0` is smooth.** -/
theorem p1hhC11_smooth (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (h1 : ‖nodeSa_c a₁‖ ≤ 1)
    (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) :
    ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (p1hhC11 A a₁ a₂) := by
  rw [p1hhC11_eq hA hρ₁]
  exact p1hfC_smooth (p1hh_flat10 hA hρ₁ h1) hρ₂

/-- Outside the disc `|χ| < |c(a₂)|/ρ` the family is the one over `a₂ = 0`. -/
lemma p1hhC11_main (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (h1 : ‖nodeSa_c a₁‖ ≤ 1)
    (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) {y : S2}
    (h : y = -pt 2 ∨ ‖nodeSa_c a₂‖ / ρ ≤ ‖nodeU_chart y‖) :
    p1hhC11 A a₁ a₂ y = p1hhC10 A a₁ (Sum.inl y) := by
  rw [p1hhC11_eq hA hρ₁, p1hfC_main (p1hh_flat10 hA hρ₁ h1) hρ₂ h]; rfl

/-- On the disc `|χ| ≤ ρ` the family is the one of the end sphere at the partner point. -/
lemma p1hhC11_end (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (h1 : ‖nodeSa_c a₁‖ ≤ 1)
    {y : S2} (hy : y ≠ -pt 2) (h : ‖nodeU_chart y‖ ≤ ρ) :
    p1hhC11 A a₁ a₂ y = p1hhCmp A 2 (p1cgTheta a₂ y) := by
  rw [p1hhC11_eq hA hρ₁, p1hfC_ghost (p1hh_flat10 hA hρ₁ h1) hy h]; rfl

/-- **On the first neck beyond the discs the family over `a₁, a₂ ≠ 0` is constant**, the value of
`A` at the node `A ∼ B`. -/
lemma p1hhC11_neck1 (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (h1 : ‖nodeSa_c a₁‖ ≤ 1)
    (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) (h2 : ‖nodeSa_c a₂‖ ≤ 1) {y : S2}
    (hy : y ≠ -pt 2) (h : 1 / ρ ≤ ‖nodeU_chart y‖) (h' : ‖nodeSa_c a₁‖ * ‖nodeU_chart y‖ ≤ ρ) :
    p1hhC11 A a₁ a₂ y = p1hhCmp A 0 (pt 2) := by
  rw [p1hhC11_main hA hρ₁ h1 hρ₂ (Or.inr (le_trans (div_le_div_of_nonneg_right h2 hA.pos.le) h)),
    p1hhC10_inl, p1hfC_mid hA.fst hρ₁ (p1cgSc_ne a₁ hy), p1hhT1_inl]
  · rw [p1hh_norm_Sc a₁ hy, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · rwa [p1hh_norm_Sc a₁ hy]

/-- **On the second neck beyond the discs the family over `a₁, a₂ ≠ 0` is constant**, the value of
`A` at the node `B ∼ C`. -/
lemma p1hhC11_neck2 (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (h1 : ‖nodeSa_c a₁‖ ≤ 1)
    (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) {y : S2} (hy : y ≠ -pt 2)
    (h : ‖nodeSa_c a₂‖ / ρ ≤ ‖nodeU_chart y‖) (h' : ‖nodeU_chart y‖ ≤ ρ) :
    p1hhC11 A a₁ a₂ y = p1hhCmp A 1 (-pt 2) := by
  have hf := p1hh_flat10 hA hρ₁ h1
  rw [p1hhC11_eq hA hρ₁, p1hfC_mid hf hρ₂ hy h h', ← p1cd_flip_pt2]
  exact p1hhC10_near hA (pt_ne_neg 2) (by
    rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, norm_zero, mul_zero]; exact hA.pos.le)

end Glue

/-! ## 3. The maps and their regularity -/

section Maps

variable (A : P1hdTw chain3.X) (β : ℝ → ℝ) (a₁ a₂ : ℂ) (u : chain3.X.S → S2)

/-- **The map over `a₁ ≠ 0 = a₂`**: `y ↦ M_{C₁₀(y)}(⊕_{a₁} u (y))`. -/
def p1hhMap10 (x : twoSpheres.S) : S2 := p1Mob (p1hhC10 A a₁ x) (p1cgGl10 u β a₁ x)

/-- **The map over `a₁ = 0 ≠ a₂`**: `y ↦ M_{C₀₁(y)}(⊕_{a₂} u (y))`. -/
def p1hhMap01 (x : twoSpheres.S) : S2 := p1Mob (p1hhC01 A a₂ x) (p1cgGl01 u β a₂ x)

/-- **The map over `a₁, a₂ ≠ 0`**: `y ↦ M_{C₁₁(y)}(⊕_{a₂}⊕_{a₁} u (y))`. -/
def p1hhMap11 (y : S2) : S2 := p1Mob (p1hhC11 A a₁ a₂ y) (p1cgGl11 u β a₁ a₂ y)

variable {A β a₁ a₂ u} {ρ : ℝ} (hA : P1hhFlat A ρ)

lemma p1hhMap10_act (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) :
    p1hhMap10 A β a₁ u = (p1hhT10 hA hρ₁).act (p1cgGl10 u β a₁) := rfl

lemma p1hhMap01_act (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) :
    p1hhMap01 A β a₂ u = (p1hhT01 hA hρ₂).act (p1cgGl01 u β a₂) := rfl

lemma p1hhMap11_gl (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) :
    p1hhMap11 A β a₁ a₂ u = p1hfGl (p1hhT10 hA hρ₁) β a₂ (p1cgGl10 u β a₁) := rfl

/-- **The maps on the chain have the regularity of the objects.** -/
theorem p1hh_reg00 (A : P1hdTw chain3.X) {d : ℝ} (hd : 0 ≤ d) (h : NTOCReg (T := chain3) d u) :
    NTOCReg (T := chain3) d (A.act u) where
  continuous := A.act_continuous h.continuous
  nodal x hx := by
    obtain ⟨p, hp, hxp⟩ := hx
    exact p1hf_isClassNear hd h.continuous (h.nodal x ⟨p, hp, hxp⟩) (A.near hp hxp)
  regular x hx := p1hf_isHlocNear A.smooth h.continuous (h.regular x hx)
  matching x y hxy := A.act_node hxy (h.matching x y hxy)

include hA in
/-- **The maps over `a₁ ≠ 0 = a₂` have the regularity of the objects.** -/
theorem p1hh_reg10 (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) {d : ℝ} (hd : 0 ≤ d)
    (h : P1NReg0 d (p1cgGl10 u β a₁)) : P1NReg0 d (p1hhMap10 A β a₁ u) :=
  p1hf_reg0 (p1hhT10 hA hρ₁) hd h

include hA in
/-- **The maps over `a₁ = 0 ≠ a₂` have the regularity of the objects.** -/
theorem p1hh_reg01 (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) {d : ℝ} (hd : 0 ≤ d)
    (h : P1NReg0 d (p1cgGl01 u β a₂)) : P1NReg0 d (p1hhMap01 A β a₂ u) :=
  p1hf_reg0 (p1hhT01 hA hρ₂) hd h

include hA in
/-- **The maps over `a₁, a₂ ≠ 0` have the regularity of the objects.** -/
theorem p1hh_reg11 (hρ₁ : Real.exp (-Real.pi * glLength a₁) ≤ ρ) (h1 : ‖nodeSa_c a₁‖ ≤ 1)
    (hρ₂ : Real.exp (-Real.pi * glLength a₂) ≤ ρ) {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    (h : P1NRegSa a ha0 ha (p1cgGl11 u β a₁ a₂)) : P1NRegSa a ha0 ha (p1hhMap11 A β a₁ a₂ u) := by
  have hc := p1hhC11_smooth hA hρ₁ h1 hρ₂
  constructor
  · have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        fun x => ((p1hhC11 A a₁ a₂ x, p1cgGl11 u β a₁ a₂ x) : p1Conf3 × S2)) :=
      contMDiff_p1Mob.continuous.comp (hc.continuous.prodMk h.continuous)
    exact h1
  · intro x
    exact p1hf_isHlocNear (X := nodeSa_surf a ha0 ha) hc h.continuous (h.regular x)

end Maps

/-! ## 4. The twisted maps and the maps of the untwisted chart -/

section Compare

variable (A : P1hdTw chain3.X) (L : LocalAddition E2 S2) (β : ℝ → ℝ) (a₁ a₂ : ℂ)
  (η : Section E2 chain3.X)

lemma p1hh_map00_std : p1CMap00 L p1Std η = ntExp ntCentre3 L η := funext fun _ => p1Mob_std _
lemma p1hh_map10_std : p1CMap10 L p1Std β a₁ η = p1cgGl10 (ntExp ntCentre3 L η) β a₁ :=
  funext fun _ => p1Mob_std _
lemma p1hh_map01_std : p1CMap01 L p1Std β a₂ η = p1cgGl01 (ntExp ntCentre3 L η) β a₂ :=
  funext fun _ => p1Mob_std _
lemma p1hh_map11_std : p1CMap11 L p1Std β a₁ a₂ η = p1cgGl11 (ntExp ntCentre3 L η) β a₁ a₂ :=
  funext fun _ => p1Mob_std _

/-- **Over `a = 0` the map is the untwisted map followed by `M_{A(y)}`.** -/
theorem p1hh_map00_eq (x : chain3.X.S) :
    A.act (ntExp ntCentre3 L η) x = p1Mob (A.c x) (p1CMap00 L p1Std η x) := by
  rw [p1hh_map00_std]; rfl

/-- **Over `a₁ ≠ 0 = a₂` the map is the untwisted map followed by `M_{C₁₀(y)}`.** -/
theorem p1hh_map10_eq (x : twoSpheres.S) : p1hhMap10 A β a₁ (ntExp ntCentre3 L η) x =
    p1Mob (p1hhC10 A a₁ x) (p1CMap10 L p1Std β a₁ η x) := by
  rw [p1hh_map10_std]; rfl

/-- **Over `a₁ = 0 ≠ a₂` the map is the untwisted map followed by `M_{C₀₁(y)}`.** -/
theorem p1hh_map01_eq (x : twoSpheres.S) : p1hhMap01 A β a₂ (ntExp ntCentre3 L η) x =
    p1Mob (p1hhC01 A a₂ x) (p1CMap01 L p1Std β a₂ η x) := by
  rw [p1hh_map01_std]; rfl

/-- **Over `a₁, a₂ ≠ 0` the map is the untwisted map followed by `M_{C₁₁(y)}`.** -/
theorem p1hh_map11_eq (y : S2) : p1hhMap11 A β a₁ a₂ (ntExp ntCentre3 L η) y =
    p1Mob (p1hhC11 A a₁ a₂ y) (p1CMap11 L p1Std β a₁ a₂ η y) := by
  rw [p1hh_map11_std]; rfl

end Compare

end GWMemoir
