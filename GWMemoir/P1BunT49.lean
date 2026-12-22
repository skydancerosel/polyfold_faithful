import GWMemoir.P1BunT48
import GWMemoir.GwIsoFormAct

/-!
# Reading forms on the chain at its two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (p. 51), §3.1 (p. 66) and
Lemma 3.17 (pp. 72–74), for the forms on the chain `A ∪ B ∪ C` along the constant map `e₂`.  The
component `B` meets both nodes; it is divided by the cut-off `θ` of the height, which is `1` for
heights `≥ -1/2` and `0` for heights `≤ -9/10`.

* `p1bvsD`, `p1bvsN`: the representative of a form on `S²` on a disc and on the neck at `e₂`; the
  representatives of the forms on the chain and on two spheres are those of their components;
* **`p1bvR1`** `F ↦ (F_A, θ F_B)`, **`p1bvR2`** `F ↦ (r^*((1 - θ) F_B), F_C)`: sc-operators from the
  blocks of a corner chart to those of the atlases `p1csA1`, `p1csA2` of two spheres;
* **`p1bvS1`** `μ ↦ (μ₁, θ μ₂, 0)`, **`p1bvS2`** `μ ↦ (0, (1 - θ) r^*μ₁, μ₂)`: sc-operators back.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. The representatives of a form on `S²` -/

section Atoms

/-- The representative of `ζ` on the disc of scale `ε` at `z`. -/
def p1bvsD (z : S2) (ε : ℝ) (d : Fin 2) (k : NN) (ζ : Form E2 sphere3) (p : ℝ × ℝ) : ℝ :=
  discCut p * crd k (ζ (p1nsDp z ε p) (tangentCoordChange 𝓘(ℝ, E2) z (p1nsDp z ε p)
    (p1nsDp z ε p) (EuclideanSpace.single d 1)))

/-- The representative of `ζ` on the neck at `e₂` starting at `s₀`. -/
def p1bvsN (s₀ : ℝ) (k : NN) (ζ : Form E2 sphere3) (q : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (q.1 - s₀) * crd k (ζ (zyPS q) (zyDS q))

lemma p1bvsD_mul (z : S2) (ε : ℝ) (d : Fin 2) (k : NN) (g : S2 → ℝ) (ζ : Form E2 sphere3)
    (p : ℝ × ℝ) : p1bvsD z ε d k (zwMul (X := sphere3) g ζ) p =
      g (p1nsDp z ε p) * p1bvsD z ε d k ζ p := by
  have h : ∀ v : E2, crd k ((zwMul (X := sphere3) g ζ) (p1nsDp z ε p) v) =
      g (p1nsDp z ε p) * crd k (ζ (p1nsDp z ε p) v) := fun v => by
    change crd k (g (p1nsDp z ε p) • ζ (p1nsDp z ε p) v) = _
    rw [map_smul, smul_eq_mul]
  rw [p1bvsD, h, p1bvsD]; ring

lemma p1bvsD_zero (z : S2) (ε : ℝ) (d : Fin 2) (k : NN) (p : ℝ × ℝ) :
    p1bvsD z ε d k 0 p = 0 := by
  change discCut p * crd k (0 : E2) = 0
  rw [map_zero, mul_zero]

/-- A form which vanishes on the closed disc has representative `0`. -/
lemma p1bvsD_eq_zero {z : S2} {ε : ℝ} (d : Fin 2) (k : NN) {ζ : Form E2 sphere3}
    (h : ∀ p ∈ closedDisc, ζ (p1nsDp z ε p) = 0) (p : ℝ × ℝ) : p1bvsD z ε d k ζ p = 0 := by
  by_cases hp : p ∈ closedDisc
  · rw [p1bvsD, h p hp]
    change discCut p * crd k (0 : E2) = 0
    rw [map_zero, mul_zero]
  · have h0 : discCut p = 0 := by
      by_contra h
      have := discD_of_discCut_ne h
      simp only [discD, closedDisc, mem_ofPred_eq] at this hp
      linarith
    rw [p1bvsD, h0, zero_mul]

/-- **The half-turn on the discs.** -/
lemma p1bvsD_rot (z : S2) (ε : ℝ) (d : Fin 2) (k : NN) (ζ : Form E2 sphere3) (p : ℝ × ℝ) :
    p1bvsD z ε d k (p1byRot ζ) p =
      ∑ t : Fin 2, gwIsoFA_O z t d * p1bvsD (gwIso_R z) ε t k ζ (gwIso_ψ z p) := by
  have hT := gwIsoFA_mfderiv_R (gwIsoFA_discPt_mem z ε p) (EuclideanSpace.single d 1)
  erw [gwIsoFA_O_single z d] at hT
  have e : gwIso_R (p1nsDp z ε p) = p1nsDp (gwIso_R z) ε (gwIso_ψ z p) := p1cs_R_dp' z ε p
  have h1 : p1bvsD z ε d k (p1byRot ζ) p = discCut p * crd k (ζ (gwIso_R (p1nsDp z ε p))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (p1nsDp z ε p) (tangentCoordChange 𝓘(ℝ, E2) z
        (p1nsDp z ε p) (p1nsDp z ε p) (EuclideanSpace.single d 1)))) := rfl
  rw [h1]
  erw [hT]
  change discCut p * crd k (ζ (gwIso_R (p1nsDp z ε p)) (tangentCoordChange 𝓘(ℝ, E2) (gwIso_R z)
    (gwIso_R (p1nsDp z ε p)) (gwIso_R (p1nsDp z ε p)) _)) = _
  rw [e, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, map_smul, map_smul, smul_eq_mul, p1bvsD, gwIso_discCut_ψ z p]
  exact mul_left_comm _ _ _

lemma p1bvsN_zero (s₀ : ℝ) (k : NN) (q : ℝ × ℝ) : p1bvsN s₀ k 0 q = 0 := by
  change _ * crd k (0 : E2) = 0
  rw [map_zero, mul_zero]

/-- The height on the necks. -/
lemma p1bv_ht_PS {s₀ : ℝ} (h1 : 1 ≤ s₀) {q : ℝ × ℝ} (hq : s₀ < q.1) :
    9 / 10 ≤ p1nsHt (zyPS q) := by
  refine p1ns_ht_neck ?_
  rw [norm_expPolar]
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

/-- A cut-off which is `c` for heights `≥ 9/10` is a constant factor on the neck. -/
lemma p1bvsN_mul {s₀ : ℝ} (h1 : 1 ≤ s₀) (k : NN) {g : S2 → ℝ} {c : ℝ}
    (hg : ∀ y, 9 / 10 ≤ p1nsHt y → g y = c) (ζ : Form E2 sphere3) (q : ℝ × ℝ) :
    p1bvsN s₀ k (zwMul (X := sphere3) g ζ) q = c * p1bvsN s₀ k ζ q := by
  rcases le_or_gt q.1 s₀ with hq | hq
  · rw [p1bvsN, p1bvsN, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul,
      mul_zero]
  · have h : crd k ((zwMul (X := sphere3) g ζ) (zyPS q) (zyDS q)) =
        c * crd k (ζ (zyPS q) (zyDS q)) := by
      change crd k (g (zyPS q) • ζ (zyPS q) (zyDS q)) = _
      rw [hg _ (p1bv_ht_PS h1 hq), map_smul, smul_eq_mul]
    rw [p1bvsN, h, p1bvsN]; ring

end Atoms

/-! ## 2. The representatives on the chain and on two spheres -/

section Read

lemma p1bv_discRep_chain {q₀ : S2} (A : SectionAtlas (E := E2) chain3.X (fun _ => q₀))
    {i : Fin A.nd} {v : Fin (chain3.k + 1)} {z : S2} (hc : NTSph.comp chain3.k v z = A.center i)
    (d : Fin 2) (k : NN) (ξ : Form E2 chain3.X) (p : ℝ × ℝ) :
    formDiscRep A i d k ξ p = p1bvsD z (A.ε i) d k (p1byCmp v ξ) p := by
  rw [formDiscRep, p1bt8_formAt_const (fun _ => rfl), ← hc, p1cs_discPt_comp, ntTcc_comp]
  rfl

lemma p1bv_discRep_inl {q₀ : E2} (A : SectionAtlas (E := E2) twoSpheres (fun _ => q₀))
    {i : Fin A.nd} {z : S2} (hc : A.center i = Sum.inl z)
    (d : Fin 2) (k : NN) (ν : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep A i d k ν p = p1bvsD z (A.ε i) d k (p1byL ν) p := by
  rw [formDiscRep, p1bt8_formAt_const (fun _ => rfl), hc, p1ns_discPt_inl]
  exact congrArg (fun L : E2 →L[ℝ] E2 => discCut p * crd k (ν (Sum.inl (p1nsDp z (A.ε i) p))
    (L (EuclideanSpace.single d 1)))) (zx_tcc_side true z (p1nsDp z (A.ε i) p) (p1nsDp z (A.ε i) p))

lemma p1bv_discRep_inr {q₀ : E2} (A : SectionAtlas (E := E2) twoSpheres (fun _ => q₀))
    {i : Fin A.nd} {z : S2} (hc : A.center i = Sum.inr z)
    (d : Fin 2) (k : NN) (ν : Form E2 twoSpheres) (p : ℝ × ℝ) :
    formDiscRep A i d k ν p = p1bvsD z (A.ε i) d k (p1byR ν) p := by
  rw [formDiscRep, p1bt8_formAt_const (fun _ => rfl), hc, p1ns_discPt_inr]
  exact congrArg (fun L : E2 →L[ℝ] E2 => discCut p * crd k (ν (Sum.inr (p1nsDp z (A.ε i) p))
    (L (EuclideanSpace.single d 1)))) (zx_tcc_side false z (p1nsDp z (A.ε i) p)
      (p1nsDp z (A.ε i) p))

lemma p1bv_neckS_inl {q₀ : E2} (A : SectionAtlas (E := E2) twoSpheres (fun _ => q₀))
    (hA : IsStdNeck A) {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2)) (k : NN)
    (ν : Form E2 twoSpheres) (q : ℝ × ℝ) :
    formNeckRep A j k ν q = p1bvsN (A.s0 j) k (p1byL ν) q := by
  rw [formNeckRep, hA j, hj, zy_formInPolar_inl]; rfl

lemma p1bv_neckS_inr {q₀ : E2} (A : SectionAtlas (E := E2) twoSpheres (fun _ => q₀))
    (hA : IsStdNeck A) {j : Fin A.nn} (hj : A.node j = Sum.inr (pt 2)) (k : NN)
    (ν : Form E2 twoSpheres) (q : ℝ × ℝ) :
    formNeckRep A j k ν q = p1bvsN (A.s0 j) k (p1byR ν) q := by
  rw [formNeckRep, hA j, hj, zy_formInPolar_inr]; rfl

variable (C : NTChart chain3 ntCentre3)

lemma p1bv_neckRep_JA (k : NN) (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    formNeckRep C.A (p1csJA C) k ξ q = p1bvsN (C.A.s0 (p1csJA C)) k (p1byCmp 0 ξ) q := by
  have e : p1csJA C = ntNodeX C.A p1ccrMG :=
    p1cs_node_injective C ((p1csJA_node C).trans (p1ci_nodeX0 C).symm)
  rw [e, p1by_neckRep_const, p1by_readX0]; rfl

lemma p1bv_neckRep_JB (k : NN) (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    formNeckRep C.A (p1csJB C) k ξ q = p1bvsN (C.A.s0 (p1csJB C)) k (p1byCmp 1 ξ) q := by
  have e : p1csJB C = ntNodeY C.A p1ccrMG :=
    p1cs_node_injective C ((p1csJB_node C).trans (p1ci_nodeY0 C).symm)
  rw [e, p1by_neckRep_const, p1by_readY0]; rfl

lemma p1bv_neckRep_JB' (k : NN) (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    formNeckRep C.A (p1csJB' C) k ξ q =
      p1bvsN (C.A.s0 (p1csJB' C)) k (p1byRot (p1byCmp 1 ξ)) q := by
  have e : p1csJB' C = ntNodeX C.A p1ccrGG :=
    p1cs_node_injective C ((p1csJB'_node C).trans ((p1ci_nodeX1 C).trans
      (congrArg (NTSph.comp chain3.k 1) p1ci_flip_pt2)).symm)
  rw [e, p1by_neckRep_const, p1by_readX1]; rfl

lemma p1bv_neckRep_JC (k : NN) (ξ : Form E2 chain3.X) (q : ℝ × ℝ) :
    formNeckRep C.A (p1csJC C) k ξ q = p1bvsN (C.A.s0 (p1csJC C)) k (p1byCmp 2 ξ) q := by
  have e : p1csJC C = ntNodeY C.A p1ccrGG :=
    p1cs_node_injective C ((p1csJC_node C).trans (p1ci_nodeY1 C).symm)
  rw [e, p1by_neckRep_const, p1by_readY1]; rfl

/-- **The four necks of a corner chart.** -/
lemma p1bv_neck_cases (j : Fin C.A.nn) :
    j = p1csJA C ∨ j = p1csJB C ∨ j = p1csJB' C ∨ j = p1csJC C := by
  rcases p1cs_nodal_cases (C.node_nodal j) with h | h | h | h
  · exact Or.inl (p1cs_node_injective C (h.trans (p1csJA_node C).symm))
  · exact Or.inr (Or.inl (p1cs_node_injective C (h.trans (p1csJB_node C).symm)))
  · exact Or.inr (Or.inr (Or.inl (p1cs_node_injective C (h.trans (p1csJB'_node C).symm))))
  · exact Or.inr (Or.inr (Or.inr (p1cs_node_injective C (h.trans (p1csJC_node C).symm))))

end Read

/-! ## 3. Discs which are kept or turned -/

section Disc

variable {Q Q' : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold 𝓘(ℝ, E2) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace E2 Q'] [IsManifold 𝓘(ℝ, E2) ∞ Q']
  {m m' : ℕ} {X : NodalSurface m} {X' : NodalSurface m'} {u : X.S → Q} {u' : X'.S → Q'}
  {A : SectionAtlas (E := E2) X u} {A' : SectionAtlas (E := E2) X' u'}
  {Ψ : Form E2 X → Form E2 X'} {i : Fin A'.nd}

/-- A disc which is kept, with a smooth factor. -/
lemma p1bvDisc_id (t : Fin A.nd) {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (h : ∀ ξ d k p, formDiscRep A' i d k (Ψ ξ) p = G p * formDiscRep A t d k ξ p) :
    P1BvDisc A A' Ψ i := by
  refine Or.inr ⟨t, idCC, fun d e p => chiP p * G p * (if e = d then 1 else 0),
    fun d e => (contDiff_chiP.mul hG).mul contDiff_const, fun d e => ?_, fun ξ d k p => ?_⟩
  · refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    exact hp (by simp only [h0, zero_mul])
  · rw [h, Finset.sum_eq_single d (fun e _ he => by
        beta_reduce; rw [if_neg he, mul_zero, zero_mul])
      (fun hd => absurd (Finset.mem_univ d) hd)]
    beta_reduce
    rw [if_pos rfl]
    change G p * formDiscRep A t d k ξ p = chiP p * G p * 1 * formDiscRep A t d k ξ p
    have h2 : chiP p * formDiscRep A t d k ξ p = formDiscRep A t d k ξ p := by
      rw [formDiscRep, ← mul_assoc, mul_comm (chiP p), discCut_mul_chiP]
    linear_combination (-(G p)) * h2

/-- A disc which is turned by the half-turn, with a smooth factor. -/
lemma p1bvDisc_rot (t : Fin A.nd) (c : S2) {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (h : ∀ ξ d k p, formDiscRep A' i d k (Ψ ξ) p =
      G p * ∑ e : Fin 2, gwIsoFA_O c e d * formDiscRep A t e k ξ (gwIso_ψ c p)) :
    P1BvDisc A A' Ψ i := by
  refine Or.inr ⟨t, gwIso_cc c, fun d e p => gwIso_b p * G p * gwIsoFA_O c e d,
    fun d e => (gwIso_b_smooth.mul hG).mul contDiff_const, fun d e => ?_, fun ξ d k p => ?_⟩
  · refine (closure_mono ?_ : tsupport _ ⊆ tsupport gwIso_b).trans gwIso_b_supp
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    exact hp (by simp only [h0, zero_mul])
  · rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    change G p * (gwIsoFA_O c e d * formDiscRep A t e k ξ (gwIso_ψ c p)) =
      gwIso_b p * G p * gwIsoFA_O c e d * formDiscRep A t e k ξ (gwIso_ψ c p)
    have h2 : gwIso_b p * formDiscRep A t e k ξ (gwIso_ψ c p) =
        formDiscRep A t e k ξ (gwIso_ψ c p) := by
      rw [formDiscRep, ← mul_assoc, gwIso_b_mul_discCut]
    linear_combination (-(G p * gwIsoFA_O c e d)) * h2

end Disc

end GWMemoir
