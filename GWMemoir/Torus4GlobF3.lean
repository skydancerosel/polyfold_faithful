import GWMemoir.Torus4GlobF2

/-!
# The family form of Theorem 2.55 near the nodes, III: multipliers, scalings and the forward
identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55,
p. 56) and §3.3.

* `t4k_exists_mul`: on a surface without nodes, for a constant map, multiplication by a smooth
  function is an sc-operator of the blocks (`secOp` with the coefficients of `g ρ_j`).
* `t4k_inv_*`: the Möbius maps `z ↦ q/(rz)` are involutions exchanging `e₂` and `-e₂`.
* `t4k_b_scale`: `b_{R₀}(e^{π(R - R₀)} w) = b_R(w)`; `t4kG_scale`: `b_R ∘ χ = (b_{R₀} ∘ χ) ∘ D`,
  `D = (z ↦ 1/z) ∘ (z ↦ 1/(λz))`.
* `t4k_glue_fwd`: `nodeSec_G a η z = b(z) ζ₁(z) + (1 - b(z)) ζ₂(I_a z)` for the sections
  `ζ_i = φ η_i + (1 - φ) η_i(e₂)`, `φ = b_{R₀} ∘ χ`, `R(a) + 4 ≤ R₀`.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Multiplication by a smooth function -/

section Mul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q)

include hX hT hu in
/-- **Multiplication by a smooth function is an sc-operator of the blocks** (no nodes, constant
map, charts onto `ℝ²`). -/
theorem t4k_exists_mul (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (g : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯) :
    ∃ P : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono),
      ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsRep η v →
        IsRep (A := A) (fun y => g y • η y) (P 0 v) := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  set ρ' : Fin A.nd → C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯ := fun j => g * ρ j with hρ'def
  have hρ'' : ∀ j, tsupport (ρ' j) ⊆ discSet (A.center j) (A.ε j) := fun j =>
    (tsupport_mul_subset_right (f := (g : X.S → ℝ)) (g := (ρ j : X.S → ℝ))).trans (hρ' j)
  choose D hDK hDψ using fun i j : Fin A.nd =>
    exists_chartChange hT (ρ := ρ' j) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ'' j)
  have hc : ∀ i j, ContDiff ℝ ∞ (coefS (ρ' j) (A.center i) (A.ε i) (A.center j) (A.ε j)) :=
    fun i j => contDiff_coefS hT (ρ' j) _ _ _ _ (hρ'' j)
  have hs : ∀ i j, tsupport (coefS (ρ' j) (A.center i) (A.ε i) (A.center j) (A.ε j)) ⊆
      (D i j).K := fun i j => (hDK i j).symm ▸ tsupport_coefS_sub hT _ _ _ _ _
  have hnn := isEmpty_neck_of_nodes_empty hX A
  set Φ := secOp δ h0 hmono D
    (fun i j => coefS (ρ' j) (A.center i) (A.ε i) (A.center j) (A.ε j)) hc hs with hΦ
  have hop : IsScOperator (Φ 0) := fun n => ⟨Φ n, toBase_secOp _ _ _ _ hnn n⟩
  refine ⟨hop.toScOperator, fun η v hr => ⟨fun i k => ?_, fun j => isEmptyElim j⟩⟩
  rw [IsScOperator.toScOperator_zero]
  have h1 : ∀ᵐ x ∂cyl, ∀ j, coefS (ρ' j) (A.center i) (A.ε i) (A.center j) (A.ε j) x *
      H.val (v.1 (j, k)) ((D i j).ψ x) =
        coefS (ρ' j) (A.center i) (A.ε i) (A.center j) (A.ε j) x *
          discRep A j k η ((D i j).ψ x) :=
    ae_all_iff.2 fun j => ChartChange.comp_congr (hs i j) (hr.1 j k)
  filter_upwards [coeFn_secOp D _ hc hs v (i, k), h1] with x hx1 hx2
  refine hx1.trans ?_
  simp only [hx2]
  rw [Finset.sum_congr rfl fun j _ => term_rep_eq hT hu (hρ'' j) (hDK i j) (hDψ i j) k η x,
    ← Finset.sum_mul, ← Finset.mul_sum, discRep_const hu]
  have h := ρ.sum_eq_one (x := X.discPt (A.center i) (A.ε i) x) (mem_univ _)
  rw [finsum_eq_sum_of_fintype] at h
  have e : ∑ j, (ρ' j) (X.discPt (A.center i) (A.ε i) x) = g (X.discPt (A.center i) (A.ε i) x) := by
    simp only [hρ'def, ContMDiffMap.coe_mul, Pi.mul_apply, ← Finset.mul_sum]
    rw [h, mul_one]
  rw [e, map_smul, smul_eq_mul, mul_assoc]

end Mul

/-! ## 2. The involutions `z ↦ q/(rz)` -/

section Inv

variable {q r : ℂ}

lemma t4k_inv_neg (hr : r ≠ 0) : nodeSaMfd_mob 0 q r 0 (-pt 2) = pt 2 := by
  rw [nodeSaMfd_mob_neg, zero_div, nodeSa_chi_symm_zero]

lemma t4k_inv_pt2 : nodeSaMfd_mob 0 q r 0 (pt 2) = -pt 2 := by
  rw [nodeSaMfd_mob_pole nodeSa_pt2_ne_neg]
  rw [(nodeSa_chi_eq_zero_iff nodeSa_pt2_ne_neg).2 rfl, neg_zero, zero_div]

lemma t4k_inv_of {y : S2} (hy : y ≠ -pt 2) (h0 : nodeU_chart y ≠ 0) :
    nodeSaMfd_mob 0 q r 0 y = nodeU_chart.symm (q / (r * nodeU_chart y)) := by
  rw [nodeSaMfd_mob_of hy (by rw [neg_zero, zero_div]; exact h0)]
  congr 1
  simp [nodeSaMfd_F]

lemma t4k_inv_invol (hq : q ≠ 0) (hr : r ≠ 0) (y : S2) :
    nodeSaMfd_mob 0 q r 0 (nodeSaMfd_mob 0 q r 0 y) = y := by
  by_cases hy : y = -pt 2
  · rw [hy, t4k_inv_neg hr, t4k_inv_pt2]
  by_cases h0 : nodeU_chart y = 0
  · have h2 : y = pt 2 := (nodeSa_chi_eq_zero_iff hy).1 h0
    rw [h2, t4k_inv_pt2, t4k_inv_neg hr]
  have hw : q / (r * nodeU_chart y) ≠ 0 := div_ne_zero hq (mul_ne_zero hr h0)
  rw [t4k_inv_of hy h0, t4k_inv_of (nodeSa_chi_symm_ne _) (by rw [nodeSa_chi_chi_symm]; exact hw),
    nodeSa_chi_chi_symm]
  have e : q / (r * (q / (r * nodeU_chart y))) = nodeU_chart y := by field_simp
  rw [e, nodeSa_chi_symm_chi hy]

/-- `(z ↦ 1/z) ∘ (z ↦ 1/(λz)) = (z ↦ λz)` off `±e₂`. -/
lemma t4k_scale_of {l : ℂ} (hl : l ≠ 0) {y : S2} (hy : y ≠ -pt 2) (h0 : nodeU_chart y ≠ 0) :
    nodeSaMfd_mob 0 1 1 0 (nodeSaMfd_mob 0 1 l 0 y) = nodeU_chart.symm (l * nodeU_chart y) := by
  have hw : (1 : ℂ) / (l * nodeU_chart y) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero hl h0)
  rw [t4k_inv_of hy h0, t4k_inv_of (nodeSa_chi_symm_ne _) (by rw [nodeSa_chi_chi_symm]; exact hw),
    nodeSa_chi_chi_symm]
  congr 1
  field_simp

end Inv

/-! ## 3. The scaling of the cut-off -/

section Scale

/-- **The cut-off under a scaling**: `b_{R₀}(e^{π(R - R₀)} w) = b_R(w)`. -/
lemma t4k_b_scale (R R₀ : ℝ) (w : ℂ) :
    nodeSec_b stdCutoff R₀ ((Real.exp (Real.pi * (R - R₀)) : ℂ) * w) = nodeSec_b stdCutoff R w := by
  by_cases hw : w = 0
  · subst hw; simp [nodeSec_b]
  have hl : (Real.exp (Real.pi * (R - R₀)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [nodeSec_b, nodeSec_b, if_neg (mul_ne_zero hl hw), if_neg hw, norm_mul,
    Complex.norm_of_nonneg (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne'
      (norm_ne_zero_iff.2 hw), Real.log_exp]
  unfold βa
  congr 1
  field_simp
  ring

/-- **The cut-off `b_R ∘ χ` is `b_{R₀} ∘ χ` after the scaling by `e^{π(R - R₀)}`.** -/
lemma t4kG_scale (R R₀ : ℝ) (y : S2) :
    t4kG R₀ (nodeSaMfd_mob 0 1 1 0 (nodeSaMfd_mob 0 1 (Real.exp (Real.pi * (R - R₀)) : ℂ) 0 y)) =
      t4kG R y := by
  have hl : (Real.exp (Real.pi * (R - R₀)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  by_cases hy : y = -pt 2
  · rw [hy, t4k_inv_neg hl, t4k_inv_pt2, t4kG_neg, t4kG_neg]
  by_cases h0 : nodeU_chart y = 0
  · have h2 : y = pt 2 := (nodeSa_chi_eq_zero_iff hy).1 h0
    rw [h2, t4k_inv_pt2, t4k_inv_neg one_ne_zero, t4kG_pt2, t4kG_pt2]
  rw [t4k_scale_of hl hy h0, t4kG_of (nodeSa_chi_symm_ne _), nodeSa_chi_chi_symm, t4k_b_scale,
    t4kG_of hy]

end Scale

/-! ## 4. The forward identity -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The section `ζ_s = φ η_s + (1 - φ) η_s(e₂)` of the sphere `s` (`inl` or `inr`). -/
def t4kZeta (R₀ : ℝ) (ι : S2 → S22) (η : twoSpheres.S → E) (y : S2) : E :=
  t4kG R₀ y • η (ι y) + (1 - t4kG R₀ y) • η (ι (pt 2))

lemma t4kZeta_of_one {R₀ : ℝ} {ι : S2 → S22} {η : twoSpheres.S → E} {y : S2}
    (h : t4kG R₀ y = 1) : t4kZeta R₀ ι η y = η (ι y) := by
  rw [t4kZeta, h, one_smul, sub_self, zero_smul, add_zero]

/-- **The glued map through the sections `ζ_s`**: for `R(a) + 4 ≤ R₀`,
`nodeSec_G a η z = b(z) ζ₁(z) + (1 - b(z)) ζ₂(I_a z)`, `b = b_{R(a)} ∘ χ`. -/
theorem t4k_glue_fwd {a : ℂ} (ha : a ∈ t4kΛ) {R₀ : ℝ} (hR : glLength a + 4 ≤ R₀)
    (η : twoSpheres.S → E) (z : S2) :
    nodeSec_G stdCutoff a η z = t4kG (glLength a) z • t4kZeta R₀ Sum.inl η z +
      (1 - t4kG (glLength a) z) • t4kZeta R₀ Sum.inr η (t4kI a z) := by
  unfold nodeSec_G
  split_ifs with h1 h2
  · subst h1
    rw [t4kG_neg, sub_self, zero_smul, add_zero, one_smul, t4kZeta_of_one (t4kG_neg R₀)]
  · have hz : z = pt 2 := (nodeSa_chi_eq_zero_iff h1).1 h2
    subst hz
    rw [t4kG_pt2, zero_smul, zero_add, sub_zero, one_smul, t4kI_pt2 ha,
      t4kZeta_of_one (t4kG_neg R₀)]
  · rw [t4kG_of h1, ← t4kI_of ha h1 h2]
    congr 1
    · by_cases hb : nodeSec_b stdCutoff (glLength a) (nodeU_chart z) = 0
      · rw [hb, zero_smul, zero_smul]
      · rw [t4kZeta_of_one (by rw [t4kG_of h1]; exact t4k_cut_one hR hb)]
    · by_cases hb : nodeSec_b stdCutoff (glLength a) (nodeU_chart z) = 1
      · rw [hb, sub_self, zero_smul, zero_smul]
      · rw [t4kZeta_of_one]
        rw [t4kI_of ha h1 h2, t4kG_of (nodeSa_chi_symm_ne _), nodeSa_chi_chi_symm]
        exact t4k_cut_one' hR (nodeSa_norm_c a) h2 hb

end Glue

end GWMemoir
