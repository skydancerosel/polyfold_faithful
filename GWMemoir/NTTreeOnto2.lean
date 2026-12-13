import GWMemoir.LevelsNodesEstimate

/-!
# The elliptic estimate on every level, along a constant map from a nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (Propositions 4.7,
4.23), at a constant map `u ≡ q` from a nodal surface `X` with `ChartsOnto X`.  The argument of
`GWMemoir.LinearCRNodesEstimate` and `GWMemoir.LevelsNodesEstimate` uses of `twoSpheres` only one
property of the complex structure, `NTJDiscConst X`: in each disc chart `j ∂_s = b ∂_t` with a
constant `b = ±1` (`jMat_disc_const_two`).  Under it, the statements hold verbatim on `X`.

* `NTJDiscConst X`; `ntJDiscConst_twoSpheres`.
* `NTKTgt`, `ntKOpN`, `ntZKN`, `ntCrOp_eqN`, `ntEstimate_discN`, `ntChiP_mul_of_memN`
  (level `0`, disc rows), `ntXBlk`, `ntPsiBlk`, `ntNeckRowN_eq`, `ntPsiN`, `ntEstimate_neckN`
  (level `0`, neck rows): those of `GWMemoir.LinearCRNodesEstimate` on `X`.
* `NTKTgtL`, `ntKOpNL`, `ntCrOpNL_eq`, `ntEstimate_discNL`, `ntNeckRowNL_eq`,
  `ntEstimate_neckNL`, **`ntEllipticEstimateNL`**: for `0 < δ_M < 2π`,
  `‖ξ‖_{H^{3+M,δ_M}} ≤ C (‖Dξ‖_{H^{2+M,δ_M}} + ‖Kξ‖)` on the sections of class `(3+M, δ_M)`;
  `ntKLowN`, `ntKOpNL_succ`: on level `n + 1` the lower-order term factors through level `n`.
* **`ntIsCompactOperator_kOpNL`**: for `0 < δ_M` the lower-order term on level `M` is compact
  (Rellich).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `j` in the disc charts -/

section JDisc

variable {m₀ : ℕ}

/-- **In each disc chart of `X`, `j ∂_s = b ∂_t` with a constant `b = ±1`.** -/
def NTJDiscConst (X : NodalSurface m₀) : Prop :=
  ∀ (z : X.S) (ε : ℝ), ∃ b : ℝ, b ^ 2 = 1 ∧ ∀ p : ℝ × ℝ,
    jMat (X := X) z (X.discPt z ε p) (EuclideanSpace.single 0 1) = b • EuclideanSpace.single 1 1

theorem ntJDiscConst_twoSpheres : NTJDiscConst twoSpheres := jMat_disc_const_two

end JDisc

/-! ## 4. The compact operator and the zeroth-order term -/

section Ops

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {A : SectionAtlas (E := E) X (fun _ => q)} (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The target of the compact operator: the disc blocks and the neck remainders in `H^{2,0}`,
the neck constants in `ℝ`. -/
abbrev NTKTgt (A : SectionAtlas (E := E) X (fun _ => q)) : Type :=
  (Fin A.nd × Fin (Module.finrank ℝ E) → H 2 (le_refl (0 : ℝ))) ×
    ((Fin A.nn × Fin (Module.finrank ℝ E) → H 2 (le_refl (0 : ℝ))) ×
      (Fin A.nn × Fin (Module.finrank ℝ E) → ℝ))

/-- **The compact operator** `v ↦ (v_{disc} ∈ H^{2,0}, v_{neck} ∈ H^{2,0}, c_{neck})`. -/
def ntKOpN : (blocks A δ h0 hmono) 0 →L[ℝ] NTKTgt A :=
  (ContinuousLinearMap.pi fun ik => (inc2 δ h0 hmono).comp (secProj δ h0 hmono ik)).prod
    ((ContinuousLinearMap.pi fun jk => (inc2 δ h0 hmono).comp (neckW δ h0 hmono jk)).prod
      (ContinuousLinearMap.pi fun jk => neckC δ h0 hmono jk))

theorem ntIsCompactOperator_kOpN (hδ : 0 < δ 0) :
    IsCompactOperator (ntKOpN (A := A) δ h0 hmono) := by
  have hi : IsCompactOperator (inc2 δ h0 hmono) :=
    isCompactOperator_inclH (m := 2) (le_refl (0 : ℝ)) (Neck.δ_nonneg δ h0 hmono 0) hδ
  refine isCompactOperator_prodN (isCompactOperator_pi fun ik => ?_)
    (isCompactOperator_prodN (isCompactOperator_pi fun jk => ?_) ?_)
  · rw [ContinuousLinearMap.coe_comp]; exact hi.comp_clm _
  · rw [ContinuousLinearMap.coe_comp]; exact hi.comp_clm _
  · exact isCompactOperator_of_finiteDimensional_range _

/-- The zeroth-order term `zBlockN` read through `ntKOpN`, in `H^{2,0}`. -/
def ntZKN (o : Ix A) : NTKTgt A →L[ℝ] H 2 (le_refl (0 : ℝ)) :=
  ∑ i', ((G.D o.1 i').op 2 (le_refl 0)
      (contDiff_coefZ hX o.2.1 (G.ρ i') _ _ _ _ (G.hρ i'))
      (G.hsZ hX o.2.1 o.1 i') (le_refl 0)).comp
        ((ContinuousLinearMap.proj (i', o.2.2)).comp (ContinuousLinearMap.fst ℝ _ _)) +
  ∑ j, ∑ a, ((G.Dn o.1 j a).op 2 (le_refl 0) (G.cN_smooth o.2.1 o.1 j a)
      (G.cN_supp o.2.1 o.1 j a) (le_refl 0)).comp
        ((Neck.shH 0 (G.θ a)).comp ((ContinuousLinearMap.proj (j, o.2.2)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) +
  ∑ j, ((ContinuousLinearMap.proj (j, o.2.2)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).smulRight
    (toHdisc (contDiff_cstD hX G o.2.1 o.1 j) (tsupport_cstD G o.2.1 o.1 j) 2
      (le_refl 0))


lemma ntVal_zKN (o : Ix A) (v : (blocks A δ h0 hmono) 0) :
    H.val (ntZKN hX G o (ntKOpN δ h0 hmono v)) =
      H.val (zBlockN hX G δ h0 hmono o v) := by
  change valCLM 2 _ (ntZKN hX G o (ntKOpN δ h0 hmono v)) =
    valCLM 2 _ (zBlockN hX G δ h0 hmono o v)
  simp only [ntZKN, zBlockN, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_add, map_sum,
    map_smul]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i' _ => ?_
    rw [valCLM_op, valCLM_op]; rfl
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [valCLM_op, valCLM_op]; rfl

end Ops

/-! ## 5. The disc rows -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {A : SectionAtlas (E := E) X (fun _ => q)}
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hj : NTJDiscConst X)

variable {δ h0 hmono} in
/-- The projection term of `D` on the block `(i, 0, k)`: `b χ ∑_l J_{kl} R_{i,1,l}`. -/
lemma ntVal_fOp_i0kN {i : Fin A.nd} {b : ℝ} (hb : ∀ p, jMat (X := X) (A.center i)
      (X.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single 0 1) =
        b • EuclideanSpace.single 1 1)
    (y : (fibreBlocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    H.val ((fOp δ h0 hmono (fun _ _ => idCC) (aPI A (J.J q))
      (fun _ _ => contDiff_aP hX (J.J q) _ _ _ _ _ _)
      (fun _ _ => tsupport_aP (J.J q) _ _ _ _ _ _) (srcP A) 0 y).1 (i, 0, k)) =
      ∑ l, (b * Jc (J.J q) k l) • idCC.compMul chiP (H.val (y.1 (i, 1, l))) := by
  refine (val_fOp ..).trans ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have e0 : ∀ l, aPI A (J.J q) (i, 0, k) (0, l) = fun _ => (0 : ℝ) := fun l => by
    funext p; simp [aPI, aP, hb p]
  have e1 : ∀ l, aPI A (J.J q) (i, 0, k) (1, l) = fun p => (b * Jc (J.J q) k l) * chiP p :=
    fun l => by funext p; simp [aPI, aP, hb p]; ring
  simp only [e0, e1, compMul_zero_fun, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [compMul_const_mul contDiff_chiP.continuous tsupport_chiP]
  rfl

variable {δ h0 hmono} in
/-- **The operator in the disc chart `i`, read in `H^{2,0}`**: for `v = χ v`,
`∂_s v_k + b ∑_l J_{kl} ∂_t v_l = 2 ε_i (D v)_{i,0,k} + Z_{i,0,k}
  + b ∑_l J_{kl} ((∂_t χ) v_l + χ Z_{i,1,l})`, with `Z` read through `ntKOpN`. -/
theorem ntCrOp_eqN (v : (blocks A δ h0 hmono) 0)
    (hχ : ∀ jk, idCC.compMul chiP (H.val (v.1 jk)) = H.val (v.1 jk)) {i : Fin A.nd} {b : ℝ}
    (hb : ∀ p, jMat (X := X) (A.center i) (X.discPt (A.center i) (A.ε i) p)
      (EuclideanSpace.single 0 1) = b • EuclideanSpace.single 1 1)
    (k : Fin (Module.finrank ℝ E)) :
    crOp 2 (fun k l => b * Jc (J.J q) k l) (fun l => inc3 δ h0 hmono (v.1 (i, l))) k =
      (2 * A.ε i) • inc22 δ h0 hmono
          ((linOpN hX G δ h0 hmono (J.J q) v).1 (i, 0, k)) +
        ntZKN hX G (i, 0, k) (ntKOpN δ h0 hmono v) + ∑ l, (b * Jc (J.J q) k l) •
          (dtChiOp (inc2 δ h0 hmono (v.1 (i, l))) +
            chiOp (ntZKN hX G (i, 1, l) (ntKOpN δ h0 hmono v))) := by
  apply valCLM_injective (m := 2) (hδ := le_refl (0 : ℝ))
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  set hd := Neck.δ_nonneg δ h0 hmono 0
  set y := rOpN hX G δ h0 hmono v
  have hD : valCLM 2 (le_refl 0) (inc22 δ h0 hmono
      ((linOpN hX G δ h0 hmono (J.J q) v).1 (i, 0, k))) =
      (1 / 2 : ℝ) • (H.val (y.1 (i, 0, k)) + H.val ((fOp δ h0 hmono (fun _ _ => idCC)
        (aPI A (J.J q)) (fun _ _ => contDiff_aP hX (J.J q) _ _ _ _ _ _)
        (fun _ _ => tsupport_aP (J.J q) _ _ _ _ _ _) (srcP A) 0 y).1 (i, 0, k))) := rfl
  rw [ntVal_fOp_i0kN J hX hb y k] at hD
  have hR : ∀ o : Ix A, H.val (y.1 o) = (A.ε o.1)⁻¹ • (valCLM 2 hd (dH δ h0 hmono o.2.1
      (v.1 (o.1, o.2.2))) - valCLM 2 (le_refl 0) (ntZKN hX G o (ntKOpN δ h0 hmono v))) :=
        fun o => by
    change valCLM 2 hd ((A.ε o.1)⁻¹ • (_ - _)) = _
    rw [map_smul, map_sub]
    congr 2
    exact (ntVal_zKN hX G δ h0 hmono o v).symm
  have a1 : ∀ l, valCLM 2 (le_refl 0) (dsH 2 (le_refl 0) (inc3 δ h0 hmono (v.1 (i, l)))) =
      valCLM 2 hd (dH δ h0 hmono 0 (v.1 (i, l))) := fun l => val_dsH_inclH _ _ _ _
  have a2 : ∀ l, valCLM 2 (le_refl 0) (dtH 2 (le_refl 0) (inc3 δ h0 hmono (v.1 (i, l)))) =
      valCLM 2 hd (dH δ h0 hmono 1 (v.1 (i, l))) := fun l => val_dtH_inclH _ _ _ _
  have a5 : ∀ l, valCLM 2 (le_refl 0) (dtChiOp (inc2 δ h0 hmono (v.1 (i, l)))) =
      idCC.compMul dtChiP (valCLM 3 hd (v.1 (i, l))) := fun l =>
    ChartChange.val_op contDiff_dtChiP tsupport_dtChiP (le_refl 0) _
  have a6 : ∀ l, valCLM 2 (le_refl 0) (chiOp (ntZKN hX G (i, 1, l) (ntKOpN δ h0 hmono v))) =
      idCC.compMul chiP (valCLM 2 (le_refl 0) (ntZKN hX G (i, 1, l) (ntKOpN δ h0 hmono v))) :=
        fun l =>
    ChartChange.val_op contDiff_chiP tsupport_chiP (le_refl 0) _
  have a7 : ∀ l, idCC.compMul chiP (valCLM 2 hd (dH δ h0 hmono 1 (v.1 (i, l)))) =
      valCLM 2 hd (dH δ h0 hmono 1 (v.1 (i, l))) - idCC.compMul dtChiP (valCLM 3 hd (v.1 (i, l))) :=
    fun l => eq_sub_of_add_eq' (val_dtH_of_chiP (v.1 (i, l)) (hχ (i, l))).symm
  simp only [crOp, map_add, map_sum, map_smul]
  rw [hD]
  simp only [hR, a1, a2, a5, a6, map_smul, map_sub, a7]
  set S := valCLM 2 hd (dH δ h0 hmono 0 (v.1 (i, k)))
  set Z0 := valCLM 2 (le_refl 0) (ntZKN hX G (i, 0, k) (ntKOpN δ h0 hmono v))
  have hsum : ∑ l, (b * Jc (J.J q) k l) • (A.ε i)⁻¹ • (valCLM 2 hd (dH δ h0 hmono 1 (v.1 (i, l))) -
      idCC.compMul dtChiP (valCLM 3 hd (v.1 (i, l))) -
        idCC.compMul chiP (valCLM 2 (le_refl 0) (ntZKN hX G (i, 1, l) (ntKOpN δ h0 hmono v)))) =
      (A.ε i)⁻¹ • (∑ l, (b * Jc (J.J q) k l) • valCLM 2 hd (dH δ h0 hmono 1 (v.1 (i, l))) -
        ∑ l, (b * Jc (J.J q) k l) • (idCC.compMul dtChiP (valCLM 3 hd (v.1 (i, l))) +
          idCC.compMul chiP
            (valCLM 2 (le_refl 0) (ntZKN hX G (i, 1, l) (ntKOpN δ h0 hmono v))))) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_comm, sub_sub, smul_sub]
  rw [hsum]
  rw [← smul_add, smul_smul, smul_smul, show 2 * A.ε i * (1 / 2) * (A.ε i)⁻¹ = 1 by
    field_simp, one_smul]
  abel

/-- The right side of `ntCrOp_eqN` as a bounded operator of `(D v, ntKOpN v)`. -/
def ntPhiOpN (i : Fin A.nd) (b : ℝ) (k : Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) 0 × NTKTgt A →L[ℝ] H 2 (le_refl (0 : ℝ)) :=
  ((2 * A.ε i) • ((inc22 δ h0 hmono).comp ((ContinuousLinearMap.proj (i, 0, k)).comp
      (ContinuousLinearMap.fst ℝ _ _)))).comp (ContinuousLinearMap.fst ℝ _ _) +
    (ntZKN hX G (i, 0, k)).comp (ContinuousLinearMap.snd ℝ _ _) +
    ∑ l, (b * Jc (J.J q) k l) • ((dtChiOp.comp ((ContinuousLinearMap.proj (i, l)).comp
      (ContinuousLinearMap.fst ℝ _ _)) + chiOp.comp (ntZKN hX G (i, 1, l))).comp
        (ContinuousLinearMap.snd ℝ _ _))

include hj in
variable {δ h0 hmono} in
/-- **The estimate against `H^{2,0}`** on the disc block `i`:
`‖v_{i,k}‖_{H^{3,0}} ≤ C (‖D v‖ + ‖ntKOpN v‖)`, for `v = χ v`. -/
lemma ntEstimate_discN (i : Fin A.nd) : ∃ C : ℝ, ∀ v : {v : (blocks A δ h0 hmono) 0 //
    ∀ jk, idCC.compMul chiP (H.val (v.1 jk)) = H.val (v.1 jk)}, ∀ k,
      ‖inc3 δ h0 hmono (v.1.1 (i, k))‖ ≤
        C * (‖linOpN hX G δ h0 hmono (J.J q) v.1‖ + ‖ntKOpN δ h0 hmono v.1‖) := by
  obtain ⟨b, hb2, hb⟩ := hj (A.center i) (A.ε i)
  obtain ⟨C0, hC0⟩ := cyl_estimate _ (isCxMat_Jc (J.sq q) hb2) 2
  set M := (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) +
    ∑ l, ‖ntPhiOpN J hX G δ h0 hmono i b l‖
  refine ⟨max C0 0 * M, fun ⟨v, hχ⟩ k => ?_⟩
  set N := ‖linOpN hX G δ h0 hmono (J.J q) v‖ + ‖ntKOpN δ h0 hmono v‖
  have hN : 0 ≤ N := by positivity
  have h1 : ∀ l, ‖H.val (inc3 δ h0 hmono (v.1 (i, l)))‖ ≤ N := fun l => by
    have e : ‖H.val (inc3 δ h0 hmono (v.1 (i, l)))‖ =
      ‖H.val ((ntKOpN δ h0 hmono v).1 (i, l))‖ := rfl
    rw [e, ← norm_wdv_idx0]
    exact (norm_wdv_le _ _).trans ((norm_le_pi_norm (ntKOpN δ h0 hmono v).1 (i, l)).trans
      ((norm_fst_le _).trans (le_add_of_nonneg_left (norm_nonneg _))))
  have h2 : ∀ l, ‖crOp 2 (fun k l => b * Jc (J.J q) k l)
      (fun l => inc3 δ h0 hmono (v.1 (i, l))) l‖ ≤ ‖ntPhiOpN J hX G δ h0 hmono i b l‖ * N := by
    intro l
    have e := ntCrOp_eqN J hX G v hχ hb l
    have e' : crOp 2 (fun k l => b * Jc (J.J q) k l) (fun l => inc3 δ h0 hmono (v.1 (i, l))) l =
        ntPhiOpN J hX G δ h0 hmono i b l
          (linOpN hX G δ h0 hmono (J.J q) v, ntKOpN δ h0 hmono v) := by
      rw [e, ntPhiOpN, add_apply, add_apply,
        sum_apply]
      exact congrArg₂ _ rfl (Finset.sum_congr rfl fun l _ => rfl)
    rw [e']
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hS : ∑ l, ‖H.val (inc3 δ h0 hmono (v.1 (i, l)))‖ + ∑ l, ‖crOp 2
      (fun k l => b * Jc (J.J q) k l) (fun l => inc3 δ h0 hmono (v.1 (i, l))) l‖ ≤ M * N := by
    have := add_le_add (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l)
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h2 l)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul] at this
    linarith
  have hk := hC0 (fun l => inc3 δ h0 hmono (v.1 (i, l))) k
  have hS0 : 0 ≤ ∑ l, ‖H.val (inc3 δ h0 hmono (v.1 (i, l)))‖ + ∑ l, ‖crOp 2
      (fun k l => b * Jc (J.J q) k l) (fun l => inc3 δ h0 hmono (v.1 (i, l))) l‖ := by positivity
  calc ‖inc3 δ h0 hmono (v.1 (i, k))‖ ≤ max C0 0 * (∑ l, ‖H.val (inc3 δ h0 hmono (v.1 (i, l)))‖ +
        ∑ l, ‖crOp 2 (fun k l => b * Jc (J.J q) k l) (fun l => inc3 δ h0 hmono (v.1 (i, l))) l‖) :=
        hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS0)
    _ ≤ max C0 0 * (M * N) := mul_le_mul_of_nonneg_left hS (le_max_right _ _)
    _ = max C0 0 * M * N := by ring

variable {δ h0 hmono} in
/-- Every section has `v = χ v` on its disc blocks (`discCut χ = discCut`). -/
lemma ntChiP_mul_of_memN {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (jk : Fin A.nd × Fin (Module.finrank ℝ E)) :
    idCC.compMul chiP (H.val (v.1 jk)) = H.val (v.1 jk) := by
  rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono] at hv
  obtain ⟨η, -, -, hr⟩ := hv
  obtain ⟨i, k⟩ := jk
  refine Lp.ext ?_
  filter_upwards [idCC.coeFn_compMul contDiff_chiP.continuous tsupport_chiP (H.val (v.1 (i, k))),
    hr.1 i k] with x h1 h2
  rw [h1]
  change chiP x * H.val (discBlock v i k) x = H.val (discBlock v i k) x
  rw [h2, discRep, ← mul_assoc, mul_comm (chiP x), discCut_mul_chiP]

end Disc

/-! ## 6. The neck rows -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {A : SectionAtlas (E := E) X (fun _ => q)}
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The shifted `(∂_s + J₀ ∂_t) v_j (s - s₀, t)` of the neck row `(j, k)`. -/
def ntXBlk (J₀ : E →L[ℝ] E) (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) 0 →L[ℝ] H 2 (Neck.δ_nonneg δ h0 hmono 0) :=
  (Neck.shH (A.s0 jk.1) 0).comp
      ((dsH 2 (Neck.δ_nonneg δ h0 hmono 0)).comp (neckW δ h0 hmono jk)) +
    ∑ l, Jm J₀ jk.2 l • (Neck.shH (A.s0 jk.1) 0).comp
      ((dtH 2 (Neck.δ_nonneg δ h0 hmono 0)).comp (neckW δ h0 hmono (jk.1, l)))

/-- The term `β'(s - s₀)(v⁺ - c)` of the neck row `(j, k)`. -/
def ntPsiBlk (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) 0 →L[ℝ] H 2 (Neck.δ_nonneg δ h0 hmono 0) :=
  ∑ i, ∑ a, (Neck.shH 0 (G.θ a)).comp
      (((G.Dd jk.1 i a).op 2 (Neck.δ_nonneg δ h0 hmono 0) (G.cD_smooth jk.1 i a)
        (G.cD_supp jk.1 i a) (Neck.δ_nonneg δ h0 hmono 0)).comp
          ((incl32 δ h0 hmono).comp (secProj δ h0 hmono (i, jk.2)))) +
    (Neck.mulHL (mulN (A.s0 jk.1) (G.χ jk.1))
      (mult_mulN (G.χ_smooth jk.1) (G.χ_zero jk.1) 2)).comp
        ((Neck.shH (A.s0 jk.1) 0).comp ((incl32 δ h0 hmono).comp (neckW δ h0 hmono jk))) -
    (neckC δ h0 hmono jk).smulRight
      (toH 2 (Neck.δ_nonneg δ h0 hmono 0) (isTest_cstN (s₀ := A.s0 jk.1) (G.χ_smooth jk.1)))

lemma ntNeckRowN_def (J₀ : E →L[ℝ] E) (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    neckRowN G δ h0 hmono J₀ jk =
      (1 / 2 : ℝ) • ntXBlk δ h0 hmono J₀ jk - (1 / 2 : ℝ) • ntPsiBlk G δ h0 hmono jk := rfl

lemma ntXBlk_apply (J₀ : E →L[ℝ] E) (jk : Fin A.nn × Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) 0) :
    ntXBlk δ h0 hmono J₀ jk v = Neck.shH (A.s0 jk.1) 0 (crOpW 2 (Neck.δ_nonneg δ h0 hmono 0)
      (Jc J₀) (fun l => neckW δ h0 hmono (jk.1, l) v) jk.2) := by
  simp only [ntXBlk, crOpW, add_apply, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, map_add, map_sum, map_smul]
  rfl

/-- **The neck row of `D`**: the shifted `(∂_s + J₀ ∂_t) v_j` is twice the neck row plus
`β'(s - s₀)(v⁺ - c)`. -/
theorem ntNeckRowN_eq (J₀ : E →L[ℝ] E) (jk : Fin A.nn × Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) 0) :
    Neck.shH (A.s0 jk.1) 0 (crOpW 2 (Neck.δ_nonneg δ h0 hmono 0) (Jc J₀)
      (fun l => neckW δ h0 hmono (jk.1, l) v) jk.2) =
      (2 : ℝ) • neckRowN G δ h0 hmono J₀ jk v + ntPsiBlk G δ h0 hmono jk v := by
  rw [← ntXBlk_apply, ntNeckRowN_def, sub_apply, smul_apply,
    smul_apply]
  module

/-- The term `β'(s - s₀)(v⁺ - c)` read through `ntKOpN`: its pieces are compactly supported. -/
def ntPsiN (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    NTKTgt A →L[ℝ] H 2 (Neck.δ_nonneg δ h0 hmono 0) :=
  ∑ i, ∑ a, (Neck.shH 0 (G.θ a)).comp
      (((G.Dd jk.1 i a).op 2 (le_refl 0) (G.cD_smooth jk.1 i a)
        (G.cD_supp jk.1 i a) (Neck.δ_nonneg δ h0 hmono 0)).comp
          ((ContinuousLinearMap.proj (i, jk.2)).comp (ContinuousLinearMap.fst ℝ _ _))) +
    (mulHW (mulN (A.s0 jk.1) (G.χ jk.1)) (mult_mulN (G.χ_smooth jk.1) (G.χ_zero jk.1) 2)
      (hasCompactSupport_mulN (G.χ_zero jk.1))).comp
        ((Neck.shH (A.s0 jk.1) 0).comp ((ContinuousLinearMap.proj jk).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) -
    ((ContinuousLinearMap.proj jk).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).smulRight
      (toH 2 (Neck.δ_nonneg δ h0 hmono 0) (isTest_cstN (s₀ := A.s0 jk.1) (G.χ_smooth jk.1)))

lemma ntPsiN_eq (jk : Fin A.nn × Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) 0) :
    ntPsiN G δ h0 hmono jk (ntKOpN δ h0 hmono v) = ntPsiBlk G δ h0 hmono jk v := by
  simp only [ntPsiN, ntPsiBlk, add_apply, sub_apply,
    sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    apply valCLM_injective
    rw [valCLM_op, valCLM_op]; rfl

variable (J : AlmostComplexStructure E Q) in
/-- **The estimate on the neck blocks** (`neck_estimate`, `0 < δ₀ < 2π`):
`‖v_{j,k}‖_{H^{3,δ₀}} ≤ C (‖D v‖ + ‖ntKOpN v‖)`. -/
theorem ntEstimate_neckN (hδ : 0 < δ 0) (hδ' : δ 0 < 2 * Real.pi) : ∃ C : ℝ,
    ∀ jk (v : (blocks A δ h0 hmono) 0), ‖neckW δ h0 hmono jk v‖ ≤
      C * (‖linOpN hX G δ h0 hmono (J.J q) v‖ + ‖ntKOpN δ h0 hmono v‖) := by
  set hd := Neck.δ_nonneg δ h0 hmono 0
  have hJ : IsCxMat (Jc (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simpa only [one_mul] using this
  obtain ⟨CN, hCN⟩ := neck_estimate (hδ := hd) hJ hδ hδ' 2
  refine exists_common_bound (ι := Fin A.nn × Fin (Module.finrank ℝ E))
    (f := fun jk v => ‖neckW δ h0 hmono jk v‖)
    (g := fun v => ‖linOpN hX G δ h0 hmono (J.J q) v‖ + ‖ntKOpN δ h0 hmono v‖)
    (fun v => by positivity) fun jk => ?_
  obtain ⟨j, k⟩ := jk
  set Sh : H 2 hd →L[ℝ] H 2 hd := Neck.shH (-(A.s0 j)) (-0)
  refine ⟨max CN 0 * ∑ l, ‖Sh‖ * (2 + ‖ntPsiN G δ h0 hmono (j, l)‖), fun v => ?_⟩
  set N := ‖linOpN hX G δ h0 hmono (J.J q) v‖ + ‖ntKOpN δ h0 hmono v‖
  have hN : 0 ≤ N := by positivity
  set g : Fin (Module.finrank ℝ E) → H (2 + 1) hd := fun l => neckW δ h0 hmono (j, l) v
  have hl : ∀ l, ‖crOpW 2 hd (Jc (J.J q)) g l‖ ≤ ‖Sh‖ * (2 + ‖ntPsiN G δ h0 hmono (j, l)‖) * N := by
    intro l
    have e : crOpW 2 hd (Jc (J.J q)) g l = Sh ((2 : ℝ) • neckRowN G δ h0 hmono (J.J q) (j, l) v +
        ntPsiN G δ h0 hmono (j, l) (ntKOpN δ h0 hmono v)) := by
      rw [ntPsiN_eq, ← ntNeckRowN_eq G δ h0 hmono (J.J q) (j, l) v]
      exact (Neck.shH_shH _ _ _).symm
    have hrow : ‖neckRowN G δ h0 hmono (J.J q) (j, l) v‖ ≤
        ‖linOpN hX G δ h0 hmono (J.J q) v‖ := by
      have e2 : neckRowN G δ h0 hmono (J.J q) (j, l) v =
          (linOpN hX G δ h0 hmono (J.J q) v).2 (j, l) := rfl
      rw [e2]
      exact (norm_le_pi_norm _ (j, l)).trans (norm_snd_le _)
    have hpsi := (ntPsiN G δ h0 hmono (j, l)).le_opNorm (ntKOpN δ h0 hmono v)
    rw [e]
    refine (Sh.le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hk : ‖ntKOpN δ h0 hmono v‖ ≤ N := le_add_of_nonneg_left (norm_nonneg _)
    have hD : ‖linOpN hX G δ h0 hmono (J.J q) v‖ ≤ N :=
      le_add_of_nonneg_right (norm_nonneg _)
    nlinarith [norm_nonneg (ntPsiN G δ h0 hmono (j, l)), norm_nonneg (ntKOpN δ h0 hmono v)]
  have hS : ∑ l, ‖crOpW 2 hd (Jc (J.J q)) g l‖ ≤
      (∑ l, ‖Sh‖ * (2 + ‖ntPsiN G δ h0 hmono (j, l)‖)) * N := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun l _ => hl l
  have hS0 : 0 ≤ ∑ l, ‖crOpW 2 hd (Jc (J.J q)) g l‖ := by positivity
  calc ‖neckW δ h0 hmono (j, k) v‖ = ‖g k‖ := rfl
    _ ≤ CN * ∑ l, ‖crOpW 2 hd (Jc (J.J q)) g l‖ := hCN g k
    _ ≤ max CN 0 * ∑ l, ‖crOpW 2 hd (Jc (J.J q)) g l‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
    _ ≤ max CN 0 * ((∑ l, ‖Sh‖ * (2 + ‖ntPsiN G δ h0 hmono (j, l)‖)) * N) :=
        mul_le_mul_of_nonneg_left hS (le_max_right _ _)
    _ = _ := by ring

end Neck

/-! ## 1. The lower-order terms on level `M` -/

section Ops

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {A : SectionAtlas (E := E) X (fun _ => q)} (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (M : ℕ)

variable (A) in
/-- The target of the lower-order term on level `M`: the disc blocks and the neck remainders
in `H^{2+M,0}`, the neck constants in `ℝ`. -/
abbrev NTKTgtL : Type :=
  (Fin A.nd × Fin (Module.finrank ℝ E) → H (2 + M) (le_refl (0 : ℝ))) ×
    ((Fin A.nn × Fin (Module.finrank ℝ E) → H (2 + M) (le_refl (0 : ℝ))) ×
      (Fin A.nn × Fin (Module.finrank ℝ E) → ℝ))

/-- The lower-order term on level `M`. -/
def ntKOpNL : (blocks A δ h0 hmono) M →L[ℝ] NTKTgtL A M :=
  (ContinuousLinearMap.pi fun ik => (incS δ h0 hmono M).comp (secProjL δ h0 hmono M ik)).prod
    ((ContinuousLinearMap.pi fun jk => (incS δ h0 hmono M).comp (neckWL δ h0 hmono M jk)).prod
      (ContinuousLinearMap.pi fun jk => neckCL δ h0 hmono M jk))

/-- The zeroth-order term `zBlockNL` read through `ntKOpNL`, in `H^{2+M,0}`. -/
def ntZKNL (o : Ix A) : NTKTgtL A M →L[ℝ] H (2 + M) (le_refl (0 : ℝ)) :=
  ∑ i', ((G.D o.1 i').op (2 + M) (le_refl 0)
      (contDiff_coefZ hX o.2.1 (G.ρ i') _ _ _ _ (G.hρ i'))
      (G.hsZ hX o.2.1 o.1 i') (le_refl 0)).comp
        ((ContinuousLinearMap.proj (i', o.2.2)).comp (ContinuousLinearMap.fst ℝ _ _)) +
  ∑ j, ∑ a, ((G.Dn o.1 j a).op (2 + M) (le_refl 0) (G.cN_smooth o.2.1 o.1 j a)
      (G.cN_supp o.2.1 o.1 j a) (le_refl 0)).comp
        ((Neck.shH 0 (G.θ a)).comp ((ContinuousLinearMap.proj (j, o.2.2)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) +
  ∑ j, ((ContinuousLinearMap.proj (j, o.2.2)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).smulRight
    (toHdisc (contDiff_cstD hX G o.2.1 o.1 j) (tsupport_cstD G o.2.1 o.1 j)
      (2 + M) (le_refl 0))

lemma ntVal_zKNL (o : Ix A) (v : (blocks A δ h0 hmono) M) :
    valCLM (2 + M) (le_refl 0) (ntZKNL hX G M o (ntKOpNL δ h0 hmono M v)) =
      valCLM (2 + M) (Neck.δ_nonneg δ h0 hmono M)
        (zBlockNL hX G δ h0 hmono M o v) := by
  simp only [ntZKNL, zBlockNL, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_add, map_sum,
    map_smul]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i' _ => ?_
    rw [valCLM_op, valCLM_op]; rfl
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [valCLM_op, valCLM_op]; rfl

/-- `ntZKNL` on level `M` agrees with `ntZKN` on level `0`. -/
lemma ntVal_zKNL_zKN (o : Ix A) (v : (blocks A δ h0 hmono) M) :
    valCLM (2 + M) (le_refl 0) (ntZKNL hX G M o (ntKOpNL δ h0 hmono M v)) =
      valCLM 2 (le_refl 0) (ntZKN hX G o (ntKOpN δ h0 hmono ((blocks A δ h0 hmono).toBase M v))) :=
  (ntVal_zKNL hX G δ h0 hmono M o v).trans ((valEqB_zBlockNL hX G δ h0 hmono M o
    v).trans (ntVal_zKN hX G δ h0 hmono o _).symm)

/-- The term `β'(s - s₀)(v⁺ - c)` of the neck row on level `M`, read through `ntKOpNL`. -/
def ntPsiNL (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    NTKTgtL A M →L[ℝ] H (2 + M) (Neck.δ_nonneg δ h0 hmono M) :=
  ∑ i, ∑ a, (Neck.shH 0 (G.θ a)).comp
      (((G.Dd jk.1 i a).op (2 + M) (le_refl 0) (G.cD_smooth jk.1 i a)
        (G.cD_supp jk.1 i a) (Neck.δ_nonneg δ h0 hmono M)).comp
          ((ContinuousLinearMap.proj (i, jk.2)).comp (ContinuousLinearMap.fst ℝ _ _))) +
    (mulHW (mulN (A.s0 jk.1) (G.χ jk.1)) (mult_mulN (G.χ_smooth jk.1) (G.χ_zero jk.1) (2 + M))
      (hasCompactSupport_mulN (G.χ_zero jk.1))).comp
        ((Neck.shH (A.s0 jk.1) 0).comp ((ContinuousLinearMap.proj jk).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) -
    ((ContinuousLinearMap.proj jk).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).smulRight
      (toH (2 + M) (Neck.δ_nonneg δ h0 hmono M) (isTest_cstN (s₀ := A.s0 jk.1) (G.χ_smooth jk.1)))

lemma ntVal_psiNL (jk : Fin A.nn × Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) M) :
    valCLM (2 + M) (Neck.δ_nonneg δ h0 hmono M)
        (ntPsiNL G δ h0 hmono M jk (ntKOpNL δ h0 hmono M v)) =
      valCLM 2 (Neck.δ_nonneg δ h0 hmono 0)
        (ntPsiBlk G δ h0 hmono jk ((blocks A δ h0 hmono).toBase M v)) := by
  simp only [ntPsiNL, ntPsiBlk, add_apply, sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_sub, map_sum, map_smul]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [valCLM_shH, valCLM_shH, valCLM_op, valCLM_op]
    congr 2
    exact (val_blocks_toBase M v _).symm
  · rw [val_mulHW]
    refine (mulχ_congr _ (mult_mulN (G.χ_smooth jk.1) (G.χ_zero jk.1) 2) _).trans ?_
    exact congrArg _ (congrArg (Neck.shLp _ _) (val_neck_toBase δ h0 hmono M v jk).symm)
  · exact congrArg₂ (· • ·) (neckCL_eq δ h0 hmono M jk v) (val_toH_eq _)

end Ops

/-! ## 2. The disc rows on level `M` -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {A : SectionAtlas (E := E) X (fun _ => q)}
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (M : ℕ)
  (hj : NTJDiscConst X)

/-- The right side of `ntCrOpNL_eq` as a bounded operator of `(D v, ntKOpNL v)`. -/
def ntPhiOpNL (i : Fin A.nd) (b : ℝ) (k : Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) M × NTKTgtL A M →L[ℝ] H (2 + M) (le_refl (0 : ℝ)) :=
  ((2 * A.ε i) • ((incF δ h0 hmono M).comp ((ContinuousLinearMap.proj (i, 0, k)).comp
      (ContinuousLinearMap.fst ℝ _ _)))).comp (ContinuousLinearMap.fst ℝ _ _) +
    (ntZKNL hX G M (i, 0, k)).comp (ContinuousLinearMap.snd ℝ _ _) +
    ∑ l, (b * Jc (J.J q) k l) • (((dtChiOpL M).comp ((ContinuousLinearMap.proj (i, l)).comp
      (ContinuousLinearMap.fst ℝ _ _)) + (chiOpL M).comp (ntZKNL hX G M (i, 1, l))).comp
        (ContinuousLinearMap.snd ℝ _ _))

variable {δ h0 hmono M} in
/-- **The operator in the disc chart `i` on level `M`, read in `H^{2+M,0}`** (the identity
`ntCrOp_eqN` of level `0`, transported along the inclusions). -/
theorem ntCrOpNL_eq (v : (blocks A δ h0 hmono) M)
    (hv : (blocks A δ h0 hmono).toBase M v ∈ sectionSpace A δ h0 hmono) {i : Fin A.nd} {b : ℝ}
    (hb : ∀ p, jMat (X := X) (A.center i) (X.discPt (A.center i) (A.ε i) p)
      (EuclideanSpace.single 0 1) = b • EuclideanSpace.single 1 1)
    (k : Fin (Module.finrank ℝ E)) :
    crOp (2 + M) (fun k l => b * Jc (J.J q) k l) (fun l => incT δ h0 hmono M (v.1 (i, l))) k =
      ntPhiOpNL J hX G δ h0 hmono M i b k
        (linOpNL hX G δ h0 hmono M (J.J q) v, ntKOpNL δ h0 hmono M v) := by
  set v0 := (blocks A δ h0 hmono).toBase M v with hv0
  have hval : ∀ ik, H.val (v0.1 ik) = H.val (v.1 ik) := fun ik => val_blocks_toBase M v ik
  have h := congrArg (valCLM 2 (le_refl (0 : ℝ)))
    (ntCrOp_eqN J hX G v0 (ntChiP_mul_of_memN hv) hb k)
  apply valCLM_injective (m := 2 + M) (hδ := le_refl (0 : ℝ))
  have hL : valCLM (2 + M) (le_refl 0) (crOp (2 + M) (fun k l => b * Jc (J.J q) k l)
      (fun l => incT δ h0 hmono M (v.1 (i, l))) k) = valCLM 2 (le_refl 0)
        (crOp 2 (fun k l => b * Jc (J.J q) k l) (fun l => inc3 δ h0 hmono (v0.1 (i, l))) k) := by
    simp only [crOp, map_add, map_sum, map_smul]
    exact congrArg₂ (· + ·) (val_dsH_eq _ _ (hval (i, k)).symm)
      (Finset.sum_congr rfl fun l _ => congrArg _ (val_dtH_eq _ _ (hval (i, l)).symm))
  rw [hL, h]
  have hD : valCLM (2 + M) (le_refl 0) (incF δ h0 hmono M
      ((linOpNL hX G δ h0 hmono M (J.J q) v).1 (i, 0, k))) =
      valCLM 2 (le_refl 0) (inc22 δ h0 hmono
        ((linOpN hX G δ h0 hmono (J.J q) v0).1 (i, 0, k))) := by
    have := val_fibre_toBase M (linOpNL hX G δ h0 hmono M (J.J q) v) (i, 0, k)
    rw [toBase_linOpNL] at this
    exact this.symm
  have hz := fun o => ntVal_zKNL_zKN hX G δ h0 hmono M o v
  have hdt : ∀ l, valCLM (2 + M) (le_refl 0) (dtChiOpL M ((ntKOpNL δ h0 hmono M v).1 (i, l))) =
      valCLM 2 (le_refl 0) (dtChiOp (inc2 δ h0 hmono (v0.1 (i, l)))) := fun l =>
    (ChartChange.val_op contDiff_dtChiP tsupport_dtChiP (le_refl 0) _).trans
      ((congrArg (idCC.compMul dtChiP) (hval (i, l)).symm).trans
        (ChartChange.val_op contDiff_dtChiP tsupport_dtChiP (le_refl 0)
          (inc2 δ h0 hmono (v0.1 (i, l)))).symm)
  have hch : ∀ l,
      valCLM (2 + M) (le_refl 0) (chiOpL M (ntZKNL hX G M (i, 1, l) (ntKOpNL δ h0 hmono M v))) =
      valCLM 2 (le_refl 0) (chiOp (ntZKN hX G (i, 1, l) (ntKOpN δ h0 hmono v0))) := fun l =>
    (ChartChange.val_op contDiff_chiP tsupport_chiP (le_refl 0) _).trans
      ((congrArg (idCC.compMul chiP) (hz _)).trans
        (ChartChange.val_op contDiff_chiP tsupport_chiP (le_refl 0) _).symm)
  simp only [ntPhiOpNL, add_apply, ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    map_add, map_smul, map_sum]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ hD.symm) (hz _).symm)
    (Finset.sum_congr rfl fun l _ => congrArg _ (congrArg₂ (· + ·) (hdt l).symm (hch l).symm))

include hj in
variable {δ h0 hmono} in
/-- **The estimate against `H^{2+M,0}`** on the disc block `i` on level `M`. -/
lemma ntEstimate_discNL (i : Fin A.nd) : ∃ C : ℝ, ∀ v : {v : (blocks A δ h0 hmono) M //
    (blocks A δ h0 hmono).toBase M v ∈ sectionSpace A δ h0 hmono}, ∀ k,
      ‖incT δ h0 hmono M (v.1.1 (i, k))‖ ≤
        C * (‖linOpNL hX G δ h0 hmono M (J.J q) v.1‖ +
          ‖ntKOpNL δ h0 hmono M v.1‖) := by
  obtain ⟨b, hb2, hb⟩ := hj (A.center i) (A.ε i)
  obtain ⟨C0, hC0⟩ := cyl_estimate _ (isCxMat_Jc (J.sq q) hb2) (2 + M)
  set Mc := (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) +
    ∑ l, ‖ntPhiOpNL J hX G δ h0 hmono M i b l‖
  refine ⟨max C0 0 * Mc, fun ⟨v, hv⟩ k => ?_⟩
  set N := ‖linOpNL hX G δ h0 hmono M (J.J q) v‖ + ‖ntKOpNL δ h0 hmono M v‖
  have hN : 0 ≤ N := by positivity
  have h1 : ∀ l, ‖H.val (incT δ h0 hmono M (v.1 (i, l)))‖ ≤ N := fun l => by
    have e : ‖H.val (incT δ h0 hmono M (v.1 (i, l)))‖ =
        ‖H.val ((ntKOpNL δ h0 hmono M v).1 (i, l))‖ := rfl
    rw [e, ← norm_wdv_idx0]
    exact (norm_wdv_le _ _).trans ((norm_le_pi_norm (ntKOpNL δ h0 hmono M v).1 (i, l)).trans
      ((norm_fst_le _).trans (le_add_of_nonneg_left (norm_nonneg _))))
  have h2 : ∀ l, ‖crOp (2 + M) (fun k l => b * Jc (J.J q) k l)
      (fun l => incT δ h0 hmono M (v.1 (i, l))) l‖ ≤
        ‖ntPhiOpNL J hX G δ h0 hmono M i b l‖ * N := fun l => by
    rw [ntCrOpNL_eq J hX G v hv hb l]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hS : ∑ l, ‖H.val (incT δ h0 hmono M (v.1 (i, l)))‖ + ∑ l, ‖crOp (2 + M)
      (fun k l => b * Jc (J.J q) k l) (fun l => incT δ h0 hmono M (v.1 (i, l))) l‖ ≤ Mc * N := by
    have := add_le_add (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l)
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h2 l)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul] at this
    linarith
  have hk := hC0 (fun l => incT δ h0 hmono M (v.1 (i, l))) k
  have hS0 : 0 ≤ ∑ l, ‖H.val (incT δ h0 hmono M (v.1 (i, l)))‖ + ∑ l, ‖crOp (2 + M)
      (fun k l => b * Jc (J.J q) k l) (fun l => incT δ h0 hmono M (v.1 (i, l))) l‖ := by
    positivity
  calc ‖incT δ h0 hmono M (v.1 (i, k))‖ ≤ max C0 0 *
        (∑ l, ‖H.val (incT δ h0 hmono M (v.1 (i, l)))‖ + ∑ l, ‖crOp (2 + M)
          (fun k l => b * Jc (J.J q) k l) (fun l => incT δ h0 hmono M (v.1 (i, l))) l‖) :=
        hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS0)
    _ ≤ max C0 0 * (Mc * N) := mul_le_mul_of_nonneg_left hS (le_max_right _ _)
    _ = max C0 0 * Mc * N := by ring

end Disc

/-! ## 3. The neck rows on level `M` -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {A : SectionAtlas (E := E) X (fun _ => q)}
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (M : ℕ)

/-- `H^{3+M,δ_M} → H^{(2+M)+1,δ_M}` (the same space). -/
abbrev ntCastW :
    H (3 + M) (Neck.δ_nonneg δ h0 hmono M) →L[ℝ] H (2 + M + 1) (Neck.δ_nonneg δ h0 hmono M) :=
  inclH _ _ (by omega) le_rfl

/-- `H^{(2+M)+1,δ_M} → H^{3+M,δ_M}`. -/
abbrev ntCastW' :
    H (2 + M + 1) (Neck.δ_nonneg δ h0 hmono M) →L[ℝ] H (3 + M) (Neck.δ_nonneg δ h0 hmono M) :=
  inclH _ _ (by omega) le_rfl

lemma ntCastW'_castW (w : H (3 + M) (Neck.δ_nonneg δ h0 hmono M)) :
    ntCastW' δ h0 hmono M (ntCastW δ h0 hmono M w) = w :=
  valCLM_injective (by rw [valCLM_inclH, valCLM_inclH])

/-- **The neck row of `D` on level `M`**: the shifted `(∂_s + J₀ ∂_t) v_j` is twice the neck row
plus `β'(s - s₀)(v⁺ - c)`. -/
theorem ntNeckRowNL_eq (J₀ : E →L[ℝ] E) (jk : Fin A.nn × Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) M) :
    Neck.shH (A.s0 jk.1) 0 (crOpW (2 + M) (Neck.δ_nonneg δ h0 hmono M) (Jc J₀)
      (fun l => ntCastW δ h0 hmono M (neckWL δ h0 hmono M (jk.1, l) v)) jk.2) =
      (2 : ℝ) • neckRowNL G δ h0 hmono M J₀ jk v +
        ntPsiNL G δ h0 hmono M jk (ntKOpNL δ h0 hmono M v) := by
  set v0 := (blocks A δ h0 hmono).toBase M v
  apply valCLM_injective (m := 2 + M) (hδ := Neck.δ_nonneg δ h0 hmono M)
  have hg : ∀ l, valCLM (2 + M + 1) (Neck.δ_nonneg δ h0 hmono M)
      (ntCastW δ h0 hmono M (neckWL δ h0 hmono M (jk.1, l) v)) =
        valCLM 3 (Neck.δ_nonneg δ h0 hmono 0) (neckW δ h0 hmono (jk.1, l) v0) := fun l => by
    rw [valCLM_inclH]
    exact (valEqB_neckWL δ h0 hmono M _ v)
  have hL : valCLM (2 + M) (Neck.δ_nonneg δ h0 hmono M) (Neck.shH (A.s0 jk.1) 0
      (crOpW (2 + M) (Neck.δ_nonneg δ h0 hmono M) (Jc J₀)
        (fun l => ntCastW δ h0 hmono M (neckWL δ h0 hmono M (jk.1, l) v)) jk.2)) =
      valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) (Neck.shH (A.s0 jk.1) 0
        (crOpW 2 (Neck.δ_nonneg δ h0 hmono 0) (Jc J₀)
          (fun l => neckW δ h0 hmono (jk.1, l) v0) jk.2)) := by
    refine valEq_shH _ _ _ _ ?_
    simp only [crOpW, map_add, map_sum, map_smul]
    exact congrArg₂ (· + ·) (val_dsH_eq _ _ (hg jk.2))
      (Finset.sum_congr rfl fun l _ => congrArg _ (val_dtH_eq _ _ (hg l)))
  rw [hL, ntNeckRowN_eq G δ h0 hmono J₀ jk v0, map_add, map_add, map_smul, map_smul,
    valEqB_neckRowNL G δ h0 hmono M J₀ jk v, ntVal_psiNL]

/-- **The estimate on the neck blocks on level `M`** (`neck_estimate`, `0 < δ_M < 2π`). -/
theorem ntEstimate_neckNL (J : AlmostComplexStructure E Q) (hδ : 0 < δ M)
    (hδ' : δ M < 2 * Real.pi) : ∃ C : ℝ,
    ∀ jk (v : (blocks A δ h0 hmono) M), ‖neckWL δ h0 hmono M jk v‖ ≤
      C * (‖linOpNL hX G δ h0 hmono M (J.J q) v‖ + ‖ntKOpNL δ h0 hmono M v‖) := by
  set hd := Neck.δ_nonneg δ h0 hmono M
  have hJ : IsCxMat (Jc (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simpa only [one_mul] using this
  obtain ⟨CN, hCN⟩ := neck_estimate (hδ := hd) hJ hδ hδ' (2 + M)
  refine exists_common_bound (ι := Fin A.nn × Fin (Module.finrank ℝ E))
    (f := fun jk v => ‖neckWL δ h0 hmono M jk v‖)
    (g := fun v => ‖linOpNL hX G δ h0 hmono M (J.J q) v‖ +
      ‖ntKOpNL δ h0 hmono M v‖)
    (fun v => by positivity) fun jk => ?_
  obtain ⟨j, k⟩ := jk
  set Sh : H (2 + M) hd →L[ℝ] H (2 + M) hd := Neck.shH (-(A.s0 j)) (-0)
  set K := ‖ntCastW' δ h0 hmono M‖
  refine ⟨K * (max CN 0 * ∑ l, ‖Sh‖ * (2 + ‖ntPsiNL G δ h0 hmono M (j, l)‖)), fun v => ?_⟩
  set N := ‖linOpNL hX G δ h0 hmono M (J.J q) v‖ + ‖ntKOpNL δ h0 hmono M v‖
  have hN : 0 ≤ N := by positivity
  set g : Fin (Module.finrank ℝ E) → H (2 + M + 1) hd :=
    fun l => ntCastW δ h0 hmono M (neckWL δ h0 hmono M (j, l) v)
  have hl : ∀ l, ‖crOpW (2 + M) hd (Jc (J.J q)) g l‖ ≤
      ‖Sh‖ * (2 + ‖ntPsiNL G δ h0 hmono M (j, l)‖) * N := by
    intro l
    have e : crOpW (2 + M) hd (Jc (J.J q)) g l = Sh ((2 : ℝ) •
        neckRowNL G δ h0 hmono M (J.J q) (j, l) v +
        ntPsiNL G δ h0 hmono M (j, l) (ntKOpNL δ h0 hmono M v)) := by
      rw [← ntNeckRowNL_eq G δ h0 hmono M (J.J q) (j, l) v]
      exact (Neck.shH_shH _ _ _).symm
    have hrow : ‖neckRowNL G δ h0 hmono M (J.J q) (j, l) v‖ ≤
        ‖linOpNL hX G δ h0 hmono M (J.J q) v‖ := by
      have e2 : neckRowNL G δ h0 hmono M (J.J q) (j, l) v =
          (linOpNL hX G δ h0 hmono M (J.J q) v).2 (j, l) := rfl
      rw [e2]
      exact (norm_le_pi_norm _ (j, l)).trans (norm_snd_le _)
    have hpsi := (ntPsiNL G δ h0 hmono M (j, l)).le_opNorm (ntKOpNL δ h0 hmono M v)
    rw [e]
    refine (Sh.le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hk : ‖ntKOpNL δ h0 hmono M v‖ ≤ N := le_add_of_nonneg_left (norm_nonneg _)
    have hD : ‖linOpNL hX G δ h0 hmono M (J.J q) v‖ ≤ N :=
      le_add_of_nonneg_right (norm_nonneg _)
    nlinarith [norm_nonneg (ntPsiNL G δ h0 hmono M (j, l)), norm_nonneg (ntKOpNL δ h0 hmono M v)]
  have hS : ∑ l, ‖crOpW (2 + M) hd (Jc (J.J q)) g l‖ ≤
      (∑ l, ‖Sh‖ * (2 + ‖ntPsiNL G δ h0 hmono M (j, l)‖)) * N := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun l _ => hl l
  have hS0 : 0 ≤ ∑ l, ‖crOpW (2 + M) hd (Jc (J.J q)) g l‖ := by positivity
  have hgk : ‖g k‖ ≤ max CN 0 * ((∑ l, ‖Sh‖ * (2 + ‖ntPsiNL G δ h0 hmono M (j, l)‖)) * N) :=
    calc ‖g k‖ ≤ CN * ∑ l, ‖crOpW (2 + M) hd (Jc (J.J q)) g l‖ := hCN g k
      _ ≤ max CN 0 * ∑ l, ‖crOpW (2 + M) hd (Jc (J.J q)) g l‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (le_max_right _ _)
  calc ‖neckWL δ h0 hmono M (j, k) v‖ = ‖ntCastW' δ h0 hmono M (g k)‖ := by
        rw [ntCastW'_castW]
    _ ≤ K * ‖g k‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * (max CN 0 * ((∑ l, ‖Sh‖ * (2 + ‖ntPsiNL G δ h0 hmono M (j, l)‖)) * N)) :=
        mul_le_mul_of_nonneg_left hgk (norm_nonneg _)
    _ = _ := by ring

end Neck

/-! ## 4. The estimate on level `M` -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {A : SectionAtlas (E := E) X (fun _ => q)}
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (M : ℕ)
  (hj : NTJDiscConst X)

include hj in
/-- **The elliptic estimate on level `M`** at a constant map from `X` with `NTJDiscConst X`, for
`0 < δ_M < 2π`: `‖ξ‖_{H^{3+M,δ_M}} ≤ C (‖Dξ‖_{H^{2+M,δ_M}} + ‖Kξ‖)` for the sections of class
`(3+M, δ_M)`. -/
theorem ntEllipticEstimateNL (hδ : 0 < δ M) (hδ' : δ M < 2 * Real.pi) :
    ∃ C : ℝ, ∀ v : (blocks A δ h0 hmono) M,
      (blocks A δ h0 hmono).toBase M v ∈ sectionSpace A δ h0 hmono →
        ‖v‖ ≤ C * (‖linOpNL hX G δ h0 hmono M (J.J q) v‖ +
          ‖ntKOpNL δ h0 hmono M v‖) := by
  set hd := Neck.δ_nonneg δ h0 hmono M
  obtain ⟨C1, hC1⟩ := exists_common_bound (ι := Fin A.nd)
    (f := fun i (x : {v : (blocks A δ h0 hmono) M // (blocks A δ h0 hmono).toBase M v ∈
      sectionSpace A δ h0 hmono} × Fin (Module.finrank ℝ E)) =>
        ‖incT δ h0 hmono M (x.1.1.1 (i, x.2))‖)
    (g := fun x => ‖linOpNL hX G δ h0 hmono M (J.J q) x.1.1‖ +
      ‖ntKOpNL δ h0 hmono M x.1.1‖) (fun x => by positivity)
    (fun i => by
      obtain ⟨C, hC⟩ := ntEstimate_discNL J hX G M hj (δ := δ) (h0 := h0) (hmono := hmono) i
      exact ⟨C, fun x => hC x.1 x.2⟩)
  obtain ⟨C2, hC2⟩ := ntEstimate_neckNL hX G δ h0 hmono M J hδ hδ'
  set chiT : H (2 + M + 1) (le_refl (0 : ℝ)) →L[ℝ] H (3 + M) hd :=
    (inclH hd hd (by omega : 3 + M ≤ 2 + M + 1) le_rfl).comp
      (idCC.op (2 + M + 1) (le_refl 0) contDiff_chiP tsupport_chiP hd)
  have hχv : ∀ {v : (blocks A δ h0 hmono) M},
      (blocks A δ h0 hmono).toBase M v ∈ sectionSpace A δ h0 hmono → ∀ jk,
        chiT (incT δ h0 hmono M (v.1 jk)) = v.1 jk := fun hv jk => by
    apply valCLM_injective (m := 3 + M) (hδ := hd)
    have h1 := ntChiP_mul_of_memN hv jk
    rw [val_blocks_toBase] at h1
    exact (ChartChange.val_op contDiff_chiP tsupport_chiP hd _).trans h1
  set C := ‖chiT‖ * max C1 0 + max C2 0 + 1
  refine ⟨C, fun v hv => ?_⟩
  set N := ‖linOpNL hX G δ h0 hmono M (J.J q) v‖ + ‖ntKOpNL δ h0 hmono M v‖
  have hN : 0 ≤ N := by positivity
  have hCN : ∀ {a : ℝ}, a ≤ C → a * N ≤ C * N := fun h => mul_le_mul_of_nonneg_right h hN
  have h0' : 0 ≤ ‖chiT‖ * max C1 0 := mul_nonneg (norm_nonneg _) (le_max_right _ _)
  have hc1 : ‖chiT‖ * max C1 0 ≤ C := by have := le_max_right C2 0; linarith
  have hc2 : max C2 0 ≤ C := by linarith
  have hc3 : (1 : ℝ) ≤ C := by linarith [le_max_right C2 0]
  have hdisc : ∀ jk, ‖v.1 jk‖ ≤ C * N := by
    rintro ⟨i, k⟩
    have h1 := hC1 i (⟨v, hv⟩, k)
    have h1' : ‖incT δ h0 hmono M (v.1 (i, k))‖ ≤ max C1 0 * N :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN)
    rw [← hχv hv (i, k)]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc ‖chiT‖ * ‖incT δ h0 hmono M (v.1 (i, k))‖ ≤ ‖chiT‖ * (max C1 0 * N) :=
          mul_le_mul_of_nonneg_left h1' (norm_nonneg _)
      _ = (‖chiT‖ * max C1 0) * N := by ring
      _ ≤ C * N := hCN hc1
  have hneck : ∀ jk, ‖v.2 jk‖ ≤ C * N := by
    intro jk
    have hc : ‖(v.2 jk).1‖ ≤ C * N := by
      have e : (v.2 jk).1 = (ntKOpNL δ h0 hmono M v).2.2 jk := rfl
      have : ‖(v.2 jk).1‖ ≤ N := by
        rw [e]
        exact (norm_le_pi_norm _ jk).trans ((norm_snd_le _).trans ((norm_snd_le _).trans
          (le_add_of_nonneg_left (norm_nonneg _))))
      calc ‖(v.2 jk).1‖ ≤ 1 * N := by rw [one_mul]; exact this
        _ ≤ C * N := hCN hc3
    have hr : ‖(v.2 jk).2‖ ≤ C * N := by
      have e : (v.2 jk).2 = neckWL δ h0 hmono M jk v := rfl
      rw [e]
      calc ‖neckWL δ h0 hmono M jk v‖ ≤ C2 * N := hC2 jk v
        _ ≤ max C2 0 * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hN
        _ ≤ C * N := hCN hc2
    exact norm_prod_le_iff.2 ⟨hc, hr⟩
  have hCN0 : 0 ≤ C * N := mul_nonneg (by linarith) hN
  exact norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hCN0).2 hdisc,
    (pi_norm_le_iff_of_nonneg hCN0).2 hneck⟩

/-- The level-`n` blocks read in `H^{2+(n+1),0}`, with the neck constants. -/
def ntKLowN (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] NTKTgtL A (n + 1) :=
  (ContinuousLinearMap.pi fun ik => (inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono n)
    (by omega : 2 + (n + 1) ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)).comp
      (secProjL δ h0 hmono n ik)).prod
    ((ContinuousLinearMap.pi fun jk => (inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono n)
      (by omega : 2 + (n + 1) ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)).comp
        (neckWL δ h0 hmono n jk)).prod
      (ContinuousLinearMap.pi fun jk => neckCL δ h0 hmono n jk))

/-- The lower-order term on level `n + 1` only depends on the inclusion into level `n`. -/
lemma ntKOpNL_succ (n : ℕ) (v : (blocks A δ h0 hmono) (n + 1)) :
    ntKOpNL δ h0 hmono (n + 1) v = ntKLowN δ h0 hmono n ((blocks A δ h0 hmono).incl n v) := by
  refine Prod.ext (funext fun ik => ?_) (Prod.ext (funext fun jk => ?_) (funext fun jk => ?_))
  · apply valCLM_injective (m := 2 + (n + 1)) (hδ := le_refl (0 : ℝ))
    change H.val (v.1 ik) = H.val (((blocks A δ h0 hmono).incl n v).1 ik)
    rw [← val_blocks_toBase (n + 1) v ik,
      ← val_blocks_toBase n ((blocks A δ h0 hmono).incl n v) ik]
    rfl
  · apply valCLM_injective (m := 2 + (n + 1)) (hδ := le_refl (0 : ℝ))
    change H.val (v.2 jk).2 = H.val (((blocks A δ h0 hmono).incl n v).2 jk).2
    rw [← val_neck_toBase δ h0 hmono (n + 1) v jk,
      ← val_neck_toBase δ h0 hmono n ((blocks A δ h0 hmono).incl n v) jk]
    rfl
  · change (v.2 jk).1 = (((blocks A δ h0 hmono).incl n v).2 jk).1
    rw [← const_neck_toBase δ h0 hmono (n + 1) v jk,
      ← const_neck_toBase δ h0 hmono n ((blocks A δ h0 hmono).incl n v) jk]
    rfl

end Main

/-! ## The lower-order term on level `M` is compact -/

section Compact

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {m₀ : ℕ} {X : NodalSurface m₀} {A : SectionAtlas (E := E) X (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `H^{3+M,δ_M} → H^{2+M,0}` is compact for `0 < δ_M` (Rellich, `isCompactOperator_inclH`). -/
theorem ntIsCompactOperator_incS (M : ℕ) (hδ : 0 < δ M) :
    IsCompactOperator (incS δ h0 hmono M) := by
  have h1 := isCompactOperator_inclH (m := 2 + M) (le_refl (0 : ℝ))
    (Neck.δ_nonneg δ h0 hmono M) hδ
  have e : incS δ h0 hmono M =
      (inclH (le_refl (0 : ℝ)) (Neck.δ_nonneg δ h0 hmono M) (Nat.le_succ (2 + M)) hδ.le).comp
        (inclH (Neck.δ_nonneg δ h0 hmono M) (Neck.δ_nonneg δ h0 hmono M)
          (by omega : 2 + M + 1 ≤ 3 + M) le_rfl) :=
    ContinuousLinearMap.ext fun u => valCLM_injective (m := 2 + M) (hδ := le_refl (0 : ℝ)) rfl
  rw [e, ContinuousLinearMap.coe_comp]
  exact h1.comp_clm _

/-- **The lower-order term on level `M` is compact** for `0 < δ_M`. -/
theorem ntIsCompactOperator_kOpNL (M : ℕ) (hδ : 0 < δ M) :
    IsCompactOperator (ntKOpNL (A := A) δ h0 hmono M) := by
  have hi := ntIsCompactOperator_incS δ h0 hmono M hδ
  refine isCompactOperator_prodN (isCompactOperator_pi fun ik => ?_)
    (isCompactOperator_prodN (isCompactOperator_pi fun jk => ?_) ?_)
  · rw [ContinuousLinearMap.coe_comp]; exact hi.comp_clm _
  · rw [ContinuousLinearMap.coe_comp]; exact hi.comp_clm _
  · exact isCompactOperator_of_finiteDimensional_range _

end Compact

end GWMemoir
