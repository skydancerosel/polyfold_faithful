import GWMemoir.P1BunY5

/-!
# The gluings of forms over the glued maps of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52: the gluing at the nodes of a nodal surface), (4.18) (p. 116) and Theorem 1.12 (p. 9),
for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The glued maps over `(a₁, 0)`, `(0, a₂)`, `(a₁, a₂)` are `p1cgGl10`, `p1cgGl01`, `p1cgGl11`.  For
each the map `H` on the forms of the chain and its inverse `B` on the fibre are made of the
gluings of forms at one node (`p1byTr`):

* type `10`: `H F = (M_{c₁}^* H₀(F_A, F_B), Γ F_C)`;
* type `01`: `H F = (Γ F_A, R^* H₁(r^* F_B, F_C))`;
* type `11`: `H F = H₂(M_{c₁}^* H₀(F_A, F_B), F_C)`, `H₂` along `(G₁₀, u_C)`.

**`p1byGl10`**, **`p1byGl01`**, **`p1byGl11`**: `H B = 1`, `B H = 1 - τ_a`, and `H` is linear for
the complex structures.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist βa)

local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The scaling `M_c` and the inversion -/

section Scale

/-- `M_{c(a)}` as a diffeomorphism. -/
abbrev p1byS2 (a : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)

variable {a : ℂ} (ha : a ∈ t4kΛ)

include ha in
/-- `I_a ∘ M_{c(a)} = r`. -/
lemma p1by_I_S (y : S2) : t4kI a (p1byS2 a y) = gwIso_R y := by
  have h : t4kI a (p1byS2 a y) = p1cgTheta a (p1byS2 a y) := by
    set z := p1byS2 a y
    by_cases h1 : z = -pt 2
    · have e : gwIso_R (-pt 2) = pt 2 := by rw [p1cg_R_eq_flip]; exact ntFlip_rotS_neg_pt2
      rw [h1, t4kI_neg ha, p1cgTheta, e]
      exact (p1cgSc_pt2 a).symm
    by_cases h2 : nodeU_chart z = 0
    · have h3 := (nodeSa_chi_eq_zero_iff h1).1 h2
      have e : gwIso_R (pt 2) = -pt 2 := by rw [p1cg_R_eq_flip]; exact p1ci_flip_pt2
      rw [h3, t4kI_pt2 ha, p1cgTheta, e]
      exact (p1cgSc_neg a).symm
    · rw [t4kI_of ha h1 h2, ← p1cgTheta_chi a h2, nodeSa_chi_symm_chi h1]
  rw [h]
  exact p1cgTheta_Sc a y

include ha in
lemma p1by_S_symm_I (w : S2) : (p1byS2 a).symm (t4kI a w) = gwIso_R w := by
  have h : p1byS2 a (gwIso_R w) = t4kI a w := by
    have e := p1by_I_S ha (gwIso_R w)
    rw [gwIso_R_R] at e
    have e' := congrArg (t4kI a) e
    rwa [t4kI_invol ha] at e'
  rw [← h, Diffeomorph.symm_apply_apply]

include ha in
/-- `M^* I^* = r^*`. -/
lemma p1by_pull_S_I (ξ : Form E2 sphere3) : zwPull (p1byS2 a) (zwPull (t4kI a) ξ) = p1byRot ξ := by
  have e : (p1byS2 a).trans (t4kI a) = gwIso_R := Diffeomorph.ext (p1by_I_S ha)
  rw [← zwPull_trans, e]

include ha in
/-- `I^* (M⁻¹)^* = r^*`. -/
lemma p1by_pull_I_S (ξ : Form E2 sphere3) :
    zwPull (t4kI a) (zwPull (p1byS2 a).symm ξ) = p1byRot ξ := by
  have e : (t4kI a).trans (p1byS2 a).symm = gwIso_R := Diffeomorph.ext (p1by_S_symm_I ha)
  rw [← zwPull_trans, e]

/-- The closed unit disc at `e₂` in the holomorphic chart. -/
def P1byNr (y : S2) : Prop := y ≠ -pt 2 ∧ ‖nodeU_chart y‖ ≤ 1

lemma p1by_nr_ht {y : S2} (h : 0 < p1nsHt y) : P1byNr y := by
  have hy : y ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
  refine ⟨hy, ?_⟩
  rw [← nodeSa_chi_symm_chi hy, p1nsHt_symm] at h
  have hp : (0 : ℝ) < 1 + ‖nodeU_chart y‖ ^ 2 := by positivity
  have h2 := (div_pos_iff_of_pos_right hp).1 h
  nlinarith [norm_nonneg (nodeU_chart y)]

lemma p1by_nr_PS {q : ℝ × ℝ} (hq : 0 ≤ q.1) : P1byNr (zyPS q) := by
  refine ⟨zyPS_ne_neg q, ?_⟩
  rw [zyPS_chi, norm_expPolar, Real.exp_le_one_iff]
  nlinarith [Real.pi_pos]

include ha in
/-- `b_a = 0` at `M_{c(a)} y`, `y` in the unit disc. -/
lemma p1by_b_S {y : S2} (hy : P1byNr y) : zyB a (p1byS2 a y) = 0 := by
  have hn : p1cgSc a y ≠ -pt 2 := p1cgSc_ne a hy.1
  change zyB a (p1cgSc a y) = 0
  rw [zyB, t4kG_of hn]
  refine nodeSec_b_eq_zero isCutoff_stdCutoff ?_
  rw [p1cgSc_chi_apply a hy.1, norm_mul, nodeSa_norm_c]
  refine le_trans ?_ (p1cg_exp_le' ha.1 ha.2)
  refine (mul_le_of_le_one_right (Real.exp_pos _).le hy.2).trans (Real.exp_le_exp.2 ?_)
  nlinarith [Real.pi_pos]

variable (T : P1Bu1Tr E2 a)

include ha in
/-- **`H F` near the node, on the side of the second sphere.** -/
lemma p1by_H_S (F : Form E2 twoSpheres) {y : S2} (hy : P1byNr y) :
    zwPull (p1byS2 a) (T.H F) y = (T.K (p1byS2 a y)).comp (p1byRot (p1byR F) y) := by
  have hb := p1by_b_S ha hy
  have hc : T.χ (p1byS2 a y) = 1 := T.hχ _ (by rw [hb]; exact zero_ne_one)
  have e1 : T.H F (p1byS2 a y) =
      (T.K (p1byS2 a y)).comp (zwPull (t4kI a) (p1byR F) (p1byS2 a y)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    refine (p1bz12_H_apply T F _ v).trans ?_
    rw [hb, hc]
    simp only [one_pow, sub_self, zero_smul, zero_add, one_smul, sub_zero]
    rfl
  rw [← p1by_pull_S_I ha]
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg (fun L : E2 →L[ℝ] E2 =>
    L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 a) y v)) e1

include ha in
/-- `B g` on the first sphere depends on `(M⁻¹)^* μ` only off the unit disc of `μ`. -/
lemma p1by_B_S_inl {μ μ' : Form E2 sphere3} (h : ∀ y : S2, ¬ P1byNr y → μ y = μ' y) (z : S2) :
    T.B (zwPull (p1byS2 a).symm μ) (Sum.inl z) = T.B (zwPull (p1byS2 a).symm μ') (Sum.inl z) := by
  by_cases hy : P1byNr ((p1byS2 a).symm z)
  · have hb := p1by_b_S ha hy
    rw [Diffeomorph.apply_symm_apply] at hb
    rw [p1by_B_inl_b T _ hb, p1by_B_inl_b T _ hb]
  · have e : zwPull (p1byS2 a).symm μ z = zwPull (p1byS2 a).symm μ' z :=
      congrArg (fun L : E2 →L[ℝ] E2 => L.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 a).symm z))
        (h _ hy)
    by_cases hc : T.χ z = 1
    · rw [T.B_inl_of_eq hc, T.B_inl_of_eq hc, e]
    · rw [T.B_inl_of_ne hc, T.B_inl_of_ne hc, e]

include ha in
/-- `B ((M⁻¹)^* μ)` on the second sphere. -/
lemma p1by_B_S_inr (μ : Form E2 sphere3) (w : S2) :
    T.B (zwPull (p1byS2 a).symm μ) (Sum.inr w) =
      Neck.F4 (zyB a (t4kI a w)) • (T.Ki (t4kI a w)).comp (p1byRot μ w) := by
  rw [← p1by_pull_I_S ha]
  exact ContinuousLinearMap.ext fun v => p1by_B_inr T _ w v

include ha in
/-- `B ((M⁻¹)^* μ)` on the second sphere, at `r y`, `y` in the unit disc. -/
lemma p1by_B_S_inr' (μ : Form E2 sphere3) {w : S2} (hw : P1byNr (gwIso_R w)) :
    T.B (zwPull (p1byS2 a).symm μ) (Sum.inr w) = (T.Ki (t4kI a w)).comp (p1byRot μ w) := by
  have h : t4kI a w = p1byS2 a (gwIso_R w) := by
    rw [← p1by_S_symm_I ha, Diffeomorph.apply_symm_apply]
  rw [p1by_B_S_inr ha, h, p1by_b_S ha hw, show Neck.F4 0 = 1 by simp [Neck.F4], one_smul]

end Scale

/-! ## 2. The complex structures on the readings -/

section Cx

lemma p1by_Two_eta (ν : Form E2 twoSpheres) : p1byTwo (p1byL ν) (p1byR ν) = ν := by
  funext x; rcases x with z | z <;> rfl

lemma p1by_pull0_J (F : Form E2 chain3.X) : p1byPull0 (p1byJv ntCentre3.fold F) =
    P1Bu1Tr.jN jStd.J p1ncJ0 (p1byPull0 F) := by
  funext x
  rcases x with z | z
  · change (jStd.J (ntCentre3.fold (NTSph.comp chain3.k 0 z))).comp _ = _
    rw [p1ci_fold_main]; rfl
  · change (jStd.J (ntCentre3.fold (NTSph.comp chain3.k 1 z))).comp _ = _
    rw [p1ci_fold_ghost (by decide)]
    exact ContinuousLinearMap.ext fun w => p1ncg_j_pt _

lemma p1by_pull1_J (F : Form E2 chain3.X) : p1byPull1 (p1byJv ntCentre3.fold F) =
    P1Bu1Tr.jN (fun _ => p1ncJ0) p1ncJ0 (p1byPull1 F) := by
  funext x
  rcases x with z | z
  · refine ContinuousLinearMap.ext fun w => ?_
    change jStd.J (ntCentre3.fold (NTSph.comp chain3.k 1 (gwIso_R z))) _ = _
    rw [p1ci_fold_ghost (by decide)]
    exact p1ncg_j_pt _
  · change (jStd.J (ntCentre3.fold (NTSph.comp chain3.k 2 z))).comp _ = _
    rw [p1ci_fold_ghost (by decide)]
    exact ContinuousLinearMap.ext fun w => p1ncg_j_pt _

lemma p1by_pull0_j (F : Form E2 chain3.X) : p1byPull0 (p1byDj F) = p1byDj (p1byPull0 F) := by
  funext x; rcases x with z | z <;> rfl

/-- `N^*(ξ ∘ j) = (N^* ξ) ∘ j` for `N` holomorphic. -/
lemma p1by_pull_j (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hN : ∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y).comp (jStdMap y) =
      (jStdMap (N y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y)) (ξ : Form E2 sphere3) :
    zwPull N (p1byDj ξ) = p1byDj (zwPull N ξ) := by
  refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
  exact congrArg (ξ (N y)) (congrArg (fun L : E2 →L[ℝ] E2 => L v) (hN y)).symm

lemma p1by_pull1_j (F : Form E2 chain3.X) : p1byPull1 (p1byDj F) = p1byDj (p1byPull1 F) := by
  funext x
  rcases x with z | z
  · exact congrFun (p1by_pull_j gwIso_R gwIso_R_holo (p1byCmp 1 F)) z
  · rfl

lemma p1by_H_j {a : ℂ} (T : P1Bu1Tr E2 a) (F : Form E2 twoSpheres) :
    T.H (p1byDj F) = p1byDj (T.H F) := funext fun z => p1bz12_H_j T F z

lemma p1by_H_neg {a : ℂ} (T : P1Bu1Tr E2 a) (F : Form E2 twoSpheres) : T.H (-F) = -T.H F :=
  funext fun z => p1bz12_H_neg T F z

lemma p1by_tau0_2 (a : ℂ) (F : Form E2 chain3.X) : p1byCmp 2 (p1byTau0 a F) = 0 := by
  refine funext fun z : S2 => ContinuousLinearMap.ext fun v => ?_
  refine (congrArg (fun L : E2 →L[ℝ] E2 => L v)
    (p1by_up_ghost _ _ (v := 2) (by decide) z)).trans ?_
  exact smul_zero (ntNChi3 chain3 p1ccrMG (NTSph.comp chain3.k 2 z))

lemma p1by_tau1_0 (a : ℂ) (F : Form E2 chain3.X) : p1byCmp 0 (p1byTau1 a F) = 0 := by
  refine funext fun z : S2 => ContinuousLinearMap.ext fun v => ?_
  refine (congrArg (fun L : E2 →L[ℝ] E2 => L v) (p1by_up_0 _ _ z)).trans ?_
  exact (congrArg (fun r : E2 => ntNChi3 chain3 p1ccrGG (NTSph.comp chain3.k 0 z) • r)
    (map_zero (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z))).trans (smul_zero _)

end Cx

/-! ## 3. The gluings of types `10` and `01` -/

section Types

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))

/-- `Γ F_v` and `Γ⁻¹ h` on the component `v`. -/
def p1byLgc (η : Section E2 chain3.X) (v : Fin (chain3.k + 1)) (ξ : Form E2 sphere3) :
    Form E2 sphere3 := fun z => (p1byLg η (NTSph.comp chain3.k v z)).comp (ξ z)

def p1byLic (η : Section E2 chain3.X) (v : Fin (chain3.k + 1)) (ξ : Form E2 sphere3) :
    Form E2 sphere3 := fun z => (p1byLi η (NTSph.comp chain3.k v z)).comp (ξ z)

include hη in
lemma p1byLgc_Lic (v : Fin (chain3.k + 1)) (ξ : Form E2 sphere3) :
    p1byLgc η v (p1byLic η v ξ) = ξ := by
  funext z
  change (p1byLg η _).comp ((p1byLi η _).comp (ξ z)) = ξ z
  rw [← ContinuousLinearMap.comp_assoc, p1byLg_Li hη, ContinuousLinearMap.id_comp]

include hη in
lemma p1byLic_Lgc (v : Fin (chain3.k + 1)) (ξ : Form E2 sphere3) :
    p1byLic η v (p1byLgc η v ξ) = ξ := by
  funext z
  change (p1byLi η _).comp ((p1byLg η _).comp (ξ z)) = ξ z
  rw [← ContinuousLinearMap.comp_assoc, p1byLi_Lg hη, ContinuousLinearMap.id_comp]

lemma p1byLgc_J (v : Fin (chain3.k + 1)) (F : Form E2 chain3.X) (z : S2) :
    p1byLgc η v (p1byCmp v (p1byJv ntCentre3.fold F)) z =
      (jStd.J (p1cgCmp (p1byU η) v z)).comp (p1byLgc η v (p1byCmp v F) z) := by
  change (p1byLg η _).comp ((jStd.J (ntCentre3.fold (NTSph.comp chain3.k v z))).comp _) = _
  rw [← ContinuousLinearMap.comp_assoc, p1byLg_J, ContinuousLinearMap.comp_assoc]
  rfl

lemma p1byLgc_neg (v : Fin (chain3.k + 1)) (ξ : Form E2 sphere3) :
    p1byLgc η v (-ξ) = -p1byLgc η v ξ :=
  funext fun _ => ContinuousLinearMap.comp_neg _ _

variable {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)

/-- The gluing at the node `A ∼ B`. -/
abbrev p1byT0 : P1Bu1Tr E2 a₁ := p1byTr ha₁ (p1byFr0 hη)

/-- The gluing at the node `B ∼ C`. -/
abbrev p1byT1 : P1Bu1Tr E2 a₂ := p1byTr ha₂ (p1byFr1 hη)

lemma p1by_T0_BH (F : Form E2 chain3.X) :
    (p1byT0 hη ha₁).B ((p1byT0 hη ha₁).H (p1byPull0 F)) = p1byPull0 (F - p1byTau0 a₁ F) := by
  rw [P1Bu1Tr.BH _ ha₁, p1by_UTQ0 hη]
  funext x; rcases x with z | z <;> rfl

lemma p1by_T1_BH (F : Form E2 chain3.X) :
    (p1byT1 hη ha₂).B ((p1byT1 hη ha₂).H (p1byPull1 F)) = p1byPull1 (F - p1byTau1 a₂ F) := by
  rw [P1Bu1Tr.BH _ ha₂, p1by_UTQ1 hη]
  funext x
  rcases x with z | z
  · exact ContinuousLinearMap.ext fun v => rfl
  · rfl

lemma p1by_T0_J (F : Form E2 chain3.X) : (p1byT0 hη ha₁).H (p1byPull0 (p1byJv ntCentre3.fold F)) =
    p1bu1Mz (fun z => jStd.J (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)) z))
      ((p1byT0 hη ha₁).H (p1byPull0 F)) := by
  rw [p1by_pull0_J]
  refine p1byTr_J ha₁ _ _ (fun z => ?_) _
  have h := p1byLg_J η (NTSph.comp chain3.k 0 z)
  rwa [p1ci_fold_main] at h

lemma p1by_T1_J (F : Form E2 chain3.X) : (p1byT1 hη ha₂).H (p1byPull1 (p1byJv ntCentre3.fold F)) =
    p1bu1Mz (fun z => jStd.J (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) z))
      ((p1byT1 hη ha₂).H (p1byPull1 F)) := by
  rw [p1by_pull1_J]
  refine p1byTr_J ha₂ _ _ (fun z => ?_) _
  have h := p1byLg_J η (NTSph.comp chain3.k 1 (rotS ntFlip z))
  rw [p1ci_fold_ghost (by decide)] at h
  refine Eq.trans ?_ h
  exact congrArg _ (ContinuousLinearMap.ext fun w => (p1ncg_j_pt w).symm)

/-- **Type `10`: `H F = (M_{c₁}^* H₀(F_A, F_B), Γ F_C)`.** -/
def p1byH10 (F : Form E2 chain3.X) : Form E2 twoSpheres :=
  p1byTwo (zwPull (p1byS2 a₁) ((p1byT0 hη ha₁).H (p1byPull0 F))) (p1byLgc η 2 (p1byCmp 2 F))

/-- Its inverse on the fibre. -/
def p1byB10 (h : Form E2 twoSpheres) : Form E2 chain3.X :=
  p1byMk (p1byL ((p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL h))))
    (p1byR ((p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL h)))) (p1byLic η 2 (p1byR h))

theorem p1by_HB10 (h : Form E2 twoSpheres) : p1byH10 hη ha₁ (p1byB10 hη ha₁ h) = h := by
  have e1 : p1byPull0 (p1byB10 hη ha₁ h) =
      (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL h)) :=
    p1by_Two_eta ((p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL h)))
  have e2 : p1byCmp 2 (p1byB10 hη ha₁ h) = p1byLic η 2 (p1byR h) := rfl
  rw [p1byH10, e1, e2, P1Bu1Tr.HB _ ha₁, p1bu1_pull_pull_symm, p1byLgc_Lic hη]
  exact p1by_Two_eta h

theorem p1by_BH10 (F : Form E2 chain3.X) :
    p1byB10 hη ha₁ (p1byH10 hη ha₁ F) = F - p1byTau0 a₁ F := by
  have e1 : p1byL (p1byH10 hη ha₁ F) =
      zwPull (p1byS2 a₁) ((p1byT0 hη ha₁).H (p1byPull0 F)) := rfl
  have e2 : p1byR (p1byH10 hη ha₁ F) = p1byLgc η 2 (p1byCmp 2 F) := rfl
  rw [p1byB10, e1, e2, p1bu1_pull_symm_pull, p1by_T0_BH, p1byLic_Lgc hη]
  refine p1by_ext3 rfl rfl ?_
  change p1byCmp 2 F = p1byCmp 2 F - p1byCmp 2 (p1byTau0 a₁ F)
  rw [p1by_tau0_2, sub_zero]

theorem p1by_H10_J (F : Form E2 chain3.X) : p1byH10 hη ha₁ (p1byJv ntCentre3.fold F) =
    p1byJv (p1cgGl10 (p1byU η) stdCutoff a₁) (p1byH10 hη ha₁ F) := by
  funext x
  rcases x with z | z
  · change zwPull (p1byS2 a₁) _ z = _
    rw [p1by_T0_J]; rfl
  · exact p1byLgc_J 2 F z

theorem p1by_H10_j (F : Form E2 chain3.X) :
    p1byH10 hη ha₁ (p1byDj F) = p1byDj (p1byH10 hη ha₁ F) := by
  funext x
  rcases x with z | z
  · change zwPull (p1byS2 a₁) _ z = _
    rw [p1by_pull0_j, p1by_H_j, p1by_pull_j _ (sdlJ_scale_holo _)]; rfl
  · rfl

theorem p1by_H10_neg (F : Form E2 chain3.X) : p1byH10 hη ha₁ (-F) = -p1byH10 hη ha₁ F := by
  funext x
  rcases x with z | z
  · have e : p1byPull0 (-F) = -p1byPull0 F := by funext x; rcases x with z | z <;> rfl
    change zwPull (p1byS2 a₁) _ z = _
    rw [e, p1by_H_neg]; rfl
  · exact congrFun (p1byLgc_neg 2 (p1byCmp 2 F)) z

/-- **Type `01`: `H F = (Γ F_A, R^* H₁(r^* F_B, F_C))`.** -/
def p1byH01 (F : Form E2 chain3.X) : Form E2 twoSpheres :=
  p1byTwo (p1byLgc η 0 (p1byCmp 0 F)) (p1byRot ((p1byT1 hη ha₂).H (p1byPull1 F)))

/-- Its inverse on the fibre. -/
def p1byB01 (h : Form E2 twoSpheres) : Form E2 chain3.X :=
  p1byMk (p1byLic η 0 (p1byL h)) (p1byRot (p1byL ((p1byT1 hη ha₂).B (p1byRot (p1byR h)))))
    (p1byR ((p1byT1 hη ha₂).B (p1byRot (p1byR h))))

/-- `pull₁` of a form given by its components. -/
lemma p1by_pull1_mk (α : Form E2 sphere3) (ν : Form E2 twoSpheres) :
    p1byPull1 (p1byMk α (p1byRot (p1byL ν)) (p1byR ν)) = ν := by
  have e : p1byPull1 (p1byMk α (p1byRot (p1byL ν)) (p1byR ν)) =
      p1byTwo (p1byRot (p1byRot (p1byL ν))) (p1byR ν) := rfl
  rw [e, p1byRot_rot]
  exact p1by_Two_eta ν

lemma p1by_rot_pull1 (F : Form E2 chain3.X) : p1byRot (p1byL (p1byPull1 F)) = p1byCmp 1 F :=
  p1byRot_rot _

theorem p1by_HB01 (h : Form E2 twoSpheres) : p1byH01 hη ha₂ (p1byB01 hη ha₂ h) = h := by
  have e1 : p1byPull1 (p1byB01 hη ha₂ h) = (p1byT1 hη ha₂).B (p1byRot (p1byR h)) :=
    p1by_pull1_mk _ _
  have e2 : p1byCmp 0 (p1byB01 hη ha₂ h) = p1byLic η 0 (p1byL h) := rfl
  rw [p1byH01, e1, e2, P1Bu1Tr.HB _ ha₂, p1byRot_rot, p1byLgc_Lic hη]
  exact p1by_Two_eta h

theorem p1by_BH01 (F : Form E2 chain3.X) :
    p1byB01 hη ha₂ (p1byH01 hη ha₂ F) = F - p1byTau1 a₂ F := by
  have e1 : p1byR (p1byH01 hη ha₂ F) = p1byRot ((p1byT1 hη ha₂).H (p1byPull1 F)) := rfl
  have e2 : p1byL (p1byH01 hη ha₂ F) = p1byLgc η 0 (p1byCmp 0 F) := rfl
  rw [p1byB01, e1, e2, p1byRot_rot, p1by_T1_BH, p1byLic_Lgc hη, p1by_rot_pull1]
  refine p1by_ext3 ?_ rfl rfl
  change p1byCmp 0 F = p1byCmp 0 F - p1byCmp 0 (p1byTau1 a₂ F)
  rw [p1by_tau1_0, sub_zero]

theorem p1by_H01_J (F : Form E2 chain3.X) : p1byH01 hη ha₂ (p1byJv ntCentre3.fold F) =
    p1byJv (p1cgGl01 (p1byU η) stdCutoff a₂) (p1byH01 hη ha₂ F) := by
  funext x
  rcases x with z | z
  · exact p1byLgc_J 0 F z
  · change zwPull gwIso_R _ z = _
    rw [p1by_T1_J]; rfl

theorem p1by_H01_j (F : Form E2 chain3.X) :
    p1byH01 hη ha₂ (p1byDj F) = p1byDj (p1byH01 hη ha₂ F) := by
  funext x
  rcases x with z | z
  · rfl
  · change zwPull gwIso_R _ z = _
    rw [p1by_pull1_j, p1by_H_j, p1by_pull_j _ gwIso_R_holo]; rfl

lemma p1by_pull1_neg (F : Form E2 chain3.X) : p1byPull1 (-F) = -p1byPull1 F := by
  funext x; rcases x with z | z <;> rfl

theorem p1by_H01_neg (F : Form E2 chain3.X) : p1byH01 hη ha₂ (-F) = -p1byH01 hη ha₂ F := by
  funext x
  rcases x with z | z
  · exact congrFun (p1byLgc_neg 0 (p1byCmp 0 F)) z
  · change zwPull gwIso_R _ z = _
    rw [p1by_pull1_neg, p1by_H_neg]; rfl

end Types

/-! ## 4. The gluing of type `11` -/

section T11

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))
  {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)

include ha₁ in
/-- In the unit disc the glued map of type `10` is `u_B ∘ r`. -/
lemma p1by_G10_nr {y : S2} (hy : P1byNr y) : p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl y) =
    p1cgCmp (p1byU η) 1 (rotS ntFlip y) :=
  p1cg10_inner _ isCutoff_stdCutoff ha₁.1 ha₁.2 hy.1 hy.2 ((p1bw8_val_loc η).gB _)

include ha₁ in
/-- The frames at the second node of the glued map of type `10`: the tangent spaces along it. -/
theorem p1byFr2 : P1byFr (p1cgGl10 (p1byU η) stdCutoff a₁)
    (fun _ => ContinuousLinearMap.id ℝ E2) (fun _ => ContinuousLinearMap.id ℝ E2) where
  l _ := ContinuousLinearMap.id_comp _
  r _ := ContinuousLinearMap.id_comp _
  src z hz := by
    rw [p1by_G10_nr ha₁ (p1by_nr_ht (by linarith))]
    exact p1by_src_ghost η (by decide) _

/-- The gluing at the second node of the glued map of type `10`. -/
abbrev p1byT2 (η : Section E2 chain3.X) : P1Bu1Tr E2 a₂ :=
  p1byTr ha₂ (p1byFr2 (η := η) ha₁)

/-- The form `(M_{c₁}^* H₀(F_A, F_B), F_C)`, of values along `G₁₀` on the first sphere. -/
def p1byY11 (F : Form E2 chain3.X) : Form E2 twoSpheres :=
  p1byTwo (zwPull (p1byS2 a₁) ((p1byT0 hη ha₁).H (p1byPull0 F))) (p1byCmp 2 F)

/-- **Type `11`: `H F = H₂(M_{c₁}^* H₀(F_A, F_B), F_C)`.** -/
def p1byH11 (F : Form E2 chain3.X) : Form E2 sphere3 := (p1byT2 ha₁ ha₂ η).H (p1byY11 hη ha₁ F)

/-- The form on the chain from a form along `(G₁₀, e₂)`. -/
def p1byZ11 (c : Form E2 twoSpheres) : Form E2 chain3.X :=
  p1byMk (p1byL ((p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL c))))
    (p1byR ((p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL c)))) (p1byR c)

/-- The inverse of `H` on the fibre. -/
def p1byB11 (h : Form E2 sphere3) : Form E2 chain3.X := p1byZ11 hη ha₁ ((p1byT2 ha₁ ha₂ η).B h)

lemma p1by_Y_Z (c : Form E2 twoSpheres) : p1byY11 hη ha₁ (p1byZ11 hη ha₁ c) = c := by
  have e1 : p1byPull0 (p1byZ11 hη ha₁ c) =
      (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL c)) :=
    p1by_Two_eta ((p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL c)))
  have e2 : p1byCmp 2 (p1byZ11 hη ha₁ c) = p1byR c := rfl
  rw [p1byY11, e1, e2, P1Bu1Tr.HB _ ha₁, p1bu1_pull_pull_symm]
  exact p1by_Two_eta c

theorem p1by_HB11 (h : Form E2 sphere3) : p1byH11 hη ha₁ ha₂ (p1byB11 hη ha₁ ha₂ h) = h := by
  rw [p1byH11, p1byB11, p1by_Y_Z, P1Bu1Tr.HB _ ha₂]

/-- `r^* (τ₁ F)` at the second node, in the frames along `G₁₀`. -/
def p1byMu (η : Section E2 chain3.X) (F : Form E2 chain3.X) : Form E2 twoSpheres := p1byTwo
  (fun z => ((p1byT2 ha₁ ha₂ η).Γi z).comp (p1byPull1 (p1byTau1 a₂ F) (Sum.inl z)))
  (p1byCmp 2 (p1byTau1 a₂ F))

/-- **`U₂ (1 - π̂) Q₂` on `(M_{c₁}^* H₀(F_A, F_B), F_C)`** is the reading of `τ₁ F`. -/
lemma p1by_UTQ11 (F : Form E2 chain3.X) :
    (p1byT2 ha₁ ha₂ η).U (zyTheta a₂ ((p1byT2 ha₁ ha₂ η).Q (p1byY11 hη ha₁ F))) =
      p1byMu ha₁ ha₂ η F := by
  refine p1by_UTQ1_gen ha₂ _ rfl F _ _ (fun z => ?_) (fun w _ => rfl) (fun z _ => rfl)
    (fun z hz => ?_) fun w => rfl
  · change p1bu1Chi z • ((p1byT2 ha₁ ha₂ η).Γ z).comp
      (zwPull (p1byS2 a₁) ((p1byT0 hη ha₁).H (p1byPull0 F)) z) = _
    by_cases hc : p1bu1Chi z = 0
    · rw [hc, zero_smul, zero_smul]
    · have hz := p1bu1Chi_ht hc
      have hy : P1byNr z := p1by_nr_ht (by linarith)
      rw [p1by_H_S ha₁ _ _ hy]
      refine congrArg (fun L => p1bu1Chi z • L) (ContinuousLinearMap.ext fun v => ?_)
      have hs : p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl z) ∈ (φp).source :=
        (p1byFr2 (η := η) ha₁).src z (by linarith)
      exact s2_tcc_inv' _ _ hs _
  · change ((p1byT2 ha₁ ha₂ η).Γi z).comp (p1byPull1 (p1byTau1 a₂ F) (Sum.inl z)) = 0
    rw [p1by_pull1_tau1_zero F (p1bz11_far_ht ha₂ hz).1, ContinuousLinearMap.comp_zero]

/-- `B₀` of the reading of `τ₁ F` is its component on `B`. -/
lemma p1by_B0_mu (F : Form E2 chain3.X) :
    (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL (p1byMu ha₁ ha₂ η F))) =
      p1byPull0 (p1byTau1 a₂ F) := by
  have h0 : ∀ y : S2, p1nsHt y ≤ 43 / 50 → p1byL (p1byMu ha₁ ha₂ η F) y = 0 := fun y hy => by
    change ((p1byT2 ha₁ ha₂ η).Γi y).comp (p1byPull1 (p1byTau1 a₂ F) (Sum.inl y)) = 0
    rw [p1by_pull1_tau1_zero F (p1bz11_far_ht ha₂ hy).1, ContinuousLinearMap.comp_zero]
  have hr : ∀ w : S2, p1byRot (p1byL (p1byPull1 (p1byTau1 a₂ F))) w =
      p1byCmp 1 (p1byTau1 a₂ F) w := fun w => congrFun (p1by_rot_pull1 _) w
  funext x
  rcases x with z | w
  · refine (p1by_B_S_inl ha₁ _ (μ' := 0) (fun y hy => h0 y ?_) z).trans ?_
    · by_contra hc
      exact hy (p1by_nr_ht (by linarith))
    · rw [p1by_B_inl_zero _ (ContinuousLinearMap.zero_comp _)]
      exact (congrFun (p1by_tau1_0 a₂ F) z).symm
  · by_cases hw : p1nsHt (gwIso_R w) ≤ 43 / 50
    · have e1 : p1byRot (p1byL (p1byMu ha₁ ha₂ η F)) w = 0 := by
        rw [p1byRot_apply, h0 _ hw]; exact ContinuousLinearMap.zero_comp _
      rw [p1by_B_S_inr ha₁, e1, ContinuousLinearMap.comp_zero, smul_zero]
      refine Eq.trans ?_ (hr w)
      rw [p1byRot_apply]
      change _ = (p1byPull1 (p1byTau1 a₂ F) (Sum.inl (gwIso_R w))).comp _
      rw [p1by_pull1_tau1_zero F (p1bz11_far_ht ha₂ hw).1]
      exact (ContinuousLinearMap.zero_comp _).symm
    · have hy : P1byNr (gwIso_R w) := p1by_nr_ht (by linarith)
      rw [p1by_B_S_inr' ha₁ _ _ hy]
      refine Eq.trans (ContinuousLinearMap.ext fun v => ?_) (hr w)
      have hI : t4kI a₁ w = p1byS2 a₁ (gwIso_R w) := by
        rw [← p1by_S_symm_I ha₁, Diffeomorph.apply_symm_apply]
      have hs : p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl (gwIso_R w)) ∈ (φp).source :=
        (p1byFr2 (η := η) ha₁).src _ (by linarith)
      rw [hI]
      exact s2_tcc_inv' _ _ hs _

theorem p1by_BH11 (F : Form E2 chain3.X) :
    p1byB11 hη ha₁ ha₂ (p1byH11 hη ha₁ ha₂ F) = F - p1byTau0 a₁ F - p1byTau1 a₂ F := by
  rw [p1byB11, p1byH11, P1Bu1Tr.BH _ ha₂, p1by_UTQ11]
  have e1 : zwPull (p1byS2 a₁).symm (p1byL (p1byY11 hη ha₁ F - p1byMu ha₁ ha₂ η F)) =
      (p1byT0 hη ha₁).H (p1byPull0 F) -
        zwPull (p1byS2 a₁).symm (p1byL (p1byMu ha₁ ha₂ η F)) := by
    have e2 : zwPull (p1byS2 a₁).symm (p1byL (p1byY11 hη ha₁ F)) =
        (p1byT0 hη ha₁).H (p1byPull0 F) := p1bu1_pull_symm_pull _ _
    rw [← e2]
    exact funext fun z => ContinuousLinearMap.ext fun v => rfl
  have e3 : (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm
      (p1byL (p1byY11 hη ha₁ F - p1byMu ha₁ ha₂ η F))) =
      p1byPull0 (F - p1byTau0 a₁ F) - p1byPull0 (p1byTau1 a₂ F) := by
    rw [e1, p1by_B_sub, p1by_T0_BH, p1by_B0_mu]
  rw [p1byZ11, e3]
  refine p1by_ext3 rfl rfl ?_
  change p1byCmp 2 F - p1byCmp 2 (p1byTau1 a₂ F) =
    p1byCmp 2 F - p1byCmp 2 (p1byTau0 a₁ F) - p1byCmp 2 (p1byTau1 a₂ F)
  rw [p1by_tau0_2, sub_zero]

theorem p1by_H11_J (F : Form E2 chain3.X) : p1byH11 hη ha₁ ha₂ (p1byJv ntCentre3.fold F) =
    p1byJv (p1cgGl11 (p1byU η) stdCutoff a₁ a₂) (p1byH11 hη ha₁ ha₂ F) := by
  have e : p1byY11 hη ha₁ (p1byJv ntCentre3.fold F) =
      P1Bu1Tr.jN (fun z => jStd.J (p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl z))) p1ncJ0
        (p1byY11 hη ha₁ F) := by
    funext x
    rcases x with z | z
    · change zwPull (p1byS2 a₁) _ z = _
      rw [p1by_T0_J]; rfl
    · change (jStd.J (ntCentre3.fold (NTSph.comp chain3.k 2 z))).comp _ = _
      rw [p1ci_fold_ghost (by decide)]
      exact ContinuousLinearMap.ext fun w => p1ncg_j_pt _
  rw [p1byH11, e]
  exact p1byTr_J ha₂ _ _ (fun z => by
    rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]) _

theorem p1by_H11_j (F : Form E2 chain3.X) :
    p1byH11 hη ha₁ ha₂ (p1byDj F) = p1byDj (p1byH11 hη ha₁ ha₂ F) := by
  have e : p1byY11 hη ha₁ (p1byDj F) = p1byDj (p1byY11 hη ha₁ F) := by
    funext x
    rcases x with z | z
    · change zwPull (p1byS2 a₁) _ z = _
      rw [p1by_pull0_j, p1by_H_j, p1by_pull_j _ (sdlJ_scale_holo _)]; rfl
    · rfl
  rw [p1byH11, e, p1by_H_j]; rfl

theorem p1by_H11_neg (F : Form E2 chain3.X) :
    p1byH11 hη ha₁ ha₂ (-F) = -p1byH11 hη ha₁ ha₂ F := by
  have e : p1byY11 hη ha₁ (-F) = -p1byY11 hη ha₁ F := by
    funext x
    rcases x with z | z
    · have e : p1byPull0 (-F) = -p1byPull0 F := by funext x; rcases x with z | z <;> rfl
      change zwPull (p1byS2 a₁) _ z = _
      rw [e, p1by_H_neg]; rfl
    · rfl
  rw [p1byH11, e, p1by_H_neg]; rfl

end T11

end GWMemoir
