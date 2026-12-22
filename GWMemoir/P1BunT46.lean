import GWMemoir.P1BunT45
import GWMemoir.P1BunY8

/-!
# The gluing of type `11` as a gluing at the node `B ∼ C` followed by one at `A ∼ B`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52: the gluing at the nodes of a nodal surface) and (4.18) (p. 116), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` over `a₁, a₂ ≠ 0`.

The glued map `G₁₁` and the splitting `p1byB11` of `GWMemoir.P1BunY6` are defined by gluing first at
`A ∼ B` and then at `B ∼ C`.  In the coordinate `z' = M_{c₁} z` of the sphere `A` the order may be
exchanged, since the two necks are disjoint:

* `p1bvcEta a₂ η`: the section on two spheres with `η_A` on the first sphere and the glued map of
  `(u_B, u_C)`, read in the chart at `e₂`, on the second; **`p1bvc_gl`**:
  `G₁₁ = p1bu1G a₁ (p1bvcEta a₂ η) ∘ M_{c₁}`;
* `p1bvcDn a₂ F = (F_A, r^*(⊕̂_{a₂}(r^* F_B, F_C)))` and `p1bvcUp a₂`, the splitting at `B ∼ C`;
  `p1bvc_Dn_Up`: `Dn ∘ Up = 1`;
* **`p1bvc_B11`**: `p1byB11 h = Up (H'_{a₁} ((M_{c₁}⁻¹)^* h))`, `H'` the splitting of
  `GWMemoir.P1BunT19` along `p1bvcEta a₂ η`;
* `p1bvcDn_anti`, `p1bvcUp_anti`: both preserve anti-linearity.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist βa)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The glued map -/

section Map

variable (η : Section E2 chain3.X) {a₁ a₂ : ℂ}

/-- **The section on two spheres**: `η_A` on the first sphere, and on the second the glued map of
`(u_B ∘ r, u_C)`, turned by `r`, in the chart at `e₂`. -/
def p1bvcEta (a₂ : ℂ) (η : Section E2 chain3.X) : Section E2 twoSpheres := fun x => match x with
  | Sum.inl z => η (NTSph.comp chain3.k 0 z)
  | Sum.inr w => φp (p1cgGl01 (p1byU η) stdCutoff a₂ (Sum.inr w)) - φp (pt 2)

/-- The glued map at the node `B ∼ C` has values in the chart at `e₂`. -/
lemma p1bvc_gl01_src (a₂ : ℂ) (w : S2) :
    p1cgGl01 (p1byU η) stdCutoff a₂ (Sum.inr w) ∈ (φp).source := by
  rw [p1cgGl01_inr]
  unfold p1NGl
  split_ifs
  · exact p1by_src_ghost η (by decide) _
  · exact s2_symm_mem_source _ _

lemma p1bvc_pre_inl (a₂ : ℂ) (z : S2) :
    p1NPre p1NLoc (p1bvcEta a₂ η) (Sum.inl z) = p1cgCmp (p1byU η) 0 z :=
  (p1cg_cmp_main p1NLoc η z).symm

lemma p1bvc_pre_inr (a₂ : ℂ) (w : S2) : p1NPre p1NLoc (p1bvcEta a₂ η) (Sum.inr w) =
    p1cgGl01 (p1byU η) stdCutoff a₂ (Sum.inr w) := by
  have h := (p1by_add_ghost (φp (p1cgGl01 (p1byU η) stdCutoff a₂ (Sum.inr w)) - φp (pt 2))).2
  refine Eq.trans (b := p1NLoc.ex ⟨pt 2, _⟩) rfl (h.trans ?_)
  rw [p1by_tcc_self, add_sub_cancel]
  exact (φp).left_inv (p1bvc_gl01_src η a₂ w)

/-- `p1NGl β a W y` depends on `W` only through `W(y)` on the first sphere and `W(θ_a y)` on the
second. -/
lemma p1bvc_gl_congr {β : ℝ → ℝ} (a : ℂ) {W W' : twoSpheres.S → S2} {y : S2}
    (h1 : W (Sum.inl y) = W' (Sum.inl y))
    (h2 : W (Sum.inr (p1cgTheta a y)) = W' (Sum.inr (p1cgTheta a y))) :
    p1NGl β a W y = p1NGl β a W' y := by
  unfold p1NGl
  split_ifs with h
  · exact h1
  · have hy : y ≠ -pt 2 := fun e => h (Or.inl e)
    rw [p1cg_G_eq β a _ hy, p1cg_G_eq β a _ hy]
    simp only [h1, h2]

variable (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)

include ha₂ in
/-- Off the unit disc the second neck is not reached. -/
lemma p1bvc_far {z : S2} (h : ¬ P1byNr z) :
    z = -pt 2 ∨ Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart z‖ := by
  by_cases hz : z = -pt 2
  · exact Or.inl hz
  · refine Or.inr (le_trans ?_ (not_le.1 fun hc => h ⟨hz, hc⟩).le)
    have hR := Neck.four_lt_glLength ha₂.1 ha₂.2
    exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])

include ha₁ ha₂ in
/-- **The glued map of type `11` is the glued map at `A ∼ B` of the section `p1bvcEta a₂ η`** in
the coordinate `M_{c₁} z`. -/
theorem p1bvc_gl (z : S2) : p1bu1G a₁ (p1bvcEta a₂ η) (p1byS2 a₁ z) =
    p1cgGl11 (p1byU η) stdCutoff a₁ a₂ z := by
  have hB : ∀ w, p1cgCmp (p1byU η) 1 w ≠ -pt 2 := (p1bw8_val_loc η).gB
  by_cases hz : P1byNr z
  · -- near the node `B ∼ C`
    rw [p1cg11_eq_01 _ isCutoff_stdCutoff ha₁.1 ha₁.2 hz.1 hz.2 (hB _)]
    have hθ : p1cgTheta a₁ (p1cgSc a₁ z) = gwIso_R z := p1cgTheta_Sc a₁ z
    have hv : p1NPre p1NLoc (p1bvcEta a₂ η) (Sum.inr (gwIso_R z)) ≠ -pt 2 := by
      rw [p1bvc_pre_inr]
      have h := p1bvc_gl01_src η a₂ (gwIso_R z)
      intro e
      rw [e] at h
      rw [p1ng_source] at h
      exact h rfl
    change p1NGl stdCutoff a₁ (p1NPre p1NLoc (p1bvcEta a₂ η)) (p1cgSc a₁ z) = _
    rw [p1cg_gl_inner isCutoff_stdCutoff a₁ _ (p1cgSc_ne a₁ hz.1) ?_ (by rw [hθ]; exact hv), hθ,
      p1bvc_pre_inr]
    rw [p1cgSc_chi_apply a₁ hz.1, norm_mul, nodeSa_norm_c]
    refine le_trans ?_ (p1cg_exp_le' ha₁.1 ha₁.2)
    refine (mul_le_of_le_one_right (Real.exp_pos _).le hz.2).trans (Real.exp_le_exp.2 ?_)
    nlinarith [Real.pi_pos]
  · have hf := p1bvc_far ha₂ hz
    rw [p1cg11_eq_10 _ isCutoff_stdCutoff hf, p1cgGl10_inl]
    refine p1bvc_gl_congr a₁ (p1bvc_pre_inl η a₂ _) ?_
    have hθ : p1cgTheta a₁ (p1byS2 a₁ z) = gwIso_R z := p1cgTheta_Sc a₁ z
    rw [hθ, p1bvc_pre_inr, p1cgGl01_inr, gwIso_R_R, p1cg_gl_far isCutoff_stdCutoff a₂ _ hf]
    change p1cgCmp (p1byU η) 1 (rotS ntFlip z) = p1cgCmp (p1byU η) 1 (gwIso_R z)
    rw [p1cg_R_eq_flip]

end Map

/-! ## 2. The gluing of forms at the node `B ∼ C` -/

section Dn

variable {a₂ : ℂ}

/-- **The gluing at `B ∼ C`**: `(F_A, r^*(⊕̂_{a₂}(r^* F_B, F_C)))`. -/
def p1bvcDn (a₂ : ℂ) (F : Form E2 chain3.X) : Form E2 twoSpheres :=
  p1byTwo (p1byCmp 0 F) (p1byRot (p1bu1Glu a₂ (p1byPull1 F)))

/-- **The splitting at `B ∼ C`.** -/
def p1bvcUp (a₂ : ℂ) (ν : Form E2 twoSpheres) : Form E2 chain3.X :=
  p1byMk (p1byL ν) (p1byRot (p1byL (p1bu1Cut a₂ (p1byRot (p1byR ν)))))
    (p1byR (p1bu1Cut a₂ (p1byRot (p1byR ν))))

lemma p1bu1Glu_cut (ha₂ : a₂ ∈ t4kΛ) (g : Form E2 sphere3) :
    p1bu1Glu a₂ (p1bu1Cut a₂ g) = g := by
  refine funext fun z : S2 => ?_
  have hQ := congrFun (p1bu1Q_cut ha₂ (p1bu1Cut a₂ g) g fun _ => rfl) z
  change zyB a₂ z • p1bu1Cut a₂ g (Sum.inl z) + (1 - zyB a₂ z) • zyQ a₂ (p1bu1Cut a₂ g) z = _
  rw [hQ, p1bu1Cut_inl]
  change zyB a₂ z • Neck.F3 (zyB a₂ z) • g z +
    (1 - zyB a₂ z) • Neck.F4 (zyB a₂ z) • g z = g z
  rw [smul_smul, smul_smul, ← add_smul, p1bu1_F_glue, one_smul]

/-- **`Dn (Up ν) = ν`.** -/
theorem p1bvc_Dn_Up (ha₂ : a₂ ∈ t4kΛ) (ν : Form E2 twoSpheres) :
    p1bvcDn a₂ (p1bvcUp a₂ ν) = ν := by
  have e1 : p1byPull1 (p1bvcUp a₂ ν) = p1bu1Cut a₂ (p1byRot (p1byR ν)) :=
    p1by_pull1_mk (p1byL ν) (p1bu1Cut a₂ (p1byRot (p1byR ν)))
  rw [p1bvcDn, e1, p1bu1Glu_cut ha₂, p1byRot_rot]
  exact p1by_Two_eta ν

lemma p1bvcUp_add (ν ν' : Form E2 twoSpheres) :
    p1bvcUp a₂ (ν + ν') = p1bvcUp a₂ ν + p1bvcUp a₂ ν' := by
  have e : p1bu1Cut a₂ (p1byRot (p1byR (ν + ν'))) =
      p1bu1Cut a₂ (p1byRot (p1byR ν)) + p1bu1Cut a₂ (p1byRot (p1byR ν')) := by
    funext x
    rcases x with z | w
    · change p1bu1Cut a₂ (p1byRot (p1byR (ν + ν'))) (Sum.inl z) =
        p1bu1Cut a₂ (p1byRot (p1byR ν)) (Sum.inl z) + p1bu1Cut a₂ (p1byRot (p1byR ν')) (Sum.inl z)
      rw [p1bu1Cut_inl, p1bu1Cut_inl, p1bu1Cut_inl, ← smul_add]
      rfl
    · change p1bu1Cut a₂ (p1byRot (p1byR (ν + ν'))) (Sum.inr w) =
        p1bu1Cut a₂ (p1byRot (p1byR ν)) (Sum.inr w) + p1bu1Cut a₂ (p1byRot (p1byR ν')) (Sum.inr w)
      rw [p1bu1Cut_inr, p1bu1Cut_inr, p1bu1Cut_inr]
      exact ContinuousLinearMap.ext fun v => smul_add (Neck.F4 (zyB a₂ (t4kI a₂ w)))
        (p1byRot (p1byR ν) (t4kI a₂ w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a₂) w v))
        (p1byRot (p1byR ν') (t4kI a₂ w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a₂) w v))
  rw [p1bvcUp, e]
  exact p1by_ext3 rfl rfl rfl

end Dn

/-! ## 3. The splitting of type `11` -/

section B11

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))
  {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)
  (hU : ∀ z : S2, IsUnit (p1bu1M (p1bvcEta a₂ η) z))

lemma p1bvc_M (z : S2) : p1bu1M (p1bvcEta a₂ η) z = p1byLg η (NTSph.comp chain3.k 0 z) := by
  change p1NLoc.transport jStd z (η (NTSph.comp chain3.k 0 z)) = _
  rw [p1byLg, p1ci_fold_main]

include hη in
/-- The hypothesis on `p1bvcEta a₂ η` follows from the one on `η`. -/
lemma p1bvc_hU (a₂ : ℂ) (z : S2) : IsUnit (p1bu1M (p1bvcEta a₂ η) z) := by
  rw [p1bvc_M]; exact hη _

/-- `B₂ h` on the first sphere, at the points where the second neck is not reached, is `h`. -/
lemma p1bvc_B2_far (h : Form E2 sphere3) {y : S2} (hy : p1bu1Chi y ≠ 1) :
    (p1byT2 ha₁ ha₂ η).B h (Sum.inl y) = h y :=
  ((p1byT2 ha₁ ha₂ η).B_inl_of_ne hy h).trans (ContinuousLinearMap.id_comp _)

lemma p1bvc_chi_nr {y : S2} (hy : ¬ P1byNr y) : p1bu1Chi y ≠ 1 := fun hc =>
  hy (p1by_nr_ht (by linarith [p1bu1Chi_ht (y := y) (by rw [hc]; exact one_ne_zero)]))

include hU in
/-- The component on `A`. -/
lemma p1bvc_B11_A (h : Form E2 sphere3) (z : S2) :
    (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL ((p1byT2 ha₁ ha₂ η).B h))) (Sum.inl z) =
      (p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).B (zwPull (p1byS2 a₁).symm h) (Sum.inl z) := by
  refine (p1by_B_S_inl ha₁ (p1byT0 hη ha₁) (μ' := h) (fun y hy =>
    p1bvc_B2_far ha₁ ha₂ h (p1bvc_chi_nr hy)) z).trans ?_
  set y := (p1byS2 a₁).symm z with hyd
  have hyz : p1byS2 a₁ y = z := Diffeomorph.apply_symm_apply _ _
  by_cases hy : P1byNr y
  · have hb := p1by_b_S ha₁ hy
    rw [hyz] at hb
    rw [p1by_B_inl_b _ _ hb, p1by_B_inl_b _ _ hb]
  · have hGe : p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)) z = p1bu1G a₁ (p1bvcEta a₂ η) z := by
      have h1 := p1bvc_gl η ha₁ ha₂ y
      rw [p1cg11_eq_10 _ isCutoff_stdCutoff (p1bvc_far ha₂ hy), p1cgGl10_inl] at h1
      rw [hyz] at h1
      exact (congrArg _ hyz.symm).trans h1.symm
    have hM : ∀ z : S2, Ring.inverse (p1bu1M (p1bvcEta a₂ η) z) =
        p1byLi η (NTSph.comp chain3.k 0 z) := fun z => by rw [p1bvc_M]; rfl
    by_cases hc : p1bu1Chi z = 1
    · rw [(p1byT0 hη ha₁).B_inl_of_eq hc, (p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).B_inl_of_eq hc]
      have hz : 1 / 2 ≤ p1nsHt z := by
        linarith [p1bu1Chi_ht (y := z) (by rw [hc]; exact one_ne_zero)]
      have hs := p1by_src_main η hz
      have eK : (p1byT0 hη ha₁).Ki z = (p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).Ki z := by
        change tangentCoordChange 𝓘(ℝ, E2) (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)) z) (pt 2 : S2)
          (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)) z) = _
        rw [hGe]; rfl
      have eΓ : (p1byT0 hη ha₁).Γi z = (p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).Γi z := by
        refine ContinuousLinearMap.ext fun v => ?_
        change p1byLi η (NTSph.comp chain3.k 0 z) (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
          (p1cgCmp (p1byU η) 0 z) (p1cgCmp (p1byU η) 0 z) v) =
          tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z v
        have e1 := congrArg (fun L : E2 →L[ℝ] E2 =>
          L (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z v)) (p1by_Lg_main η hz)
        have e2 : tangentCoordChange 𝓘(ℝ, E2) (p1cgCmp (p1byU η) 0 z) (pt 2 : S2)
            (p1cgCmp (p1byU η) 0 z) (p1byLg η (NTSph.comp chain3.k 0 z)
              (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z v)) = v :=
          e1.trans (s2_tcc_inv' _ _ (p1bu1_source hz) v)
        have e3 := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
          (p1cgCmp (p1byU η) 0 z) (p1cgCmp (p1byU η) 0 z)) e2
        rw [s2_tcc_inv _ _ hs] at e3
        rw [← e3]
        exact congrArg (fun L : E2 →L[ℝ] E2 => L _) (p1byLi_Lg hη _)
      rw [eK, eΓ]
    · rw [(p1byT0 hη ha₁).B_inl_of_ne hc, (p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).B_inl_of_ne hc]
      exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp _) (hM z).symm

/-- `H'` on the second sphere in the coordinate `r w` of the glued sphere. -/
lemma p1bvc_BN_inr (h : Form E2 sphere3) (w : S2) :
    (p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).B (zwPull (p1byS2 a₁).symm h) (Sum.inr w) =
      Neck.F4 (zyB a₁ (t4kI a₁ w)) • ((p1byT2 ha₁ ha₂ η).Ki (gwIso_R w)).comp (p1byRot h w) := by
  rw [p1by_B_S_inr ha₁]
  have hI : p1byS2 a₁ (gwIso_R w) = t4kI a₁ w := by
    rw [← p1by_S_symm_I ha₁, Diffeomorph.apply_symm_apply]
  have e : (p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).Ki (t4kI a₁ w) =
      (p1byT2 ha₁ ha₂ η).Ki (gwIso_R w) := by
    change tangentCoordChange 𝓘(ℝ, E2) (p1bu1G a₁ (p1bvcEta a₂ η) (t4kI a₁ w)) (pt 2 : S2)
      (p1bu1G a₁ (p1bvcEta a₂ η) (t4kI a₁ w)) = _
    rw [← hI, p1bvc_gl η ha₁ ha₂]; rfl
  rw [e]

/-- The component on `B`. -/
lemma p1bvc_B11_B (h : Form E2 sphere3) (w : S2) :
    (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL ((p1byT2 ha₁ ha₂ η).B h))) (Sum.inr w) =
      Neck.F3 (zyB a₂ (gwIso_R w)) •
        (p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).B (zwPull (p1byS2 a₁).symm h) (Sum.inr w) := by
  rw [p1bvc_BN_inr ha₁ ha₂ hU, p1by_B_S_inr ha₁]
  have hI : p1byS2 a₁ (gwIso_R w) = t4kI a₁ w := by
    rw [← p1by_S_symm_I ha₁, Diffeomorph.apply_symm_apply]
  have eK : (p1byT0 hη ha₁).Ki (t4kI a₁ w) = tangentCoordChange 𝓘(ℝ, E2)
      (p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl (gwIso_R w))) (pt 2 : S2)
      (p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl (gwIso_R w))) := by rw [← hI]; rfl
  rw [eK]
  refine ContinuousLinearMap.ext fun v => ?_
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R w v
  set K₁ : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2)
      (p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl (gwIso_R w))) (pt 2 : S2)
      (p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl (gwIso_R w))) with hK₁
  change Neck.F4 (zyB a₁ (t4kI a₁ w)) • K₁ ((p1byT2 ha₁ ha₂ η).B h (Sum.inl (gwIso_R w)) v') =
    Neck.F3 (zyB a₂ (gwIso_R w)) • Neck.F4 (zyB a₁ (t4kI a₁ w)) •
      (p1byT2 ha₁ ha₂ η).Ki (gwIso_R w) (h (gwIso_R w) v')
  by_cases hc : p1bu1Chi (gwIso_R w) = 1
  · have hz : 1 / 2 ≤ p1nsHt (gwIso_R w) := by
      linarith [p1bu1Chi_ht (y := gwIso_R w) (by rw [hc]; exact one_ne_zero)]
    have hs := (p1byFr2 (η := η) ha₁).src (gwIso_R w) hz
    have e1 : (p1byT2 ha₁ ha₂ η).B h (Sum.inl (gwIso_R w)) v' =
        tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
          (p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl (gwIso_R w)))
          (p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl (gwIso_R w)))
          (Neck.F3 (zyB a₂ (gwIso_R w)) • (p1byT2 ha₁ ha₂ η).Ki (gwIso_R w) (h (gwIso_R w) v')) :=
      congrArg (fun L : E2 →L[ℝ] E2 => L v') ((p1byT2 ha₁ ha₂ η).B_inl_of_eq hc h)
    have e2 : K₁ ((p1byT2 ha₁ ha₂ η).B h (Sum.inl (gwIso_R w)) v') =
        Neck.F3 (zyB a₂ (gwIso_R w)) • (p1byT2 ha₁ ha₂ η).Ki (gwIso_R w) (h (gwIso_R w) v') :=
      (congrArg K₁ e1).trans (s2_tcc_inv' _ _ hs _)
    rw [e2, smul_comm]
  · have hb : zyB a₂ (gwIso_R w) = 1 := p1bu1_b_far ha₂ (p1bu1Chi_ht' hc).le
    have hG : p1NGl stdCutoff a₂ (p1cgGl10 (p1byU η) stdCutoff a₁) (gwIso_R w) =
        p1cgGl10 (p1byU η) stdCutoff a₁ (Sum.inl (gwIso_R w)) :=
      p1bu1_gl_far isCutoff_stdCutoff ha₂ _ (p1bu1Chi_ht' hc).le
    have e2 : (p1byT2 ha₁ ha₂ η).Ki (gwIso_R w) = K₁ := by
      change tangentCoordChange 𝓘(ℝ, E2)
        (p1NGl stdCutoff a₂ (p1cgGl10 (p1byU η) stdCutoff a₁) (gwIso_R w)) (pt 2 : S2)
        (p1NGl stdCutoff a₂ (p1cgGl10 (p1byU η) stdCutoff a₁) (gwIso_R w)) = _
      rw [hG]
    rw [p1bvc_B2_far ha₁ ha₂ h hc, e2, hb, P1Bu1Tr.F3_one, one_smul]

/-- The component on `C`. -/
lemma p1bvc_B11_C (h : Form E2 sphere3) (w : S2) :
    (p1byT2 ha₁ ha₂ η).B h (Sum.inr w) = p1bu1Cut a₂ (p1byRot (p1byR
      ((p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).B (zwPull (p1byS2 a₁).symm h)))) (Sum.inr w) := by
  rw [P1Bu1Tr.B_inr, p1bu1Cut_inr, p1bu1Cut_inr]
  refine ContinuousLinearMap.ext fun v => ?_
  set y := t4kI a₂ w with hy
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a₂) w v
  change Neck.F4 (zyB a₂ y) • (p1byT2 ha₁ ha₂ η).Ki y (h y v') = Neck.F4 (zyB a₂ y) •
    (p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).B (zwPull (p1byS2 a₁).symm h) (Sum.inr (gwIso_R y))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y v')
  by_cases hb : zyB a₂ y = 1
  · rw [hb, P1Bu1Tr.F4_one, zero_smul, zero_smul]
  · have hn : P1byNr y := by
      by_contra hn
      refine hb ?_
      rcases p1bvc_far ha₂ hn with h1 | h1
      · rw [h1]; exact t4kG_neg _
      · by_cases h2 : y = -pt 2
        · rw [h2]; exact t4kG_neg _
        · rw [zyB, t4kG_of h2]
          exact nodeSec_b_eq_one isCutoff_stdCutoff
            (norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) h1)) h1
    have hI : t4kI a₁ (gwIso_R y) = p1byS2 a₁ y := by
      have h1 := p1by_S_symm_I ha₁ (gwIso_R y)
      rw [gwIso_R_R] at h1
      exact ((p1byS2 a₁).apply_symm_apply _).symm.trans (congrArg (p1byS2 a₁) h1)
    have hb1 : zyB a₁ (t4kI a₁ (gwIso_R y)) = 0 := by rw [hI]; exact p1by_b_S ha₁ hn
    rw [p1bvc_BN_inr ha₁ ha₂ hU, hb1, show Neck.F4 0 = 1 by simp [Neck.F4], one_smul, gwIso_R_R]
    refine congrArg (fun r : E2 => Neck.F4 (zyB a₂ y) • (p1byT2 ha₁ ha₂ η).Ki y r) ?_
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L v')
      (congrFun (p1byRot_rot h) y)).symm

/-- **The splitting of type `11`** is the splitting at `A ∼ B` along `p1bvcEta a₂ η` followed by
the splitting at `B ∼ C`. -/
theorem p1bvc_B11 (h : Form E2 sphere3) : p1byB11 hη ha₁ ha₂ h =
    p1bvcUp a₂ ((p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).B (zwPull (p1byS2 a₁).symm h)) := by
  refine p1by_ext3 (funext fun z => p1bvc_B11_A hη ha₁ ha₂ hU h z) (funext fun w => ?_)
    (funext fun w => p1bvc_B11_C ha₁ ha₂ hU h w)
  refine (p1bvc_B11_B hη ha₁ ha₂ hU h w).trans ?_
  set ν := (p1bu1TrN ha₁ (p1bvcEta a₂ η) hU).B (zwPull (p1byS2 a₁).symm h)
  refine ContinuousLinearMap.ext fun v => ?_
  change _ = p1bu1Cut a₂ (p1byRot (p1byR ν)) (Sum.inl (gwIso_R w))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R w v)
  rw [p1bu1Cut_inl]
  exact congrArg (fun r : E2 => Neck.F3 (zyB a₂ (gwIso_R w)) • r)
    (congrArg (fun L : E2 →L[ℝ] E2 => L v) (congrFun (p1byRot_rot (p1byR ν)) w)).symm

end B11

/-! ## 4. Anti-linearity -/

section Anti

local notation "AL" => sphere3.antiLinearForms p1bvJ0 (0 : E2)

/-- Anti-linearity along a constant `e₂` is anti-linearity for `J₀`. -/
lemma p1bvc_anti_pt {L : E2 →L[ℝ] E2} {w : S2} :
    L ∈ sphere3.antiLinearForms jStd (pt 2 : S2) w ↔ L ∈ (AL) w := by
  have e : jStd.J (pt 2 : S2) = p1ncJ0 := ContinuousLinearMap.ext fun v => p1ncg_j_pt v
  change (jStd.J (pt 2 : S2)).comp L = -(L.comp (sphere3.j.J w)) ↔
    p1ncJ0.comp L = -(L.comp (sphere3.j.J w))
  rw [e]

lemma p1bvc_anti2 {ν : Form E2 twoSpheres} :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (ν : Form E2 sphTree2.X) ↔
      (∀ z : S2, z ≠ pt 2 → p1byL ν z ∈ sphere3.antiLinearForms jStd z z) ∧
        ∀ w : S2, w ≠ pt 2 → p1byR ν w ∈ (AL) w := by
  constructor
  · intro h
    refine ⟨fun z hz => ?_, fun w hw => p1bvc_anti_pt.1 ?_⟩
    · have h1 := h (Sum.inl z : S2 ⊕ S2) ((p1bv_node_iff _).2 (zx_off_nodes (b := true) hz))
      exact (congrArg (fun q : S2 => p1byL ν z ∈ sphere3.antiLinearForms jStd q z)
        (ntg4_fold_inl z)).mp h1
    · have h1 := h (Sum.inr w : S2 ⊕ S2) ((p1bv_node_iff _).2 (zx_off_nodes (b := false) hw))
      exact (congrArg (fun q : S2 => p1byR ν w ∈ sphere3.antiLinearForms jStd q w)
        (ntg4_fold_inr w)).mp h1
  · rintro ⟨h1, h2⟩ x hx
    change S2 ⊕ S2 at x
    have hx' := (p1bv_node_iff x).1 hx
    rcases x with z | w
    · have h := h1 z (zy_off_nodes hx' z (Or.inl rfl))
      exact (congrArg (fun q : S2 => p1byL ν z ∈ sphere3.antiLinearForms jStd q z)
        (ntg4_fold_inl z)).mpr h
    · have h := p1bvc_anti_pt.2 (h2 w (zy_off_nodes hx' w (Or.inr rfl)))
      exact (congrArg (fun q : S2 => p1byR ν w ∈ sphere3.antiLinearForms jStd q w)
        (ntg4_fold_inr w)).mpr h

lemma p1bvc_anti3 {F : Form E2 chain3.X} : IsAntiOff jStd chain3.X ntCentre3.fold F ↔
    (∀ z : S2, z ≠ pt 2 → p1byCmp 0 F z ∈ sphere3.antiLinearForms jStd z z) ∧
      (∀ w : S2, w ≠ pt 2 → w ≠ -pt 2 → p1byCmp 1 F w ∈ (AL) w) ∧
        ∀ w : S2, w ≠ pt 2 → p1byCmp 2 F w ∈ (AL) w := by
  have key : ∀ (v : Fin (chain3.k + 1)) (x : S2), (v = 1 → x ≠ -pt 2) → x ≠ pt 2 →
      ∀ q ∈ chain3.X.nodes, NTSph.comp chain3.k v x ∉ q := fun v x hv hx q hq hm => by
    have h := p1cs_comp_nodal ⟨q, hq, hm⟩
    rcases h.2 with h2 | h2
    · exact hx h2
    · by_cases h1 : v = 1
      · exact hv h1 h2
      · exact hx (h.1 h1)
  constructor
  · intro h
    refine ⟨fun z hz => ?_, fun w hw hw' => p1bvc_anti_pt.1 ?_, fun w hw => p1bvc_anti_pt.1 ?_⟩
    · have h1 := h _ (key 0 z (fun h => absurd h (by decide)) hz)
      rw [p1ci_fold_main] at h1
      exact h1
    · have h1 := h _ (key 1 w (fun _ => hw') hw)
      rw [p1ci_fold_ghost (by decide)] at h1
      exact h1
    · have h1 := h _ (key 2 w (fun h => absurd h (by decide)) hw)
      rw [p1ci_fold_ghost (by decide)] at h1
      exact h1
  · rintro ⟨h0, h1, h2⟩ x hx
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp x
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by
      change Fin 3 at v
      fin_cases v
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    rcases hv with rfl | rfl | rfl
    · rw [p1ci_fold_main]
      exact h0 z fun e => hx _ p1cs_mem_nodes₁ (by rw [e]; exact Sym2.mem_mk_left _ _)
    · rw [p1ci_fold_ghost (by decide)]
      exact p1bvc_anti_pt.2 (h1 z
        (fun e => hx _ p1cs_mem_nodes₁ (by rw [e]; exact Sym2.mem_mk_right _ _))
        fun e => hx _ p1cs_mem_nodes₂ (by rw [e]; exact Sym2.mem_mk_left _ _))
    · rw [p1ci_fold_ghost (by decide)]
      exact p1bvc_anti_pt.2 (h2 z fun e =>
        hx _ p1cs_mem_nodes₂ (by rw [e]; exact Sym2.mem_mk_right _ _))

lemma p1bvc_rot_anti {ξ : Form E2 sphere3} {w : S2} (h : ξ (gwIso_R w) ∈ (AL) (gwIso_R w)) :
    p1byRot ξ w ∈ (AL) w := zy_anti_pull p1bvJ0 (0 : E2) gwIso_R gwIso_R_holo h

lemma p1bvc_R_ne {w : S2} (h : w ≠ pt 2) : gwIso_R w ≠ -pt 2 := fun e => h (by
  have h1 := congrArg gwIso_R e
  rw [gwIso_R_R, p1cg_R_eq_flip, ntFlip_rotS_neg_pt2] at h1
  exact h1)

lemma p1bvc_R_ne' {w : S2} (h : w ≠ -pt 2) : gwIso_R w ≠ pt 2 := fun e => h (by
  have h1 := congrArg gwIso_R e
  rw [gwIso_R_R, gwIso_R_pt2] at h1
  exact h1)

variable {a₂ : ℂ} (ha₂ : a₂ ∈ t4kΛ)

include ha₂ in
lemma p1bvc_I_ne {w : S2} (h : w ≠ pt 2) : t4kI a₂ w ≠ -pt 2 := fun e => h (by
  have h1 := congrArg (t4kI a₂) e
  rwa [t4kI_invol ha₂, t4kI_neg ha₂] at h1)

include ha₂ in
lemma p1bvc_I_ne' {w : S2} (h : w ≠ -pt 2) : t4kI a₂ w ≠ pt 2 := fun e => h (by
  have h1 := congrArg (t4kI a₂) e
  rwa [t4kI_invol ha₂, t4kI_pt2 ha₂] at h1)

include ha₂ in
/-- **`Dn` preserves anti-linearity.** -/
theorem p1bvcDn_anti {F : Form E2 chain3.X} (h : IsAntiOff jStd chain3.X ntCentre3.fold F) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bvcDn a₂ F : Form E2 sphTree2.X) := by
  obtain ⟨h0, h1, h2⟩ := p1bvc_anti3.1 h
  refine p1bvc_anti2.2 ⟨h0, fun w hw => p1bvc_rot_anti ?_⟩
  set y := gwIso_R w with hy
  have hy' : y ≠ -pt 2 := p1bvc_R_ne hw
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
  · change zyB a₂ y • p1byRot (p1byCmp 1 F) y ∈ _
    by_cases hw' : w = -pt 2
    · have e : y = pt 2 := by rw [hy, hw', p1cg_R_eq_flip]; exact ntFlip_rotS_neg_pt2
      rw [e, zyB, t4kG_pt2, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (p1bvc_rot_anti ?_)
      rw [hy, gwIso_R_R]
      exact h1 w hw hw'
  · refine zy_anti_pull p1bvJ0 (0 : E2) (t4kI a₂) (fun x => zr_t4kN_holo _ _ _ _ a₂ x) ?_
    exact h2 _ (p1bvc_I_ne' ha₂ hy')

include ha₂ in
/-- **`Up` preserves anti-linearity.** -/
theorem p1bvcUp_anti {ν : Form E2 twoSpheres}
    (h : IsAntiOff jStd sphTree2.X ntCentre2.fold (ν : Form E2 sphTree2.X)) :
    IsAntiOff jStd chain3.X ntCentre3.fold (p1bvcUp a₂ ν) := by
  obtain ⟨h0, h1⟩ := p1bvc_anti2.1 h
  refine p1bvc_anti3.2 ⟨h0, fun w hw _ => p1bvc_rot_anti ?_, fun w hw => ?_⟩
  · change p1bu1Cut a₂ (p1byRot (p1byR ν)) (Sum.inl (gwIso_R w)) ∈ _
    rw [p1bu1Cut_inl]
    refine Submodule.smul_mem _ _ (p1bvc_rot_anti ?_)
    rw [gwIso_R_R]
    exact h1 w hw
  · change p1bu1Cut a₂ (p1byRot (p1byR ν)) (Sum.inr w) ∈ _
    rw [p1bu1Cut_inr]
    refine zy_anti_pull p1bvJ0 (0 : E2) (t4kI a₂) (fun x => zr_t4kN_holo _ _ _ _ a₂ x) ?_
    exact Submodule.smul_mem _ _ (p1bvc_rot_anti (h1 _ (p1bvc_R_ne' (p1bvc_I_ne ha₂ hw))))

end Anti

end GWMemoir
