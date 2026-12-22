import GWMemoir.P1BunZ8
import GWMemoir.P1Ori14

/-!
# The complex structure on the fibres of the nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the fibre
of `W` over a stable map consists of the complex anti-linear `ξ : (T_zS, j) → (T_{u(z)}Q, J)`),
§2.4 (the hat gluing and the projection `π̂_a` of Theorem 2.50, pp. 49–52) and Theorem 1.11 =
Theorem 4.6 (p. 101: the orientation is induced by complex structures), for `Q = ℙ¹ = S²`,
`J = jStd`, at every point of the nodal charts, those with a node included.

For an anti-linear `ξ`, `ξ ∘ j = −J ∘ ξ`.  `jStd` is constant in every chart of `S²`
(`GWMemoir.p1ord_qJMat_eq`), so `ξ ↦ −J ∘ ξ` is read in the blocks of a section atlas by constant
matrices in the coordinates `k` of the values, on the disc blocks and on the neck blocks alike.
On the neck blocks, which hold `ξ(∂_s)` alone, no other formula in the blocks is available.

## Main results

* `p1bz9Form`: `ξ ↦ −J ∘ ξ`; `p1bz9Form_eq`: it is `ξ ∘ j` where `ξ` is anti-linear;
* `p1bz9JB A`: the sc-operator on the blocks; **`p1bz9_isFormRep`**: it represents `−J ∘ ξ`;
* `p1bz9JF`: the sc-operator on the fibre `fibreSc`, with **`p1bz9JF_sq`**: `J² = −1`;
* on a tree chart `C`: `p1bz9_Q₂`, `p1bz9_up`, `p1bz9_theta`: `J` commutes with `Q₂ⱼ`, `Uⱼ`,
  `Θ⁽ʲ⁾_b`; **`p1bz9_rho`**: `J` commutes with `ρ_a` for every `a`;
* `p1bz9JL`: the complex structure on the fibres `L(a) = {ξ | ρ_a ξ = ξ}`; **`p1bz9J`**: on the
  fibres of all charts of the covering family; **`p1bz9J_sq`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `ξ ↦ −J ∘ ξ` and its blocks -/

section Blocks

/-- `J` at a point `y` read in the chart at `z` is the matrix `M_z`. -/
lemma p1bz9_tcc {z y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) y z y (jStd.J y w) =
      p1ordM z (tangentCoordChange 𝓘(ℝ, E2) y z y w) := by
  rw [← p1ord_qJMat_eq hy]
  simp only [qJMat, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := y) (x := z) (y := y) (z := y)
    ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _)]

lemma p1bz9_sumCLM {ι E F : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ι → ℝ) (L : ι → E →L[ℝ] F) (v : E) :
    (-∑ l, a l • L l) v = -∑ l, a l • L l v := by
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply]

/-- The entries of `M_z` in the fixed basis. -/
def p1bz9c (z : S2) (k l : Fin (Module.finrank ℝ E2)) : ℝ :=
  crd k (p1ordM z (Module.finBasis ℝ E2 l))

lemma p1bz9_sum (z : S2) (k : Fin (Module.finrank ℝ E2)) (w : E2) :
    ∑ l, p1bz9c z k l * crd l w = crd k (p1ordM z w) := sum_crd_basis (p1ordM z) k w

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

variable (u) in
/-- **`ξ ↦ −J ∘ ξ`**. -/
def p1bz9Form (ξ : Form E2 X) : Form E2 X := fun y => -((jStd.J (u y)).comp (ξ y))

/-- `−J ∘ ξ = ξ ∘ j` where `ξ` is anti-linear. -/
lemma p1bz9Form_eq {ξ : Form E2 X} {y : X.S} (h : ξ y ∈ X.antiLinearForms jStd (u y) y) :
    p1bz9Form u ξ y = (ξ y).comp (X.j.J y) := by
  have h' : (jStd.J (u y)).comp (ξ y) = -((ξ y).comp (X.j.J y)) := h
  rw [p1bz9Form, h', neg_neg]

lemma p1bz9Form_anti {ξ : Form E2 X} (h : IsAntiOff jStd X u ξ) :
    IsAntiOff jStd X u (p1bz9Form u ξ) := by
  intro x hx
  have h' := h x hx
  rw [NodalSurface.mem_antiLinearForms] at h' ⊢
  intro v
  simp only [p1bz9Form, neg_apply, ContinuousLinearMap.comp_apply, map_neg]
  rw [neg_neg, jStd.J_J, neg_neg, h' (X.j.J x v), X.j.J_J, map_neg, neg_neg]

lemma p1bz9Form_sq (ξ : Form E2 X) : p1bz9Form u (p1bz9Form u ξ) = (-1 : ℝ) • ξ := by
  funext y
  ext1 v
  simp only [p1bz9Form, neg_apply, ContinuousLinearMap.comp_apply, map_neg, neg_neg, jStd.J_J,
    Pi.smul_apply, smul_apply, neg_smul, one_smul]

variable (A : SectionAtlas (E := E2) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `ξ ↦ −J ∘ ξ` on the blocks of level `n`. -/
def p1bz9Blk (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2) =>
      -∑ l, p1bz9c (u (A.center o.1)) o.2.2 l •
        (ContinuousLinearMap.proj ((o.1, o.2.1, l) :
          Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2))).comp
            (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.pi fun o : Fin A.nn × Fin (Module.finrank ℝ E2) =>
      -∑ l, p1bz9c (u (A.node o.1)) o.2 l •
        (ContinuousLinearMap.proj ((o.1, l) : Fin A.nn × Fin (Module.finrank ℝ E2))).comp
          (ContinuousLinearMap.snd ℝ _ _))

variable {A δ h0 hmono} in
lemma p1bz9Blk_disc (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) (i d k) :
    (p1bz9Blk A δ h0 hmono n v).1 (i, d, k) =
      -∑ l, p1bz9c (u (A.center i)) k l • v.1 (i, d, l) := by
  exact p1bz9_sumCLM _ _ v

variable {A δ h0 hmono} in
lemma p1bz9Blk_neck (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) (j k) :
    (p1bz9Blk A δ h0 hmono n v).2 (j, k) = -∑ l, p1bz9c (u (A.node j)) k l • v.2 (j, l) := by
  exact p1bz9_sumCLM _ _ v

/-- **`ξ ↦ −J ∘ ξ` on the blocks**: `(J v)_{i,d,k} = −Σ_l (M_{u(z_i)})_{kl} v_{i,d,l}` on the disc
blocks and `(J v)_{j,k} = −Σ_l (M_{u(x_j)})_{kl} v_{j,l}` on the neck blocks. -/
def p1bz9JB : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) where
  lvl n := p1bz9Blk A δ h0 hmono n
  incl_comm n x := by
    refine Prod.ext (funext fun ⟨i, d, k⟩ => ?_) (funext fun ⟨j, k⟩ => ?_)
    · refine Eq.trans ?_ (p1bz9Blk_disc n _ i d k).symm
      change (Neck.scCylOff 2 δ h0 hmono).incl n ((p1bz9Blk A δ h0 hmono (n + 1) x).1 (i, d, k)) = _
      rw [p1bz9Blk_disc, map_neg, map_sum]
      simp only [map_smul]
      rfl
    · refine Eq.trans ?_ (p1bz9Blk_neck n _ j k).symm
      change (Neck.scCylOff 2 δ h0 hmono).incl n ((p1bz9Blk A δ h0 hmono (n + 1) x).2 (j, k)) = _
      rw [p1bz9Blk_neck, map_neg, map_sum]
      simp only [map_smul]
      rfl

variable {A δ h0 hmono}

lemma p1bz9JB_disc (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) (i d k) :
    (p1bz9JB A δ h0 hmono n v).1 (i, d, k) =
      -∑ l, p1bz9c (u (A.center i)) k l • v.1 (i, d, l) := p1bz9Blk_disc n v i d k

lemma p1bz9JB_neck (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) (j k) :
    (p1bz9JB A δ h0 hmono n v).2 (j, k) = -∑ l, p1bz9c (u (A.node j)) k l • v.2 (j, l) :=
  p1bz9Blk_neck n v j k

/-- The values of `−Σ c_l f_l`. -/
lemma p1bz9_val {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {ι : Type} [Fintype ι] (c : ι → ℝ)
    (f : ι → H k hd) (r : ι → ℝ × ℝ → ℝ) (h : ∀ l, (H.val (f l) : ℝ × ℝ → ℝ) =ᵐ[cyl] r l) :
    (H.val (-∑ l, c l • f l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => -∑ l, c l * r l p := by
  classical
  have hs : ∀ s : Finset ι, (H.val (∑ l ∈ s, c l • f l) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => ∑ l ∈ s, c l * r l p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [val_zero_ae (k := k) (hd := hd)] with p hp
      rw [Finset.sum_empty, hp, Finset.sum_empty]
      rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [val_add_ae (c a • f a) (∑ l ∈ s, c l • f l), val_smul_ae (c a) (f a), ih,
        h a] with p h1 h2 h3 h4
      rw [h1, h2, h3, Finset.sum_insert ha, smul_eq_mul, h4]
  have e : -∑ l, c l • f l = (-1 : ℝ) • ∑ l, c l • f l := (neg_one_smul ℝ _).symm
  rw [e]
  filter_upwards [val_smul_ae (-1 : ℝ) (∑ l, c l • f l), hs Finset.univ] with p h1 h2
  rw [h1, h2, smul_eq_mul, neg_one_mul]

/-- **`p1bz9JB` represents `−J ∘ ξ`.** -/
theorem p1bz9_isFormRep {ξ : Form E2 X} {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (p1bz9Form u ξ) (p1bz9JB A δ h0 hmono 0 v) := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · rw [show fDiscBlock (p1bz9JB A δ h0 hmono 0 v) i d k = _ from p1bz9JB_disc 0 v i d k]
    refine (p1bz9_val _ (fun l => fDiscBlock v i d l) _ fun l => hv.1 i d l).trans
      (EventuallyEq.of_eq (funext fun p => ?_))
    simp only [formDiscRep]
    by_cases hc : discCut p = 0
    · simp [hc]
    have hy := (A.disc_chart i p (discD_of_discCut_ne hc)).2
    have e : ∀ w, formAt u (A.center i) (p1bz9Form u ξ) (X.discPt (A.center i) (A.ε i) p) w =
        -p1ordM (u (A.center i))
          (formAt u (A.center i) ξ (X.discPt (A.center i) (A.ε i) p) w) := by
      intro w
      simp only [formAt, p1bz9Form, ContinuousLinearMap.comp_apply, neg_apply, map_neg]
      rw [p1bz9_tcc hy]
    rw [e, map_neg, ← p1bz9_sum, mul_neg, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun l _ => by ring)
  · rw [show fNeckBlock (p1bz9JB A δ h0 hmono 0 v) j k = _ from p1bz9JB_neck 0 v j k]
    refine (p1bz9_val _ (fun l => fNeckBlock v j l) _ fun l => hv.2 j l).trans
      (EventuallyEq.of_eq (funext fun p => ?_))
    simp only [formNeckRep]
    by_cases hp : p.1 - A.s0 j ≤ 0
    · simp [Real.smoothTransition.zero_of_nonpos hp]
    have hy := (A.neck_chart j p (by linarith [not_le.1 hp])).2
    have e : X.formInPolar u (p1bz9Form u ξ) (A.hol j) (A.node j) p =
        -p1ordM (u (A.node j)) (X.formInPolar u ξ (A.hol j) (A.node j) p) := by
      exact (map_neg (tangentCoordChange 𝓘(ℝ, E2) _ _ _) _).trans
        (congrArg Neg.neg (p1bz9_tcc hy _))
    rw [e, map_neg, ← p1bz9_sum, mul_neg, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun l _ => by ring)

/-- Every vector of the fibre represents an anti-linear form. -/
lemma p1bz9_ex_form {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    ∃ ξ : Form E2 X, IsAntiOff jStd X u ξ ∧ IsFormRep ξ v := by
  rwa [fibreSpace_eq_formsSub] at hv

theorem p1bz9_mem {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    p1bz9JB A δ h0 hmono 0 v ∈ fibreSpace jStd A δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at hv ⊢
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, p1bz9Form_anti ha, p1bz9_isFormRep hr⟩

variable (hd : FormsDense jStd A δ h0 hmono)

/-- **The complex structure `ξ ↦ ξ ∘ j` on the fibre**, an sc-operator. -/
def p1bz9JF : ScOperator (fibreSc jStd A δ h0 hmono hd) (fibreSc jStd A δ h0 hmono hd) :=
  (p1bz9JB A δ h0 hmono).restrict hd hd fun _ hw => p1bz9_mem hw

lemma p1bz9JF_coe (n : ℕ) (w : (fibreSc jStd A δ h0 hmono hd) n) :
    (p1bz9JF hd n w).1 = p1bz9JB A δ h0 hmono n w.1 := rfl

/-- **`J² = −1`** on the fibre. -/
theorem p1bz9JF_sq (w : (fibreSc jStd A δ h0 hmono hd) 0) :
    p1bz9JF hd 0 (p1bz9JF hd 0 w) = -w := by
  apply Subtype.ext
  rw [p1bz9JF_coe, p1bz9JF_coe]
  obtain ⟨ξ, -, hr⟩ := p1bz9_ex_form w.2
  have h2 := p1bz9_isFormRep (p1bz9_isFormRep hr)
  rw [p1bz9Form_sq] at h2
  rw [h2.unique (hr.smul (-1)), neg_one_smul]
  rfl

end Blocks

/-! ## 2. `J` commutes with `ρ_a` -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "FC" => fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)

/-- `J` on `F_c`. -/
abbrev p1bz9JC : ScOperator (ntFib C) (ntFib C) := p1bz9JF (nt_formsDense C)

/-- `J` on the forms along the constant map `e₂`. -/
abbrev p1bz9J2 : ScOperator (FC) (FC) := p1bz9JF (ntRegFD C)

/-- `χ Γ⁻¹ (−J ∘ ξ) = −J ∘ (χ Γ⁻¹ ξ)`. -/
lemma p1bz9_down {χ : T.X.S → ℝ}
    (hsupp : ∀ x ∈ tsupport χ, c.fold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)
    (ξ : Form E2 T.X) : ntDownF c χ (p1bz9Form c.fold ξ) =
      p1bz9Form (fun _ => (pt 2 : S2)) (ntDownF c χ ξ) := by
  funext y
  by_cases hχy : χ y = 0
  · simp [ntDownF, p1bz9Form, hχy]
  have h2 := hsupp y (subset_tsupport _ hχy)
  ext1 v
  simp only [ntDownF, p1bz9Form, smul_apply, neg_apply, ContinuousLinearMap.comp_apply, map_neg,
    map_smul, smul_neg]
  have h := p1nc_tcc_j h2 (ξ y v)
  rw [← p1ncg_j_pt] at h
  exact congrArg (fun w => -(χ y • w)) h

/-- `χ Γ (−J ∘ ξ) = −J ∘ (χ Γ ξ)`. -/
lemma p1bz9_upF {χ : T.X.S → ℝ}
    (hsupp : ∀ x ∈ tsupport χ, c.fold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)
    (ξ : Form E2 T.X) : ntUpF c χ (p1bz9Form (fun _ => (pt 2 : S2)) ξ) =
      p1bz9Form c.fold (ntUpF c χ ξ) := by
  funext y
  by_cases hχy : χ y = 0
  · simp [ntUpF, p1bz9Form, hχy]
  have h2 := hsupp y (subset_tsupport _ hχy)
  ext1 v
  simp only [ntUpF, p1bz9Form, smul_apply, neg_apply, ContinuousLinearMap.comp_apply, map_neg,
    map_smul, smul_neg]
  exact congrArg (fun w => -(χ y • w)) (ntGam_j h2 (ξ y v)).symm

/-- **`Q₂ⱼ J = J Q₂ⱼ`.** -/
theorem p1bz9_Q₂ (j : Fin T.k) (w : (ntFib C) 0) :
    ntRegQ₂ C j 0 (p1bz9JC C 0 w) = p1bz9J2 C 0 (ntRegQ₂ C j 0 w) := by
  apply Subtype.ext
  rw [ntRegQ₂_coe, p1bz9JF_coe, p1bz9JF_coe, ntRegQ₂_coe]
  obtain ⟨ξ, -, hr⟩ := p1bz9_ex_form w.2
  have h1 := ntDownF_isFormRep C (ntNChi4_for C j) (p1bz9_isFormRep hr)
  have h2 := p1bz9_isFormRep (ntDownF_isFormRep C (ntNChi4_for C j) hr)
  rw [p1bz9_down (ntNChi4_for C j).supp] at h1
  rw [ntQ₂B, ntDnFB_zero]
  exact h1.unique h2

/-- **`Uⱼ J = J Uⱼ`.** -/
theorem p1bz9_up (j : Fin T.k) (w : (FC) 0) :
    ntFiUp C j (ntRegFD C) 0 (p1bz9J2 C 0 w) = p1bz9JC C 0 (ntFiUp C j (ntRegFD C) 0 w) := by
  apply Subtype.ext
  rw [ntFiUp_coe, p1bz9JF_coe, p1bz9JF_coe, ntFiUp_coe]
  obtain ⟨ξ, -, hr⟩ := p1bz9_ex_form w.2
  have h1 := ntUpF_isFormRep C (ntNChi3_for C j) (p1bz9_isFormRep hr)
  have h2 := p1bz9_isFormRep (ntUpF_isFormRep C (ntNChi3_for C j) hr)
  rw [p1bz9_upF (ntNChi3_for C j).supp] at h1
  rw [ntUB, ntUpFB_zero]
  exact h1.unique h2

/-- The neck operator `1 − π̂` is the same in every coordinate `k`, so it commutes with constant
matrices in `k`. -/
lemma p1bz9_thL (R ϑ : ℝ) (jx jy : Fin C.A.nn) (v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) :
    ntThL C.δ C.h0 C.hmono Neck.isCutoff_stdCutoff R ϑ jx jy 0
        (p1bz9JB C.A C.δ C.h0 C.hmono 0 v) =
      p1bz9JB C.A C.δ C.h0 C.hmono 0
        (ntThL C.δ C.h0 C.hmono Neck.isCutoff_stdCutoff R ϑ jx jy 0 v) := by
  refine Prod.ext (funext fun ⟨i, d, k⟩ => ?_) (funext fun ⟨j, k⟩ => ?_)
  · rw [p1bz9JB_disc, ntThL_fst, ntThL_fst]
    exact (neg_eq_zero.2 (Finset.sum_eq_zero fun l _ => smul_zero _)).symm
  · rw [p1bz9JB_neck]
    have hx : ∀ (j' : Fin C.A.nn) (k : Fin (Module.finrank ℝ E2)),
        ntFibNeck C.δ C.h0 C.hmono 0 (j', k) (p1bz9JB C.A C.δ C.h0 C.hmono 0 v) =
          -∑ l, p1bz9c (pt 2) k l • ntFibNeck C.δ C.h0 C.hmono 0 (j', l) v := fun j' k =>
      p1bz9JB_neck 0 v j' k
    have hP : ∀ k, ntGP C.δ C.h0 C.hmono jx 0 k (p1bz9JB C.A C.δ C.h0 C.hmono 0 v) =
        -∑ l, p1bz9c (pt 2) k l • ntGP C.δ C.h0 C.hmono jx 0 l v := by
      intro k
      simp only [ntGP, ContinuousLinearMap.comp_apply, hx, map_neg, map_sum, map_smul]
    have hN : ∀ k, ntGN C.δ C.h0 C.hmono R ϑ jy 0 k (p1bz9JB C.A C.δ C.h0 C.hmono 0 v) =
        -∑ l, p1bz9c (pt 2) k l • ntGN C.δ C.h0 C.hmono R ϑ jy 0 l v := by
      intro k
      simp only [ntGN, ContinuousLinearMap.comp_apply, neg_apply, hx, map_neg, map_sum, map_smul,
        smul_neg, Finset.sum_neg_distrib]
    change ntThBlk C.δ C.h0 C.hmono Neck.isCutoff_stdCutoff R ϑ jx jy 0 (j, k) _ =
      -∑ l, p1bz9c (pt 2) k l •
        ntThBlk C.δ C.h0 C.hmono Neck.isCutoff_stdCutoff R ϑ jx jy 0 (j, l) v
    by_cases h1 : j = jx
    · simp only [ntThBlk, if_pos h1, ntTP, ContinuousLinearMap.comp_apply, add_apply, hP, hN,
        map_neg, map_sum, map_smul, map_add, smul_add, Finset.sum_add_distrib, neg_add]
    by_cases h2 : j = jy
    · simp only [ntThBlk, if_neg h1, if_pos h2, ntTN, ContinuousLinearMap.comp_apply, add_apply,
        neg_apply, hP, hN, map_neg, map_sum, map_smul, map_add, smul_add, smul_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_add, neg_neg]
    · simp only [ntThBlk, if_neg h1, if_neg h2, zero_apply, smul_zero, Finset.sum_const_zero,
        neg_zero]

/-- **`Θ⁽ʲ⁾_b J = J Θ⁽ʲ⁾_b`.** -/
theorem p1bz9_theta (j : Fin T.k) (b : ℂ) (w : (FC) 0) :
    ntIdxTh C j b (p1bz9J2 C 0 w) = p1bz9J2 C 0 (ntIdxTh C j b w) := by
  by_cases h : ntSmSmall (T.ntSmNodeAt jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ j) b
  · apply Subtype.ext
    rw [ntIdxTh_val C j h, p1bz9JF_coe, p1bz9JF_coe, ntIdxTh_val C j h]
    exact p1bz9_thL C _ _ _ _ _
  · unfold ntIdxTh
    rw [dif_neg h, zero_apply, zero_apply, map_zero]

/-- **`J` commutes with the projection `ρ_a` onto the forms along the glued map**, for every
`a`. -/
theorem p1bz9_rho (a : Fin T.k → ℂ) (w : (ntFib C) 0) :
    p1b3Rho C a 0 (p1bz9JC C 0 w) = p1bz9JC C 0 (p1b3Rho C a 0 w) := by
  rw [p1b3Rho_apply, p1b3Rho_apply, map_sub, p1b3Tau_apply, p1b3Tau_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [p1bz9_Q₂, p1bz9_theta]
  exact p1bz9_up C j _

end Tree

/-! ## 3. The fibres `L(a)` -/

section Fib

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (Φ : P1FibFam V) (J : Φ.X 0 →L[ℝ] Φ.X 0)
  (hJ : ∀ a w, Φ.P a 0 (J w) = J (Φ.P a 0 w)) (hJ2 : ∀ w, J (J w) = -w)

/-- **`J` on the fibre `L(a) = {ξ | P_a ξ = ξ}`** of a family of projections commuting with `J`. -/
def p1bz9JL (a : V) : p1fLU Φ a →L[ℝ] p1fLU Φ a :=
  (((ContinuousLinearEquiv.ulift.symm : Φ.X 0 ≃L[ℝ] ULift.{1} (Φ.X 0)).toContinuousLinearMap.comp
    (J.comp (ContinuousLinearEquiv.ulift : ULift.{1} (Φ.X 0) ≃L[ℝ] Φ.X 0).toContinuousLinearMap)).comp
      (p1fLU Φ a).subtypeL).codRestrict _ fun v => (p1f_mem_LU Φ).2 (by
        change Φ.P a 0 (J v.1.down) = J v.1.down
        rw [hJ, (p1f_mem_LU Φ).1 v.2])

lemma p1bz9JL_down (a : V) (v : p1fLU Φ a) : (p1bz9JL Φ J hJ a v).1.down = J v.1.down := rfl

include hJ2 in
theorem p1bz9JL_sq (a : V) (v : p1fLU Φ a) : p1bz9JL Φ J hJ a (p1bz9JL Φ J hJ a v) = -v :=
  Subtype.ext (ULift.ext _ _ (hJ2 v.1.down))

end Fib

/-! ## 4. The complex structures on the fibres of all charts -/

section Family

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} {In : P1G2TransIn D} {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  (hzN : P1GBNZeros NF In h322) (hzT : P1GBTZeros TF In h322) (hzC : P1GBCZeros CF In h322)

local notation "NB" => p1bcNodal TF CF In h322 NF hzN hzT hzC

/-- **The complex structures `J_i(x)` on the fibres of all charts**, at every point `x`. -/
def p1bz9J : ∀ i (x : (p1gbΨ D In h322 i).O),
    (p1gbAllB (NB) i).rep.L x →L[ℝ] (p1gbAllB (NB) i).rep.L x
  | .sm, x => p1ordJL D In h322 x
  | .N _ _, x => p1bz9JL (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)) (p1bz9JC NF.C 0)
      (fun _ w => p1bz9_rho NF.C _ w) x.down.1.1
  | .T _, x => p1bz9JL (p1bcTFam D.CT) (p1bz9JC D.CT 0) (fun _ w => p1bz9_rho D.CT _ w) x.down.1.1
  | .C _ _, x => p1bz9JL (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)) (p1bz9JC D.CC 0)
      (fun _ w => p1bz9_rho D.CC _ w) x.down.1.1

/-- **`J_i(x)² = −1`** on every fibre, those over the maps with a node included. -/
theorem p1bz9J_sq : ∀ i x v, p1bz9J hzN hzT hzC i x (p1bz9J hzN hzT hzC i x v) = -v
  | .sm, x, v => p1ordJL_sq D In h322 x v
  | .N _ _, _, v => p1bz9JL_sq _ _ (fun _ w => p1bz9_rho NF.C _ w)
      (p1bz9JF_sq (nt_formsDense NF.C)) _ v
  | .T _, _, v => p1bz9JL_sq _ _ (fun _ w => p1bz9_rho D.CT _ w)
      (p1bz9JF_sq (nt_formsDense D.CT)) _ v
  | .C _ _, _, v => p1bz9JL_sq _ _ (fun _ w => p1bz9_rho D.CC _ w)
      (p1bz9JF_sq (nt_formsDense D.CC)) _ v

end Family

end GWMemoir
