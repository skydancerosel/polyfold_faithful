import GWMemoir.NcNodeFrMul

/-!
# Multiplication by a smooth matrix function on the weighted neck blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.4 (Propositions
4.7, 4.8, pp. 102–104), on two spheres joined at a node (`twoSpheres`) with the standard neck
charts (`IsStdNeck`): multiplication by a smooth matrix function `c : S → End E` which vanishes
at the nodal points, but not necessarily near them.  Such coefficients appear in the
linearization of the filled section at a map which is nonconstant near the node.

In the polar coordinates `σ(s, t)` of a neck, `c ∘ σ = O(e^{-2πs})` together with all its
derivatives, so `c ∘ σ`, cut off for `s → -∞`, lies in `H^{3+n,δ_n}` whenever `δ_n < 2π`
(`ncNeckCylH`, from the neck class of `GWMemoir.CokernelNodesNeck`).

* **`ncNeckMulL n c`**: multiplication by `c` on the section blocks of level `n`: on the discs
  as in `ncFrMulL`, and on the neck block `(j, k)` with constant `0` and remainder
  `∑_l (c_{kl} ∘ σ) w_l + c_l · β (c_{kl} ∘ σ)`.  It represents `η ↦ cη` (`ncNeck_isRep_mul`)
  and agrees with level `0` along the inclusions (`toBase_ncNeckMulL`).
* **`ncNeckMulFL n c`**: multiplication by `c` on the fibre blocks of level `n`; it represents
  `ξ ↦ c ξ` (`ncNeck_isFormRep_mul`) and agrees with level `0` (`toBase_ncNeckMulFL`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Scalar functions of the neck coordinate -/

section Scalar

/-- The inverse `σ₋₁⁻¹ : ℂ → S²` of the chart at `e₂`. -/
def ncNeckTau : ℂ → S2 := (holChart (-1) (by norm_num)).symm

lemma contMDiff_ncNeckTau : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ ncNeckTau :=
  contMDiff_holChart_symm (-1) (by norm_num)

lemma ncNeckTau_zero : ncNeckTau 0 = pt 2 := holChart_neg_symm_zero

/-- `β(-log|w|/(2π) - s₁) · f(σ₋₁⁻¹ w)`, for `f : S² → ℝ`. -/
def ncNeckFn (f : S2 → ℝ) (s₁ : ℝ) (w : ℂ) : ℝ := cutW s₁ w * f (ncNeckTau w)

/-- For `f` smooth with `f(e₂) = 0`, `ncNeckFn f s₁` is in the neck class of radius
`e^{-2πs₁}`. -/
theorem neckCls_ncNeckFn {f : S2 → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ f) (hf0 : f (pt 2) = 0)
    (s₁ : ℝ) : NeckCls (Real.exp (-2 * Real.pi * s₁)) (ncNeckFn f s₁) := by
  have hgh : ContDiff ℝ ∞ fun w => f (ncNeckTau w) :=
    contMDiff_iff_contDiff.1 (hf.comp contMDiff_ncNeckTau)
  have h0 : f (ncNeckTau 0) = 0 := by rw [ncNeckTau_zero, hf0]
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, ?_, fun w hw => ?_⟩
  · by_cases hw : w = 0
    · subst hw
      refine hgh.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * (s₁ + 1)))]
        with w hw'
      by_cases hw0 : w = 0
      · subst hw0; rw [ncNeckFn, h0, mul_zero]
      · rw [ncNeckFn, cutW_eq_one hw0 (mem_ball_zero_iff.1 hw'), one_mul]
    · exact (contDiffAt_cutW s₁ hw).mul hgh.contDiffAt
  · rw [ncNeckFn, h0, mul_zero]
  · rw [ncNeckFn, cutW_eq_zero hw, zero_mul]

/-- The function `β(s) · f(σ₋₁⁻¹(e^{-2π((s + s₁) + it)}))` on the cylinder. -/
def ncNeckCyl (f : S2 → ℝ) (s₁ : ℝ) (p : ℝ × ℝ) : ℝ := ncNeckFn f s₁ (ePol s₁ p)

lemma ncNeckCyl_eq (f : S2 → ℝ) (s₁ : ℝ) (p : ℝ × ℝ) :
    ncNeckCyl f s₁ p = Real.smoothTransition p.1 * f (ncNeckTau (expPolar (p.1 + s₁, p.2))) := by
  rw [ncNeckCyl, ncNeckFn, cutW_ePol]; rfl

variable {f : S2 → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ f) (hf0 : f (pt 2) = 0)

include hf hf0 in
lemma memLp_ncNeckCyl (s₁ : ℝ) : MemLp (ncNeckCyl f s₁) 2 cyl :=
  memLp_comp_ePol (neckCls_ncNeckFn hf hf0 s₁)

include hf hf0 in
lemma memH_ncNeckCyl (s₁ : ℝ) (k : ℕ) {d : ℝ} (hδ : d < 2 * Real.pi) :
    MemH k d (ncNeckCyl f s₁) :=
  memH_comp_ePol (neckCls_ncNeckFn hf hf0 s₁) k hδ

/-- `ncNeckCyl f s₁ ∈ H^{k,d}` for `0 ≤ d < 2π`. -/
def ncNeckCylH (s₁ : ℝ) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hδ : d < 2 * Real.pi) : H k hd :=
  (⟨(memLp_ncNeckCyl hf hf0 s₁).toLp _,
    mem_Hsub_toLp hd (memLp_ncNeckCyl hf hf0 s₁) (memH_ncNeckCyl hf hf0 s₁ k hδ)⟩ : Hsub _ _)

lemma val_ncNeckCylH (s₁ : ℝ) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hδ : d < 2 * Real.pi) :
    (H.val (ncNeckCylH hf hf0 s₁ k hd hδ) : ℝ × ℝ → ℝ) =ᵐ[cyl] ncNeckCyl f s₁ :=
  (memLp_ncNeckCyl hf hf0 s₁).coeFn_toLp

end Scalar

/-! ## 2. The neck coefficients of a matrix function vanishing at the nodal points -/

section Coef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The inclusion `S² → S² ⊔ S²` of the sphere containing `x`. -/
def ncNeckSide (x : twoSpheres.S) : S2 → twoSpheres.S :=
  Sum.elim (fun _ => Sum.inl) (fun _ => Sum.inr) x

lemma contMDiff_ncNeckSide (x : twoSpheres.S) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ncNeckSide x) := by
  rcases x with x | x
  exacts [ContMDiff.inl, ContMDiff.inr]

variable {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))

variable {A} in
/-- In the standard neck charts, `σ_j(s, t) = σ₋₁⁻¹(e^{-2π(s+it)})` on the sphere of `x_j`. -/
lemma ncNeck_polar (hA : IsStdNeck A) (j : Fin A.nn) (p : ℝ × ℝ) :
    twoSpheres.polar (A.hol j) p = ncNeckSide (A.node j) (ncNeckTau (expPolar p)) := by
  rcases A.node_cases j with hj | hj <;> rw [hA j, hj] <;> rfl

lemma ncNeckSide_pt (j : Fin A.nn) : ncNeckSide (A.node j) (pt 2) = A.node j := by
  rcases A.node_cases j with hj | hj <;> rw [hj] <;> rfl

lemma node_mem_nodalPts (j : Fin A.nn) : A.node j ∈ twoSpheres.nodalPts := by
  obtain ⟨p, hp, hxp⟩ := A.node_nodal j
  exact ⟨p, hp, hxp⟩

/-- **A matrix function vanishing at the nodal points**: smooth, with `c(x) = 0` at the two
nodal points (and arbitrary near them). -/
def NcNeckMat (c : twoSpheres.S → E →L[ℝ] E) : Prop :=
  ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ c ∧ ∀ x ∈ twoSpheres.nodalPts, c x = 0

lemma NcNeckMat.node {c : twoSpheres.S → E →L[ℝ] E} (hc : NcNeckMat c) (j : Fin A.nn) :
    c (A.node j) = 0 :=
  hc.2 _ (node_mem_nodalPts A j)

lemma NcNeckMat.pair {c : twoSpheres.S → E →L[ℝ] E} (hc : NcNeckMat c) {x y : twoSpheres.S}
    (h : s(x, y) ∈ twoSpheres.nodes) : c x = 0 ∧ c y = 0 :=
  ⟨hc.2 x ⟨_, h, Sym2.mem_mk_left x y⟩, hc.2 y ⟨_, h, Sym2.mem_mk_right x y⟩⟩

/-- The entry `(k, l)` of `c` on the sphere of `x_j`, as a function on `S²`. -/
def ncNeckEnt (c : twoSpheres.S → E →L[ℝ] E) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E))
    (z : S2) : ℝ :=
  Jc (c (ncNeckSide (A.node j) z)) k l

variable {A} {c : twoSpheres.S → E →L[ℝ] E}

lemma contMDiff_ncNeckEnt (hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ c) (j : Fin A.nn)
    (k l : Fin (Module.finrank ℝ E)) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ncNeckEnt A c j k l) :=
  ((crdL k).comp (ContinuousLinearMap.apply ℝ E (Module.finBasis ℝ E l))).contDiff.contMDiff.comp
    (hc.comp (contMDiff_ncNeckSide _))

lemma ncNeckEnt_pt (hc : NcNeckMat c) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    ncNeckEnt A c j k l (pt 2) = 0 := by
  simp [ncNeckEnt, ncNeckSide_pt, hc.node A j, Jc]

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi)
  (hc : NcNeckMat c)

/-- The coefficient `β(s) · c_{kl}(σ_j(s + s₀, t)) ∈ H^{3+n,δ_n}` of the neck constants. -/
def ncNeckR (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l) (ncNeckEnt_pt hc j k l) (A.s0 j) (3 + n)
    (Neck.δ_nonneg δ h0 hmono n) (hδ n)

/-- The coefficient `β(s + 1) · c_{kl}(σ_j(s + s₀, t)) ∈ H^{3+n,δ_n}` of the neck remainders:
it equals `c_{kl}(σ_j(s + s₀, t))` for `s ≥ 0`. -/
def ncNeckB (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  Neck.shH (-1) 0 (ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l) (ncNeckEnt_pt hc j k l)
    (A.s0 j - 1) (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hδ n))

/-- The coefficient `β(s - s₀ + 1) · c_{kl}(σ_j(s, t)) ∈ H^{3+n,δ_n}` of the fibre neck blocks:
it equals `c_{kl}(σ_j(s, t))` for `s ≥ s₀`. -/
def ncNeckBF (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  Neck.shH (A.s0 j - 1) 0 (ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l) (ncNeckEnt_pt hc j k l)
    (A.s0 j - 1) (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hδ n))

variable {δ h0 hmono hδ hc}

lemma val_ncNeckR (hA : IsStdNeck A) (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    (H.val (ncNeckR δ h0 hmono hδ hc n j k l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition p.1 * Jc (c (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) k l := by
  filter_upwards [val_ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l) (ncNeckEnt_pt hc j k l)
    (A.s0 j) (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hδ n)] with p hp
  rw [ncNeckR, hp, ncNeckCyl_eq, ncNeck_polar hA]
  rfl

lemma val_ncNeckB (hA : IsStdNeck A) (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    (H.val (ncNeckB δ h0 hmono hδ hc n j k l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition (p.1 + 1) *
        Jc (c (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) k l := by
  filter_upwards [coeFn_shH_s _ (val_ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l)
    (ncNeckEnt_pt hc j k l) (A.s0 j - 1) (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hδ n)) (-1)]
    with p hp
  rw [ncNeckB, hp, ncNeckCyl_eq, ncNeck_polar hA, sub_neg_eq_add]
  have e : p.1 + 1 + (A.s0 j - 1) = p.1 + A.s0 j := by ring
  rw [e]
  rfl

lemma val_ncNeckBF (hA : IsStdNeck A) (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    (H.val (ncNeckBF δ h0 hmono hδ hc n j k l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition (p.1 - A.s0 j + 1) * Jc (c (twoSpheres.polar (A.hol j) p)) k l := by
  filter_upwards [coeFn_shH_s _ (val_ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l)
    (ncNeckEnt_pt hc j k l) (A.s0 j - 1) (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hδ n))
      (A.s0 j - 1)] with p hp
  rw [ncNeckBF, hp, ncNeckCyl_eq, ncNeck_polar hA]
  have e1 : p.1 - (A.s0 j - 1) = p.1 - A.s0 j + 1 := by ring
  have e2 : (p.1 - A.s0 j + 1 + (A.s0 j - 1), p.2) = p := by ext <;> simp
  rw [e1]
  simp only
  rw [e2]
  rfl

lemma val_ncNeckR_eq (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    H.val (ncNeckR δ h0 hmono hδ hc n j k l) = H.val (ncNeckR δ h0 hmono hδ hc 0 j k l) :=
  Lp.ext ((val_ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l) (ncNeckEnt_pt hc j k l) (A.s0 j)
    (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hδ n)).trans
      (val_ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l) (ncNeckEnt_pt hc j k l) (A.s0 j)
        (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hδ 0)).symm)

lemma val_ncNeckB_eq (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    H.val (ncNeckB δ h0 hmono hδ hc n j k l) = H.val (ncNeckB δ h0 hmono hδ hc 0 j k l) :=
  Lp.ext ((coeFn_shH_s _ (val_ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l)
    (ncNeckEnt_pt hc j k l) (A.s0 j - 1) (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hδ n)) (-1)).trans
      (coeFn_shH_s _ (val_ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l)
        (ncNeckEnt_pt hc j k l) (A.s0 j - 1) (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hδ 0))
          (-1)).symm)

lemma val_ncNeckBF_eq (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    H.val (ncNeckBF δ h0 hmono hδ hc n j k l) = H.val (ncNeckBF δ h0 hmono hδ hc 0 j k l) :=
  Lp.ext ((coeFn_shH_s _ (val_ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l)
    (ncNeckEnt_pt hc j k l) (A.s0 j - 1) (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hδ n))
      (A.s0 j - 1)).trans
      (coeFn_shH_s _ (val_ncNeckCylH (contMDiff_ncNeckEnt hc.1 j k l)
        (ncNeckEnt_pt hc j k l) (A.s0 j - 1) (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hδ 0))
          (A.s0 j - 1)).symm)

end Coef

/-! ## 3. Multiplication on the section blocks -/

section Mul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi)
  {c : twoSpheres.S → E →L[ℝ] E} (hc : NcNeckMat c)

/-- The product `H^{3+n,δ_n} × H^{3+n,δ_n} → H^{3+n,δ_n}`. -/
def ncNeckMulH (n : ℕ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ]
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (ContinuousLinearMap.compL ℝ _ _ _ (inclH (Neck.δ_nonneg δ h0 hmono n)
    (add_nonneg (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)) le_rfl
    (le_add_of_nonneg_right (Neck.δ_nonneg δ h0 hmono n)))).comp
      (SobAlg.mulL (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 3 + n) le_rfl
        (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n))

lemma val_ncNeckMulH (n : ℕ) (a b : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    (H.val (ncNeckMulH δ h0 hmono n a b) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => H.val a x * H.val b x :=
  SobAlg.val_mulH (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 3 + n) le_rfl
    (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n) a b

/-- The remainder of the neck block `(j, k)` of `M_c v` on level `n`:
`∑_l (β(s + 1) c_{kl} ∘ σ_j) w_l + c_l · β(s) c_{kl} ∘ σ_j`. -/
def ncNeckRem (n : ℕ) (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, ((ncNeckMulH δ h0 hmono n (ncNeckB δ h0 hmono hδ hc n jk.1 jk.2 l)).comp
      (neckWL δ h0 hmono n (jk.1, l)) +
    (neckCL δ h0 hmono n (jk.1, l)).smulRight (ncNeckR δ h0 hmono hδ hc n jk.1 jk.2 l))

/-- **Multiplication by `c` on the section blocks of level `n`**: `ncFrMulL` on the discs, and
on the neck block `(j, k)` the constant `0` and the remainder `ncNeckRem`. -/
def ncNeckMulL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun ik => ncFrMulBlock A δ h0 hmono hc.1 n ik).prod
    (ContinuousLinearMap.pi fun jk =>
      (0 : (blocks A δ h0 hmono) n →L[ℝ] ℝ).prod (ncNeckRem A δ h0 hmono hδ hc n jk))

lemma ncNeckMulL_fst (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (ncNeckMulL A δ h0 hmono hδ hc n v).1 = (ncFrMulL A δ h0 hmono hc.1 n v).1 := rfl

lemma ncNeckMulL_snd (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (ncNeckMulL A δ h0 hmono hδ hc n v).2 jk = (0, ncNeckRem A δ h0 hmono hδ hc n jk v) := rfl

lemma coeFn_ncNeckRem (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (H.val (ncNeckRem A δ h0 hmono hδ hc n jk v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, (H.val (ncNeckB δ h0 hmono hδ hc n jk.1 jk.2 l) x *
          H.val (neckWL δ h0 hmono n (jk.1, l) v) x +
        neckCL δ h0 hmono n (jk.1, l) v * H.val (ncNeckR δ h0 hmono hδ hc n jk.1 jk.2 l) x) := by
  have e : ncNeckRem A δ h0 hmono hδ hc n jk v = ∑ l,
      (ncNeckMulH δ h0 hmono n (ncNeckB δ h0 hmono hδ hc n jk.1 jk.2 l)
        (neckWL δ h0 hmono n (jk.1, l) v) +
      neckCL δ h0 hmono n (jk.1, l) v • ncNeckR δ h0 hmono hδ hc n jk.1 jk.2 l) := by
    simp only [ncNeckRem, _root_.sum_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  rw [e]
  filter_upwards [coeFn_sumH _ _, ae_all_iff.2 fun l => val_add_ae (k := 3 + n)
      (hd := Neck.δ_nonneg δ h0 hmono n) (ncNeckMulH δ h0 hmono n
        (ncNeckB δ h0 hmono hδ hc n jk.1 jk.2 l) (neckWL δ h0 hmono n (jk.1, l) v))
      (neckCL δ h0 hmono n (jk.1, l) v • ncNeckR δ h0 hmono hδ hc n jk.1 jk.2 l),
    ae_all_iff.2 fun l => val_ncNeckMulH δ h0 hmono n (ncNeckB δ h0 hmono hδ hc n jk.1 jk.2 l)
      (neckWL δ h0 hmono n (jk.1, l) v),
    ae_all_iff.2 fun l => val_smul_ae (neckCL δ h0 hmono n (jk.1, l) v)
      (ncNeckR δ h0 hmono hδ hc n jk.1 jk.2 l)] with x h1 h2 h3 h4
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => by rw [h2 l, h3 l, h4 l, smul_eq_mul]

/-- **`M_c` on level `n` agrees with `M_c` on level `0` along the inclusions.** -/
lemma toBase_ncNeckMulL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (ncNeckMulL A δ h0 hmono hδ hc n v) =
      ncNeckMulL A δ h0 hmono hδ hc 0 ((blocks A δ h0 hmono).toBase n v) := by
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine ((val_blocks_toBase n _ ik).trans ?_).trans
      (val_ncFrMulL A δ h0 hmono hc.1 0 _ ik).symm
    rw [ncNeckMulL_fst, val_ncFrMulL]
    exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]
  · rw [neck_blocks_toBase, ncNeckMulL_snd, ncNeckMulL_snd]
    refine Prod.ext rfl (valCLM_injective ?_)
    refine (Neck.val_toBase δ h0 hmono n _).trans (Lp.ext ?_)
    have eW : ∀ l, H.val (neckWL δ h0 hmono n (jk.1, l) v) =
        H.val (neckWL δ h0 hmono 0 (jk.1, l) ((blocks A δ h0 hmono).toBase n v)) :=
      fun l => (val_neck_toBase δ h0 hmono n v (jk.1, l)).symm
    have eC : ∀ l, neckCL δ h0 hmono n (jk.1, l) v =
        neckCL δ h0 hmono 0 (jk.1, l) ((blocks A δ h0 hmono).toBase n v) :=
      fun l => (const_neck_toBase δ h0 hmono n v (jk.1, l)).symm
    filter_upwards [coeFn_ncNeckRem A δ h0 hmono hδ hc n v jk,
      coeFn_ncNeckRem A δ h0 hmono hδ hc 0 ((blocks A δ h0 hmono).toBase n v) jk] with x h1 h2
    simp only [eW, eC, val_ncNeckB_eq (n := n), val_ncNeckR_eq (n := n)] at h1
    exact h1.trans h2.symm

variable {A δ h0 hmono hδ hc}

/-- **`M_c` represents `η ↦ cη`.** -/
theorem ncNeck_isRep_mul (hA : IsStdNeck A) {η : Section E twoSpheres}
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) :
    IsRep (fun y => c y (η y)) (ncNeckMulL A δ h0 hmono hδ hc 0 v) := by
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · filter_upwards [coeFn_ncFrMul A δ h0 hmono hc.1 v (i, k),
      ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
    change H.val ((ncFrMulL A δ h0 hmono hc.1 0 v).1 (i, k)) x = _
    rw [h1, ← sum_ncFrMulCoef_rep A]
    exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl
  · change (0 : ℝ) = crd k (c (A.node j) (η (A.node j)))
    rw [hc.node A j]
    simp
  · change (H.val (ncNeckRem A δ h0 hmono hδ hc 0 (j, k) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    filter_upwards [coeFn_ncNeckRem A δ h0 hmono hδ hc 0 v (j, k),
      ae_all_iff.2 fun l => (hr.2 j l).2,
      ae_all_iff.2 fun l => val_ncNeckB (δ := δ) (h0 := h0) (hmono := hmono) (hc := hc)
        (hδ := hδ) hA 0 j k l,
      ae_all_iff.2 fun l => val_ncNeckR (δ := δ) (h0 := h0) (hmono := hmono) (hc := hc)
        (hδ := hδ) hA 0 j k l] with x h1 h2 h3 h4
    rw [h1]
    have e2 : ∀ l, H.val (neckWL δ h0 hmono 0 (j, l) v) x = neckRep A j l η x := h2
    have eC : ∀ l, neckCL δ h0 hmono 0 (j, l) v = neckConst A j l η := fun l => (hr.2 j l).1
    simp only [e2, eC, h3, h4]
    have tq : ∀ e : E, tangentCoordChange 𝓘(ℝ, E) q q q e = e := fun e =>
      tangentCoordChange_self (mem_extChartAt_source q)
    simp only [neckRep, neckConst, tq]
    rw [hc.node A j, _root_.zero_apply, map_zero, sub_zero,
      ← sum_Jc (c (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases le_or_gt 0 x.1 with hx | hx
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x.1 + 1)]
      ring
    · rw [Real.smoothTransition.zero_of_nonpos hx.le]
      ring

lemma ncNeck_isMatching_mul (hc : NcNeckMat c) (η : Section E twoSpheres) :
    IsMatchingSection twoSpheres fun y => c y (η y) := fun x y h => by
  have h1 := hc.pair h
  change c x (η x) = c y (η y)
  rw [h1.1, h1.2]
  simp

/-- **`M_c` maps the sections into the sections.** -/
lemma ncNeck_mul_mem_sub (hA : IsStdNeck A) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionsSub A δ h0 hmono) :
    ncNeckMulL A δ h0 hmono hδ hc 0 v ∈ sectionsSub A δ h0 hmono := by
  obtain ⟨η, hη, -, hr⟩ := hv
  exact ⟨_, ncFr_isContSection_mul hc.1 hη, ncNeck_isMatching_mul hc η,
    ncNeck_isRep_mul hA hr⟩

/-- **`M_c` maps `H^{3,δ₀}_c` into itself.** -/
theorem ncNeck_mul_mem (hA : IsStdNeck A) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    ncNeckMulL A δ h0 hmono hδ hc 0 v ∈ sectionSpace A δ h0 hmono :=
  ncFr_closure_mapsTo A δ h0 hmono (ncNeckMulL A δ h0 hmono hδ hc 0).continuous
    (isClosed_sectionSpace A δ h0 hmono)
    (fun _ hw => Submodule.le_topologicalClosure _ (ncNeck_mul_mem_sub hA hw)) hv

/-- **`(1 + c')(1 + c) = 1` gives `(1 + M_{c'})(1 + M_c) = 1` on the section space.** -/
theorem ncNeck_mul_inv (hA : IsStdNeck A) {c' : twoSpheres.S → E →L[ℝ] E} (hc' : NcNeckMat c')
    (h : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
      ContinuousLinearMap.id ℝ E) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    (v + ncNeckMulL A δ h0 hmono hδ hc 0 v) +
      ncNeckMulL A δ h0 hmono hδ hc' 0 (v + ncNeckMulL A δ h0 hmono hδ hc 0 v) = v := by
  set L : (blocks A δ h0 hmono) 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
    (ContinuousLinearMap.id ℝ _ + ncNeckMulL A δ h0 hmono hδ hc 0) +
      (ncNeckMulL A δ h0 hmono hδ hc' 0).comp
        (ContinuousLinearMap.id ℝ _ + ncNeckMulL A δ h0 hmono hδ hc 0) -
      ContinuousLinearMap.id ℝ _ with hL
  have hz : L v ∈ ({0} : Set _) := by
    refine ncFr_closure_mapsTo A δ h0 hmono L.continuous isClosed_singleton (fun w hw => ?_) hv
    obtain ⟨η, -, -, hr⟩ := hw
    have h1 := hr.add (ncNeck_isRep_mul (hc := hc) (hδ := hδ) hA hr)
    have h2 := h1.add (ncNeck_isRep_mul (hc := hc') (hδ := hδ) hA h1)
    have e : ((η + fun y => c y (η y)) + fun y => c' y ((η + fun y => c y (η y)) y)) = η := by
      funext y
      have := congrArg (fun T => T (η y)) (h y)
      simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
        ContinuousLinearMap.id_apply, map_add] at this
      simp only [Pi.add_apply, map_add]
      convert this using 1
      abel
    rw [e] at h2
    have := ncFr_isRep_unique A δ h0 hmono h2 hr
    change L w = 0
    simp only [hL, _root_.sub_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [this, sub_self]
  have hz' : L v = 0 := hz
  simp only [hL, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hz'
  exact sub_eq_zero.1 hz'

end Mul

/-! ## 4. Multiplication on the fibre blocks -/

section MulF

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi)
  {c : twoSpheres.S → E →L[ℝ] E} (hc : NcNeckMat c)

/-- The form `c ξ : v ↦ c(y) (ξ(y) v)`. -/
def ncNeckMulForm (c : twoSpheres.S → E →L[ℝ] E) (ξ : Form E twoSpheres) : Form E twoSpheres :=
  fun y => (c y).comp (ξ y)

/-- The disc block `(i, d, k)` of `M_c` on the fibre blocks of level `n`. -/
def ncNeckMulFDisc (n : ℕ) (o : Ix A) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, (idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_ncFrMulCoef A hc.1 o.1 o.2.2 l)
      (tsupport_ncFrMulCoef A c o.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj (o.1, o.2.1, l)).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The neck block `(j, k)` of `M_c` on the fibre blocks of level `n`:
`∑_l (β(s - s₀ + 1) c_{kl} ∘ σ_j) w_{j,l}`. -/
def ncNeckMulFNeck (n : ℕ) (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, (ncBlock_mulL δ h0 hmono n (ncNeckBF δ h0 hmono hδ hc n jk.1 jk.2 l)).comp
    ((ContinuousLinearMap.proj (jk.1, l)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- **Multiplication by `c` on the fibre blocks of level `n`.** -/
def ncNeckMulFL (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => ncNeckMulFDisc A δ h0 hmono hc n o).prod
    (ContinuousLinearMap.pi fun jk => ncNeckMulFNeck A δ h0 hmono hδ hc n jk)

lemma val_ncNeckMulFDisc (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    H.val ((ncNeckMulFL A δ h0 hmono hδ hc n w).1 o) =
      ∑ l, idCC.compMul (ncFrMulCoef A c o.1 o.2.2 l) (H.val (w.1 (o.1, o.2.1, l))) := by
  change H.val (ncNeckMulFDisc A δ h0 hmono hc n o w) = _
  rw [ncNeckMulFDisc, _root_.sum_apply]
  refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (contDiff_ncFrMulCoef A hc.1 o.1 o.2.2 l)
    (tsupport_ncFrMulCoef A c o.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono n) _

lemma coeFn_ncNeckMulFDisc (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    (H.val ((ncNeckMulFL A δ h0 hmono hδ hc n w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, ncFrMulCoef A c o.1 o.2.2 l x * H.val (w.1 (o.1, o.2.1, l)) x := by
  rw [val_ncNeckMulFDisc]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => idCC.compMul (ncFrMulCoef A c o.1 o.2.2 l) (H.val (w.1 (o.1, o.2.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul (contDiff_ncFrMulCoef A hc.1 o.1 o.2.2 l).continuous
      (tsupport_ncFrMulCoef A c o.1 o.2.2 l) (H.val (w.1 (o.1, o.2.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

lemma coeFn_ncNeckMulFNeck (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (H.val ((ncNeckMulFL A δ h0 hmono hδ hc n w).2 jk) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, H.val (ncNeckBF δ h0 hmono hδ hc n jk.1 jk.2 l) x *
        H.val (w.2 (jk.1, l)) x := by
  have e : (ncNeckMulFL A δ h0 hmono hδ hc n w).2 jk = ∑ l,
      ncBlock_mulL δ h0 hmono n (ncNeckBF δ h0 hmono hδ hc n jk.1 jk.2 l) (w.2 (jk.1, l)) := by
    change ncNeckMulFNeck A δ h0 hmono hδ hc n jk w = _
    rw [ncNeckMulFNeck, _root_.sum_apply]
    rfl
  rw [e]
  filter_upwards [coeFn_sumH _ _, ae_all_iff.2 fun l => ncBlock_val_mulL δ h0 hmono n
    (ncNeckBF δ h0 hmono hδ hc n jk.1 jk.2 l) (w.2 (jk.1, l))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

/-- **`M_c` on the fibre blocks of level `n` agrees with level `0` along the inclusions.** -/
lemma toBase_ncNeckMulFL (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncNeckMulFL A δ h0 hmono hδ hc n w) =
      ncNeckMulFL A δ h0 hmono hδ hc 0 ((fibreBlocks A δ h0 hmono).toBase n w) := by
  refine fibre_ext_val δ h0 hmono (fun o => ?_) (fun jk => ?_)
  · refine ((val_fibre_toBase n _ o).trans ?_).trans
      (val_ncNeckMulFDisc A δ h0 hmono hδ hc 0 _ o).symm
    rw [val_ncNeckMulFDisc]
    exact Finset.sum_congr rfl fun l _ => by rw [val_fibre_toBase]
  · refine (val_fibreNeck_toBase δ h0 hmono n _ jk).trans (Lp.ext ?_)
    have eW : ∀ l, H.val (w.2 (jk.1, l)) =
        H.val (((fibreBlocks A δ h0 hmono).toBase n w).2 (jk.1, l)) :=
      fun l => (val_fibreNeck_toBase δ h0 hmono n w (jk.1, l)).symm
    filter_upwards [coeFn_ncNeckMulFNeck A δ h0 hmono hδ hc n w jk,
      coeFn_ncNeckMulFNeck A δ h0 hmono hδ hc 0 ((fibreBlocks A δ h0 hmono).toBase n w) jk]
      with x h1 h2
    simp only [eW, val_ncNeckBF_eq (n := n)] at h1
    exact h1.trans h2.symm

lemma sum_ncFrMulCoef_formRep (ξ : Form E twoSpheres) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    ∑ l, ncFrMulCoef A c i k l x * formDiscRep A i d l ξ x =
      formDiscRep A i d k (ncNeckMulForm c ξ) x := by
  simp only [formDiscRep, formAt_of_const (X := twoSpheres) (u := fun _ => q) (q := q)
    (fun _ => rfl), ncNeckMulForm, ContinuousLinearMap.comp_apply, ncFrMulCoef]
  set y := twoSpheres.discPt (A.center i) (A.ε i) x
  set w := ξ y (tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y (EuclideanSpace.single d 1))
  rw [← sum_Jc (c y) k w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := discCut_mul_chiP x
  linear_combination (Jc (c y) k l * crd l w) * this

variable {A δ h0 hmono hδ hc}

/-- **`M_c` on the fibre blocks represents `ξ ↦ c ξ`.** -/
theorem ncNeck_isFormRep_mul (hA : IsStdNeck A) {ξ : Form E twoSpheres}
    {w : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ w) :
    IsFormRep (ncNeckMulForm c ξ) (ncNeckMulFL A δ h0 hmono hδ hc 0 w) := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · filter_upwards [coeFn_ncNeckMulFDisc A δ h0 hmono hδ hc 0 w (i, d, k),
      ae_all_iff.2 fun l => hr.1 i d l] with x h1 h2
    change H.val ((ncNeckMulFL A δ h0 hmono hδ hc 0 w).1 (i, d, k)) x = _
    rw [h1, ← sum_ncFrMulCoef_formRep A]
    exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl
  · change (H.val ((ncNeckMulFL A δ h0 hmono hδ hc 0 w).2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    filter_upwards [coeFn_ncNeckMulFNeck A δ h0 hmono hδ hc 0 w (j, k),
      ae_all_iff.2 fun l => hr.2 j l, ae_all_iff.2 fun l => val_ncNeckBF (δ := δ) (h0 := h0)
        (hmono := hmono) (hc := hc) (hδ := hδ) hA 0 j k l] with x h1 h2 h3
    rw [h1]
    have e2 : ∀ l, H.val (w.2 (j, l)) x = formNeckRep A j l ξ x := h2
    simp only [e2, h3]
    have tq : ∀ e : E, tangentCoordChange 𝓘(ℝ, E) q q q e = e := fun e =>
      tangentCoordChange_self (mem_extChartAt_source q)
    simp only [formNeckRep, NodalSurface.formInPolar, tq, ncNeckMulForm]
    refine Eq.trans ?_ (congrArg (fun r => Real.smoothTransition (x.1 - A.s0 j) * r)
      (sum_Jc (c (twoSpheres.polar (A.hol j) x)) k (ξ (twoSpheres.polar (A.hol j) x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) x (1, 0)))))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases le_or_gt (A.s0 j) x.1 with hx | hx
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x.1 - A.s0 j + 1)]
      ring
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : x.1 - A.s0 j ≤ 0)]
      ring

end MulF

end GWMemoir
