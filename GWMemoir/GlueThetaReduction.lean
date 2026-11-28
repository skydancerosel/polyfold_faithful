import GWMemoir.GlueProp423
import GWMemoir.GlueEquations
import Polyfold.Chapter3.ParamPerturbation

/-!
# `GlueThetaScSmooth` from Theorem 2.50(2)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.50(2) (p. 52) and
Propositions 4.7, 4.8, 4.11, 4.23, 4.25 (pp. 102–121), at the constant map `u ≡ q` from two
spheres joined at a node (`twoSpheres`).

The map `(a, ξ) ↦ (1 - π̂_a) ξ` of `GWMemoir.GlueProp423` (`glueThetaMap`) acts on the fibre
through the node pair.  For every coordinate `k` let
* `P_k = glPairOp k : fibScN → F`, the node pair `nodePairF` (Memoir p. 51, `F = scFHat 2`);
* `L_k = glReinsOp k : F → fibScN`, the reinsertion: `ξ⁺ ↦ χ · τ_{s₀} ξ⁺` in the neck at `inl e₂`,
  `ξ⁻ ↦ -χ · ξ⁻(s₀ - s, -t)` in the neck at `inr e₂`, with `χ(s) = β(s - σ)` (`reinsCut`)
  and `σ` the far bound `glSigma` of the atlas.
Both are sc-operators and neither depends on `a`.  Then, on `{|a| < a₀}`,

  `glueThetaMap (a, ξ) = ∑_k L_k (P_k ξ - π̂_a (P_k ξ))`   (`glueThetaMap_eq_sum`),

from two facts: `P_k ∘ (1 - π̂_a) = (1 - π̂_a) ∘ P_k` on the fibre blocks (`nodePairF_glTheta`,
read through `Φ̂_a`, which is injective), and `∑_k L_k ∘ P_k = id` on the tuples carried by
`s ≥ σ + 1` in the polar coordinates (`sum_glReins_nodePairF`); `1 - π̂_a` is such a tuple once
`σ + 3 < R/2 + s₀` (`glA0_spec_three`).  At `a = 0` both sides vanish (`π̂_0 = id`).

* **`glueTheta_of_memoirTheorem250Two`**: `MemoirTheorem250Two → GlueThetaScSmooth`, by the
  chain rule, the sum rule and the sc-smoothness of sc-operators.  The domain `{|a| < a₀}` lies
  in `B_{1/2}` (`glA0_le_half`), the levels agree (`F_m = H^{2+m,δ_m}` on both sides), and the
  cut-off is `stdCutoff`.
* The main theorems of `GWMemoir.GlueProp423` with `MemoirTheorem250Two` in place of
  `GlueThetaScSmooth`: `memoir_proposition_4_11_glue_of_250`, `isScSmooth_fGlue_of_250`,
  `glueCompactAt_of_ne_of_250`, `memoir_proposition_4_7_glue_of_250`,
  `memoir_proposition_4_23_glue_of_250`, `memoir_proposition_4_25_glue_of_250`,
  `memoir_proposition_4_8_glue_of_250`.  They rest on `MemoirTheorem250Two`, `GlueKScSmooth` and
  (for 4.23 and 4.8) `GlueCompactZero`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 IsCutoff shH reflH mulHL Van van_shH van_reflH van_mulHL glLength glTwist
  stdCutoff isCutoff_stdCutoff)

/-! ## 1. The cut-off of the reinsertion -/

/-- `χ(s) = β(s - σ)`: `0` for `s ≤ σ`, `1` for `s ≥ σ + 1`. -/
def reinsCut (σ : ℝ) (s : ℝ) : ℝ := Real.smoothTransition (s - σ)

lemma mult_reinsCut (σ : ℝ) (m : ℕ) : Mult m (reinsCut σ) :=
  Neck.mult_of_deriv (χ := reinsCut σ)
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const))
    (fun s => Neck.st_abs_le _)
    (Neck.hasCompactSupport_deriv_of_locConst (a := σ) (b := σ + 1) fun s hs => by
      simp only [mem_Icc, not_and_or, not_le] at hs
      rcases hs with hs | hs
      · have h1 : s - σ < 0 := by linarith
        filter_upwards [((continuous_sub_right σ).tendsto s).eventually
          (Neck.st_ev_zero h1)] with y hy
        simp only [reinsCut] at hy ⊢
        rw [hy, Real.smoothTransition.zero_of_nonpos h1.le]
      · have h1 : 1 < s - σ := by linarith
        filter_upwards [((continuous_sub_right σ).tendsto s).eventually
          (Neck.st_ev_one h1)] with y hy
        simp only [reinsCut] at hy ⊢
        rw [hy, Real.smoothTransition.one_of_one_le h1.le]) m

lemma reinsCut_zero {σ s : ℝ} (hs : s ≤ σ) : reinsCut σ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma reinsCut_one {σ s : ℝ} (hs : σ + 1 ≤ s) : reinsCut σ s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

section Mul

variable {m : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- Multiplication by `χ` is the identity on the maps vanishing on `s ≤ c`, when `χ = 1` on
`s > c`. -/
lemma mulHL_eq_self_of_van {χ : ℝ → ℝ} (hχ : Mult m χ) {c : ℝ} (hc : ∀ s, c < s → χ s = 1)
    {u : H m hd} (hu : Van (Iic c) (valCLM m hd u)) : mulHL χ hχ u = u := by
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [Neck.val_mulHL χ hχ u, hu] with x h1 h2
  rw [h1]
  by_cases hx : x.1 ∈ Iic c
  · rw [h2 hx, mul_zero]
  · rw [hc x.1 (not_le.1 hx), one_mul]

lemma van_mulHL_of_zero {χ : ℝ → ℝ} (hχ : Mult m χ) {J : Set ℝ} (hJ : ∀ s ∈ J, χ s = 0)
    (u : H m hd) : Van J (valCLM m hd (mulHL χ hχ u)) :=
  van_mulHL (I := ∅) (Eventually.of_forall fun _ h => False.elim h) hχ
    fun s hs _ => hJ s hs

end Mul

/-! ## 2. The reinsertion on the fibre blocks -/

section Reins

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {σ : ℝ} (hσ : ∀ j, A.s0 j + 1 ≤ σ)
  (n : ℕ) (k : Fin (Module.finrank ℝ E))

include hσ in
/-- `ξ⁺ ↦ χ · ξ⁺(s - s₀, t)` from `H^{2+n,δ_n}(ℝ⁺ × S¹)` to the neck at `inl e₂` (polar
coordinates); well defined since `χ = 0` on `s ≤ σ` and `s₀ < σ`. -/
def glReinsX : (Neck.scHalfPosOff 2 δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (Neck.LPo 2 δ h0 hmono n).liftQL
    ((mulHL _ (mult_reinsCut σ (2 + n))).comp (shH (A.s0 (glNodeX A)) 0)) fun u hu =>
    Neck.eq_zero_of_van_univ (van_mulHL (I := Ioi (A.s0 (glNodeX A)))
      (van_shH (Neck.memLo.1 hu) _ 0 fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith) _
      fun s _ hs => reinsCut_zero (by
        simp only [mem_Ioi, not_lt] at hs; linarith [hσ (glNodeX A)]))

include hσ in
/-- `ξ⁻ ↦ -χ · ξ⁻(s₀ - s, -t)` from `H^{2+n,δ_n}(ℝ⁻ × S¹)` to the neck at `inr e₂`. -/
def glReinsY : (Neck.scHalfNegOff 2 δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (Neck.LNo 2 δ h0 hmono n).liftQL
    (-((mulHL _ (mult_reinsCut σ (2 + n))).comp (reflH (A.s0 (glNodeY A)) 0))) fun u hu =>
    neg_eq_zero.2 (Neck.eq_zero_of_van_univ (van_mulHL (I := Ioi (A.s0 (glNodeY A)))
      (van_reflH (Neck.memLo.1 hu) _ 0 fun s hs => by
        simp only [mem_Ioi] at hs; simp only [mem_Iio]; linarith) _
      fun s _ hs => reinsCut_zero (by
        simp only [mem_Ioi, not_lt] at hs; linarith [hσ (glNodeY A)])))

/-- The neck block `(j, k')` of the reinsertion of coordinate `k`. -/
def glReinsBlk (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  if jk.2 = k then
    (if jk.1 = glNodeX A then (glReinsX δ h0 hmono hσ n).comp (ContinuousLinearMap.fst ℝ _ _)
    else if jk.1 = glNodeY A then (glReinsY δ h0 hmono hσ n).comp (ContinuousLinearMap.snd ℝ _ _)
    else 0)
  else 0

/-- **The reinsertion `L_k`** on level `n`: `F_n → ` fibre blocks, `0` on the disc blocks. -/
def glReins : (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (0 : (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun jk => glReinsBlk δ h0 hmono hσ n k jk)

lemma glReins_x (v : (Neck.scFHat 2 δ h0 hmono) n) :
    (glReins δ h0 hmono hσ n k v).2 (glNodeX A, k) = glReinsX δ h0 hmono hσ n v.1 := by
  change glReinsBlk δ h0 hmono hσ n k (glNodeX A, k) v = _
  rw [glReinsBlk, if_pos rfl, if_pos rfl]; rfl

lemma glReins_y (v : (Neck.scFHat 2 δ h0 hmono) n) :
    (glReins δ h0 hmono hσ n k v).2 (glNodeY A, k) = glReinsY δ h0 hmono hσ n v.2 := by
  change glReinsBlk δ h0 hmono hσ n k (glNodeY A, k) v = _
  rw [glReinsBlk, if_pos rfl, if_neg (glNodeX_ne_glNodeY A).symm, if_pos rfl]; rfl

lemma glReins_other {j : Fin A.nn} {k' : Fin (Module.finrank ℝ E)}
    (h : ¬ (k' = k ∧ (j = glNodeX A ∨ j = glNodeY A))) (v : (Neck.scFHat 2 δ h0 hmono) n) :
    (glReins δ h0 hmono hσ n k v).2 (j, k') = 0 := by
  change glReinsBlk δ h0 hmono hσ n k (j, k') v = _
  rw [glReinsBlk]
  by_cases hk : k' = k
  · rw [if_pos hk]
    have hx : j ≠ glNodeX A := fun hx => h ⟨hk, Or.inl hx⟩
    have hy : j ≠ glNodeY A := fun hy => h ⟨hk, Or.inr hy⟩
    rw [if_neg hx, if_neg hy]; rfl
  · rw [if_neg hk]; rfl

lemma glReinsX_mk (u : H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    glReinsX δ h0 hmono hσ n (Neck.qPo 2 δ h0 hmono n u) =
      mulHL _ (mult_reinsCut σ (2 + n)) (shH (A.s0 (glNodeX A)) 0 u) := rfl

lemma glReinsY_mk (u : H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    glReinsY δ h0 hmono hσ n (Neck.qNo 2 δ h0 hmono n u) =
      -mulHL _ (mult_reinsCut σ (2 + n)) (reflH (A.s0 (glNodeY A)) 0 u) := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma fibreBlocks_incl_snd (m : ℕ) (x : (fibreBlocks A δ h0 hmono) (m + 1))
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ((fibreBlocks A δ h0 hmono).incl m x).2 jk = (Neck.scCylOff 2 δ h0 hmono).incl m (x.2 jk) :=
  rfl

lemma glReinsX_incl (m : ℕ) (p : (Neck.scHalfPosOff 2 δ h0 hmono) (m + 1)) :
    (Neck.scCylOff 2 δ h0 hmono).incl m (glReinsX δ h0 hmono hσ (m + 1) p) =
      glReinsX δ h0 hmono hσ m ((Neck.scHalfPosOff 2 δ h0 hmono).incl m p) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qPo 2 δ h0 hmono (m + 1) a = p := Submodule.mkQ_surjective _ p
  exact valCLM_injective rfl

lemma glReinsY_incl (m : ℕ) (p : (Neck.scHalfNegOff 2 δ h0 hmono) (m + 1)) :
    (Neck.scCylOff 2 δ h0 hmono).incl m (glReinsY δ h0 hmono hσ (m + 1) p) =
      glReinsY δ h0 hmono hσ m ((Neck.scHalfNegOff 2 δ h0 hmono).incl m p) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qNo 2 δ h0 hmono (m + 1) a = p := Submodule.mkQ_surjective _ p
  exact valCLM_injective rfl

/-- The reinsertion commutes with the inclusions. -/
theorem glReins_incl (m : ℕ) (v : (Neck.scFHat 2 δ h0 hmono) (m + 1)) :
    (fibreBlocks A δ h0 hmono).incl m (glReins δ h0 hmono hσ (m + 1) k v) =
      glReins δ h0 hmono hσ m k ((Neck.scFHat 2 δ h0 hmono).incl m v) := by
  refine Prod.ext ?_ (funext fun ⟨j, k'⟩ => ?_)
  · change ((finPiSc fun _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E) =>
      Neck.scCylOff 2 δ h0 hmono).incl m) 0 = 0
    exact map_zero _
  rw [fibreBlocks_incl_snd]
  by_cases hk : k' = k
  · subst hk
    by_cases hx : j = glNodeX A
    · subst hx
      rw [glReins_x, glReins_x, glReinsX_incl]; rfl
    by_cases hy : j = glNodeY A
    · subst hy
      rw [glReins_y, glReins_y, glReinsY_incl]; rfl
    · have h : ¬ (k' = k' ∧ (j = glNodeX A ∨ j = glNodeY A)) := by tauto
      rw [glReins_other δ h0 hmono hσ _ _ h, glReins_other δ h0 hmono hσ _ _ h, map_zero]
  · have h : ¬ (k' = k ∧ (j = glNodeX A ∨ j = glNodeY A)) := fun h' => hk h'.1
    rw [glReins_other δ h0 hmono hσ _ _ h, glReins_other δ h0 hmono hσ _ _ h, map_zero]

include hσ in
/-- The reinsertion on level `n` agrees with level `0` along the inclusions. -/
theorem toBase_glReins (v : (Neck.scFHat 2 δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (glReins δ h0 hmono hσ n k v) =
      glReins δ h0 hmono hσ 0 k ((Neck.scFHat 2 δ h0 hmono).toBase n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fibreBlocks A δ h0 hmono).toBase n
        ((fibreBlocks A δ h0 hmono).incl n (glReins δ h0 hmono hσ (n + 1) k v)) = _
    rw [glReins_incl, ih]
    rfl

lemma van_glReinsX (p : (Neck.scHalfPosOff 2 δ h0 hmono) n) :
    Van (Iic σ) (valCLM _ _ (glReinsX δ h0 hmono hσ n p)) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qPo 2 δ h0 hmono n a = p := Submodule.mkQ_surjective _ p
  rw [glReinsX_mk]
  exact van_mulHL_of_zero _ (fun s hs => reinsCut_zero hs) _

lemma van_glReinsY (p : (Neck.scHalfNegOff 2 δ h0 hmono) n) :
    Van (Iic σ) (valCLM _ _ (glReinsY δ h0 hmono hσ n p)) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qNo 2 δ h0 hmono n a = p := Submodule.mkQ_surjective _ p
  rw [glReinsY_mk, map_neg]
  exact Neck.van_neg (van_mulHL_of_zero _ (fun s hs => reinsCut_zero hs) _)

/-- **The reinsertion is carried by `s ≥ σ`** in the polar coordinates of the necks. -/
theorem isFar_glReins (v : (Neck.scFHat 2 δ h0 hmono) 0) :
    IsFar σ (glReins δ h0 hmono hσ 0 k v) := by
  refine ⟨rfl, fun ⟨j, k'⟩ => ?_⟩
  by_cases h : k' = k ∧ (j = glNodeX A ∨ j = glNodeY A)
  · obtain ⟨rfl, hj | hj⟩ := h
    · subst hj; rw [glReins_x]; exact van_glReinsX δ h0 hmono hσ 0 _
    · subst hj; rw [glReins_y]; exact van_glReinsY δ h0 hmono hσ 0 _
  · rw [glReins_other δ h0 hmono hσ _ _ h]
    change Van _ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) 0)
    rw [map_zero]
    exact Neck.van_zero _

/-! ### The node pair -/

lemma nodePairF_fst (y : (fibreBlocks A δ h0 hmono) n) :
    (nodePairF δ h0 hmono n k y).1 =
      Neck.qPo 2 δ h0 hmono n (shH (-A.s0 (glNodeX A)) 0 (y.2 (glNodeX A, k))) := rfl

lemma nodePairF_snd (y : (fibreBlocks A δ h0 hmono) n) :
    (nodePairF δ h0 hmono n k y).2 =
      Neck.qNo 2 δ h0 hmono n (-reflH (A.s0 (glNodeY A)) 0 (y.2 (glNodeY A, k))) := rfl

/-- The node pair commutes with the inclusions. -/
theorem nodePairF_incl (m : ℕ) (y : (fibreBlocks A δ h0 hmono) (m + 1)) :
    (Neck.scFHat 2 δ h0 hmono).incl m (nodePairF δ h0 hmono (m + 1) k y) =
      nodePairF δ h0 hmono m k ((fibreBlocks A δ h0 hmono).incl m y) := by
  refine Prod.ext ?_ ?_
  · change Neck.qPo 2 δ h0 hmono m ((Neck.scCylOff 2 δ h0 hmono).incl m
        (shH (-A.s0 (glNodeX A)) 0 (y.2 (glNodeX A, k)))) =
      Neck.qPo 2 δ h0 hmono m (shH (-A.s0 (glNodeX A)) 0
        ((Neck.scCylOff 2 δ h0 hmono).incl m (y.2 (glNodeX A, k))))
    exact congrArg _ (valCLM_injective rfl)
  · change Neck.qNo 2 δ h0 hmono m ((Neck.scCylOff 2 δ h0 hmono).incl m
        (-reflH (A.s0 (glNodeY A)) 0 (y.2 (glNodeY A, k)))) =
      Neck.qNo 2 δ h0 hmono m (-reflH (A.s0 (glNodeY A)) 0
        ((Neck.scCylOff 2 δ h0 hmono).incl m (y.2 (glNodeY A, k))))
    exact congrArg _ (valCLM_injective rfl)

lemma fibreBlocks_sum_fst {ι : Type} (s : Finset ι) (f : ι → (fibreBlocks A δ h0 hmono) n) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum ((ContinuousLinearMap.fst ℝ _ _ : (fibreBlocks A δ h0 hmono) n →L[ℝ] _)) f s

lemma fibreBlocks_sum_snd {ι : Type} (s : Finset ι) (f : ι → (fibreBlocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (∑ i ∈ s, f i).2 jk = ∑ i ∈ s, (f i).2 jk :=
  map_sum (glFibNeck δ h0 hmono n jk) f s

/-- **`∑_k L_k ∘ P_k = id`** on the tuples carried by `s ≥ σ + 1` in the necks at the node pair
(and `0` elsewhere). -/
theorem sum_glReins_nodePairF (z : (fibreBlocks A δ h0 hmono) 0) (hz : IsFar (σ + 1) z)
    (hzo : ∀ j k, j ≠ glNodeX A → j ≠ glNodeY A → z.2 (j, k) = 0) :
    ∑ k, glReins δ h0 hmono hσ 0 k (nodePairF δ h0 hmono 0 k z) = z := by
  refine Prod.ext ?_ (funext fun ⟨j, k'⟩ => ?_)
  · rw [fibreBlocks_sum_fst, hz.1]
    exact Finset.sum_eq_zero fun _ _ => rfl
  rw [fibreBlocks_sum_snd, Finset.sum_eq_single k']
  · by_cases hx : j = glNodeX A
    · subst hx
      rw [glReins_x, nodePairF_fst, glReinsX_mk]
      have e := Neck.shH_shH' (m := 2 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (A.s0 (glNodeX A)) 0
        (z.2 (glNodeX A, k'))
      rw [neg_zero] at e
      rw [e]
      exact mulHL_eq_self_of_van _ (fun s hs => reinsCut_one hs.le) (hz.2 _)
    by_cases hy : j = glNodeY A
    · subst hy
      rw [glReins_y, nodePairF_snd, glReinsY_mk]
      have e : ∀ u : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0),
          -mulHL _ (mult_reinsCut σ (2 + 0)) (reflH (A.s0 (glNodeY A)) 0
            (-reflH (A.s0 (glNodeY A)) 0 u)) = mulHL _ (mult_reinsCut σ (2 + 0)) u := fun u => by
        rw [map_neg, Neck.reflH_reflH, map_neg, neg_neg]
      exact (e _).trans (mulHL_eq_self_of_van _ (fun s hs => reinsCut_one hs.le) (hz.2 _))
    · rw [glReins_other δ h0 hmono hσ _ _ (by tauto), hzo j k' hx hy]
  · intro k _ hk
    exact glReins_other δ h0 hmono hσ _ _ (fun h => hk h.1.symm) _
  · intro h; exact absurd (Finset.mem_univ _) h

end Reins

/-! ## 3. `1 - π̂_a` and the node pair -/

section Theta

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ}
  (hR2 : 2 ≤ R) (ϑ : ℝ) (n : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **`P_k ∘ (1 - π̂_a) = (1 - π̂_a) ∘ P_k`**: the node pair of `glTheta y` is
`(1 - π̂_a)` of the node pair of `y` (both have hat gluing part `0` and hat anti-gluing part
`⊖̂_a y`; `Φ̂_a` is injective). -/
theorem nodePairF_glTheta (y : (fibreBlocks A δ h0 hmono) n) :
    nodePairF δ h0 hmono n k (glTheta δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) n y) =
      nodePairF δ h0 hmono n k y -
        Neck.piHatLvl 2 δ h0 hmono hβ hR2 ϑ n (nodePairF δ h0 hmono n k y) := by
  apply (Neck.hatGluingScIso 2 δ h0 hmono hβ hR2 ϑ n).injective
  change Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ n _ = Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ n _
  rw [map_sub, phiHat_piHatLvl_nodePairF, phiHat_nodePairF, phiHat_nodePairF,
    glHat_theta (glNodeX_ne_glNodeY A), glAnti_theta (glNodeX_ne_glNodeY A)]
  refine Prod.ext ?_ ?_
  · change Neck.qZo 2 δ h0 hmono (R := R) n 0 = _ - _
    rw [map_zero, sub_self]
  · exact (sub_zero _).symm

end Theta

/-! ## 4. `P_k` and `L_k` as sc-operators of the fibre -/

section Ops

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (k : Fin (Module.finrank ℝ E))

local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **`P_k`**: the node pair, coordinate `k`, as an sc-operator `fibScN → F`. -/
def glPairOp : ScOperator SF (Neck.scFHat 2 δ h0 hmono) where
  lvl m := (nodePairF δ h0 hmono m k).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m).subtypeL
  incl_comm m x := nodePairF_incl δ h0 hmono k m x.1

/-- **`L_k`**: the reinsertion, coordinate `k`, as an sc-operator `F → fibScN` (its values are
carried by `s ≥ σ`, so they lie in the fibre, `mem_fibreSpace_of_isFar`). -/
def glReinsOp : ScOperator (Neck.scFHat 2 δ h0 hmono) SF where
  lvl m := (glReins δ h0 hmono (glSigma_spec hG).1 m k).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m) fun v => by
      rw [ScBanach.mem_levelSub, toBase_glReins]
      exact mem_fibreSpace_of_isFar J hG (glSigma_spec hG) (isFar_glReins δ h0 hmono _ k _)
  incl_comm m v := Subtype.ext (glReins_incl δ h0 hmono (glSigma_spec hG).1 k m v)

lemma glPairOp_apply (y : SF 0) :
    glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 y = nodePairF δ h0 hmono 0 k y.1 := rfl

lemma glReinsOp_val (v : (Neck.scFHat 2 δ h0 hmono) 0) :
    (glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 v).1 =
      glReins δ h0 hmono (glSigma_spec hG).1 0 k v := rfl

/-- For `0 < |a| < a₀`: `σ + 3 < R/2 + s₀` in every neck. -/
theorem glA0_spec_three {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG) (j : Fin A.nn) :
    glSigma hG + 3 < glLength a / 2 + A.s0 j := by
  have h := lt_glLength ha ha0
  have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
    Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [neg_abs_le (A.s0 j)]

lemma piHatSc_of_ne {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : a ≠ 0) (ha2 : ‖a‖ < 1 / 2)
    (x : (Neck.scFHat 2 δ h0 hmono) 0) :
    Neck.piHatSc 2 δ h0 hmono hβ (a, x) =
      Neck.piHatLvl 2 δ h0 hmono hβ (Neck.two_le_glLength ha ha2) (glTwist a) 0 x :=
  dif_pos ⟨ha, ha2⟩

/-- **`1 - π̂_a = ∑_k L_k ∘ (1 - π̂_a) ∘ P_k`** on `{|a| < a₀} ⊂ ℂ ⊕ fibScN`, with
`(1 - π̂_a) ξ = ξ - piHatSc (a, ξ)` on `F`. -/
theorem glueThetaMap_eq_sum (p : (linFamDom SF) 0) (hp : p ∈ linFamU SF (glA0 hG)) :
    glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG p =
      ∑ k, glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0
        (glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 p.2 -
          Neck.piHatSc 2 δ h0 hmono isCutoff_stdCutoff
            (p.1, glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 p.2)) := by
  obtain ⟨a, y⟩ := p
  change ‖a‖ < glA0 hG at hp
  by_cases h : GlueSmall hG a
  · have ha2 : ‖a‖ < 1 / 2 := lt_of_lt_of_le h.2 (glA0_le_half hG)
    have e : ∀ k, glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 y -
        Neck.piHatSc 2 δ h0 hmono isCutoff_stdCutoff
          (a, glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 y) =
        nodePairF δ h0 hmono 0 k (glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
          (glNodeX A) (glNodeY A) 0 y.1) := fun k => by
      rw [piHatSc_of_ne δ h0 hmono _ h.1 ha2, glPairOp_apply,
        nodePairF_glTheta δ h0 hmono isCutoff_stdCutoff (Neck.two_le_glLength h.1 ha2)]
    simp only [e]
    rw [glueThetaMap, dif_pos h]
    let ι : SF 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
      ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) 0).subtypeL
    apply (show Function.Injective ι from Subtype.val_injective)
    rw [map_sub, map_sum]
    change y.1 + (1 : ℝ) • glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (glNodeX A) (glNodeY A) 0 y.1 - y.1 =
      ∑ k, glReins δ h0 hmono (glSigma_spec hG).1 0 k (nodePairF δ h0 hmono 0 k
        (glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0
          y.1))
    rw [sum_glReins_nodePairF δ h0 hmono (glSigma_spec hG).1 _
      (isFar_glTheta (glNodeX_ne_glNodeY A) (fun j => by linarith [glA0_spec_three hG h.1 h.2 j]) _)
      fun j k hx hy => glTheta_other hx hy _ _, one_smul, add_sub_cancel_left]
  · have ha : a = 0 := by
      by_contra ha; exact h ⟨ha, hp⟩
    subst ha
    rw [glueThetaMap, dif_neg h]
    simp only [Neck.piHatSc_zero, sub_self, map_zero, Finset.sum_const_zero]

/-- **`MemoirTheorem250Two` gives `GlueThetaScSmooth`**: Theorem 2.50(2) (the sc-smoothness of
`(a, ξ) ↦ π̂_a ξ` on `B_{1/2} ⊕ F`, cut-off `stdCutoff`) implies the sc-smoothness of
`(a, ξ) ↦ (1 - π̂_a) ξ` on `{|a| < a₀} ⊂ ℂ ⊕ fibScN`.  By `glueThetaMap_eq_sum` the map is
`∑_k L_k (P_k ξ - π̂_a P_k ξ)`, with `P_k`, `L_k` sc-operators; the chain rule, the sum rule and
`{|a| < a₀} ⊂ B_{1/2}` (`glA0_le_half`) conclude. -/
theorem glueTheta_of_memoirTheorem250Two
    (hT : Neck.MemoirTheorem250Two δ h0 hmono isCutoff_stdCutoff) :
    GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG := by
  have hU : IsScDomain (linFamDom SF) (linFamU SF (glA0 hG)) := isScDomain_linFamU
  have hV : IsScDomain ((ScBanach.const ℂ).prod (Neck.scFHat 2 δ h0 hmono))
      {p | ‖p.1‖ < 1 / 2} := isScDomain_linFamU
  have hk : ∀ k, IsScSmooth (linFamU SF (glA0 hG)) fun p : (linFamDom SF) 0 =>
      glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0
        (glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 p.2 -
          Neck.piHatSc 2 δ h0 hmono isCutoff_stdCutoff
            (p.1, glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 p.2)) := fun k => by
    have hP : IsScSmooth (linFamU SF (glA0 hG)) fun p : (linFamDom SF) 0 =>
        glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 p.2 :=
      ((glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k).comp
        ((ScBanach.const ℂ).prodSndOp SF)).isScSmooth hU
    have hfst : IsScSmooth (linFamU SF (glA0 hG)) fun p : (linFamDom SF) 0 => p.1 :=
      ((ScBanach.const ℂ).prodFstOp SF).isScSmooth hU
    have hpi := hT.comp hU hV (hfst.scPair hU hP)
      fun p hp => lt_of_lt_of_le hp (glA0_le_half hG)
    have hsub := hP.sub hU hpi
    exact ((glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k).isScSmooth (isScDomain_univ _)).comp hU
      (isScDomain_univ _) hsub (mapsTo_univ _ _)
  exact (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k).congr hU fun p hp =>
    (glueThetaMap_eq_sum J hsm G δ h0 hmono hA hδ hδ0 hG p hp).symm

end Ops

/-! ## 5. Propositions 4.7, 4.8, 4.11, 4.23, 4.25 from Theorem 2.50(2) -/

section Props

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **Memoir Proposition 4.11, p. 106, at the nodal constant map**, from `GlueKScSmooth` and
Theorem 2.50(2): the hat gluing part `(a, η) ↦ D η + K_a η` and the hat anti-gluing part
`(a, η) ↦ (1 - π̂_a)(D η + K_a η)` are sc-smooth on `{|a| < a₀} ⊂ ℂ ⊕ E`. -/
theorem memoir_proposition_4_11_glue_of_250 (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hT : Neck.MemoirTheorem250Two δ h0 hmono isCutoff_stdCutoff) :
    IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (glueXi J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
      IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG)
        (glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG ∘ gluePair J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_11_glue J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (glueTheta_of_memoirTheorem250Two J hsm G δ h0 hmono hA hδ hδ0 hG hT)

/-- **The filled section is sc-smooth**, from `GlueKScSmooth` and Theorem 2.50(2). -/
theorem isScSmooth_fGlue_of_250 (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hT : Neck.MemoirTheorem250Two δ h0 hmono isCutoff_stdCutoff) :
    IsScSmooth (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  isScSmooth_fGlue J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (glueTheta_of_memoirTheorem250Two J hsm G δ h0 hmono hA hδ hδ0 hG hT)

/-- Bullet (3) of Proposition 4.23 at a parameter `a₀ ≠ 0`, from `GlueKScSmooth` and
Theorem 2.50(2). -/
theorem glueCompactAt_of_ne_of_250 (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hT : Neck.MemoirTheorem250Two δ h0 hmono isCutoff_stdCutoff) {a₀ : ℂ} (ha : a₀ ≠ 0)
    (ha0 : ‖a₀‖ < glA0 hG) :
    LinFamCompactAt (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG) (glA0 hG) a₀ :=
  glueCompactAt_of_ne J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (glueTheta_of_memoirTheorem250Two J hsm G δ h0 hmono hA hδ hδ0 hG hT) ha ha0

/-- **Memoir Proposition 4.7, p. 102, near the nodal constant map**, from `GlueKScSmooth` and
Theorem 2.50(2). -/
theorem memoir_proposition_4_7_glue_of_250 (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hT : Neck.MemoirTheorem250Two δ h0 hmono isCutoff_stdCutoff) :
    Prop_4_7 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_7_glue J hsm G δ h0 hmono hA hδ hδ0 hG
    (isScSmooth_fGlue_of_250 J hsm G δ h0 hmono hA hδ hδ0 hG hK hT)

/-- **Memoir Proposition 4.23, p. 118, near the nodal constant map**, with `A = ℂ × 0`,
`H = 0 × secScN`, from `GlueKScSmooth`, Theorem 2.50(2) and `GlueCompactZero`. -/
theorem memoir_proposition_4_23_glue_of_250 (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hT : Neck.MemoirTheorem250Two δ h0 hmono isCutoff_stdCutoff)
    (hZ : GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_23 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
      (linFamA SE) (linFamH SE) (isScSmooth_fGlue_of_250 J hsm G δ h0 hmono hA hδ hδ0 hG hK hT) :=
  memoir_proposition_4_23_glue J hsm G δ h0 hmono hA hδ hδ0 hG _ hK
    (glueTheta_of_memoirTheorem250Two J hsm G δ h0 hmono hA hδ hδ0 hG hT) hZ

/-- **Memoir Proposition 4.25, p. 121, near the nodal constant map**, from `GlueKScSmooth` and
Theorem 2.50(2). -/
theorem memoir_proposition_4_25_glue_of_250 (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hT : Neck.MemoirTheorem250Two δ h0 hmono isCutoff_stdCutoff) :
    Prop_4_25 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
      (linFamA SE) (linFamH SE) :=
  memoir_proposition_4_25_glue J hsm G δ h0 hmono hA hδ hδ0 hG
    (isScSmooth_fGlue_of_250 J hsm G δ h0 hmono hA hδ hδ0 hG hK hT)

/-- **Memoir Proposition 4.8, p. 104, in the coordinates `(a, η)` near the nodal constant map**,
from `GlueKScSmooth`, Theorem 2.50(2) and `GlueCompactZero` (Proposition 5.5). -/
theorem memoir_proposition_4_8_glue_of_250 (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hT : Neck.MemoirTheorem250Two δ h0 hmono isCutoff_stdCutoff)
    (hZ : GlueCompactZero J hsm G δ h0 hmono hA hδ hδ0 hG) :
    Prop_4_8 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  memoir_proposition_4_8_glue J hsm G δ h0 hmono hA hδ hδ0 hG hK
    (glueTheta_of_memoirTheorem250Two J hsm G δ h0 hmono hA hδ hδ0 hG hT) hZ

end Props

end GWMemoir
