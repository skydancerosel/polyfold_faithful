import GWMemoir.NTSpliceFar
import GWMemoir.SaSpliceCore

/-!
# The node pair and the reinsertion at a node pair of any nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the space
`E = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)` and the total gluing, pp. 45–51) and
§3.1 (p. 66), at a constant map of a nodal surface `X`; the generalization of
`GWMemoir.SaSpliceOps` (`nodePairE`, `saIns`) from the two necks of `twoSpheres` to any two necks
`jx ≠ jy` of an atlas of `X`.

* `ntPairE jx jy n k`: the node pair `(c, r⁺, r⁻)` of the necks `jx`, `jy`, coordinate `k`,
  level `n`; `ntIns jx jy hσ n k`: the reinsertion `L_k`, `0` on the disc blocks and on the other
  necks.  Both commute with the inclusions (`ntPairE_incl`, `ntIns_incl`).
* `ntPairE_ntIns_self`, `ntPairE_ntIns_other`, **`ntPairE_ntIns_disj`**: the node pair of a
  reinsertion; for a pair of necks disjoint from `{jx, jy}` it is `0`.
* **`ntAnti_ntIns`**: for `R/2 ≥ σ + 3` the anti-gluing does not see the reinsertion.
* **`ntIns_mem_sectionSpace`**: under `NTGlueCharts` and when `{node jx, node jy}` is a union of
  nodal pairs, the reinsertion is the plateau tuple of `c e_k` plus a far tuple, so it lies in
  `H^{3,δ₀}_c` once `σ` lies beyond the closed discs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 IsCutoff shH reflH mulHL Van van_shH van_reflH van_mulHL glLength glTwist)

/-! ## 1. The node pair and the reinsertion -/

section Ins

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {σ : ℝ} (hσ : 0 ≤ σ)
  (jx jy : Fin A.nn) (n : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **The node pair of the necks `(jx, jy)`**, level `n`, coordinate `k`: the constant `c` of
`jx` and the remainders `r⁺ = w_{jx,k}`, `r⁻(s', t') = w_{jy,k}(-s', -t')`. -/
def ntPairE : (blocks A δ h0 hmono) n →L[ℝ]
    ℝ × (Neck.scHalfPosOff 3 δ h0 hmono) n × (Neck.scHalfNegOff 3 δ h0 hmono) n :=
  (neckCL δ h0 hmono n (jx, k)).prod
    (((Neck.qPo 3 δ h0 hmono n).comp (neckWL δ h0 hmono n (jx, k))).prod
      ((Neck.qNo 3 δ h0 hmono n).comp ((reflH 0 0).comp (neckWL δ h0 hmono n (jy, k)))))

/-- The neck block `(j, k')` of the reinsertion of coordinate `k` at `(jx, jy)`. -/
def ntInsBlk (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (Neck.scPair δ h0 hmono) n →L[ℝ] (Neck.scCylC δ h0 hmono) n :=
  if jk.2 = k then
    (if jk.1 = jx then saLamX δ h0 hmono hσ n
    else if jk.1 = jy then saLamY δ h0 hmono hσ n
    else 0)
  else 0

/-- **The reinsertion `L_k` at `(jx, jy)`** on level `n`, `0` on the disc blocks and on the
other necks. -/
def ntIns : (Neck.scPair δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (0 : (Neck.scPair δ h0 hmono) n →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun jk => ntInsBlk δ h0 hmono hσ jx jy n k jk)

lemma ntIns_fst (x : (Neck.scPair δ h0 hmono) n) : (ntIns δ h0 hmono hσ jx jy n k x).1 = 0 :=
  rfl

lemma ntIns_x (x : (Neck.scPair δ h0 hmono) n) :
    (ntIns δ h0 hmono hσ jx jy n k x).2 (jx, k) = saLamX δ h0 hmono hσ n x := by
  change ntInsBlk δ h0 hmono hσ jx jy n k (jx, k) x = _
  rw [ntInsBlk, if_pos rfl, if_pos rfl]

lemma ntIns_y (hxy : jx ≠ jy) (x : (Neck.scPair δ h0 hmono) n) :
    (ntIns δ h0 hmono hσ jx jy n k x).2 (jy, k) = saLamY δ h0 hmono hσ n x := by
  change ntInsBlk δ h0 hmono hσ jx jy n k (jy, k) x = _
  rw [ntInsBlk, if_pos rfl, if_neg (Ne.symm hxy), if_pos rfl]

lemma ntIns_other {j : Fin A.nn} {k' : Fin (Module.finrank ℝ E)}
    (h : ¬ (k' = k ∧ (j = jx ∨ j = jy))) (x : (Neck.scPair δ h0 hmono) n) :
    (ntIns δ h0 hmono hσ jx jy n k x).2 (j, k') = 0 := by
  change ntInsBlk δ h0 hmono hσ jx jy n k (j, k') x = _
  rw [ntInsBlk]
  by_cases hk : k' = k
  · rw [if_pos hk]
    have hx : j ≠ jx := fun hx => h ⟨hk, Or.inl hx⟩
    have hy : j ≠ jy := fun hy => h ⟨hk, Or.inr hy⟩
    rw [if_neg hx, if_neg hy]; rfl
  · rw [if_neg hk]; rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma nt_blocks_incl_snd (m : ℕ) (x : (blocks A δ h0 hmono) (m + 1))
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ((blocks A δ h0 hmono).incl m x).2 jk = (Neck.scCylC δ h0 hmono).incl m (x.2 jk) :=
  rfl

/-- The reinsertion commutes with the inclusions. -/
theorem ntIns_incl (hxy : jx ≠ jy) (m : ℕ) (x : (Neck.scPair δ h0 hmono) (m + 1)) :
    (blocks A δ h0 hmono).incl m (ntIns δ h0 hmono hσ jx jy (m + 1) k x) =
      ntIns δ h0 hmono hσ jx jy m k ((Neck.scPair δ h0 hmono).incl m x) := by
  refine Prod.ext ?_ (funext fun ⟨j, k'⟩ => ?_)
  · change ((finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) =>
      Neck.scCyl δ h0 hmono).incl m) 0 = 0
    exact map_zero _
  rw [nt_blocks_incl_snd]
  by_cases hk : k' = k
  · subst hk
    by_cases hx : j = jx
    · subst hx
      rw [ntIns_x, ntIns_x, saLamX_incl]
    by_cases hy : j = jy
    · subst hy
      rw [ntIns_y _ _ _ _ _ _ _ _ hxy, ntIns_y _ _ _ _ _ _ _ _ hxy, saLamY_incl]
    · have h : ¬ (k' = k' ∧ (j = jx ∨ j = jy)) := by tauto
      rw [ntIns_other δ h0 hmono hσ jx jy _ _ h, ntIns_other δ h0 hmono hσ jx jy _ _ h, map_zero]
  · have h : ¬ (k' = k ∧ (j = jx ∨ j = jy)) := fun h' => hk h'.1
    rw [ntIns_other δ h0 hmono hσ jx jy _ _ h, ntIns_other δ h0 hmono hσ jx jy _ _ h, map_zero]

/-- The reinsertion on level `n` agrees with level `0` along the inclusions. -/
theorem ntIns_toBase (hxy : jx ≠ jy) (x : (Neck.scPair δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (ntIns δ h0 hmono hσ jx jy n k x) =
      ntIns δ h0 hmono hσ jx jy 0 k ((Neck.scPair δ h0 hmono).toBase n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (blocks A δ h0 hmono).toBase n
        ((blocks A δ h0 hmono).incl n (ntIns δ h0 hmono hσ jx jy (n + 1) k x)) = _
    rw [ntIns_incl δ h0 hmono hσ jx jy k hxy, ih]
    rfl

/-- The node pair commutes with the inclusions. -/
theorem ntPairE_incl (m : ℕ) (y : (blocks A δ h0 hmono) (m + 1)) :
    (Neck.scPair δ h0 hmono).incl m (ntPairE δ h0 hmono jx jy (m + 1) k y) =
      ntPairE δ h0 hmono jx jy m k ((blocks A δ h0 hmono).incl m y) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change Neck.qPo 3 δ h0 hmono m ((Neck.scCyl δ h0 hmono).incl m
        (neckWL δ h0 hmono (m + 1) (jx, k) y)) =
      Neck.qPo 3 δ h0 hmono m (neckWL δ h0 hmono m (jx, k)
        ((blocks A δ h0 hmono).incl m y))
    exact congrArg _ (valCLM_injective rfl)
  · change Neck.qNo 3 δ h0 hmono m ((Neck.scCyl δ h0 hmono).incl m
        (reflH 0 0 (neckWL δ h0 hmono (m + 1) (jy, k) y))) =
      Neck.qNo 3 δ h0 hmono m (reflH 0 0 (neckWL δ h0 hmono m (jy, k)
        ((blocks A δ h0 hmono).incl m y)))
    exact congrArg _ (valCLM_injective rfl)

/-! ### The node pair of the reinsertion -/

lemma ntPairE_ntIns_self (hxy : jx ≠ jy) (x : (Neck.scPair δ h0 hmono) n) :
    ntPairE δ h0 hmono jx jy n k (ntIns δ h0 hmono hσ jx jy n k x) =
      (x.1, Neck.qPo 3 δ h0 hmono n (saLX δ h0 hmono hσ n x.2.1 - x.1 • saEP δ h0 hmono hσ n),
        Neck.qNo 3 δ h0 hmono n
          (reflH 0 0 (saLY δ h0 hmono hσ n x.2.2 - x.1 • saEP δ h0 hmono hσ n))) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change ((ntIns δ h0 hmono hσ jx jy n k x).2 (jx, k)).1 = x.1
    rw [ntIns_x]; rfl
  · change Neck.qPo 3 δ h0 hmono n ((ntIns δ h0 hmono hσ jx jy n k x).2 (jx, k)).2 = _
    rw [ntIns_x]; rfl
  · change Neck.qNo 3 δ h0 hmono n
      (reflH 0 0 ((ntIns δ h0 hmono hσ jx jy n k x).2 (jy, k)).2) = _
    rw [ntIns_y _ _ _ _ _ _ _ _ hxy]; rfl

/-- **The node pair of a reinsertion vanishes** at every pair of necks `(jx', jy')` and
coordinate `k'` at which the reinsertion has no block. -/
lemma ntPairE_ntIns_zero {jx' jy' : Fin A.nn} {k' : Fin (Module.finrank ℝ E)}
    (hx : ¬ (k' = k ∧ (jx' = jx ∨ jx' = jy))) (hy : ¬ (k' = k ∧ (jy' = jx ∨ jy' = jy)))
    (x : (Neck.scPair δ h0 hmono) n) :
    ntPairE δ h0 hmono jx' jy' n k' (ntIns δ h0 hmono hσ jx jy n k x) = 0 := by
  have ex := ntIns_other δ h0 hmono hσ jx jy n k hx x
  have ey := ntIns_other δ h0 hmono hσ jx jy n k hy x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change ((ntIns δ h0 hmono hσ jx jy n k x).2 (jx', k')).1 = 0
    rw [ex]; rfl
  · change Neck.qPo 3 δ h0 hmono n ((ntIns δ h0 hmono hσ jx jy n k x).2 (jx', k')).2 = 0
    rw [ex]; exact map_zero _
  · change Neck.qNo 3 δ h0 hmono n
      (reflH 0 0 ((ntIns δ h0 hmono hσ jx jy n k x).2 (jy', k')).2) = 0
    rw [ey]
    change Neck.qNo 3 δ h0 hmono n (reflH 0 0 0) = 0
    rw [map_zero, map_zero]

/-- For another coordinate the node pair of the reinsertion is `0`. -/
lemma ntPairE_ntIns_other {k' : Fin (Module.finrank ℝ E)} (hk : k' ≠ k)
    (x : (Neck.scPair δ h0 hmono) n) :
    ntPairE δ h0 hmono jx jy n k' (ntIns δ h0 hmono hσ jx jy n k x) = 0 :=
  ntPairE_ntIns_zero δ h0 hmono hσ jx jy n k (fun h => hk h.1) (fun h => hk h.1) x

/-- **At a pair of necks disjoint from `{jx, jy}` the node pair of the reinsertion is `0`.** -/
lemma ntPairE_ntIns_disj {jx' jy' : Fin A.nn} (hx : jx' ≠ jx ∧ jx' ≠ jy)
    (hy : jy' ≠ jx ∧ jy' ≠ jy) (k' : Fin (Module.finrank ℝ E)) (x : (Neck.scPair δ h0 hmono) n) :
    ntPairE δ h0 hmono jx' jy' n k' (ntIns δ h0 hmono hσ jx jy n k x) = 0 :=
  ntPairE_ntIns_zero δ h0 hmono hσ jx jy n k (fun h => h.2.elim hx.1 hx.2)
    (fun h => h.2.elim hy.1 hy.2) x

end Ins

/-! ## 2. The anti-gluing does not see the reinsertion -/

section Anti

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) {σ : ℝ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (hσ : 0 ≤ σ)
  (jx jy : Fin A.nn) (k : Fin (Module.finrank ℝ E))

/-- **The anti-gluing does not see the reinsertion**: for `R/2 ≥ σ + 3`,
`⊖_a(P_k(L_k x)) = ⊖_a x`. -/
theorem ntAnti_ntIns (hxy : jx ≠ jy) (hR : σ + 3 ≤ R / 2) (x : (Neck.scPair δ h0 hmono) 0) :
    (Neck.Phi δ h0 hmono hβ hR2 ϑ 0
      (ntPairE δ h0 hmono jx jy 0 k (ntIns δ h0 hmono hσ jx jy 0 k x))).2 =
      (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 x).2 := by
  obtain ⟨c, p, r⟩ := x
  obtain ⟨u, rfl⟩ : ∃ u : H0, Neck.qPo 3 δ h0 hmono 0 u = p := Submodule.mkQ_surjective _ p
  obtain ⟨w, rfl⟩ : ∃ w : H0, Neck.qNo 3 δ h0 hmono 0 w = r := Submodule.mkQ_surjective _ r
  have hX : Van (Ioi (σ + 1)) (valCLM _ _ ((saLX δ h0 hmono hσ 0 (Neck.qPo 3 δ h0 hmono 0 u) -
      c • saEP δ h0 hmono hσ 0) - u)) := by
    rw [saLX_mk]
    have e : (mulHL _ (mult_reinsCut σ (3 + 0)) u - c • saEP δ h0 hmono hσ 0) - u =
        (mulHL _ (mult_reinsCut σ (3 + 0)) u - u) + -(c • saEP δ h0 hmono hσ 0) := by abel
    rw [e, map_add, map_neg, map_smul]
    exact Neck.van_add (van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) u)
      (Neck.van_neg (Neck.van_smul c (van_saEP hσ δ h0 hmono 0)))
  have hY : Van (Iio (-σ - 1)) (valCLM _ _ (reflH 0 0 (saLY δ h0 hmono hσ 0
      (Neck.qNo 3 δ h0 hmono 0 w) - c • saEP δ h0 hmono hσ 0) - w)) := by
    rw [saLY_mk]
    have e : reflH 0 0 (mulHL _ (mult_reinsCut σ (3 + 0)) (reflH 0 0 w) -
        c • saEP δ h0 hmono hσ 0) - w = reflH 0 0 ((mulHL _ (mult_reinsCut σ (3 + 0))
          (reflH 0 0 w) - reflH 0 0 w) + -(c • saEP δ h0 hmono hσ 0)) := by
      rw [map_add, map_sub, map_neg, map_sub, Neck.reflH_reflH]; abel
    rw [e]
    refine van_reflH ?_ 0 0 fun s hs => by
      rw [mem_Iio] at hs; change σ + 1 < 0 - s; linarith
    rw [map_add, map_neg, map_smul]
    exact Neck.van_add (van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) _)
      (Neck.van_neg (Neck.van_smul c (van_saEP hσ δ h0 hmono 0)))
  have e := congrArg (fun z => (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 z).2)
    (ntPairE_ntIns_self δ h0 hmono hσ jx jy 0 k hxy
      (c, Neck.qPo 3 δ h0 hmono 0 u, Neck.qNo 3 δ h0 hmono 0 w))
  refine e.trans ?_
  exact Prod.ext (congrArg₂ (· + ·) (saTP_eq δ h0 hmono hR2 (by linarith) hX)
      (saTN_eq δ h0 hmono hR2 (by linarith) hY))
    (congrArg₂ (· + ·) (saBP_eq δ h0 hmono hβ hR2 (by linarith) hX)
      (saBN_eq δ h0 hmono hβ hR2 ϑ (by linarith) hY))

end Anti

/-! ## 3. The reinsertion lies in `H^{3,δ₀}_c` -/

section Mem

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {σ : ℝ} (hσ : 0 ≤ σ)
  {jx jy : Fin A.nn} (hxy : jx ≠ jy) (k : Fin (Module.finrank ℝ E))

include hxy in
/-- **The reinsertion is the plateau tuple of `c e_k` plus a far tuple.** -/
theorem ntIns_sub_far (x : (Neck.scPair δ h0 hmono) 0) :
    NTFarTup A δ h0 hmono σ (ntIns δ h0 hmono hσ jx jy 0 k x -
      x.1 • ntPlTup A δ h0 hmono jx jy hσ (Module.finBasis ℝ E k)) := by
  refine ⟨?_, fun ⟨j, k'⟩ => ?_⟩
  · change (ntIns δ h0 hmono hσ jx jy 0 k x).1 -
      x.1 • (ntPlTup A δ h0 hmono jx jy hσ (Module.finBasis ℝ E k)).1 = 0
    rw [ntIns_fst]
    simp [ntPlTup]
  have eb : (ntIns δ h0 hmono hσ jx jy 0 k x -
      x.1 • ntPlTup A δ h0 hmono jx jy hσ (Module.finBasis ℝ E k)).2 (j, k') =
      (ntIns δ h0 hmono hσ jx jy 0 k x).2 (j, k') -
        x.1 • (ntPlTup A δ h0 hmono jx jy hσ (Module.finBasis ℝ E k)).2 (j, k') := rfl
  rw [eb, ntPlTup_snd]
  by_cases hj : (j, k').1 = jx ∨ (j, k').1 = jy
  · rw [if_pos hj]
    change (j = jx ∨ j = jy) at hj
    change (_ : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) - x.1 • (crd k' (Module.finBasis ℝ E k),
      -(crd k' (Module.finBasis ℝ E k)) • toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (isTest_saEPsi hσ)) ∈ {z | z.1 = 0 ∧ Van (Iic σ) (H.val z.2)}
    rw [crd_finBasis]
    by_cases hk : k' = k
    · rw [if_pos hk]
      subst hk
      have key : ∀ w : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0),
          ((x.1, w - x.1 • saEP δ h0 hmono hσ 0) : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) -
            x.1 • ((1 : ℝ), -(1 : ℝ) • saEP δ h0 hmono hσ 0) = (0, w) := fun w => by
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_sub, Prod.smul_snd, neg_smul, one_smul, smul_neg]
          abel
      rcases hj with rfl | rfl
      · rw [ntIns_x, saLamX_apply]
        erw [key]
        exact ⟨rfl, van_saLX δ h0 hmono hσ 0 _⟩
      · rw [ntIns_y _ _ _ _ _ _ _ _ hxy, saLamY_apply]
        erw [key]
        exact ⟨rfl, van_saLY δ h0 hmono hσ 0 _⟩
    · rw [if_neg hk, ntIns_other δ h0 hmono hσ jx jy 0 k (fun h => hk h.1) x]
      simp only [neg_zero, zero_smul]
      have e0 : ((0 : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) -
          x.1 • ((0 : ℝ), (0 : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)))) = 0 := by simp
      erw [e0]
      exact ⟨rfl, by
        change Van (Iic σ) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) 0)
        rw [map_zero]; exact Neck.van_zero _⟩
  · rw [if_neg hj, ntIns_other δ h0 hmono hσ jx jy 0 k (fun h => hj h.2) x]
    have e0 : ((0 : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) -
        x.1 • (0 : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))) = 0 := by simp
    erw [e0]
    exact ⟨rfl, by
      change Van (Iic σ) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) 0)
      rw [map_zero]; exact Neck.van_zero _⟩

variable (hN : NTGlueCharts A) (hX : ChartsOnto X)

include hxy hN hX in
/-- **The reinsertion at `(jx, jy)` lies in `H^{3,δ₀}_c`** when `σ` lies beyond the closed discs
and `{node jx, node jy}` is a union of nodal pairs. -/
theorem ntIns_mem_sectionSpace (hP : NTPairClosed A jx jy) {σ₁ : ℝ} (hσ₁ : ntFarBound A σ₁)
    (hσj : ∀ j, σ₁ + 1 ≤ σ + A.s0 j) (hσ1 : 1 ≤ σ) (x : (Neck.scPair δ h0 hmono) 0) :
    ntIns δ h0 hmono hσ jx jy 0 k x ∈ sectionSpace A δ h0 hmono := by
  have e : ntIns δ h0 hmono hσ jx jy 0 k x =
      x.1 • ntPlTup A δ h0 hmono jx jy hσ (Module.finBasis ℝ E k) +
        (ntIns δ h0 hmono hσ jx jy 0 k x -
          x.1 • ntPlTup A δ h0 hmono jx jy hσ (Module.finBasis ℝ E k)) :=
    (add_sub_cancel _ _).symm
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
      (nt_plTup_mem_sectionsSub hN hX hσ₁ (fun j => by linarith [hσj j]) hσ1 hxy hP _)))
    (nt_mem_sectionSpace_of_far hN hX hσ₁ hσj (ntIns_sub_far hσ hxy k x))

end Mem

end GWMemoir
