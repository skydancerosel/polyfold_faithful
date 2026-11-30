import GWMemoir.SaSplicePlat
import GWMemoir.SaSecLem317

/-!
# The node pair and its reinsertion as sc-operators of `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the space
`E = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)`, pp. 49–50) and §3.1 (p. 66), at the constant
map `u ≡ q` from two spheres joined at a node (`twoSpheres`).

For every coordinate `k`:
* `P_k = saPairOp k : H^{3,δ₀}_c → E`, the node pair `nodePairE`: the common constant `c` and
  the classes of the remainders of the necks at `inl e₂` and `inr e₂` (the latter reflected);
* `L_k = saInsOp k : E → H^{3,δ₀}_c`, the reinsertion: for `x = (c, [u⁺], [u⁻])` the constant `c`
  at both necks and the remainders `χ u⁺ - c (β - χ)` at `inl e₂`,
  `χ u⁻(-s, -t) - c (β - χ)` at `inr e₂`, with `χ(s) = β(s - σ)` and `β` the smooth transition
  of the neck representatives.  The section it represents is `χ (c + u^±)` near the node: the
  constant `c` at the nodal point, carried by `s ≥ σ` in the necks.

Both are sc-operators and neither depends on a gluing parameter.

* `saIns_mem_sectionSpace`: the reinsertion is the plateau tuple of `c e_k` plus a far tuple, so
  it lies in `H^{3,δ₀}_c` once `σ` lies beyond the closed discs.
* `nodePairE_saIns`: the node pair of the reinsertion of `x` is `x` up to a term carried by
  `s ≤ σ + 1` (resp. `s ≥ -σ - 1`) (`saIns_pair_sub`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 IsCutoff shH reflH mulHL Van van_shH van_reflH van_mulHL glLength glTwist)

/-! ## 1. The lifts of `ℝ^± × S¹` into the neck blocks -/

section Lifts

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ)

include hσ in
/-- `[u⁺] ↦ χ u⁺` from `H^{3+n,δ_n}(ℝ⁺ × S¹)` to the neck blocks; well defined since `χ = 0` on
`s ≤ σ`. -/
def saLX : (Neck.scHalfPosOff 3 δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (Neck.LPo 3 δ h0 hmono n).liftQL (mulHL _ (mult_reinsCut σ (3 + n))) fun u hu =>
    Neck.eq_zero_of_van_univ (van_mulHL (Neck.memLo.1 hu) _ fun s _ hs => reinsCut_zero (by
      simp only [mem_Ioi, not_lt] at hs; linarith))

include hσ in
/-- `[u⁻] ↦ χ u⁻(-s, -t)` from `H^{3+n,δ_n}(ℝ⁻ × S¹)` to the neck blocks. -/
def saLY : (Neck.scHalfNegOff 3 δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (Neck.LNo 3 δ h0 hmono n).liftQL ((mulHL _ (mult_reinsCut σ (3 + n))).comp (reflH 0 0))
    fun u hu => Neck.eq_zero_of_van_univ (van_mulHL (I := Ioi 0)
      (van_reflH (Neck.memLo.1 hu) 0 0 fun s hs => by
        simp only [mem_Ioi] at hs; simp only [mem_Iio]; linarith) _
      fun s _ hs => reinsCut_zero (by simp only [mem_Ioi, not_lt] at hs; linarith))

/-- `β - χ` in `H^{3+n,δ_n}`. -/
def saEP : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  toH (3 + n) (Neck.δ_nonneg δ h0 hmono n) (isTest_saEPsi hσ)

lemma saLX_mk (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    saLX δ h0 hmono hσ n (Neck.qPo 3 δ h0 hmono n u) = mulHL _ (mult_reinsCut σ (3 + n)) u := rfl

lemma saLY_mk (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    saLY δ h0 hmono hσ n (Neck.qNo 3 δ h0 hmono n u) =
      mulHL _ (mult_reinsCut σ (3 + n)) (reflH 0 0 u) := rfl

lemma saLX_incl (m : ℕ) (p : (Neck.scHalfPosOff 3 δ h0 hmono) (m + 1)) :
    (Neck.scCyl δ h0 hmono).incl m (saLX δ h0 hmono hσ (m + 1) p) =
      saLX δ h0 hmono hσ m ((Neck.scHalfPosOff 3 δ h0 hmono).incl m p) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qPo 3 δ h0 hmono (m + 1) a = p := Submodule.mkQ_surjective _ p
  exact valCLM_injective rfl

lemma saLY_incl (m : ℕ) (p : (Neck.scHalfNegOff 3 δ h0 hmono) (m + 1)) :
    (Neck.scCyl δ h0 hmono).incl m (saLY δ h0 hmono hσ (m + 1) p) =
      saLY δ h0 hmono hσ m ((Neck.scHalfNegOff 3 δ h0 hmono).incl m p) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qNo 3 δ h0 hmono (m + 1) a = p := Submodule.mkQ_surjective _ p
  exact valCLM_injective rfl

lemma saEP_incl (m : ℕ) :
    (Neck.scCyl δ h0 hmono).incl m (saEP δ h0 hmono hσ (m + 1)) = saEP δ h0 hmono hσ m :=
  valCLM_injective rfl

lemma van_saLX (p : (Neck.scHalfPosOff 3 δ h0 hmono) n) :
    Van (Iic σ) (valCLM _ _ (saLX δ h0 hmono hσ n p)) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qPo 3 δ h0 hmono n a = p := Submodule.mkQ_surjective _ p
  rw [saLX_mk]
  exact van_mulHL_of_zero _ (fun s hs => reinsCut_zero hs) _

lemma van_saLY (p : (Neck.scHalfNegOff 3 δ h0 hmono) n) :
    Van (Iic σ) (valCLM _ _ (saLY δ h0 hmono hσ n p)) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qNo 3 δ h0 hmono n a = p := Submodule.mkQ_surjective _ p
  rw [saLY_mk]
  exact van_mulHL_of_zero _ (fun s hs => reinsCut_zero hs) _

end Lifts

/-! ## 2. The reinsertion on the blocks -/

section Ins

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {σ : ℝ} (hσ : 0 ≤ σ)
  (n : ℕ) (k : Fin (Module.finrank ℝ E))

/-- The block of the neck at `inl e₂`: `(c, χ u⁺ - c (β - χ))`. -/
def saLamX : (Neck.scPair δ h0 hmono) n →L[ℝ] (Neck.scCylC δ h0 hmono) n :=
  (Neck.prC δ h0 hmono n).prod ((saLX δ h0 hmono hσ n).comp (Neck.prP δ h0 hmono n) -
    (Neck.prC δ h0 hmono n).smulRight (saEP δ h0 hmono hσ n))

/-- The block of the neck at `inr e₂`: `(c, χ u⁻(-s, -t) - c (β - χ))`. -/
def saLamY : (Neck.scPair δ h0 hmono) n →L[ℝ] (Neck.scCylC δ h0 hmono) n :=
  (Neck.prC δ h0 hmono n).prod ((saLY δ h0 hmono hσ n).comp (Neck.prN δ h0 hmono n) -
    (Neck.prC δ h0 hmono n).smulRight (saEP δ h0 hmono hσ n))

lemma saLamX_apply (x : (Neck.scPair δ h0 hmono) n) :
    saLamX δ h0 hmono hσ n x =
      (x.1, saLX δ h0 hmono hσ n x.2.1 - x.1 • saEP δ h0 hmono hσ n) := rfl

lemma saLamY_apply (x : (Neck.scPair δ h0 hmono) n) :
    saLamY δ h0 hmono hσ n x =
      (x.1, saLY δ h0 hmono hσ n x.2.2 - x.1 • saEP δ h0 hmono hσ n) := rfl

variable (A) in
/-- The neck block `(j, k')` of the reinsertion of coordinate `k`. -/
def saInsBlk (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (Neck.scPair δ h0 hmono) n →L[ℝ] (Neck.scCylC δ h0 hmono) n :=
  if jk.2 = k then
    (if jk.1 = glNodeX A then saLamX δ h0 hmono hσ n
    else if jk.1 = glNodeY A then saLamY δ h0 hmono hσ n
    else 0)
  else 0

variable (A) in
/-- **The reinsertion `L_k`** on level `n`: `E_n → ` blocks, `0` on the disc blocks. -/
def saIns : (Neck.scPair δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (0 : (Neck.scPair δ h0 hmono) n →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun jk => saInsBlk A δ h0 hmono hσ n k jk)

lemma saIns_fst (x : (Neck.scPair δ h0 hmono) n) : (saIns A δ h0 hmono hσ n k x).1 = 0 := rfl

lemma saIns_x (x : (Neck.scPair δ h0 hmono) n) :
    (saIns A δ h0 hmono hσ n k x).2 (glNodeX A, k) = saLamX δ h0 hmono hσ n x := by
  change saInsBlk A δ h0 hmono hσ n k (glNodeX A, k) x = _
  rw [saInsBlk, if_pos rfl, if_pos rfl]

lemma saIns_y (x : (Neck.scPair δ h0 hmono) n) :
    (saIns A δ h0 hmono hσ n k x).2 (glNodeY A, k) = saLamY δ h0 hmono hσ n x := by
  change saInsBlk A δ h0 hmono hσ n k (glNodeY A, k) x = _
  rw [saInsBlk, if_pos rfl, if_neg (glNodeX_ne_glNodeY A).symm, if_pos rfl]

lemma saIns_other {j : Fin A.nn} {k' : Fin (Module.finrank ℝ E)}
    (h : ¬ (k' = k ∧ (j = glNodeX A ∨ j = glNodeY A))) (x : (Neck.scPair δ h0 hmono) n) :
    (saIns A δ h0 hmono hσ n k x).2 (j, k') = 0 := by
  change saInsBlk A δ h0 hmono hσ n k (j, k') x = _
  rw [saInsBlk]
  by_cases hk : k' = k
  · rw [if_pos hk]
    have hx : j ≠ glNodeX A := fun hx => h ⟨hk, Or.inl hx⟩
    have hy : j ≠ glNodeY A := fun hy => h ⟨hk, Or.inr hy⟩
    rw [if_neg hx, if_neg hy]; rfl
  · rw [if_neg hk]; rfl

lemma saLamX_incl (m : ℕ) (x : (Neck.scPair δ h0 hmono) (m + 1)) :
    (Neck.scCylC δ h0 hmono).incl m (saLamX δ h0 hmono hσ (m + 1) x) =
      saLamX δ h0 hmono hσ m ((Neck.scPair δ h0 hmono).incl m x) := by
  obtain ⟨c, p, r⟩ := x
  refine Prod.ext rfl ?_
  have e1 := map_sub ((Neck.scCyl δ h0 hmono).incl m) (saLX δ h0 hmono hσ (m + 1) p)
    (c • saEP δ h0 hmono hσ (m + 1))
  have e2 := map_smul ((Neck.scCyl δ h0 hmono).incl m) c (saEP δ h0 hmono hσ (m + 1))
  have e3 := saLX_incl δ h0 hmono hσ m p
  have e4 := saEP_incl δ h0 hmono hσ m
  change (Neck.scCyl δ h0 hmono).incl m (saLX δ h0 hmono hσ (m + 1) p -
      c • saEP δ h0 hmono hσ (m + 1)) =
    saLX δ h0 hmono hσ m ((Neck.scHalfPosOff 3 δ h0 hmono).incl m p) - c • saEP δ h0 hmono hσ m
  exact e1.trans (congrArg₂ (· - ·) e3 (e2.trans (congrArg (c • ·) e4)))

lemma saLamY_incl (m : ℕ) (x : (Neck.scPair δ h0 hmono) (m + 1)) :
    (Neck.scCylC δ h0 hmono).incl m (saLamY δ h0 hmono hσ (m + 1) x) =
      saLamY δ h0 hmono hσ m ((Neck.scPair δ h0 hmono).incl m x) := by
  obtain ⟨c, p, r⟩ := x
  refine Prod.ext rfl ?_
  have e1 := map_sub ((Neck.scCyl δ h0 hmono).incl m) (saLY δ h0 hmono hσ (m + 1) r)
    (c • saEP δ h0 hmono hσ (m + 1))
  have e2 := map_smul ((Neck.scCyl δ h0 hmono).incl m) c (saEP δ h0 hmono hσ (m + 1))
  have e3 := saLY_incl δ h0 hmono hσ m r
  have e4 := saEP_incl δ h0 hmono hσ m
  change (Neck.scCyl δ h0 hmono).incl m (saLY δ h0 hmono hσ (m + 1) r -
      c • saEP δ h0 hmono hσ (m + 1)) =
    saLY δ h0 hmono hσ m ((Neck.scHalfNegOff 3 δ h0 hmono).incl m r) - c • saEP δ h0 hmono hσ m
  exact e1.trans (congrArg₂ (· - ·) e3 (e2.trans (congrArg (c • ·) e4)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma blocks_incl_snd (m : ℕ) (x : (blocks A δ h0 hmono) (m + 1))
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ((blocks A δ h0 hmono).incl m x).2 jk = (Neck.scCylC δ h0 hmono).incl m (x.2 jk) :=
  rfl

/-- The reinsertion commutes with the inclusions. -/
theorem saIns_incl (m : ℕ) (x : (Neck.scPair δ h0 hmono) (m + 1)) :
    (blocks A δ h0 hmono).incl m (saIns A δ h0 hmono hσ (m + 1) k x) =
      saIns A δ h0 hmono hσ m k ((Neck.scPair δ h0 hmono).incl m x) := by
  refine Prod.ext ?_ (funext fun ⟨j, k'⟩ => ?_)
  · change ((finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) =>
      Neck.scCyl δ h0 hmono).incl m) 0 = 0
    exact map_zero _
  rw [blocks_incl_snd]
  by_cases hk : k' = k
  · subst hk
    by_cases hx : j = glNodeX A
    · subst hx
      rw [saIns_x, saIns_x, saLamX_incl]
    by_cases hy : j = glNodeY A
    · subst hy
      rw [saIns_y, saIns_y, saLamY_incl]
    · have h : ¬ (k' = k' ∧ (j = glNodeX A ∨ j = glNodeY A)) := by tauto
      rw [saIns_other δ h0 hmono hσ _ _ h, saIns_other δ h0 hmono hσ _ _ h, map_zero]
  · have h : ¬ (k' = k ∧ (j = glNodeX A ∨ j = glNodeY A)) := fun h' => hk h'.1
    rw [saIns_other δ h0 hmono hσ _ _ h, saIns_other δ h0 hmono hσ _ _ h, map_zero]

/-- The reinsertion on level `n` agrees with level `0` along the inclusions. -/
theorem toBase_saIns (x : (Neck.scPair δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (saIns A δ h0 hmono hσ n k x) =
      saIns A δ h0 hmono hσ 0 k ((Neck.scPair δ h0 hmono).toBase n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (blocks A δ h0 hmono).toBase n
        ((blocks A δ h0 hmono).incl n (saIns A δ h0 hmono hσ (n + 1) k x)) = _
    rw [saIns_incl, ih]
    rfl

/-- The node pair commutes with the inclusions. -/
theorem nodePairE_incl (m : ℕ) (y : (blocks A δ h0 hmono) (m + 1)) :
    (Neck.scPair δ h0 hmono).incl m (nodePairE δ h0 hmono (m + 1) k y) =
      nodePairE δ h0 hmono m k ((blocks A δ h0 hmono).incl m y) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change Neck.qPo 3 δ h0 hmono m ((Neck.scCyl δ h0 hmono).incl m
        (neckWL δ h0 hmono (m + 1) (glNodeX A, k) y)) =
      Neck.qPo 3 δ h0 hmono m (neckWL δ h0 hmono m (glNodeX A, k)
        ((blocks A δ h0 hmono).incl m y))
    exact congrArg _ (valCLM_injective rfl)
  · change Neck.qNo 3 δ h0 hmono m ((Neck.scCyl δ h0 hmono).incl m
        (reflH 0 0 (neckWL δ h0 hmono (m + 1) (glNodeY A, k) y))) =
      Neck.qNo 3 δ h0 hmono m (reflH 0 0 (neckWL δ h0 hmono m (glNodeY A, k)
        ((blocks A δ h0 hmono).incl m y)))
    exact congrArg _ (valCLM_injective rfl)

/-! ### The node pair of the reinsertion -/

lemma nodePairE_saIns_self (x : (Neck.scPair δ h0 hmono) n) :
    nodePairE δ h0 hmono n k (saIns A δ h0 hmono hσ n k x) =
      (x.1, Neck.qPo 3 δ h0 hmono n (saLX δ h0 hmono hσ n x.2.1 - x.1 • saEP δ h0 hmono hσ n),
        Neck.qNo 3 δ h0 hmono n
          (reflH 0 0 (saLY δ h0 hmono hσ n x.2.2 - x.1 • saEP δ h0 hmono hσ n))) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change ((saIns A δ h0 hmono hσ n k x).2 (glNodeX A, k)).1 = x.1
    rw [saIns_x]; rfl
  · change Neck.qPo 3 δ h0 hmono n ((saIns A δ h0 hmono hσ n k x).2 (glNodeX A, k)).2 = _
    rw [saIns_x]; rfl
  · change Neck.qNo 3 δ h0 hmono n (reflH 0 0 ((saIns A δ h0 hmono hσ n k x).2 (glNodeY A, k)).2)
      = _
    rw [saIns_y]; rfl

lemma nodePairE_saIns_other {k' : Fin (Module.finrank ℝ E)} (hk : k' ≠ k)
    (x : (Neck.scPair δ h0 hmono) n) :
    nodePairE δ h0 hmono n k' (saIns A δ h0 hmono hσ n k x) = 0 := by
  have hx := saIns_other (A := A) δ h0 hmono hσ n k (j := glNodeX A) (k' := k')
    (fun h => hk h.1) x
  have hy := saIns_other (A := A) δ h0 hmono hσ n k (j := glNodeY A) (k' := k')
    (fun h => hk h.1) x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change ((saIns A δ h0 hmono hσ n k x).2 (glNodeX A, k')).1 = 0
    rw [hx]; rfl
  · change Neck.qPo 3 δ h0 hmono n ((saIns A δ h0 hmono hσ n k x).2 (glNodeX A, k')).2 = 0
    rw [hx]; exact map_zero _
  · change Neck.qNo 3 δ h0 hmono n (reflH 0 0 ((saIns A δ h0 hmono hσ n k x).2 (glNodeY A, k')).2)
      = 0
    rw [hy]
    change Neck.qNo 3 δ h0 hmono n (reflH 0 0 0) = 0
    rw [map_zero, map_zero]

end Ins

/-! ## 3. The reinsertion lies in `H^{3,δ₀}_c` -/

section Mem

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {σ : ℝ} (hσ : 0 ≤ σ)
  (k : Fin (Module.finrank ℝ E)) (hG : GlueCharts A)

lemma crd_finBasis (k' : Fin (Module.finrank ℝ E)) :
    crd k' (Module.finBasis ℝ E k) = if k' = k then 1 else 0 := by
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

include hG in
/-- **The reinsertion is the plateau tuple of `c e_k` plus a far tuple.** -/
theorem saIns_sub_saFar (x : (Neck.scPair δ h0 hmono) 0) :
    SaFar A δ h0 hmono σ (saIns A δ h0 hmono hσ 0 k x -
      x.1 • saPlTup A δ h0 hmono hσ (Module.finBasis ℝ E k)) := by
  refine ⟨?_, fun ⟨j, k'⟩ => ?_⟩
  · change (saIns A δ h0 hmono hσ 0 k x).1 -
      x.1 • (saPlTup A δ h0 hmono hσ (Module.finBasis ℝ E k)).1 = 0
    rw [saIns_fst]
    simp [saPlTup]
  have eb : (saIns A δ h0 hmono hσ 0 k x -
      x.1 • saPlTup A δ h0 hmono hσ (Module.finBasis ℝ E k)).2 (j, k') =
      (saIns A δ h0 hmono hσ 0 k x).2 (j, k') -
        x.1 • (saPlTup A δ h0 hmono hσ (Module.finBasis ℝ E k)).2 (j, k') := rfl
  have ep : (saPlTup A δ h0 hmono hσ (Module.finBasis ℝ E k)).2 (j, k') =
      (if k' = k then 1 else 0, -(if k' = k then (1 : ℝ) else 0) •
        saEP δ h0 hmono hσ 0) := by
    change (crd k' (Module.finBasis ℝ E k), _) = _
    rw [crd_finBasis]; rfl
  rw [eb, ep]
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
    rcases sa_neck_cases hG j with rfl | rfl
    · rw [saIns_x, saLamX_apply]
      erw [key]
      exact ⟨rfl, van_saLX δ h0 hmono hσ 0 _⟩
    · rw [saIns_y, saLamY_apply]
      erw [key]
      exact ⟨rfl, van_saLY δ h0 hmono hσ 0 _⟩
  · rw [saIns_other δ h0 hmono hσ 0 k (fun h => hk h.1) x]
    simp only [if_neg hk, neg_zero, zero_smul]
    have e0 : ((0 : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) -
        x.1 • ((0 : ℝ), (0 : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)))) = 0 := by simp
    erw [e0]
    exact ⟨rfl, by
      change Van (Iic σ) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) 0)
      rw [map_zero]; exact Neck.van_zero _⟩

include hG in
/-- **The reinsertion lies in `H^{3,δ₀}_c`** when `σ` lies beyond the closed discs. -/
theorem saIns_mem_sectionSpace {σ₁ : ℝ} (hσ₁ : FarBound A σ₁)
    (hσj : ∀ j, σ₁ + 1 ≤ σ + A.s0 j) (hσ1 : 1 ≤ σ) (x : (Neck.scPair δ h0 hmono) 0) :
    saIns A δ h0 hmono hσ 0 k x ∈ sectionSpace A δ h0 hmono := by
  have e : saIns A δ h0 hmono hσ 0 k x =
      x.1 • saPlTup A δ h0 hmono hσ (Module.finBasis ℝ E k) +
        (saIns A δ h0 hmono hσ 0 k x - x.1 • saPlTup A δ h0 hmono hσ (Module.finBasis ℝ E k)) :=
    (add_sub_cancel _ _).symm
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
      (saPlTup_mem_sectionsSub hG hσ₁ (fun j => by linarith [hσj j]) hσ1 _)))
    (mem_sectionSpace_of_saFar hG hσ₁ hσj (saIns_sub_saFar hσ k hG x))

end Mem

/-! ## 4. `P_k` and `L_k` as sc-operators of `H^{3,δ₀}_c` -/

section Ops

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (k : Fin (Module.finrank ℝ E))

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- The reinsertion cut `σ = |σ₁| + ∑_j |s₀(j)| + 1`, beyond the closed discs in every neck. -/
def saSig : ℝ := |glSigma hG| + ∑ j, |A.s0 j| + 1

lemma saSig_one : 1 ≤ saSig hG := by
  have : 0 ≤ ∑ j, |A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [saSig]; linarith [abs_nonneg (glSigma hG)]

lemma saSig_nonneg : 0 ≤ saSig hG := by linarith [saSig_one hG]

lemma saSig_far (j : Fin A.nn) : glSigma hG + 1 ≤ saSig hG + A.s0 j := by
  have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
    Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  simp only [saSig]
  linarith [le_abs_self (glSigma hG), neg_abs_le (A.s0 j)]

/-- **`P_k`**: the node pair, coordinate `k`, as an sc-operator `H^{3,δ₀}_c → E`. -/
def saPairOp : ScOperator SE (Neck.scPair δ h0 hmono) where
  lvl m := (nodePairE δ h0 hmono m k).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL
  incl_comm m x := nodePairE_incl δ h0 hmono k m x.1

/-- **`L_k`**: the reinsertion, coordinate `k`, as an sc-operator `E → H^{3,δ₀}_c`. -/
def saInsOp : ScOperator (Neck.scPair δ h0 hmono) SE where
  lvl m := (saIns A δ h0 hmono (saSig_nonneg hG) m k).codRestrict
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m) fun v => by
      rw [ScBanach.mem_levelSub, toBase_saIns]
      exact saIns_mem_sectionSpace (saSig_nonneg hG) k hG (glSigma_spec hG) (saSig_far hG)
        (saSig_one hG) _
  incl_comm m v := Subtype.ext (saIns_incl δ h0 hmono (saSig_nonneg hG) k m v)

lemma saPairOp_apply (y : SE 0) :
    saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 y = nodePairE δ h0 hmono 0 k y.1 := rfl

lemma saInsOp_val (x : (Neck.scPair δ h0 hmono) 0) :
    (saInsOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 x).1 =
      saIns A δ h0 hmono (saSig_nonneg hG) 0 k x := rfl

end Ops

end GWMemoir
