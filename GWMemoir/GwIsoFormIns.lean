import GWMemoir.GwIsoFormDense
import GWMemoir.GwIsoFormAct
import GWMemoir.GwIsoFibSwap
import GWMemoir.GwIsoKProj
import GWMemoir.GwIsoLenRho
import GWMemoir.GlueThetaReduction
import GWMemoir.SaSpliceCore
import GWMemoir.NeckEstimate

/-!
# The splicing of the forms at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing
`Φ̂_a = (⊕̂_a, ⊖̂_a)` and the projection `π̂_a` of Theorem 2.50, pp. 49–52) and §3.1 (the fibre
`H^{2,δ₀}(S, Λ^{0,1} ⊗ u*TQ)` of p. 66 and the action of `R(z) = 1/z`, Definition 3.11), at a
constant map from the sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`).

The forms of class `(2, δ₀)` are read in the blocks `fibreBlocks`: the disc blocks and the neck
blocks, in the polar coordinates `(s, t)` of the necks.  At the self-node the two necks `j` and
`πj = R j` carry the two half-cylinders at the node; with `σ` the far bound `gwIsoKI_sig` of the
atlas:

* **`gwIsoFI_mem_of_far`** (the far support lemma): a tuple with no disc blocks and neck blocks
  vanishing on `s ≤ σ` lies in the fibre.  `Φ` of `GWMemoir.GwIsoFormDenseCoef` is the
  identity on such a tuple (`gwIsoFI_phi_of_far`): the closed discs meet the necks only on
  `s ≤ σ` (`gwIsoKI_sig1_spec`), and the neck cut-offs are `1` on `s ≥ s₀ + 1`.
* `gwIsoFI_pair`, the node pair `P_k`: `(ξ⁺, ξ⁻) = ([v_{j,k}], [-v_{πj,k}(-s, -t)])`, the form
  on `ℝ⁺ × S¹` read by the neck `j` and on `ℝ⁻ × S¹` by the neck `πj`, its value on `∂_s` in
  the coordinate `k` (the reflection reverses `ds`);
* `gwIsoFI_ins`, the reinsertion `L_k`: `ξ⁺ ↦ χ ξ⁺` in the neck `j`, `ξ⁻ ↦ -χ ξ⁻(-s, -t)` in
  the neck `πj`, `χ(s) = β(s - σ)`; it lands in the fibre on every level
  (`gwIsoFI_ins_mem_lvl`);
* **`gwIsoFI_anti_ins`**: `⊖̂_a(P_k(L_k x)) = ⊖̂_a x` once `σ + 2 ≤ R/2`;
* `gwIsoFI_projB b = id + ∑_k L_k (π̂_b - id) P_k`, and on the fibre `gwIsoFI_proj a`, the
  sc-operator with `b = ρ(a)`, the gluing parameter at the length `φ(|a|) + 2`;
* **`gwIsoFI_proj_idem`**: a projection for `|a| < a₁`, `gwIsoFI_proj_zero`: the identity at
  `a = 0`; **`gwIsoFI_proj_isScSmooth`**: `(a, ξ) ↦ Π_a ξ` is sc-smooth on `{|a| < a₁}`
  (Theorem 2.50(2) and the chain rule);
* **`gwIsoFI_proj_actG`**: `Π_a` commutes with the action of `ℤ/2` (`gwIsoFA_actG`), since the
  pull-back by `R` exchanges the two halves of the node pair (`gwIsoFI_pair_T`,
  `gwIsoFI_T_ins`) and `π̂` commutes with the exchange (`gwIsoFib_piHatT_swap`);
* **`gwIsoFI_exists_ne`**: the fibre is not zero, and the generator of `ℤ/2` moves a vector.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff shH reflH mulHL Van van_shH van_reflH van_mulHL glLength glTwist)

/-! ## 1. The far support lemma -/

section Far

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) sphereNode (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (σ : ℝ) in
/-- A tuple of blocks **carried by `s > σ`**: no disc blocks, and neck blocks vanishing on
`s ≤ σ` in the polar coordinates. -/
def gwIsoFI_IsFar (y : (fibreBlocks A δ h0 hmono) 0) : Prop :=
  y.1 = 0 ∧ ∀ jk, Neck.Van (Iic σ) (H.val (y.2 jk))

lemma gwIsoFI_fBlock_of_fst_zero {T : Type} [Fintype T] (D : Ix A → T → ChartChange)
    (a : Ix A → T → ℝ × ℝ → ℝ) (hc : ∀ o t, ContDiff ℝ ∞ (a o t))
    (hs : ∀ o t, tsupport (a o t) ⊆ (D o t).K) (src : Ix A → T → Ix A) (n : ℕ) (o : Ix A)
    {y : (fibreBlocks A δ h0 hmono) n} (hy : y.1 = 0) :
    fBlock δ h0 hmono D a hc hs src n o y = 0 := by
  rw [fBlock, sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  exact comp_proj_fst_of_fst_zero hy _ _

variable (hF : gwIsoKI_Far A)

/-- The closed discs meet the neck `j` only on `s ≤ σ`: for `p` in the piece `KDn` of the
change from the disc `i` to the neck `j`, `-log |w| / 2π ≤ σ`. -/
lemma gwIsoFI_far_KDn (hT : ChartsOnto sphereNode) (hC : gwIsoKD_Charts A) (i : Fin A.nd)
    (j : Fin A.nn) (a : Fin 2) {p : ℝ × ℝ} (hp : p ∈ KDn A i j a) :
    -Real.log ‖wN A i j p‖ / (2 * Real.pi) ≤ gwIsoKI_sig A hF := by
  have hs := gwIsoKD_mem_source_of_tsupport hC hT hp.2.1
  have hK : sphereNode.discPt (A.center i) (A.ε i) p ∈ gwIsoKI_KF A j :=
    Or.inl (mem_iUnion.2 ⟨i, p, hp.1, rfl⟩)
  have hle : Real.exp (-2 * Real.pi * gwIsoKI_sig1 A hF) ≤ ‖wN A i j p‖ :=
    not_lt.1 fun h => gwIsoKI_sig1_spec hF j _ hs h hK
  have hpos : 0 < ‖wN A i j p‖ := (Real.exp_pos _).trans_le hle
  have hlog : -2 * Real.pi * gwIsoKI_sig1 A hF ≤ Real.log ‖wN A i j p‖ := by
    rw [← Real.log_exp (-2 * Real.pi * gwIsoKI_sig1 A hF)]
    exact Real.log_le_log (Real.exp_pos _) hle
  have hπ := Real.pi_pos
  have h1 : -Real.log ‖wN A i j p‖ / (2 * Real.pi) ≤ gwIsoKI_sig1 A hF := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : 0 ≤ ∑ j, |A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [gwIsoKI_sig]
  linarith [le_abs_self (gwIsoKI_sig1 A hF)]

lemma gwIsoFI_s0_le (j : Fin A.nn) : A.s0 j + 1 ≤ gwIsoKI_sig A hF := by
  have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
    Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  simp only [gwIsoKI_sig]
  linarith [le_abs_self (A.s0 j), abs_nonneg (gwIsoKI_sig1 A hF)]

/-- **`Φ` is the identity on the tuples carried by `s > σ`.** -/
theorem gwIsoFI_phi_of_far (hT : ChartsOnto sphereNode) (hC : gwIsoKD_Charts A)
    (F : FormGlueN A) (J₀ : E →L[ℝ] E) {y : (fibreBlocks A δ h0 hmono) 0}
    (hy : gwIsoFI_IsFar (gwIsoKI_sig A hF) y) : gwIsoFD_phi hT hC F J₀ δ h0 hmono y = y := by
  have hglue : gwIsoFD_glue hT hC F J₀ δ h0 hmono y = y := by
    refine Prod.ext (funext fun o => ?_) (funext fun jk => ?_)
    · change gwIsoFD_discOut hT hC F J₀ δ h0 hmono o y = y.1 o
      rw [hy.1]
      simp only [gwIsoFD_discOut, add_apply, sum_apply,
        ContinuousLinearMap.comp_apply]
      rw [gwIsoFI_fBlock_of_fst_zero _ _ _ _ _ _ _ hy.1, zero_add]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun l _ => ?_
      refine op_shH_eq_zero _ _ _ _ (fun p hp => ?_) (hy.2 (j, l))
      rw [F.hDnK] at hp
      rw [F.hDnψ _ _ _ p (by rw [F.hDnK]; exact hp), gwIsoKD_fDn_fst hC, lamN]
      have := gwIsoFI_far_KDn hF hT hC o.1 j a hp
      linarith
    · change gwIsoFD_neckOut hT hC F J₀ δ h0 hmono jk y = y.2 jk
      simp only [gwIsoFD_neckOut, add_apply, sum_apply]
      rw [Finset.sum_eq_zero, add_zero]
      · exact mulHL_chiN_eq (gwIsoFI_s0_le hF jk.1) (hy.2 jk)
      refine fun i _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ =>
        Finset.sum_eq_zero fun l _ => ?_
      rw [ContinuousLinearMap.comp_apply]
      exact (congrArg (Neck.shH 0 (thetaN a)) (comp_proj_fst_of_fst_zero hy.1 _ _)).trans
        (map_zero _)
  have hP : (projPN hT J₀ δ h0 hmono y).1 = 0 := by
    funext o
    exact gwIsoFI_fBlock_of_fst_zero _ _ _ _ _ _ _ hy.1
  refine Prod.ext ?_ ?_
  · change ((1 / 2 : ℝ) • (gwIsoFD_glue hT hC F J₀ δ h0 hmono y +
      projPN hT J₀ δ h0 hmono (gwIsoFD_glue hT hC F J₀ δ h0 hmono y))).1 = y.1
    rw [hglue]
    change (1 / 2 : ℝ) • (y.1 + (projPN hT J₀ δ h0 hmono y).1) = y.1
    rw [hP, hy.1, add_zero, smul_zero]
  · change (gwIsoFD_glue hT hC F J₀ δ h0 hmono y).2 = y.2
    rw [hglue]

/-- **The far support lemma**: on an atlas with the stereographic neck charts and
`gwIsoKI_Far`, a tuple carried by `s > σ` lies in the fibre. -/
theorem gwIsoFI_mem_of_far (J : AlmostComplexStructure E E) (hS : gwIso2_IsStd A)
    {y : (fibreBlocks A δ h0 hmono) 0} (hy : gwIsoFI_IsFar (gwIsoKI_sig A hF) y) :
    y ∈ fibreSpace J A δ h0 hmono := by
  have hC := gwIsoKD_charts_of_std hF hS
  have hT : ChartsOnto sphereNode := S2_target
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue hC hT
  rw [← gwIsoFI_phi_of_far hF hT hC F (J.J q) hy]
  exact gwIsoFD_phi_mem δ h0 hmono hT hC J F y

end Far

/-! ## 2. The node pair and the reinsertion -/

section Ins

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) sphereNode (fun _ => q)} (S : gwIso_Sym A)
  (j : Fin A.nn) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {σ : ℝ} (hσ : 0 ≤ σ)
  (n : ℕ) (k : Fin (Module.finrank ℝ E))

local notation "HL" n => H (2 + n) (Neck.δ_nonneg δ h0 hmono n)

/-- The neck block `jk` of the level-`n` blocks. -/
def gwIsoFI_nk (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] HL n :=
  (ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _)

/-- **The node pair `P_k`** on level `n`: `([v_{j,k}], [-v_{πj,k}(-s, -t)])`. -/
def gwIsoFI_pair : (fibreBlocks A δ h0 hmono) n →L[ℝ] (Neck.scFHat 2 δ h0 hmono) n :=
  ((Neck.qPo 2 δ h0 hmono n).comp (gwIsoFI_nk δ h0 hmono n (j, k))).prod
    ((Neck.qNo 2 δ h0 hmono n).comp
      (-((reflH 0 0).comp (gwIsoFI_nk δ h0 hmono n (S.πn j, k)))))

include hσ in
/-- `ξ⁺ ↦ χ ξ⁺`, from `H^{2+n,δ_n}(ℝ⁺ × S¹)` to the neck blocks. -/
def gwIsoFI_LX : (Neck.scHalfPosOff 2 δ h0 hmono) n →L[ℝ] HL n :=
  (Neck.LPo 2 δ h0 hmono n).liftQL (mulHL _ (mult_reinsCut σ (2 + n))) fun u hu =>
    Neck.eq_zero_of_van_univ (van_mulHL (Neck.memLo.1 hu) _ fun s _ hs => reinsCut_zero (by
      simp only [mem_Ioi, not_lt] at hs; linarith))

include hσ in
/-- `ξ⁻ ↦ -χ ξ⁻(-s, -t)`, from `H^{2+n,δ_n}(ℝ⁻ × S¹)` to the neck blocks. -/
def gwIsoFI_LY : (Neck.scHalfNegOff 2 δ h0 hmono) n →L[ℝ] HL n :=
  (Neck.LNo 2 δ h0 hmono n).liftQL (-((mulHL _ (mult_reinsCut σ (2 + n))).comp (reflH 0 0)))
    fun u hu => neg_eq_zero.2 (Neck.eq_zero_of_van_univ (van_mulHL (I := Ioi 0)
      (van_reflH (Neck.memLo.1 hu) 0 0 fun s hs => by
        simp only [mem_Ioi] at hs; simp only [mem_Iio]; linarith) _
      fun s _ hs => reinsCut_zero (by simp only [mem_Ioi, not_lt] at hs; linarith)))

/-- The neck block `(j', k')` of the reinsertion of the coordinate `k`. -/
def gwIsoFI_blk (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] HL n :=
  if jk.2 = k then
    (if jk.1 = j then (gwIsoFI_LX δ h0 hmono hσ n).comp (ContinuousLinearMap.fst ℝ _ _)
    else if jk.1 = S.πn j then (gwIsoFI_LY δ h0 hmono hσ n).comp (ContinuousLinearMap.snd ℝ _ _)
    else 0)
  else 0

/-- **The reinsertion `L_k`** on level `n`, `0` on the disc blocks. -/
def gwIsoFI_ins : (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (0 : (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun jk => gwIsoFI_blk S j δ h0 hmono hσ n k jk)

variable {δ h0 hmono}

lemma gwIsoFI_pair_apply (y : (fibreBlocks A δ h0 hmono) n) :
    gwIsoFI_pair S j δ h0 hmono n k y = (Neck.qPo 2 δ h0 hmono n (y.2 (j, k)),
      Neck.qNo 2 δ h0 hmono n (-reflH 0 0 (y.2 (S.πn j, k)))) := rfl

lemma gwIsoFI_LX_mk (u : HL n) :
    gwIsoFI_LX δ h0 hmono hσ n (Neck.qPo 2 δ h0 hmono n u) =
      mulHL _ (mult_reinsCut σ (2 + n)) u := rfl

lemma gwIsoFI_LY_mk (u : HL n) :
    gwIsoFI_LY δ h0 hmono hσ n (Neck.qNo 2 δ h0 hmono n u) =
      -mulHL _ (mult_reinsCut σ (2 + n)) (reflH 0 0 u) := rfl

lemma gwIsoFI_ins_fst (x : (Neck.scFHat 2 δ h0 hmono) n) :
    (gwIsoFI_ins S j δ h0 hmono hσ n k x).1 = 0 := rfl

lemma gwIsoFI_ins_j (x : (Neck.scFHat 2 δ h0 hmono) n) :
    (gwIsoFI_ins S j δ h0 hmono hσ n k x).2 (j, k) = gwIsoFI_LX δ h0 hmono hσ n x.1 := by
  change gwIsoFI_blk S j δ h0 hmono hσ n k (j, k) x = _
  rw [gwIsoFI_blk, if_pos rfl, if_pos rfl]; rfl

lemma gwIsoFI_ins_πj (x : (Neck.scFHat 2 δ h0 hmono) n) :
    (gwIsoFI_ins S j δ h0 hmono hσ n k x).2 (S.πn j, k) = gwIsoFI_LY δ h0 hmono hσ n x.2 := by
  change gwIsoFI_blk S j δ h0 hmono hσ n k (S.πn j, k) x = _
  rw [gwIsoFI_blk, if_pos rfl, if_neg (gwIsoKI_πn_ne S j), if_pos rfl]; rfl

lemma gwIsoFI_ins_other {j' : Fin A.nn} {k' : Fin (Module.finrank ℝ E)}
    (h : ¬ (k' = k ∧ (j' = j ∨ j' = S.πn j))) (x : (Neck.scFHat 2 δ h0 hmono) n) :
    (gwIsoFI_ins S j δ h0 hmono hσ n k x).2 (j', k') = 0 := by
  change gwIsoFI_blk S j δ h0 hmono hσ n k (j', k') x = _
  rw [gwIsoFI_blk]
  by_cases hk : k' = k
  · rw [if_pos hk]
    have hx : j' ≠ j := fun hx => h ⟨hk, Or.inl hx⟩
    have hy : j' ≠ S.πn j := fun hy => h ⟨hk, Or.inr hy⟩
    rw [if_neg hx, if_neg hy]; rfl
  · rw [if_neg hk]; rfl

/-! ### Along the inclusions -/

omit [FiniteDimensional ℝ E] in
lemma gwIsoFI_incl_snd (m : ℕ) (x : (fibreBlocks A δ h0 hmono) (m + 1))
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ((fibreBlocks A δ h0 hmono).incl m x).2 jk = (Neck.scCylOff 2 δ h0 hmono).incl m (x.2 jk) :=
  rfl

/-- The node pair commutes with the inclusions. -/
theorem gwIsoFI_pair_incl (m : ℕ) (y : (fibreBlocks A δ h0 hmono) (m + 1)) :
    (Neck.scFHat 2 δ h0 hmono).incl m (gwIsoFI_pair S j δ h0 hmono (m + 1) k y) =
      gwIsoFI_pair S j δ h0 hmono m k ((fibreBlocks A δ h0 hmono).incl m y) := by
  refine Prod.ext ?_ ?_
  · change Neck.qPo 2 δ h0 hmono m ((Neck.scCylOff 2 δ h0 hmono).incl m (y.2 (j, k))) =
      Neck.qPo 2 δ h0 hmono m ((Neck.scCylOff 2 δ h0 hmono).incl m (y.2 (j, k)))
    rfl
  · change Neck.qNo 2 δ h0 hmono m ((Neck.scCylOff 2 δ h0 hmono).incl m
        (-reflH 0 0 (y.2 (S.πn j, k)))) =
      Neck.qNo 2 δ h0 hmono m (-reflH 0 0
        ((Neck.scCylOff 2 δ h0 hmono).incl m (y.2 (S.πn j, k))))
    exact congrArg _ (valCLM_injective rfl)

lemma gwIsoFI_LX_incl (m : ℕ) (p : (Neck.scHalfPosOff 2 δ h0 hmono) (m + 1)) :
    (Neck.scCylOff 2 δ h0 hmono).incl m (gwIsoFI_LX δ h0 hmono hσ (m + 1) p) =
      gwIsoFI_LX δ h0 hmono hσ m ((Neck.scHalfPosOff 2 δ h0 hmono).incl m p) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qPo 2 δ h0 hmono (m + 1) a = p := Submodule.mkQ_surjective _ p
  exact valCLM_injective rfl

lemma gwIsoFI_LY_incl (m : ℕ) (p : (Neck.scHalfNegOff 2 δ h0 hmono) (m + 1)) :
    (Neck.scCylOff 2 δ h0 hmono).incl m (gwIsoFI_LY δ h0 hmono hσ (m + 1) p) =
      gwIsoFI_LY δ h0 hmono hσ m ((Neck.scHalfNegOff 2 δ h0 hmono).incl m p) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qNo 2 δ h0 hmono (m + 1) a = p := Submodule.mkQ_surjective _ p
  exact valCLM_injective rfl

/-- The reinsertion commutes with the inclusions. -/
theorem gwIsoFI_ins_incl (m : ℕ) (v : (Neck.scFHat 2 δ h0 hmono) (m + 1)) :
    (fibreBlocks A δ h0 hmono).incl m (gwIsoFI_ins S j δ h0 hmono hσ (m + 1) k v) =
      gwIsoFI_ins S j δ h0 hmono hσ m k ((Neck.scFHat 2 δ h0 hmono).incl m v) := by
  refine Prod.ext ?_ (funext fun ⟨j', k'⟩ => ?_)
  · change ((finPiSc fun _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E) =>
      Neck.scCylOff 2 δ h0 hmono).incl m) 0 = 0
    exact map_zero _
  rw [gwIsoFI_incl_snd]
  by_cases hk : k' = k
  · subst hk
    by_cases hx : j' = j
    · subst hx
      rw [gwIsoFI_ins_j, gwIsoFI_ins_j, gwIsoFI_LX_incl]; rfl
    by_cases hy : j' = S.πn j
    · subst hy
      rw [gwIsoFI_ins_πj, gwIsoFI_ins_πj, gwIsoFI_LY_incl]; rfl
    · have h : ¬ (k' = k' ∧ (j' = j ∨ j' = S.πn j)) := by tauto
      rw [gwIsoFI_ins_other S j hσ _ _ h, gwIsoFI_ins_other S j hσ _ _ h, map_zero]
  · have h : ¬ (k' = k ∧ (j' = j ∨ j' = S.πn j)) := fun h' => hk h'.1
    rw [gwIsoFI_ins_other S j hσ _ _ h, gwIsoFI_ins_other S j hσ _ _ h, map_zero]

/-- The reinsertion on level `n` agrees with level `0` along the inclusions. -/
theorem gwIsoFI_toBase_ins (v : (Neck.scFHat 2 δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (gwIsoFI_ins S j δ h0 hmono hσ n k v) =
      gwIsoFI_ins S j δ h0 hmono hσ 0 k ((Neck.scFHat 2 δ h0 hmono).toBase n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fibreBlocks A δ h0 hmono).toBase n
        ((fibreBlocks A δ h0 hmono).incl n (gwIsoFI_ins S j δ h0 hmono hσ (n + 1) k v)) = _
    rw [gwIsoFI_ins_incl, ih]
    rfl

lemma gwIsoFI_van_LX (p : (Neck.scHalfPosOff 2 δ h0 hmono) n) :
    Van (Iic σ) (valCLM _ _ (gwIsoFI_LX δ h0 hmono hσ n p)) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qPo 2 δ h0 hmono n a = p := Submodule.mkQ_surjective _ p
  rw [gwIsoFI_LX_mk]
  exact van_mulHL_of_zero _ (fun s hs => reinsCut_zero hs) _

lemma gwIsoFI_van_LY (p : (Neck.scHalfNegOff 2 δ h0 hmono) n) :
    Van (Iic σ) (valCLM _ _ (gwIsoFI_LY δ h0 hmono hσ n p)) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qNo 2 δ h0 hmono n a = p := Submodule.mkQ_surjective _ p
  rw [gwIsoFI_LY_mk, map_neg]
  exact Neck.van_neg (van_mulHL_of_zero _ (fun s hs => reinsCut_zero hs) _)

/-- **The reinsertion is carried by `s > σ`.** -/
theorem gwIsoFI_isFar_ins (v : (Neck.scFHat 2 δ h0 hmono) 0) :
    gwIsoFI_IsFar σ (gwIsoFI_ins S j δ h0 hmono hσ 0 k v) := by
  refine ⟨rfl, fun ⟨j', k'⟩ => ?_⟩
  by_cases h : k' = k ∧ (j' = j ∨ j' = S.πn j)
  · obtain ⟨rfl, hj | hj⟩ := h
    · subst hj; rw [gwIsoFI_ins_j]; exact gwIsoFI_van_LX hσ 0 _
    · subst hj; rw [gwIsoFI_ins_πj]; exact gwIsoFI_van_LY hσ 0 _
  · rw [gwIsoFI_ins_other S j hσ _ _ h]
    change Van _ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) 0)
    rw [map_zero]
    exact Neck.van_zero _

/-- **The reinsertion lands in the fibre on every level** (cut `σ = gwIsoKI_sig`). -/
theorem gwIsoFI_ins_mem_lvl (J : AlmostComplexStructure E E) (hF : gwIsoKI_Far A)
    (hS : gwIso2_IsStd A) (v : (Neck.scFHat 2 δ h0 hmono) n) :
    gwIsoFI_ins S j δ h0 hmono (gwIsoKI_sig_nonneg hF) n k v ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, gwIsoFI_toBase_ins]
  exact gwIsoFI_mem_of_far hF J hS (gwIsoFI_isFar_ins S j (gwIsoKI_sig_nonneg hF) k _)

/-! ### The node pair of the reinsertion -/

lemma gwIsoFI_pair_ins_gen (x : (Neck.scFHat 2 δ h0 hmono) n) :
    gwIsoFI_pair S j δ h0 hmono n k (gwIsoFI_ins S j δ h0 hmono hσ n k x) =
      (Neck.qPo 2 δ h0 hmono n (gwIsoFI_LX δ h0 hmono hσ n x.1),
        Neck.qNo 2 δ h0 hmono n (-reflH 0 0 (gwIsoFI_LY δ h0 hmono hσ n x.2))) := by
  rw [gwIsoFI_pair_apply, gwIsoFI_ins_j, gwIsoFI_ins_πj]

/-- **The node pair of the reinsertion**: `P_k(L_k [u⁺], [u⁻]) = ([χ u⁺], [χ(-s) u⁻])`. -/
lemma gwIsoFI_pair_ins (u w : HL n) :
    gwIsoFI_pair S j δ h0 hmono n k
      (gwIsoFI_ins S j δ h0 hmono hσ n k (Neck.qPo 2 δ h0 hmono n u, Neck.qNo 2 δ h0 hmono n w)) =
      (Neck.qPo 2 δ h0 hmono n (mulHL _ (mult_reinsCut σ (2 + n)) u),
        Neck.qNo 2 δ h0 hmono n (reflH 0 0 (mulHL _ (mult_reinsCut σ (2 + n)) (reflH 0 0 w)))) :=
  (gwIsoFI_pair_ins_gen S j hσ n k _).trans (by
    change (Neck.qPo 2 δ h0 hmono n (gwIsoFI_LX δ h0 hmono hσ n (Neck.qPo 2 δ h0 hmono n u)),
      Neck.qNo 2 δ h0 hmono n (-reflH 0 0 (gwIsoFI_LY δ h0 hmono hσ n
        (Neck.qNo 2 δ h0 hmono n w)))) = _
    rw [gwIsoFI_LX_mk, gwIsoFI_LY_mk]
    simp only [map_neg, neg_neg])

/-- For another coordinate the reinsertion has node pair `0`. -/
lemma gwIsoFI_pair_ins_other {k' : Fin (Module.finrank ℝ E)} (hk : k' ≠ k)
    (x : (Neck.scFHat 2 δ h0 hmono) n) :
    gwIsoFI_pair S j δ h0 hmono n k' (gwIsoFI_ins S j δ h0 hmono hσ n k x) = 0 := by
  rw [gwIsoFI_pair_apply, gwIsoFI_ins_other S j hσ n k (fun h => hk h.1),
    gwIsoFI_ins_other S j hσ n k (fun h => hk h.1)]
  change (Neck.qPo 2 δ h0 hmono n 0, Neck.qNo 2 δ h0 hmono n (-reflH 0 0 0)) = 0
  rw [map_zero, map_zero, neg_zero, map_zero]; rfl

end Ins

/-! ## 3. The hat anti-gluing does not see the reinsertion -/

section Anti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) sphereNode (fun _ => q)} (S : gwIso_Sym A)
  (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ}
  (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
  (k : Fin (Module.finrank ℝ E))

local notation "H0" => H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)

/-- `-(1 - β_a) ξ⁺` does not see `ξ⁺` on `s ≤ σ + 1` when `R/2 ≥ σ + 2`. -/
lemma gwIsoFI_BPh_eq (hR : σ + 2 ≤ R / 2) {a u : H0}
    (h : Van (Ioi (σ + 1)) (valCLM _ _ (a - u))) :
    Neck.BPh 2 δ h0 hmono hβ hR2 0 (Neck.qPo 2 δ h0 hmono 0 a) =
      Neck.BPh 2 δ h0 hmono hβ hR2 0 (Neck.qPo 2 δ h0 hmono 0 u) := by
  have e := map_sub (Neck.BPh 2 δ h0 hmono hβ hR2 0) (Neck.qPo 2 δ h0 hmono 0 a)
    (Neck.qPo 2 δ h0 hmono 0 u)
  have e2 := map_sub (Neck.qPo 2 δ h0 hmono 0) a u
  have h3 : Neck.BPh 2 δ h0 hmono hβ hR2 0 (Neck.qPo 2 δ h0 hmono 0 (a - u)) = 0 := by
    change mulHL _ (Neck.m5 hβ R (2 + 0)) (a - u) = 0
    exact Neck.eq_zero_of_van_univ (van_mulHL h _ fun s _ hs => by
      simp only [mem_Ioi, not_lt] at hs
      rw [Neck.βa_one hβ (by linarith), sub_self])
  exact sub_eq_zero.1 (e.symm.trans ((congrArg _ e2.symm).trans h3))

/-- `β_a τ ξ⁻` does not see `ξ⁻` on `s ≥ -σ - 1` when `R/2 ≥ σ + 2`. -/
lemma gwIsoFI_BNh_eq (hR : σ + 2 ≤ R / 2) {b w : H0}
    (h : Van (Iio (-σ - 1)) (valCLM _ _ (b - w))) :
    Neck.BNh 2 δ h0 hmono hβ hR2 ϑ 0 (Neck.qNo 2 δ h0 hmono 0 b) =
      Neck.BNh 2 δ h0 hmono hβ hR2 ϑ 0 (Neck.qNo 2 δ h0 hmono 0 w) := by
  have e := map_sub (Neck.BNh 2 δ h0 hmono hβ hR2 ϑ 0) (Neck.qNo 2 δ h0 hmono 0 b)
    (Neck.qNo 2 δ h0 hmono 0 w)
  have e2 := map_sub (Neck.qNo 2 δ h0 hmono 0) b w
  have h3 : Neck.BNh 2 δ h0 hmono hβ hR2 ϑ 0 (Neck.qNo 2 δ h0 hmono 0 (b - w)) = 0 := by
    change mulHL _ (Neck.m1 hβ R (2 + 0)) (shH R ϑ (b - w)) = 0
    exact Neck.eq_zero_of_van_univ (van_mulHL (I := Iio (R - σ - 1))
      (van_shH h R ϑ fun s hs => by simp only [mem_Iio] at hs ⊢; linarith) _
      fun s _ hs => by
        simp only [mem_Iio, not_lt] at hs
        exact Neck.βa_zero hβ (by linarith))
  exact sub_eq_zero.1 (e.symm.trans ((congrArg _ e2.symm).trans h3))

/-- **The hat anti-gluing does not see the reinsertion**: for `R/2 ≥ σ + 2`,
`⊖̂_a(P_k(L_k x)) = ⊖̂_a x`. -/
theorem gwIsoFI_anti_ins (hR : σ + 2 ≤ R / 2) (x : (Neck.scFHat 2 δ h0 hmono) 0) :
    (Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ 0
      (gwIsoFI_pair S j δ h0 hmono 0 k (gwIsoFI_ins S j δ h0 hmono hσ 0 k x))).2 =
      (Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ 0 x).2 := by
  obtain ⟨u, w, rfl⟩ := gwIsoFib_exists_mk x
  rw [gwIsoFI_pair_ins, Neck.phiHat_apply, Neck.phiHat_apply]
  have hX : Van (Ioi (σ + 1)) (valCLM _ _ (mulHL _ (mult_reinsCut σ (2 + 0)) u - u)) :=
    van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) u
  have hY : Van (Iio (-σ - 1)) (valCLM _ _
      (reflH 0 0 (mulHL _ (mult_reinsCut σ (2 + 0)) (reflH 0 0 w)) - w)) := by
    have e : reflH 0 0 (mulHL _ (mult_reinsCut σ (2 + 0)) (reflH 0 0 w)) - w =
        reflH 0 0 (mulHL _ (mult_reinsCut σ (2 + 0)) (reflH 0 0 w) - reflH 0 0 w) := by
      rw [map_sub, Neck.reflH_reflH]
    rw [e]
    refine van_reflH ?_ 0 0 fun s hs => by
      rw [mem_Iio] at hs; change σ + 1 < 0 - s; linarith
    exact van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) _
  exact congrArg₂ (· + ·) (gwIsoFI_BPh_eq hβ hR2 (by linarith) hX)
    (gwIsoFI_BNh_eq hβ hR2 ϑ (by linarith) hY)

/-- For another coordinate the hat anti-gluing part of the node pair of the reinsertion is
`0`. -/
lemma gwIsoFI_anti_ins_other {k' : Fin (Module.finrank ℝ E)} (hk : k' ≠ k)
    (x : (Neck.scFHat 2 δ h0 hmono) 0) :
    (Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ 0
      (gwIsoFI_pair S j δ h0 hmono 0 k' (gwIsoFI_ins S j δ h0 hmono hσ 0 k x))).2 = 0 := by
  rw [gwIsoFI_pair_ins_other S j hσ 0 k hk x, map_zero]; rfl

end Anti

/-! ## 4. The projection -/

section Proj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) sphereNode (fun _ => q)} (S : gwIso_Sym A)
  (j : Fin A.nn) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ}
  (hβ : IsCutoff β) (hF : gwIsoKI_Far A)

local notation "LK" n => gwIsoFI_ins S j δ h0 hmono (gwIsoKI_sig_nonneg hF) n
local notation "PK" n => gwIsoFI_pair S j δ h0 hmono n

/-- **`Π_b = id + ∑_k L_k (π̂_b - id) P_k`** on the level-`n` blocks (`π̂_b = id` unless
`0 < |b| < 1/2`). -/
def gwIsoFI_projB (n : ℕ) (b : ℂ) :
    (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  ContinuousLinearMap.id ℝ _ + ∑ k, ((LK n) k).comp
    ((Neck.piHatT 2 δ h0 hmono hβ n b - ContinuousLinearMap.id ℝ _).comp ((PK n) k))

variable {δ h0 hmono}

lemma gwIsoFI_projB_apply (n : ℕ) (b : ℂ) (v : (fibreBlocks A δ h0 hmono) n) :
    gwIsoFI_projB S j δ h0 hmono hβ hF n b v =
      v + ∑ k, (LK n) k (Neck.piHatT 2 δ h0 hmono hβ n b ((PK n) k v) - (PK n) k v) := by
  simp only [gwIsoFI_projB, add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.comp_apply, sub_apply]

/-- `Π_0 = id`. -/
lemma gwIsoFI_projB_zero (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    gwIsoFI_projB S j δ h0 hmono hβ hF n 0 v = v := by
  rw [gwIsoFI_projB_apply, Neck.piHatT_zero]
  simp only [ContinuousLinearMap.id_apply, sub_self, map_zero, Finset.sum_const_zero, add_zero]

/-- `Π_b` commutes with the inclusions of the levels. -/
theorem gwIsoFI_projB_incl (m : ℕ) (b : ℂ) (v : (fibreBlocks A δ h0 hmono) (m + 1)) :
    (fibreBlocks A δ h0 hmono).incl m (gwIsoFI_projB S j δ h0 hmono hβ hF (m + 1) b v) =
      gwIsoFI_projB S j δ h0 hmono hβ hF m b ((fibreBlocks A δ h0 hmono).incl m v) := by
  rw [gwIsoFI_projB_apply, gwIsoFI_projB_apply, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := (Neck.piHatOp 2 δ h0 hmono hβ b).incl_comm m (gwIsoFI_pair S j δ h0 hmono (m + 1) k v)
  change (Neck.scFHat 2 δ h0 hmono).incl m
      (Neck.piHatT 2 δ h0 hmono hβ (m + 1) b (gwIsoFI_pair S j δ h0 hmono (m + 1) k v)) =
    Neck.piHatT 2 δ h0 hmono hβ m b
      ((Neck.scFHat 2 δ h0 hmono).incl m (gwIsoFI_pair S j δ h0 hmono (m + 1) k v)) at e
  rw [gwIsoFI_ins_incl, map_sub, e, gwIsoFI_pair_incl]

/-! ### Idempotence -/

/-- **The node pairs of `Π_b v` have hat anti-gluing part `0`**, for `0 < |b| < 1/2` with
`σ + 2 ≤ φ(|b|)/2`. -/
theorem gwIsoFI_anti_projB {b : ℂ} (hb : b ≠ 0) (hb2 : ‖b‖ < 1 / 2)
    (hR : gwIsoKI_sig A hF + 2 ≤ glLength b / 2) (v : (fibreBlocks A δ h0 hmono) 0)
    (k' : Fin (Module.finrank ℝ E)) :
    (Neck.PhiHat 2 δ h0 hmono hβ (Neck.two_le_glLength hb hb2) (glTwist b) 0
      ((PK 0) k' (gwIsoFI_projB S j δ h0 hmono hβ hF 0 b v))).2 = 0 := by
  set T := (ContinuousLinearMap.snd ℝ _ _).comp
    (Neck.PhiHat 2 δ h0 hmono hβ (Neck.two_le_glLength hb hb2) (glTwist b) 0) with hT
  have hPx : ∀ z, Neck.piHatT 2 δ h0 hmono hβ 0 b z = Neck.piHatLvl 2 δ h0 hmono hβ
      (Neck.two_le_glLength hb hb2) (glTwist b) 0 z := fun z => by
    simp only [Neck.piHatT, dif_pos (show b ≠ 0 ∧ ‖b‖ < 1 / 2 from ⟨hb, hb2⟩)]
  have e2 : ∀ k, T ((PK 0) k' ((LK 0) k (Neck.piHatT 2 δ h0 hmono hβ 0 b ((PK 0) k v) -
      (PK 0) k v))) = if k = k' then
        T (Neck.piHatT 2 δ h0 hmono hβ 0 b ((PK 0) k v) - (PK 0) k v) else 0 := by
    intro k
    by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl]
      exact gwIsoFI_anti_ins S j hβ _ _ (gwIsoKI_sig_nonneg hF) k hR _
    · rw [if_neg hk]
      exact gwIsoFI_anti_ins_other S j hβ _ _ (gwIsoKI_sig_nonneg hF) k (Ne.symm hk) _
  change T ((PK 0) k' (gwIsoFI_projB S j δ h0 hmono hβ hF 0 b v)) = 0
  rw [gwIsoFI_projB_apply, map_add, map_add, map_sum, map_sum]
  simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← map_add, add_sub_cancel, hPx]
  change (Neck.PhiHat 2 δ h0 hmono hβ (Neck.two_le_glLength hb hb2) (glTwist b) 0
    (Neck.piHatLvl 2 δ h0 hmono hβ (Neck.two_le_glLength hb hb2) (glTwist b) 0 _)).2 = 0
  rw [Neck.phiHat_piHatLvl]

/-- **`Π_b v = v` when the node pairs of `v` have hat anti-gluing part `0`.** -/
theorem gwIsoFI_projB_of_anti {b : ℂ} (hb : b ≠ 0) (hb2 : ‖b‖ < 1 / 2)
    (v : (fibreBlocks A δ h0 hmono) 0)
    (hv : ∀ k, (Neck.PhiHat 2 δ h0 hmono hβ (Neck.two_le_glLength hb hb2) (glTwist b) 0
      ((PK 0) k v)).2 = 0) :
    gwIsoFI_projB S j δ h0 hmono hβ hF 0 b v = v := by
  rw [gwIsoFI_projB_apply]
  have hk : ∀ k, Neck.piHatT 2 δ h0 hmono hβ 0 b ((PK 0) k v) - (PK 0) k v = 0 := fun k => by
    rw [sub_eq_zero]
    simp only [Neck.piHatT, dif_pos (show b ≠ 0 ∧ ‖b‖ < 1 / 2 from ⟨hb, hb2⟩)]
    exact (Neck.piHatLvl_eq_self_iff 2 δ h0 hmono hβ _ _ 0 _).2 (hv k)
  simp only [hk, map_zero, Finset.sum_const_zero, add_zero]

/-- The length at `ρ(a)`: `σ + 2 ≤ φ(|ρ(a)|)/2` for `0 < |a| < a₁`. -/
lemma gwIsoFI_len_rho {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < gwIsoKP_a1 A hF) :
    gwIsoKI_sig A hF + 2 ≤ glLength (gwIsoLen_rho a) / 2 := by
  rw [gwIsoLen_glLength ha]
  have := gwIsoKP_a1_len hF ha h
  linarith

/-- **`Π_{ρ(a)} ∘ Π_{ρ(a)} = Π_{ρ(a)}`** on the level-`0` blocks, `|a| < a₁`. -/
theorem gwIsoFI_projB_idem {a : ℂ} (h : ‖a‖ < gwIsoKP_a1 A hF) (v : (fibreBlocks A δ h0 hmono) 0) :
    gwIsoFI_projB S j δ h0 hmono hβ hF 0 (gwIsoLen_rho a)
        (gwIsoFI_projB S j δ h0 hmono hβ hF 0 (gwIsoLen_rho a) v) =
      gwIsoFI_projB S j δ h0 hmono hβ hF 0 (gwIsoLen_rho a) v := by
  by_cases ha : a = 0
  · subst ha; rw [gwIsoLen_rho_zero, gwIsoFI_projB_zero]
  have hb := gwIsoLen_rho_ne ha
  have hb2 : ‖gwIsoLen_rho a‖ < 1 / 2 :=
    (gwIsoLen_norm_rho_le a).trans_lt (gwIsoKP_a1_half hF h)
  exact gwIsoFI_projB_of_anti S j hβ hF hb hb2 _ fun k =>
    gwIsoFI_anti_projB S j hβ hF hb hb2 (gwIsoFI_len_rho hF ha h) v k

/-! ### The action of `R` -/

/-- **The pull-back by `R` exchanges the two halves of the node pair**: `P_k(T v) = T(P_k v)`,
`T(ξ⁺, ξ⁻) = (-ξ⁻(-s, -t), -ξ⁺(-s', -t'))` (`gwIsoFib_swap`). -/
lemma gwIsoFI_pair_T (n : ℕ) (k : Fin (Module.finrank ℝ E)) (v : (fibreBlocks A δ h0 hmono) n) :
    (PK n) k (gwIsoFA_Tlvl A S δ h0 hmono n v) = gwIsoFib_swap 2 δ h0 hmono n ((PK n) k v) := by
  rw [gwIsoFI_pair_apply, gwIsoFI_pair_apply]
  refine Eq.trans ?_ (gwIsoFib_swap_mk (ℓ := 2) (δ := δ) (h0 := h0) (hmono := hmono) (m := n)
    (v.2 (j, k)) (-reflH 0 0 (v.2 (S.πn j, k)))).symm
  change (Neck.qPo 2 δ h0 hmono n (v.2 (S.πn j, k)),
    Neck.qNo 2 δ h0 hmono n (-reflH 0 0 (v.2 (S.πn (S.πn j), k)))) = _
  refine Prod.ext ?_ ?_
  · change Neck.qPo 2 δ h0 hmono n (v.2 (S.πn j, k)) =
      Neck.qPo 2 δ h0 hmono n (reflH 0 0 (- -reflH 0 0 (v.2 (S.πn j, k))))
    rw [neg_neg]
    exact congrArg _ (Neck.reflH_reflH 0 0 _).symm
  change Neck.qNo 2 δ h0 hmono n (-reflH 0 0 (v.2 (S.πn (S.πn j), k))) =
    Neck.qNo 2 δ h0 hmono n (reflH 0 0 (-v.2 (j, k)))
  rw [S.πn_πn]
  exact (map_neg _ _).trans (congrArg _ (map_neg _ _).symm)

lemma gwIsoFI_LX_swap (n : ℕ) (x : (Neck.scFHat 2 δ h0 hmono) n) :
    gwIsoFI_LX δ h0 hmono (gwIsoKI_sig_nonneg hF) n (gwIsoFib_swap 2 δ h0 hmono n x).1 =
      gwIsoFI_LY δ h0 hmono (gwIsoKI_sig_nonneg hF) n x.2 := by
  obtain ⟨u, w, rfl⟩ := gwIsoFib_exists_mk x
  rw [gwIsoFib_swap_mk]
  change gwIsoFI_LX δ h0 hmono (gwIsoKI_sig_nonneg hF) n
      (Neck.qPo 2 δ h0 hmono n (reflH 0 0 (-w))) =
    gwIsoFI_LY δ h0 hmono (gwIsoKI_sig_nonneg hF) n (Neck.qNo 2 δ h0 hmono n w)
  rw [gwIsoFI_LX_mk, gwIsoFI_LY_mk, map_neg, map_neg]

lemma gwIsoFI_LY_swap (n : ℕ) (x : (Neck.scFHat 2 δ h0 hmono) n) :
    gwIsoFI_LY δ h0 hmono (gwIsoKI_sig_nonneg hF) n (gwIsoFib_swap 2 δ h0 hmono n x).2 =
      gwIsoFI_LX δ h0 hmono (gwIsoKI_sig_nonneg hF) n x.1 := by
  obtain ⟨u, w, rfl⟩ := gwIsoFib_exists_mk x
  rw [gwIsoFib_swap_mk]
  change gwIsoFI_LY δ h0 hmono (gwIsoKI_sig_nonneg hF) n
      (Neck.qNo 2 δ h0 hmono n (reflH 0 0 (-u))) =
    gwIsoFI_LX δ h0 hmono (gwIsoKI_sig_nonneg hF) n (Neck.qPo 2 δ h0 hmono n u)
  rw [gwIsoFI_LY_mk, gwIsoFI_LX_mk, Neck.reflH_reflH, map_neg, neg_neg]

/-- **The action of `R` on the reinsertion**: `T(L_k x) = L_k(T x)`. -/
theorem gwIsoFI_T_ins (n : ℕ) (k : Fin (Module.finrank ℝ E)) (x : (Neck.scFHat 2 δ h0 hmono) n) :
    gwIsoFA_Tlvl A S δ h0 hmono n ((LK n) k x) = (LK n) k (gwIsoFib_swap 2 δ h0 hmono n x) := by
  refine Prod.ext (gwIsoFA_Tlvl_disc_of_zero A S δ h0 hmono n _ rfl) (funext fun ⟨j', k'⟩ => ?_)
  change ((LK n) k x).2 (S.πn j', k') = _
  by_cases hk : k' = k
  · subst hk
    by_cases h1 : j' = j
    · subst h1
      rw [gwIsoFI_ins_πj, gwIsoFI_ins_j, gwIsoFI_LX_swap]
    by_cases h2 : j' = S.πn j
    · subst h2
      rw [S.πn_πn, gwIsoFI_ins_j, gwIsoFI_ins_πj, gwIsoFI_LY_swap]
    have h3 : ¬ (k' = k' ∧ (S.πn j' = j ∨ S.πn j' = S.πn j)) := by
      rintro ⟨-, h | h⟩
      · exact h2 (by rw [← h, S.πn_πn])
      · exact h1 (by rw [← S.πn_πn j', h, S.πn_πn])
    have h4 : ¬ (k' = k' ∧ (j' = j ∨ j' = S.πn j)) := by tauto
    rw [gwIsoFI_ins_other S j _ n k' h3, gwIsoFI_ins_other S j _ n k' h4]
  · rw [gwIsoFI_ins_other S j _ n k (fun h => hk h.1),
      gwIsoFI_ins_other S j _ n k (fun h => hk h.1)]

/-- **`Π_b` commutes with the pull-back by `R`** on the blocks, every `b`. -/
theorem gwIsoFI_projB_T (n : ℕ) (b : ℂ) (v : (fibreBlocks A δ h0 hmono) n) :
    gwIsoFI_projB S j δ h0 hmono hβ hF n b (gwIsoFA_Tlvl A S δ h0 hmono n v) =
      gwIsoFA_Tlvl A S δ h0 hmono n (gwIsoFI_projB S j δ h0 hmono hβ hF n b v) := by
  rw [gwIsoFI_projB_apply, gwIsoFI_projB_apply, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gwIsoFI_T_ins, gwIsoFI_pair_T, gwIsoFib_piHatT_swap hβ n b,
    map_sub (gwIsoFib_swap 2 δ h0 hmono n)]

end Proj

/-! ## 5. The projection on the fibre -/

section Fib

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) sphereNode (fun _ => q)} (S : gwIso_Sym A) (j : Fin A.nn)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} (hβ : IsCutoff β) (hF : gwIsoKI_Far A) (hS : gwIso2_IsStd A)
  (hFD : FormsDense J A δ h0 hmono)

local notation "XF" => fibreSc J A δ h0 hmono hFD
local notation "LS" n =>
  ScBanach.levelSub (fibreBlocks A δ h0 hmono) (fibreSpace J A δ h0 hmono) n

include hS in
lemma gwIsoFI_projB_mem (n : ℕ) (b : ℂ) {v : (fibreBlocks A δ h0 hmono) n} (hv : v ∈ LS n) :
    gwIsoFI_projB S j δ h0 hmono hβ hF n b v ∈ LS n := by
  rw [gwIsoFI_projB_apply]
  exact add_mem hv (Submodule.sum_mem _ fun k _ => gwIsoFI_ins_mem_lvl S j n k J hF hS _)

/-- `Π_b` on level `n` of the fibre. -/
def gwIsoFI_projL (n : ℕ) (b : ℂ) :
    (fibreScale J A δ h0 hmono) n →L[ℝ] (fibreScale J A δ h0 hmono) n :=
  ((gwIsoFI_projB S j δ h0 hmono hβ hF n b).comp (LS n).subtypeL).codRestrict (LS n)
    fun v => gwIsoFI_projB_mem J S j hβ hF hS n b v.2

/-- **The splicing projection of the forms at the self-node**, `Π_a = Π_{ρ(a)}`, as an
sc-operator of the fibre. -/
def gwIsoFI_proj (a : ℂ) : ScOperator XF XF where
  lvl n := gwIsoFI_projL J S j hβ hF hS n (gwIsoLen_rho a)
  incl_comm n x := Subtype.ext (gwIsoFI_projB_incl S j hβ hF n (gwIsoLen_rho a) x.1)

lemma gwIsoFI_proj_val (a : ℂ) (n : ℕ) (x : XF n) :
    Subtype.val (gwIsoFI_proj J S j hβ hF hS hFD a n x) =
      gwIsoFI_projB S j δ h0 hmono hβ hF n (gwIsoLen_rho a) (Subtype.val x) := rfl

/-- `Π_0 = id`. -/
theorem gwIsoFI_proj_zero (n : ℕ) (x : XF n) : gwIsoFI_proj J S j hβ hF hS hFD 0 n x = x :=
  Subtype.ext ((gwIsoFI_proj_val J S j hβ hF hS hFD 0 n x).trans (by
    rw [gwIsoLen_rho_zero, gwIsoFI_projB_zero]))

/-- **`Π_a ∘ Π_a = Π_a`** on the fibre, `|a| < a₁`. -/
theorem gwIsoFI_proj_idem {a : ℂ} (h : ‖a‖ < gwIsoKP_a1 A hF) (x : XF 0) :
    gwIsoFI_proj J S j hβ hF hS hFD a 0 (gwIsoFI_proj J S j hβ hF hS hFD a 0 x) =
      gwIsoFI_proj J S j hβ hF hS hFD a 0 x :=
  Subtype.ext (gwIsoFI_projB_idem S j hβ hF h x.1)

/-- **`Π_a` commutes with the action of `ℤ/2`** on the fibre (`gwIsoFA_actG`), every `a`. -/
theorem gwIsoFI_proj_actG (g : Multiplicative (ZMod 2)) (a : ℂ) (n : ℕ) (x : XF n) :
    gwIsoFI_proj J S j hβ hF hS hFD a n (gwIsoFA_actG J A S δ h0 hmono hFD g n x) =
      gwIsoFA_actG J A S δ h0 hmono hFD g n (gwIsoFI_proj J S j hβ hF hS hFD a n x) := by
  apply Subtype.ext
  rw [gwIsoFI_proj_val, gwIsoFA_actG_val, gwIsoFA_actG_val, gwIsoFI_proj_val]
  split_ifs
  · rfl
  · exact gwIsoFI_projB_T S j hβ hF n _ _

/-! ### sc-smoothness -/

/-- **`P_k`**, the node pair, as an sc-operator from the fibre to `F`. -/
def gwIsoFI_pairOp (k : Fin (Module.finrank ℝ E)) : ScOperator XF (Neck.scFHat 2 δ h0 hmono) where
  lvl m := (gwIsoFI_pair S j δ h0 hmono m k).comp (LS m).subtypeL
  incl_comm m x := gwIsoFI_pair_incl S j k m x.1

/-- **`L_k`**, the reinsertion, as an sc-operator from `F` to the fibre. -/
def gwIsoFI_insOp (k : Fin (Module.finrank ℝ E)) : ScOperator (Neck.scFHat 2 δ h0 hmono) XF where
  lvl m := (gwIsoFI_ins S j δ h0 hmono (gwIsoKI_sig_nonneg hF) m k).codRestrict (LS m)
    fun v => gwIsoFI_ins_mem_lvl S j m k J hF hS v
  incl_comm m v := Subtype.ext (gwIsoFI_ins_incl S j _ k m v)

lemma gwIsoFI_piHatSc_eq (b : ℂ) (x : (Neck.scFHat 2 δ h0 hmono) 0) :
    Neck.piHatSc 2 δ h0 hmono hβ (b, x) = Neck.piHatT 2 δ h0 hmono hβ 0 b x :=
  (congrFun (Neck.famMap_piHatOp 2 δ h0 hmono hβ) (b, x)).symm

/-- `Π_a v = v + ∑_k L_k (π̂_{ρ(a)}(P_k v) - P_k v)` on level `0` of the fibre. -/
lemma gwIsoFI_proj_apply (a : ℂ) (v : XF 0) :
    gwIsoFI_proj J S j hβ hF hS hFD a 0 v =
      v + ∑ k, gwIsoFI_insOp J S j hF hS hFD k 0
        (Neck.piHatSc 2 δ h0 hmono hβ (gwIsoLen_rho a, gwIsoFI_pairOp J S j hFD k 0 v) -
          gwIsoFI_pairOp J S j hFD k 0 v) := by
  apply Subtype.ext
  rw [gwIsoFI_proj_val, gwIsoFI_projB_apply]
  let ι : XF 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 := (LS 0).subtypeL
  change _ = ι (v + ∑ k, _)
  rw [map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gwIsoFI_piHatSc_eq]
  rfl

/-- **`(a, ξ) ↦ Π_a ξ` is sc-smooth** on `{|a| < a₁} ⊂ ℂ ⊕ fibreSc`: Theorem 2.50(2)
(`isScSmooth_piHatSc`) composed with the `C^∞` map `ρ`, `|ρ(a)| ≤ |a|`, and the sc-operators
`P_k`, `L_k`. -/
theorem gwIsoFI_proj_isScSmooth :
    IsScSmooth (E := linFamDom XF) (F := XF) (linFamU XF (gwIsoKP_a1 A hF))
      fun p => gwIsoFI_proj J S j hβ hF hS hFD p.1 0 p.2 := by
  have hU : IsScDomain (linFamDom XF) (linFamU XF (gwIsoKP_a1 A hF)) := isScDomain_linFamU
  have hV : IsScDomain ((ScBanach.const ℂ).prod (Neck.scFHat 2 δ h0 hmono))
      {p | ‖p.1‖ < 1 / 2} := isScDomain_linFamU
  have hr : IsScSmooth (E := linFamDom XF) (F := ScBanach.const ℂ)
      (linFamU XF (gwIsoKP_a1 A hF)) fun p : (linFamDom XF) 0 => gwIsoLen_rho p.1 :=
    IsScSmooth.of_contDiffOn_finiteDimensional hU
      (gwIsoLen_rho_contDiff.comp contDiff_fst).contDiffOn
  have hk : ∀ k, IsScSmooth (linFamU XF (gwIsoKP_a1 A hF)) fun p : (linFamDom XF) 0 =>
      gwIsoFI_insOp J S j hF hS hFD k 0
        (Neck.piHatSc 2 δ h0 hmono hβ (gwIsoLen_rho p.1, gwIsoFI_pairOp J S j hFD k 0 p.2) -
          gwIsoFI_pairOp J S j hFD k 0 p.2) := fun k => by
    have hP : IsScSmooth (linFamU XF (gwIsoKP_a1 A hF)) fun p : (linFamDom XF) 0 =>
        gwIsoFI_pairOp J S j hFD k 0 p.2 :=
      ((gwIsoFI_pairOp J S j hFD k).comp ((ScBanach.const ℂ).prodSndOp XF)).isScSmooth hU
    have hpi := (Neck.isScSmooth_piHatSc 2 δ h0 hmono hβ).comp hU hV (hr.scPair hU hP)
      fun p hp => (gwIsoLen_norm_rho_le p.1).trans_lt (gwIsoKP_a1_half hF hp)
    have hsub := hpi.sub hU hP
    exact ((gwIsoFI_insOp J S j hF hS hFD k).isScSmooth (isScDomain_univ _)).comp hU
      (isScDomain_univ _) hsub (mapsTo_univ _ _)
  have hid : IsScSmooth (linFamU XF (gwIsoKP_a1 A hF)) fun p : (linFamDom XF) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp XF).isScSmooth hU
  refine (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k)).congr hU
    fun p _ => ?_
  rw [gwIsoFI_proj_apply]

/-! ### The fibre is not zero -/

include j hF hS in
/-- **The fibre is not zero, and the generator of `ℤ/2` moves a vector**: the reinsertion of a
bump carried by `σ + 1 < s < σ + 4` in the neck `j`. -/
theorem gwIsoFI_exists_ne [Nontrivial E] :
    ∃ x : XF 0, x ≠ 0 ∧ gwIsoFA_actG J A S δ h0 hmono hFD (Multiplicative.ofAdd 1) 0 x ≠ x := by
  obtain ⟨φ, hφ, hneg, hone⟩ := exists_test_bump
  set σ := gwIsoKI_sig A hF
  let k : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  let u0 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) := toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ
  have hu0 : u0 ≠ 0 := toH_ne_zero (2 + 0) hφ hone
  have hv0 : Van (Iic 0) (valCLM _ _ u0) := by
    filter_upwards [val_toH (m := 2 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) hφ] with x hx hx0
    exact hx.trans (hneg x hx0)
  let u : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) := shH (σ + 1) 0 u0
  have hvu : Van (Iic (σ + 1)) (valCLM _ _ u) :=
    van_shH hv0 (σ + 1) 0 fun s hs => by simp only [mem_Iic] at hs ⊢; linarith
  have hu : u ≠ 0 := fun h => hu0 (by
    have e := Neck.shH_shH (m := 2 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (σ + 1) 0 u0
    change shH (-(σ + 1)) (-0) u = u0 at e
    rw [h, map_zero] at e
    exact e.symm)
  let y : (Neck.scFHat 2 δ h0 hmono) 0 := (Neck.qPo 2 δ h0 hmono 0 u, Neck.qNo 2 δ h0 hmono 0 0)
  let x : XF 0 := gwIsoFI_insOp J S j hF hS hFD k 0 y
  have hxj : x.1.2 (j, k) = u := by
    refine (gwIsoFI_ins_j S j (gwIsoKI_sig_nonneg hF) 0 k y).trans ?_
    change gwIsoFI_LX δ h0 hmono (gwIsoKI_sig_nonneg hF) 0 (Neck.qPo 2 δ h0 hmono 0 u) = u
    rw [gwIsoFI_LX_mk]
    exact mulHL_eq_self_of_van _ (fun s hs => reinsCut_one hs.le) hvu
  have hxπ : x.1.2 (S.πn j, k) = 0 := by
    refine (gwIsoFI_ins_πj S j (gwIsoKI_sig_nonneg hF) 0 k y).trans ?_
    change gwIsoFI_LY δ h0 hmono (gwIsoKI_sig_nonneg hF) 0 (Neck.qNo 2 δ h0 hmono 0 0) = 0
    rw [map_zero, map_zero]
  refine ⟨x, fun h => hu ?_, fun h => hu ?_⟩
  · rw [← hxj, h]; rfl
  · have e := congrArg (fun y : XF 0 => y.1.2 (j, k)) h
    simp only at e
    rw [gwIsoFA_actG_val, toAdd_ofAdd, if_neg gwIso_one_ne_zero] at e
    change x.1.2 (S.πn j, k) = x.1.2 (j, k) at e
    rw [hxπ, hxj] at e
    exact e.symm

end Fib

end GWMemoir
