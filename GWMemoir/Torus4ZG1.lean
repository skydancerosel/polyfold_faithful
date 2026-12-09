import GWMemoir.Torus4ZR4
import GWMemoir.Torus4GlobN3
import GWMemoir.Torus4GlobK6
import GWMemoir.GlueKScSmoothMain
import GWMemoir.LevelRegularitySphere

/-!
# The hat gluing of forms on `12 | 34`, I: sums, right inverses and the families `ρ_a`, `K_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 51–52), §4.2–§4.3 (the filled section (4.4)–(4.6) and (4.18), pp. 103–116).

Tools for the families of `GWMemoir.Torus4ZG2`:

* `t4zg_ext`: sc-operators which agree on level `0` agree;
* `t4zgSum`: a finite sum of sc-operators, its value (`t4zgSum_apply`) and its class
  (`t4zgSum_isScFam`);
* **`t4zg_exists_rinv`**: an sc-Fredholm operator onto on level `0` has an sc-operator right
  inverse; `t4zg_exists_rinvS`: for `D` on `sphere3`, `0 < δ₀`;
* `t4zg_saA1_le`: `a₁ ≤ a₀` (`saA1 ≤ glA0`), so the points of the nodal charts over `a ≠ 0` lie
  in `0 < |a| < a₀`;
* **`t4zg_rho_isScFam`**: `a ↦ ρ_a` on the fibre `fibScN` is in the class `IsScFam n` on
  `{|a| < a₀}`, from `ρ_a = id + ∑_k L_k (π̂_a - id) P_k` and Theorem 2.50(2);
* **`t4zgK`**, `t4zgK_isScFam`: `K_a = ∑_k gkFam k a` (the `β_a'` terms of the filled section);
* **`t4zg_rho_glue`**: `ρ_a ∘ T_a = ρ_a ∘ (D + K_a)` for `0 < |a| < a₀`, `T_a` the filled section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold GWMemoir.Neck
open Neck (isCutoff_stdCutoff)

/-! ## 1. Sc-operators: agreement on level `0`, finite sums -/

section Sum

variable {X Y : ScBanach}

/-- **Sc-operators which agree on level `0` agree.** -/
lemma t4zg_ext {T₁ T₂ : ScOperator X Y} (h : ∀ x : X 0, T₁ 0 x = T₂ 0 x) : T₁ = T₂ := by
  have hl : T₁.lvl = T₂.lvl := by
    funext m
    ext x
    apply Y.toBase_injective m
    rw [T₁.toBase_comm, T₂.toBase_comm, h]
  cases T₁
  cases T₂
  cases hl
  rfl

variable {ι : Type}

/-- The sum `∑_{i ∈ l} T i` of sc-operators over a list. -/
def t4zgSum (X Y : ScBanach) (T : ι → ScOperator X Y) : List ι → ScOperator X Y
  | [] => t4zkZero X Y
  | i :: l => T i + t4zgSum X Y T l

lemma t4zgSum_apply (T : ι → ScOperator X Y) (m : ℕ) (x : X m) :
    ∀ l : List ι, t4zgSum X Y T l m x = (l.map fun i => T i m x).sum
  | [] => rfl
  | i :: l => by
    rw [List.map_cons, List.sum_cons, ← t4zgSum_apply T m x l]
    rfl

lemma t4zgSum_univ [Fintype ι] (T : ι → ScOperator X Y) (m : ℕ) (x : X m) :
    t4zgSum X Y T Finset.univ.toList m x = ∑ i, T i m x := by
  rw [t4zgSum_apply, Finset.sum_map_toList]

/-- **Finite sums of families in the class are in the class.** -/
theorem t4zgSum_isScFam {n : ℕ} {B : Set ℂ} {T : ι → ℂ → ScOperator X Y}
    (h : ∀ i, IsScFam n ℂ X Y B (T i)) :
    ∀ l : List ι, IsScFam n ℂ X Y B (fun a => t4zgSum X Y (fun i => T i a) l)
  | [] => isScFam_const n B _
  | i :: l => (h i).add (t4zgSum_isScFam h l)

end Sum

/-! ## 2. Right inverses of sc-Fredholm operators which are onto -/

section RInv

variable {X Y : ScBanach}

/-- **An sc-Fredholm operator which is onto on level `0` has a right inverse**, an sc-operator
`R` with `T R = id` on every level: the inverse of `T` on the sc-complement of the kernel. -/
theorem t4zg_exists_rinv {T : ScOperator X Y} (hT : IsScFredholm T)
    (hs : Surjective (T 0)) : ∃ R : ScOperator Y X, ∀ m y, T m (R m y) = y := by
  obtain ⟨s⟩ := hT
  have hX : IsClosed (s.X : Set (X 0)) := s.splitE.2.1.1
  have hY : ∀ m (y : Y m), y ∈ Y.levelSub s.Y m := fun m y => by
    rw [ScBanach.mem_levelSub, s.range_eq]
    obtain ⟨x, hx⟩ := hs (Y.toBase m y)
    exact ⟨x, hx⟩
  have hbij : ∀ m, Bijective ((T m).comp (X.levelSub s.X m).subtypeL) := fun m => by
    refine ⟨fun u v huv => Subtype.ext ((s.bijOn m).injOn u.2 v.2 huv), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := (s.bijOn m).surjOn (hY m y)
    exact ⟨⟨x, hx⟩, hxy⟩
  have hc : ∀ m, CompleteSpace (X.levelSub s.X m) := fun m =>
    (X.isClosed_levelSub hX m).completeSpace_coe
  let e : ∀ m, (X.levelSub s.X m) ≃L[ℝ] Y m := fun m =>
    ContinuousLinearEquiv.ofBijective ((T m).comp (X.levelSub s.X m).subtypeL)
      (LinearMap.ker_eq_bot.2 (hbij m).1) (LinearMap.range_eq_top.2 (hbij m).2)
  have he : ∀ m y, T m ((e m).symm y : X m) = y := fun m y => by
    have h := (e m).apply_symm_apply y
    exact h
  let Rl : ∀ m, Y m →L[ℝ] X m := fun m =>
    (X.levelSub s.X m).subtypeL.comp ((e m).symm : Y m →L[ℝ] X.levelSub s.X m)
  have hRmem : ∀ m y, Rl m y ∈ X.levelSub s.X m := fun m y => ((e m).symm y).2
  have hR : ∀ m y, T m (Rl m y) = y := fun m y => he m y
  refine ⟨⟨Rl, fun m y => ?_⟩, hR⟩
  refine (s.bijOn m).injOn (X.incl_mem_levelSub (hRmem (m + 1) y)) (hRmem m _) ?_
  rw [← T.incl_comm, hR, hR]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **`D` on `sphere3` has an sc-operator right inverse** (`0 < δ₀`). -/
theorem t4zg_exists_rinvS (J : AlmostComplexStructure E Q) {q : Q}
    {A : SectionAtlas (E := E) sphere3 (fun _ => q)} (G : GlueData A) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0) :
    ∃ R : ScOperator (fibSc J A δ h0 hmono) (secSc A δ h0 hmono),
      ∀ m y, crSc J G δ h0 hmono m (R m y) = y :=
  t4zg_exists_rinv (crSc_isScFredholm_uncond J G δ h0 hmono hδ) (by
    rw [crSc_zero]
    exact crBase_surjective J G δ h0 hmono hδ)

end RInv

/-! ## 3. The smallness of the nodal charts -/

section Small

lemma t4zg_glSmall_anti {ρ ρ' : ℝ} (h : |ρ| ≤ |ρ'|) : glSmall ρ' ≤ glSmall ρ := by
  unfold glSmall
  refine min_le_min le_rfl ?_
  have he : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h1 : 0 < Real.log (|ρ| + Real.exp 1 + 1) :=
    Real.log_pos (by linarith [abs_nonneg ρ])
  exact inv_anti₀ h1 (Real.log_le_log (by positivity) (by linarith))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hG : GlueCharts A)

/-- **`a₁ ≤ a₀`**: the parameters of the splicing lie in the smallness of the filled section. -/
lemma t4zg_saA1_le : saA1 hG ≤ glA0 hG := by
  unfold saA1 glA0 saSig
  refine t4zg_glSmall_anti ?_
  have hs : 0 ≤ ∑ j, |A.s0 j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hσ := abs_nonneg (glSigma hG)
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (|glSigma hG| + ∑ j, |A.s0 j| + 1) + 6)]
  refine (abs_le.2 ⟨?_, ?_⟩).trans (le_refl _) <;>
    nlinarith [le_abs_self (glSigma hG), neg_abs_le (glSigma hG)]

/-- `0 < |a| < a₁` gives `0 < |a| < a₀`. -/
lemma t4zg_glueSmall {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < saA1 hG) : GlueSmall hG a :=
  ⟨ha0, lt_of_lt_of_le ha (t4zg_saA1_le hG)⟩

end Small

/-! ## 4. The families `ρ_a` and `K_a` on the node pair -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "Fh" => Neck.scFHat 2 δ h0 hmono

/-- The term `L_k (π̂_a - id) P_k` of `ρ_a`. -/
def t4zgRhoT (k : Fin (Module.finrank ℝ E)) (a : ℂ) : ScOperator SF SF :=
  (glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k).comp
    ((piHatOp 2 δ h0 hmono isCutoff_stdCutoff a + smulSc (-1) (ScOperator.id (Fh))).comp
      (glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k))

/-- **`ρ_a = id + ∑_k L_k (π̂_a - id) P_k`.** -/
def t4zgRho (a : ℂ) : ScOperator SF SF :=
  ScOperator.id SF +
    t4zgSum SF SF (fun k => t4zgRhoT J hsm G δ h0 hmono hA hδ hδ0 hG k a) Finset.univ.toList

lemma t4zg_piHatOp_zero (a : ℂ) (x : (Fh) 0) :
    piHatOp 2 δ h0 hmono isCutoff_stdCutoff a 0 x =
      piHatSc 2 δ h0 hmono isCutoff_stdCutoff (a, x) :=
  congrFun (famMap_piHatOp 2 δ h0 hmono isCutoff_stdCutoff) (a, x)

/-- **`ρ_a` is `t4zgRho a`** for `|a| < a₀`. -/
lemma t4zg_rho_eq {a : ℂ} (ha : ‖a‖ < glA0 hG) :
    saFOp J hsm G δ h0 hmono hA hδ hδ0 hG a = t4zgRho J hsm G δ h0 hmono hA hδ hδ0 hG a := by
  refine t4zg_ext fun ξ => ?_
  have hk : ∀ k, t4zgRhoT J hsm G δ h0 hmono hA hδ hδ0 hG k a 0 ξ =
      -(glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0
        (glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ -
          piHatSc 2 δ h0 hmono isCutoff_stdCutoff
            (a, glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ))) := fun k => by
    rw [← map_neg, neg_sub]
    change glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0
      (piHatOp 2 δ h0 hmono isCutoff_stdCutoff a 0
          (glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ) +
        (-1 : ℝ) • (glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k 0 ξ)) = _
    rw [t4zg_piHatOp_zero, neg_one_smul, ← sub_eq_add_neg]
  change saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a ξ = _
  rw [saFLvl_eq_sum J hsm G δ h0 hmono hA hδ hδ0 hG ha ξ, t4zgRho, ScOperator.add_apply,
    t4zgSum_univ, Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

/-- **`a ↦ ρ_a` is in the class `IsScFam n`** on every open `B ⊆ {|a| < a₀}`. -/
theorem t4zg_rho_isScFam {B : Set ℂ} (hBo : IsOpen B) (hB : ∀ a ∈ B, ‖a‖ < glA0 hG) (n : ℕ) :
    IsScFam n ℂ SF SF B (saFOp J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have hB2 : B ⊆ ballπ (ContinuousLinearMap.id ℝ ℂ) := fun a ha =>
    lt_of_lt_of_le (hB a ha) (glA0_le_half hG)
  have hT : ∀ k, IsScFam n ℂ SF SF B (t4zgRhoT J hsm G δ h0 hmono hA hδ hδ0 hG k) := fun k =>
    (((isScFam_piHatOp 2 δ h0 hmono isCutoff_stdCutoff n).add
      (isScFam_const n _ (smulSc (-1) (ScOperator.id (Fh))))).sandwich
        (glReinsOp J hsm G δ h0 hmono hA hδ hδ0 hG k)
        (glPairOp J hsm G δ h0 hmono hA hδ hδ0 hG k)).mono hB2
  refine IsScFam.congr hBo (fun a ha => (t4zg_rho_eq J hsm G δ h0 hmono hA hδ hδ0 hG
    (hB a ha)).symm) ?_
  exact (isScFam_const n B _).add (t4zgSum_isScFam hT _)

/-- **`K_a = ∑_k gkFam k a`**, the `β_a'` terms of the filled section. -/
def t4zgK (a : ℂ) : ScOperator SE SF :=
  t4zgSum SE SF (fun k => gkFam J hsm G δ h0 hmono hA hδ hδ0 hG k a) Finset.univ.toList

/-- **`a ↦ K_a` is in the class `IsScFam n`** on `B_{1/2}`. -/
theorem t4zgK_isScFam (n : ℕ) :
    IsScFam n ℂ SE SF (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (t4zgK J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  t4zgSum_isScFam (fun k => isScFam_gkFam J hsm G δ h0 hmono hA hδ hδ0 hG k n) _

/-- The value of `K_a` on level `0`, `0 < |a| < a₀`. -/
lemma t4zgK_val {a : ℂ} (h : GlueSmall hG a) (η : SE 0) :
    (t4zgK J hsm G δ h0 hmono hA hδ hδ0 hG a 0 η).1 =
      (fibreBlocks A δ h0 hmono).incl 0 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
        (glTwist a) (glNodeX A) (glNodeY A) 0 η.1) := by
  have e := glueKBase_eq_sum J hsm G δ h0 hmono hA hδ hδ0 hG (a, η) h.2
  rw [t4zgK, t4zgSum_univ]
  change _ = ((fibreBlocks A δ h0 hmono).toBase 1 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
    (glTwist a) (glNodeX A) (glNodeY A) 0 η.1))
  have hl : (glueKBase J hsm G δ h0 hmono hA hδ hδ0 hG (a, η)).1 =
      (fibreBlocks A δ h0 hmono).toBase 1 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
        (glTwist a) (glNodeX A) (glNodeY A) 0 η.1) := by
    simp only [glueKBase, glueKMap, dif_pos h]
    rfl
  rw [← hl, e]
  rfl

/-- **`ρ_a ∘ T_a = ρ_a ∘ (D + K_a)`** for `0 < |a| < a₀`: `ρ_a (1 + (1 - π̂_a)) = ρ_a`. -/
theorem t4zg_rho_glue {a : ℂ} (h : GlueSmall hG a) (η : SE 0) :
    saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0 η) =
      saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 a
        ((crScN J hsm G δ h0 hmono hA hδ hδ0 hG +
          t4zgK J hsm G δ h0 hmono hA hδ hδ0 hG a) 0 η) := by
  have key : ∀ (Θ : (fibreBlocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0),
      (∀ z, Θ (Θ z) = Θ z) → ∀ y, (y + (1 : ℝ) • Θ y) - Θ (y + (1 : ℝ) • Θ y) = y - Θ y := by
    intro Θ hΘ y
    rw [one_smul, map_add, hΘ]
    abel
  have hy : ((crScN J hsm G δ h0 hmono hA hδ hδ0 hG + t4zgK J hsm G δ h0 hmono hA hδ hδ0 hG a)
      0 η).1 = (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 η).1 +
        (t4zgK J hsm G δ h0 hmono hA hδ hδ0 hG a 0 η).1 := rfl
  rw [glueFam_of J hsm G δ h0 hmono hA hδ hδ0 hG h]
  apply Subtype.ext
  rw [saFLvl_val J hsm G δ h0 hmono hA hδ hδ0 hG h, saFLvl_val J hsm G δ h0 hmono hA hδ hδ0 hG h,
    filledOp_val, hy, t4zgK_val J hsm G δ h0 hmono hA hδ hδ0 hG h]
  exact key _ (glTheta_idem (glNodeX_ne_glNodeY A)) _

end Fam

end GWMemoir
