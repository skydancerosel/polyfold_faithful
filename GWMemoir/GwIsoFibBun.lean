import GWMemoir.GwIsoFibSwap
import GWMemoir.GwIsoBunThm

/-!
# The bundle of the node pair of the forms over the self-node family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing
`Φ̂_a` and the projection `π̂_a` of Theorem 2.50, pp. 49–52), §3.1 (the action of `R(z) = 1/z`,
Definition 3.11) and §3.6 (the bundle `W` near a nodal map, pp. 91–98), read through the 2021
book, Definitions 2.6.1–2.6.8.

Over the self-node the forms of class `(2, δ₀)` are read on the two half-cylinders at the node by
their values on `∂_s`, one coordinate for each real coordinate of `E`:

  `F = ∏_{k < dim E} (H^{2,δ₀}(ℝ⁺ × S¹) ⊕ H^{2,δ₀}(ℝ⁻ × S¹))`   (`gwIsoFib_FP`).

At the length `φ(|a|) + 2` of the uniformizer the hat gluing of Theorem 2.50 splits `F` as
`ker ⊖̂_{ρ(a)} ⊕ ker ⊕̂_{ρ(a)}`, and the fibre over the gluing parameter `a` is the image of the
projection `π̂_{ρ(a)}` (`gwIsoFib_rho`), which is all of `F` for `a = 0`.

* `gwIsoFib_rho_isScSmooth`, `gwIsoFib_rho_isScSmooth_one`: `(a, ξ) ↦ π̂_{ρ(a)} ξ` is sc-smooth
  on `{|a| < 1/2} ⊂ ℂ ⊕ F` and on `ℂ ⊕ F¹` (Theorem 2.50(2) and the chain rule);
* **`gwIsoFib_R_isStrongBundleRetraction`**: `R(a, ξ) = (a, π̂_{ρ(a)} ξ)` is a strong bundle
  retraction on `{|a| < 1/2} ◁ F` (Definition 2.6.1 of the book);
* **`gwIsoFib_bundleD`**: the strong bundle `K_D → D` over the disc `D = {|a| < 1/2}` with fibre
  `π̂_{ρ(a)}(F)` over `a`, with its one chart onto `R(D ◁ F)`;
* `gwIsoFib_swG`: `ℤ/2` acting on `F` by the pull-back along `R` (`gwIsoFib_swapOp` in every
  coordinate), commuting with every `π̂_{ρ(a)}`; **`gwIsoFib_isStrongBundleMap_act`**: it acts on
  `K_D` by strong bundle maps covering the identity.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function TopologicalSpace
open Polyfold

noncomputable section

namespace GWMemoir

open Neck StrongBundle

/-! ## 1. Finite products of sc-operators -/

section Pi

variable {ι : Type} [Fintype ι] {F : ι → ScBanach}

/-- `(ξ_k) ↦ (T_k ξ_k)` as an sc-operator of `∏ F_k`. -/
def gwIsoFib_piOp (T : ∀ i, ScOperator (F i) (F i)) : ScOperator (finPiSc F) (finPiSc F) where
  lvl m := ContinuousLinearMap.pi fun i => (T i m).comp (ContinuousLinearMap.proj i)
  incl_comm m x := funext fun i => (T i).incl_comm m (x i)

lemma gwIsoFib_piOp_apply (T : ∀ i, ScOperator (F i) (F i)) (m : ℕ) (x : (finPiSc F) m) (i : ι) :
    gwIsoFib_piOp T m x i = T i m (x i) := rfl

variable (F) in
/-- The `i`-th coordinate `∏ F_k → F_i` as an sc-operator. -/
def gwIsoFib_projOp (i : ι) : ScOperator (finPiSc F) (F i) where
  lvl m := ContinuousLinearMap.proj (R := ℝ) (φ := fun i => F i m) i
  incl_comm _ _ := rfl

variable (F) in
/-- The inclusion `F_i → ∏ F_k` as an sc-operator. -/
def gwIsoFib_singleOp [DecidableEq ι] (i : ι) : ScOperator (F i) (finPiSc F) where
  lvl m := ContinuousLinearMap.single ℝ (fun i => F i m) i
  incl_comm m x := by
    funext j
    change (F j).incl m (Pi.single (M := fun i => F i (m + 1)) i x j) =
      Pi.single (M := fun i => F i m) i ((F i).incl m x) j
    by_cases h : j = i
    · subst h; simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne h, map_zero]

/-- **A map into a finite product is sc-smooth when each coordinate is.** -/
theorem gwIsoFib_isScSmooth_pi {X : ScBanach} {U : Set (X 0)} (hU : IsScDomain X U)
    {f : ∀ i, X 0 → F i 0} (hf : ∀ i, IsScSmooth U (f i)) :
    IsScSmooth (F := finPiSc F) U (fun x => (fun i => f i x : (finPiSc F) 0)) := by
  classical
  have h : IsScSmooth (F := finPiSc F) U
      (fun x => ∑ i ∈ Finset.univ, gwIsoFib_singleOp F i 0 (f i x)) :=
    IsScSmooth.finsetSum hU Finset.univ fun i _ =>
      IsScSmooth.comp hU (isScDomain_univ _) ((gwIsoFib_singleOp F i).isScSmooth
        (isScDomain_univ _)) (hf i) (mapsTo_univ _ _)
  refine IsScSmooth.congr hU (fun x _ => ?_) h
  funext j
  change (∑ i ∈ Finset.univ, Pi.single (M := fun i => F i 0) i (f i x)) j = f j x
  rw [Finset.sum_apply, Finset.sum_pi_single, if_pos (Finset.mem_univ _)]

end Pi

/-! ## 2. The fibre model and the family `π̂_{ρ(a)}` -/

section Rho

variable (N : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ}
  (hβ : IsCutoff β)

/-- **The fibre model** `F = ∏_{k < N} (H^{2+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{2+m,δ_m}(ℝ⁻ × S¹))`: the node
pair of a form, one coordinate for each real coordinate of `E`. -/
abbrev gwIsoFib_FP : ScBanach := finPiSc fun _ : Fin N => scFHat 2 δ h0 hmono

local notation "FP" => gwIsoFib_FP N δ h0 hmono

/-- `π̂_{ρ(a)}` in every coordinate, as an sc-operator of `F`. -/
def gwIsoFib_rhoOp (a : ℂ) : ScOperator (FP) (FP) :=
  gwIsoFib_piOp fun _ => piHatOp 2 δ h0 hmono hβ (gwIsoLen_rho a)

/-- **`π̂_{ρ(a)}` on level `m`.** -/
abbrev gwIsoFib_rho (m : ℕ) (a : ℂ) : (FP) m →L[ℝ] (FP) m :=
  gwIsoFib_rhoOp N δ h0 hmono hβ a m

local notation "RHO" => gwIsoFib_rho N δ h0 hmono hβ

lemma gwIsoFib_rho_apply (m : ℕ) (a : ℂ) (x : (FP) m) (k : Fin N) :
    RHO m a x k = piHatT 2 δ h0 hmono hβ m (gwIsoLen_rho a) (x k) := rfl

lemma gwIsoFib_toBase_rho (m : ℕ) (a : ℂ) (x : (FP) m) :
    (FP).toBase m (RHO m a x) = RHO 0 a ((FP).toBase m x) :=
  (gwIsoFib_rhoOp N δ h0 hmono hβ a).toBase_comm m x

lemma gwIsoFib_piHatT_idem (m : ℕ) (b : ℂ) (x : (scFHat 2 δ h0 hmono) m) :
    piHatT 2 δ h0 hmono hβ m b (piHatT 2 δ h0 hmono hβ m b x) = piHatT 2 δ h0 hmono hβ m b x := by
  unfold piHatT
  split_ifs
  · exact piHatLvl_idem 2 δ h0 hmono hβ _ _ m x
  · rfl

/-- `π̂_{ρ(a)} ∘ π̂_{ρ(a)} = π̂_{ρ(a)}`. -/
lemma gwIsoFib_rho_idem (m : ℕ) (a : ℂ) (x : (FP) m) : RHO m a (RHO m a x) = RHO m a x :=
  funext fun k => gwIsoFib_piHatT_idem δ h0 hmono hβ m _ (x k)

/-- Over the nodal parameter `a = 0` the projection is the identity. -/
lemma gwIsoFib_rho_zero (m : ℕ) (x : (FP) m) : RHO m 0 x = x := by
  funext k
  rw [gwIsoFib_rho_apply, gwIsoLen_rho_zero, piHatT_zero]
  rfl

/-- **`(a, ξ) ↦ π̂_{ρ(a)} ξ` is sc-smooth** on `{|a| < 1/2} ⊂ ℂ ⊕ F`: Theorem 2.50(2) in every
coordinate, composed with the `C^∞` map `ρ`, `|ρ(a)| ≤ |a|`. -/
theorem gwIsoFib_rho_isScSmooth :
    IsScSmooth (E := linFamDom FP) (F := FP) (linFamU FP (1 / 2))
      fun p => RHO 0 p.1 p.2 := by
  have hU : IsScDomain (linFamDom FP) (linFamU FP (1 / 2)) := isScDomain_linFamU
  refine gwIsoFib_isScSmooth_pi hU fun k => ?_
  have hr : IsScSmooth (E := linFamDom FP) (F := ScBanach.const ℂ) (linFamU FP (1 / 2))
      fun p : (linFamDom FP) 0 => gwIsoLen_rho p.1 :=
    IsScSmooth.of_contDiffOn_finiteDimensional hU
      (gwIsoLen_rho_contDiff.comp contDiff_fst).contDiffOn
  have hk : IsScSmooth (E := linFamDom FP) (F := scFHat 2 δ h0 hmono) (linFamU FP (1 / 2))
      fun p : (linFamDom FP) 0 => p.2 k :=
    IsScSmooth.comp hU (isScDomain_univ _)
      ((gwIsoFib_projOp (fun _ : Fin N => scFHat 2 δ h0 hmono) k).isScSmooth
        (isScDomain_univ _))
      (((ScBanach.const ℂ).prodSndOp FP).isScSmooth hU) (mapsTo_univ _ _)
  have hp := IsScSmooth.scPair hU hr hk
  have hV : IsScDomain (linFamDom (scFHat 2 δ h0 hmono)) (linFamU (scFHat 2 δ h0 hmono) (1 / 2)) :=
    isScDomain_linFamU
  refine (IsScSmooth.comp hU hV (isScSmooth_piHatSc 2 δ h0 hmono hβ) hp fun p hp => ?_).congr hU
    fun p _ => ?_
  · exact (gwIsoLen_norm_rho_le p.1).trans_lt hp
  · exact (congrFun (famMap_piHatOp 2 δ h0 hmono hβ) (gwIsoLen_rho p.1, p.2 k)).symm

/-- **`(a, ξ) ↦ π̂_{ρ(a)} ξ` is sc-smooth on `ℂ ⊕ F¹`**, on level `1` of the fibre. -/
theorem gwIsoFib_rho_isScSmooth_one :
    IsScSmooth (E := linFamDom (FP).shift) (F := (FP).shift) (linFamU (FP).shift (1 / 2))
      fun p => RHO 1 p.1 p.2 := by
  have h := (gwIsoFib_rho_isScSmooth N δ h0 hmono hβ).shift isScDomain_linFamU
  have hdom : IsScDomain (linFamDom (FP).shift) (linFamU (FP).shift (1 / 2)) := isScDomain_linFamU
  refine h.congr hdom fun p _ => ?_
  apply levelMap_eq_of_toBase_eq
  exact gwIsoFib_toBase_rho N δ h0 hmono hβ 1 p.1 p.2

end Rho

/-! ## 3. The strong bundle retraction over the disc -/

section Retraction

variable (N : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ}
  (hβ : IsCutoff β)

local notation "FP" => gwIsoFib_FP N δ h0 hmono
local notation "RHO" => gwIsoFib_rho N δ h0 hmono hβ

/-- The disc `D = {|a| < 1/2} ⊂ ℂ` of the gluing parameters. -/
def gwIsoFib_D : Set ((ScBanach.const ℂ) 0) := {a | ‖a‖ < 1 / 2}

lemma gwIsoFib_D_relOpen : IsRelOpenInQuadrant (ScBanach.const ℂ) univ gwIsoFib_D :=
  ⟨isPartialQuadrant_univ _, gwIsoFib_D, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩

lemma gwIsoFib_D_prod (X : ScBanach) :
    gwIsoFib_D ×ˢ (univ : Set (X 0)) = linFamU X (1 / 2) := by
  ext p
  simp only [mem_prod, mem_univ, and_true]
  rfl

lemma gwIsoFib_zero_mem_D : (0 : ℂ) ∈ gwIsoFib_D := by
  change ‖(0 : ℂ)‖ < 1 / 2
  norm_num

/-- **The strong bundle retraction** `R(a, ξ) = (a, π̂_{ρ(a)} ξ)` of `D ◁ F`. -/
def gwIsoFib_R (p : (ScBanach.const ℂ) 0 × (FP) 0) : (ScBanach.const ℂ) 0 × (FP) 0 :=
  (p.1, RHO 0 p.1 p.2)

/-- The forgetful sc-operator `(a, ξ) ↦ a`. -/
abbrev gwIsoFib_fstOp (X : ScBanach) : ScOperator ((ScBanach.const ℂ).prod X) (ScBanach.const ℂ) :=
  (ScBanach.const ℂ).prodFstOp X

/-- **`R` is a strong bundle retraction** on `D ◁ F` (Definition 2.6.1 of the book). -/
theorem gwIsoFib_R_isStrongBundleRetraction :
    IsStrongBundleRetraction (E := ScBanach.const ℂ) (F := FP) gwIsoFib_D
      (gwIsoFib_R N δ h0 hmono hβ) where
  mapsTo p hp := ⟨hp.1, mem_univ _⟩
  fst_independent _ _ _ _ := rfl
  fiber_linear u _ := ⟨fun h h' => map_add (RHO 0 u) h h', fun c h => map_smul (RHO 0 u) c h⟩
  preserves_filtration m k _ u _ hum h hh := by
    obtain ⟨h', rfl⟩ := hh
    exact ⟨hum, RHO k u h', gwIsoFib_toBase_rho N δ h0 hmono hβ k u h'⟩
  isScSmooth_zero := by
    rw [gwIsoFib_D_prod]
    have hU : IsScDomain (linFamDom FP) (linFamU FP (1 / 2)) := isScDomain_linFamU
    exact (((gwIsoFib_fstOp FP).isScSmooth hU).scPair hU
      (gwIsoFib_rho_isScSmooth N δ h0 hmono hβ)).congr hU fun _ _ => rfl
  isScSmooth_one := by
    rw [gwIsoFib_D_prod]
    have hU : IsScDomain (linFamDom (FP).shift) (linFamU (FP).shift (1 / 2)) :=
      isScDomain_linFamU
    refine IsScSmooth.congr hU ?_ (((gwIsoFib_fstOp (FP).shift).isScSmooth hU).scPair hU
      (gwIsoFib_rho_isScSmooth_one N δ h0 hmono hβ))
    intro p _
    refine Prod.ext rfl ?_
    change RHO 1 p.1 p.2 = Function.invFun ((FP).toBase 1) (RHO 0 p.1 ((FP).toBase 1 p.2))
    rw [← gwIsoFib_toBase_rho N δ h0 hmono hβ 1,
      Function.leftInverse_invFun ((FP).toBase_injective 1)]
  idem p _ := Prod.ext rfl (gwIsoFib_rho_idem N δ h0 hmono hβ 0 p.1 p.2)

/-- **The points of `K = R(D ◁ F)`**: `|a| < 1/2` and `π̂_{ρ(a)} ξ = ξ`. -/
theorem gwIsoFib_mem_K_iff (p : (ScBanach.const ℂ) 0 × (FP) 0) :
    p ∈ gwIsoFib_R N δ h0 hmono hβ '' (gwIsoFib_D ×ˢ univ) ↔
      p.1 ∈ gwIsoFib_D ∧ RHO 0 p.1 p.2 = p.2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, gwIsoFib_rho_idem N δ h0 hmono hβ 0 q.1 q.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p, ⟨h1, mem_univ _⟩, Prod.ext rfl h2⟩

/-- The base retraction of `R` is the identity of `D`. -/
theorem gwIsoFib_baseRetract :
    ((gwIsoFib_R_isStrongBundleRetraction N δ h0 hmono hβ).baseRetraction
      gwIsoFib_D_relOpen).retract = gwIsoFib_D := by
  ext a
  rw [ScRetraction.mem_retract_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

end Retraction

/-! ## 4. The strong bundle `K_D → D` -/

section BundleD

variable (N : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ}
  (hβ : IsCutoff β)

local notation "FP" => gwIsoFib_FP N δ h0 hmono
local notation "RHO" => gwIsoFib_rho N δ h0 hmono hβ

/-- The centre `0` of the disc. -/
def gwIsoFib_d0 : gwIsoFib_D := ⟨0, gwIsoFib_zero_mem_D⟩

/-- **The disc `D` as an M-polyfold** (on `ULift`), with its single chart. -/
abbrev gwIsoFib_PD : MPolyfold (ULift.{1} gwIsoFib_D) :=
  saUPolyR gwIsoFib_D_relOpen.isScRetract gwIsoFib_d0

/-- The fibre `π̂_{ρ(a)}(F) = ker(π̂_{ρ(a)} - 1)`, a closed subspace of `F₀`. -/
def gwIsoFib_L (a : ℂ) : Submodule ℝ ((FP) 0) :=
  LinearMap.ker ((RHO 0 a - ContinuousLinearMap.id ℝ _ : (FP) 0 →L[ℝ] (FP) 0) : (FP) 0 →ₗ[ℝ] (FP) 0)

lemma gwIsoFib_mem_L {a : ℂ} {ξ : (FP) 0} : ξ ∈ gwIsoFib_L N δ h0 hmono hβ a ↔ RHO 0 a ξ = ξ := by
  rw [gwIsoFib_L, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero]

lemma gwIsoFib_isClosed_L (a : ℂ) : IsClosed (gwIsoFib_L N δ h0 hmono hβ a : Set ((FP) 0)) :=
  ContinuousLinearMap.isClosed_ker _

instance gwIsoFib_completeSpace_L (a : ℂ) : CompleteSpace (gwIsoFib_L N δ h0 hmono hβ a) :=
  (gwIsoFib_isClosed_L N δ h0 hmono hβ a).completeSpace_coe

/-- **The total space** `K_D = {(a, ξ) : |a| < 1/2, π̂_{ρ(a)} ξ = ξ}`. -/
def gwIsoFib_KDset : Set (ULift.{1} gwIsoFib_D × (FP) 0) :=
  {p | RHO 0 p.1.down.1 p.2 = p.2}

/-- The total space as a type. -/
abbrev gwIsoFib_KD : Type 1 := gwIsoFib_KDset N δ h0 hmono hβ

local notation "KD" => gwIsoFib_KD N δ h0 hmono hβ

/-- The projection `K_D → D`. -/
def gwIsoFib_pD : KD → ULift.{1} gwIsoFib_D := fun k => k.1.1

/-- The fibre of `K_D` over `x` is `π̂_{ρ(a)}(F)`, `a = x`. -/
def gwIsoFib_fibEquiv (x : ULift.{1} gwIsoFib_D) :
    (gwIsoFib_pD N δ h0 hmono hβ ⁻¹' {x}) ≃ gwIsoFib_L N δ h0 hmono hβ x.down.1 where
  toFun v := ⟨v.1.1.2, (gwIsoFib_mem_L N δ h0 hmono hβ).2 (by
    have h : v.1.1.1 = x := v.2
    have h2 : RHO 0 v.1.1.1.down.1 v.1.1.2 = v.1.1.2 := v.1.2
    rw [h] at h2; exact h2)⟩
  invFun w := ⟨⟨(x, w.1), (gwIsoFib_mem_L N δ h0 hmono hβ).1 w.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨x', ξ⟩, hk⟩, h⟩
    have h' : x' = x := h
    subst h'
    rfl
  right_inv _ := rfl

instance gwIsoFib_addFib (x : ULift.{1} gwIsoFib_D) :
    AddCommGroup (gwIsoFib_pD N δ h0 hmono hβ ⁻¹' {x}) :=
  (gwIsoFib_fibEquiv N δ h0 hmono hβ x).addCommGroup

instance gwIsoFib_modFib (x : ULift.{1} gwIsoFib_D) :
    Module ℝ (gwIsoFib_pD N δ h0 hmono hβ ⁻¹' {x}) :=
  (gwIsoFib_fibEquiv N δ h0 hmono hβ x).module ℝ

/-- The fibre of `K_D` over `x` and `π̂_{ρ(a)}(F)`, as a topological linear isomorphism. -/
def gwIsoFib_fibCLE (x : ULift.{1} gwIsoFib_D) :
    (gwIsoFib_pD N δ h0 hmono hβ ⁻¹' {x}) ≃L[ℝ] gwIsoFib_L N δ h0 hmono hβ x.down.1 where
  toLinearEquiv := (gwIsoFib_fibEquiv N δ h0 hmono hβ x).linearEquiv ℝ
  continuous_toFun :=
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun :=
    ((continuous_const.prodMk (continuous_subtype_val)).subtype_mk _).subtype_mk _

lemma gwIsoFib_fibCLE_apply (x : ULift.{1} gwIsoFib_D) (v : gwIsoFib_pD N δ h0 hmono hβ ⁻¹' {x}) :
    (gwIsoFib_fibCLE N δ h0 hmono hβ x v : (FP) 0) = v.1.1.2 := rfl

/-- A point of `K_D`. -/
def gwIsoFib_k0 : KD := ⟨(ULift.up gwIsoFib_d0, 0), map_zero _⟩

open scoped Classical in
/-- The bundle chart `(x, ξ) ↦ (x, ξ)` onto `R(D ◁ F)`. -/
def gwIsoFib_chartPE : PartialEquiv KD ((ScBanach.const ℂ) 0 × (FP) 0) where
  toFun k := (k.1.1.down.1, k.1.2)
  invFun p := if h : p.1 ∈ gwIsoFib_D ∧ RHO 0 p.1 p.2 = p.2 then
      ⟨(ULift.up ⟨p.1, h.1⟩, p.2), h.2⟩ else gwIsoFib_k0 N δ h0 hmono hβ
  source := univ
  target := gwIsoFib_R N δ h0 hmono hβ '' (gwIsoFib_D ×ˢ univ)
  map_source' k _ := (gwIsoFib_mem_K_iff N δ h0 hmono hβ _).2 ⟨k.1.1.down.2, k.2⟩
  map_target' _ _ := mem_univ _
  left_inv' k _ := by
    have h : k.1.1.down.1 ∈ gwIsoFib_D ∧ RHO 0 k.1.1.down.1 k.1.2 = k.1.2 := ⟨k.1.1.down.2, k.2⟩
    simp only [dif_pos h]
  right_inv' p hp := by
    have h := (gwIsoFib_mem_K_iff N δ h0 hmono hβ p).1 hp
    simp only [dif_pos h]

/-- **The strong bundle chart of `K_D`** over the chart of `D`, with the strong bundle retraction
`R(a, ξ) = (a, π̂_{ρ(a)} ξ)`. -/
def gwIsoFib_chart : StrongBundleChart gwIsoFib_PD (gwIsoFib_pD N δ h0 hmono hβ) where
  φ := saURetractChart gwIsoFib_D_relOpen.isScRetract gwIsoFib_d0
  isChart := gwIsoFib_PD.isChart_of_mem (mem_singleton _)
  F := FP
  U := gwIsoFib_D
  R := gwIsoFib_R N δ h0 hmono hβ
  relOpen := gwIsoFib_D_relOpen
  isRetraction := gwIsoFib_R_isStrongBundleRetraction N δ h0 hmono hβ
  base_retract := gwIsoFib_baseRetract N δ h0 hmono hβ
  toPartialEquiv := gwIsoFib_chartPE N δ h0 hmono hβ
  source_eq := preimage_univ.symm
  target_eq := rfl
  continuousOn_toFun := ((continuous_subtype_val.comp (continuous_uliftDown.comp
    (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (gwIsoFib_R N δ h0 hmono hβ '' (gwIsoFib_D ×ˢ univ)).domRestrict
        (gwIsoFib_chartPE N δ h0 hmono hβ).symm =
        fun q => ⟨(ULift.up ⟨q.1.1, ((gwIsoFib_mem_K_iff N δ h0 hmono hβ _).1 q.2).1⟩, q.1.2),
          ((gwIsoFib_mem_K_iff N δ h0 hmono hβ _).1 q.2).2⟩ := by
      funext q
      change (if h : (q : (ScBanach.const ℂ) 0 × (FP) 0).1 ∈ gwIsoFib_D ∧
          RHO 0 (q : (ScBanach.const ℂ) 0 × (FP) 0).1 (q : (ScBanach.const ℂ) 0 × (FP) 0).2 =
            (q : (ScBanach.const ℂ) 0 × (FP) 0).2 then _ else _) = _
      rw [dif_pos ((gwIsoFib_mem_K_iff N δ h0 hmono hβ _).1 q.2)]
    change Continuous ((gwIsoFib_R N δ h0 hmono hβ '' (gwIsoFib_D ×ˢ univ)).domRestrict
      (gwIsoFib_chartPE N δ h0 hmono hβ).symm)
    rw [e]
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_uliftUp.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    · exact continuous_snd.comp continuous_subtype_val
  covers _ _ := rfl
  fiber_linear x _ := by
    have e : (fun v : gwIsoFib_pD N δ h0 hmono hβ ⁻¹' {x} =>
        ((gwIsoFib_chartPE N δ h0 hmono hβ) v).2) =
        fun v => ((gwIsoFib_L N δ h0 hmono hβ x.down.1).subtype.comp
          ((gwIsoFib_fibEquiv N δ h0 hmono hβ x).linearEquiv ℝ).toLinearMap) v := rfl
    rw [e]
    exact LinearMap.isLinear _

/-- **The strong bundle `K_D → D`** with fibre `π̂_{ρ(a)}(F)` over `a`, and its one chart. -/
def gwIsoFib_bundleD : StrongBundle gwIsoFib_PD (gwIsoFib_pD N δ h0 hmono hβ) where
  continuous := continuous_fst.comp continuous_subtype_val
  surjective x := ⟨⟨(x, 0), map_zero _⟩, rfl⟩
  banachable x := ⟨gwIsoFib_L N δ h0 hmono hβ x.down.1, inferInstance, inferInstance,
    inferInstance, ⟨gwIsoFib_fibCLE N δ h0 hmono hβ x⟩⟩
  atlas :=
    { charts := {gwIsoFib_chart N δ h0 hmono hβ}
      compatible := by
        rintro c hc c' hc'
        rw [mem_singleton_iff.1 hc, mem_singleton_iff.1 hc']
        exact StrongBundleChart.compatible_self _
      cover := fun _ => ⟨gwIsoFib_chart N δ h0 hmono hβ, mem_singleton _, mem_univ _⟩ }

/-- The fibre `L(a) ⊂ F = ULift F₀`: `π̂_{ρ(a)}(F)` in the universe of the base. -/
def gwIsoFib_LU (a : ℂ) : Submodule ℝ (ULift.{1} ((FP) 0)) :=
  (gwIsoFib_L N δ h0 hmono hβ a).comap
    (ContinuousLinearEquiv.ulift : ULift.{1} ((FP) 0) ≃L[ℝ] (FP) 0).toLinearEquiv.toLinearMap

lemma gwIsoFib_mem_LU {a : ℂ} {v : ULift.{1} ((FP) 0)} :
    v ∈ gwIsoFib_LU N δ h0 hmono hβ a ↔ v.down ∈ gwIsoFib_L N δ h0 hmono hβ a := Iff.rfl

/-- `π̂_{ρ(a)}(F) ≃L L(a)`. -/
def gwIsoFib_upCLE (a : ℂ) :
    gwIsoFib_L N δ h0 hmono hβ a ≃L[ℝ] gwIsoFib_LU N δ h0 hmono hβ a :=
  ContinuousLinearEquiv.equivOfInverse
    ((((ContinuousLinearEquiv.ulift.symm : (FP) 0 ≃L[ℝ] ULift.{1} ((FP) 0)) :
      (FP) 0 →L[ℝ] ULift.{1} ((FP) 0)).comp
      (gwIsoFib_L N δ h0 hmono hβ a).subtypeL).codRestrict _ fun v => v.2)
    ((((ContinuousLinearEquiv.ulift : ULift.{1} ((FP) 0) ≃L[ℝ] (FP) 0) :
      ULift.{1} ((FP) 0) →L[ℝ] (FP) 0).comp
      (gwIsoFib_LU N δ h0 hmono hβ a).subtypeL).codRestrict _ fun v => v.2)
    (fun _ => rfl) fun _ => rfl

/-- Over the nodal parameter the fibre is all of `F₀`. -/
theorem gwIsoFib_L_zero : gwIsoFib_L N δ h0 hmono hβ 0 = ⊤ :=
  eq_top_iff.2 fun ξ _ => (gwIsoFib_mem_L N δ h0 hmono hβ).2 (gwIsoFib_rho_zero N δ h0 hmono hβ 0 ξ)

end BundleD

/-! ## 5. The action of `ℤ/2` by the pull-back along `R` -/

section Act

variable (N : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ}
  (hβ : IsCutoff β)

local notation "FP" => gwIsoFib_FP N δ h0 hmono
local notation "RHO" => gwIsoFib_rho N δ h0 hmono hβ
local notation "KD" => gwIsoFib_KD N δ h0 hmono hβ
local notation "BD" => gwIsoFib_bundleD N δ h0 hmono hβ

/-- The pull-back along `R` in every coordinate of `F`. -/
abbrev gwIsoFib_swapFP : ScOperator (FP) (FP) :=
  gwIsoFib_piOp fun _ => gwIsoFib_swapOp 2 δ h0 hmono

/-- **The action of `ℤ/2` on `F`**: `0` by the identity, `1` by the pull-back along `R`. -/
def gwIsoFib_swG (g : Multiplicative (ZMod 2)) : ScOperator (FP) (FP) where
  lvl m := if Multiplicative.toAdd g = 0 then ContinuousLinearMap.id ℝ _
    else gwIsoFib_swapFP N δ h0 hmono m
  incl_comm m x := by
    split_ifs
    · rfl
    · exact (gwIsoFib_swapFP N δ h0 hmono).incl_comm m x

local notation "SW" => gwIsoFib_swG N δ h0 hmono

lemma gwIsoFib_swG_cases (g : Multiplicative (ZMod 2)) (m : ℕ) :
    (Multiplicative.toAdd g = 0 ∧ SW g m = ContinuousLinearMap.id ℝ _) ∨
      (Multiplicative.toAdd g = 1 ∧ SW g m = gwIsoFib_swapFP N δ h0 hmono m) := by
  rcases gwIso_zmod2 (Multiplicative.toAdd g) with h | h
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg (h ▸ gwIso_one_ne_zero)⟩

lemma gwIsoFib_swG_one (m : ℕ) (x : (FP) m) : SW 1 m x = x := by
  change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then
    ContinuousLinearMap.id ℝ _ else gwIsoFib_swapFP N δ h0 hmono m) x = x
  rw [if_pos (show Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 from rfl)]; rfl

lemma gwIsoFib_swapFP_swapFP (m : ℕ) (x : (FP) m) :
    gwIsoFib_swapFP N δ h0 hmono m (gwIsoFib_swapFP N δ h0 hmono m x) = x :=
  funext fun k => gwIsoFib_swap_swap (x k)

/-- **The action is a group action** on every level. -/
theorem gwIsoFib_swG_mul (g h : Multiplicative (ZMod 2)) (m : ℕ) (x : (FP) m) :
    SW (g * h) m x = SW g m (SW h m x) := by
  have e : Multiplicative.toAdd (g * h) = Multiplicative.toAdd g + Multiplicative.toAdd h := rfl
  rcases gwIsoFib_swG_cases N δ h0 hmono (g * h) m with ⟨hgh, egh⟩ | ⟨hgh, egh⟩ <;>
    rcases gwIsoFib_swG_cases N δ h0 hmono g m with ⟨hg, eg⟩ | ⟨hg, eg⟩ <;>
    rcases gwIsoFib_swG_cases N δ h0 hmono h m with ⟨hh, eh⟩ | ⟨hh, eh⟩ <;>
    rw [egh, eg, eh] <;> rw [e, hg, hh] at hgh <;> simp only [add_zero, zero_add,
      gwIso_one_add_one] at hgh <;>
    first
    | rfl
    | exact absurd hgh gwIso_one_ne_zero
    | exact absurd hgh.symm gwIso_one_ne_zero
    | exact (gwIsoFib_swapFP_swapFP N δ h0 hmono m x).symm

/-- **`π̂_{ρ(a)}` commutes with the action of `ℤ/2`** (`gwIsoFib_piHatT_swap` in every
coordinate). -/
theorem gwIsoFib_rho_swG (g : Multiplicative (ZMod 2)) (m : ℕ) (a : ℂ) (x : (FP) m) :
    RHO m a (SW g m x) = SW g m (RHO m a x) := by
  rcases gwIsoFib_swG_cases N δ h0 hmono g m with ⟨-, eg⟩ | ⟨-, eg⟩ <;> rw [eg]
  · rfl
  · exact funext fun k => gwIsoFib_piHatT_swap hβ m _ (x k)

lemma gwIsoFib_swG_mem_L (g : Multiplicative (ZMod 2)) {a : ℂ} {ξ : (FP) 0}
    (h : ξ ∈ gwIsoFib_L N δ h0 hmono hβ a) : SW g 0 ξ ∈ gwIsoFib_L N δ h0 hmono hβ a := by
  rw [gwIsoFib_mem_L] at h ⊢
  rw [gwIsoFib_rho_swG, h]

/-- `g ∗ (a, ξ) = (a, g ξ)` on `K_D`. -/
def gwIsoFib_actD (g : Multiplicative (ZMod 2)) (k : KD) : KD :=
  ⟨(k.1.1, SW g 0 k.1.2), by
    change RHO 0 k.1.1.down.1 (SW g 0 k.1.2) = SW g 0 k.1.2
    rw [gwIsoFib_rho_swG]
    exact congrArg (SW g 0) k.2⟩

/-- The ambient sc-operator `(a, ξ) ↦ (a, T ξ)` of `ℂ ⊕ X`. -/
abbrev gwIsoFib_ambOp {X : ScBanach} (T : ScOperator X X) :
    ScOperator ((ScBanach.const ℂ).prod X) ((ScBanach.const ℂ).prod X) :=
  (ScOperator.id (ScBanach.const ℂ)).prodMap T

lemma gwIsoFib_chart_mem : gwIsoFib_chart N δ h0 hmono hβ ∈ (BD).atlas.charts := mem_singleton _

lemma gwIsoFib_mem_K_amb (g : Multiplicative (ZMod 2)) {z : (ScBanach.const ℂ) 0 × (FP) 0}
    (hz : z ∈ gwIsoFib_R N δ h0 hmono hβ '' (gwIsoFib_D ×ˢ univ)) :
    (z.1, SW g 0 z.2) ∈ gwIsoFib_R N δ h0 hmono hβ '' (gwIsoFib_D ×ˢ univ) := by
  obtain ⟨h1, h2⟩ := (gwIsoFib_mem_K_iff N δ h0 hmono hβ z).1 hz
  refine (gwIsoFib_mem_K_iff N δ h0 hmono hβ _).2 ⟨h1, ?_⟩
  change RHO 0 z.1 (SW g 0 z.2) = SW g 0 z.2
  rw [gwIsoFib_rho_swG, h2]

lemma gwIsoFib_chart_symm {z : (ScBanach.const ℂ) 0 × (FP) 0}
    (hz : z ∈ gwIsoFib_R N δ h0 hmono hβ '' (gwIsoFib_D ×ˢ univ)) :
    ((gwIsoFib_chartPE N δ h0 hmono hβ).symm z).1 =
      (ULift.up ⟨z.1, ((gwIsoFib_mem_K_iff N δ h0 hmono hβ z).1 hz).1⟩, z.2) := by
  classical
  change (if h : z.1 ∈ gwIsoFib_D ∧ RHO 0 z.1 z.2 = z.2 then
    (⟨(ULift.up ⟨z.1, h.1⟩, z.2), h.2⟩ : KD) else gwIsoFib_k0 N δ h0 hmono hβ).1 = _
  rw [dif_pos ((gwIsoFib_mem_K_iff N δ h0 hmono hβ z).1 hz)]

/-- `g ∗ ·` is sc-smooth on `K_D[0]`: in the chart it is `(a, ξ) ↦ (a, g ξ)`. -/
theorem gwIsoFib_isScSmoothMap_actD (g : Multiplicative (ZMod 2)) :
    (BD).toMPolyfold0.IsScSmoothMap (BD).toMPolyfold0 (gwIsoFib_actD N δ h0 hmono hβ g) := by
  have hc := gwIsoFib_chart_mem N δ h0 hmono hβ
  refine MPolyfold.isScSmoothMap_of_local fun k =>
    ⟨(gwIsoFib_chart N δ h0 hmono hβ).toMChart (BD).continuous,
      (gwIsoFib_chart N δ h0 hmono hβ).toMChart (BD).continuous, univ,
      (BD).isChart_toMChart hc, (BD).isChart_toMChart hc, isOpen_univ, mem_univ k,
      fun _ _ => mem_univ _, fun _ _ => mem_univ _, ?_⟩
  have himg : ((gwIsoFib_chart N δ h0 hmono hβ).toMChart (BD).continuous) '' univ =
      gwIsoFib_R N δ h0 hmono hβ '' (gwIsoFib_D ×ˢ univ) :=
    ((gwIsoFib_chart N δ h0 hmono hβ).toMChart (BD).continuous).image_source
  rw [himg]
  refine ((gwIsoFib_ambOp (SW g)).isScSmoothRetractMap
    ((gwIsoFib_chart N δ h0 hmono hβ).isScRetract)
    (O₁ := gwIsoFib_R N δ h0 hmono hβ '' (gwIsoFib_D ×ˢ univ))
    fun z hz => gwIsoFib_mem_K_amb N δ h0 hmono hβ g hz).congr fun z hz => ?_
  change (z.1, SW g 0 z.2) =
    (((gwIsoFib_actD N δ h0 hmono hβ g ((gwIsoFib_chartPE N δ h0 hmono hβ).symm z)).1.1.down.1,
      (gwIsoFib_actD N δ h0 hmono hβ g ((gwIsoFib_chartPE N δ h0 hmono hβ).symm z)).1.2))
  simp only [gwIsoFib_actD, gwIsoFib_chart_symm N δ h0 hmono hβ hz]

/-- `g ∗ ·` maps `K_D[1]` into itself. -/
theorem gwIsoFib_mapsTo_oneSet_actD (g : Multiplicative (ZMod 2)) :
    MapsTo (gwIsoFib_actD N δ h0 hmono hβ g) (BD).oneSet (BD).oneSet := by
  have hc := gwIsoFib_chart_mem N δ h0 hmono hβ
  intro k hk
  rw [(BD).mem_oneSet_iff hc (mem_univ _)] at hk ⊢
  obtain ⟨w, hw⟩ := hk
  exact ⟨SW g 1 w, ((SW g).toBase_comm 1 w).trans (congrArg (SW g 0) hw)⟩

/-- `g ∗ ·` is sc-smooth on `K_D[1]`: in the chart `Φ[1]` it is `(a, ξ) ↦ (a, g ξ)` on
`ℂ ⊕ F¹`. -/
theorem gwIsoFib_isScSmoothMap_one_actD (g : Multiplicative (ZMod 2)) :
    (BD).toMPolyfold1.IsScSmoothMap (BD).toMPolyfold1
      (oneRestrict BD BD (gwIsoFib_actD N δ h0 hmono hβ g)
        (gwIsoFib_mapsTo_oneSet_actD N δ h0 hmono hβ g)) := by
  have hc := gwIsoFib_chart_mem N δ h0 hmono hβ
  refine MPolyfold.isScSmoothMap_of_local fun y => ⟨oneChart hc y, oneChart hc
    (oneRestrict BD BD (gwIsoFib_actD N δ h0 hmono hβ g)
      (gwIsoFib_mapsTo_oneSet_actD N δ h0 hmono hβ g) y), univ,
    (BD).isChart_oneChart hc y, (BD).isChart_oneChart hc _, isOpen_univ, mem_univ y,
    fun _ _ => trivial, fun _ _ => trivial, ?_⟩
  have hsrc : (oneChart hc y).source = univ := eq_univ_of_forall fun _ => trivial
  have himg : (oneChart hc y) '' univ = strongShiftOne (gwIsoFib_chart N δ h0 hmono hβ).K := by
    rw [← hsrc]; exact (oneChart hc y).image_source
  rw [himg]
  refine ((gwIsoFib_ambOp (SW g).shift).isScSmoothRetractMap
    ((gwIsoFib_chart N δ h0 hmono hβ).isScRetract_one)
    (O₁ := strongShiftOne (gwIsoFib_chart N δ h0 hmono hβ).K) fun z hz => ?_).congr
      fun z hz => ?_
  · change (z.1, (FP).toBase 1 (SW g 1 z.2)) ∈ gwIsoFib_R N δ h0 hmono hβ '' (gwIsoFib_D ×ˢ univ)
    rw [(SW g).toBase_comm]
    exact gwIsoFib_mem_K_amb N δ h0 hmono hβ g hz
  · have hp := oneChart_symm_apply (B := BD) hc y hz
    change (z.1, SW g 1 z.2) = (gwIsoFib_chart N δ h0 hmono hβ).liftOne
      (gwIsoFib_actD N δ h0 hmono hβ g ((BD).oneVal ((oneChart hc y).symm z)))
    rw [hp]
    unfold StrongBundleChart.liftOne
    change (z.1, SW g 1 z.2) = ((gwIsoFib_actD N δ h0 hmono hβ g
      ((gwIsoFib_chartPE N δ h0 hmono hβ).symm (z.1, (FP).toBase 1 z.2))).1.1.down.1,
      Function.invFun ((FP).toBase 1) (gwIsoFib_actD N δ h0 hmono hβ g
      ((gwIsoFib_chartPE N δ h0 hmono hβ).symm (z.1, (FP).toBase 1 z.2))).1.2)
    have hs := gwIsoFib_chart_symm N δ h0 hmono hβ (z := (z.1, (FP).toBase 1 z.2)) hz
    simp only [gwIsoFib_actD]
    rw [hs]
    refine Prod.ext rfl ?_
    change SW g 1 z.2 = Function.invFun ((FP).toBase 1) (SW g 0 ((FP).toBase 1 z.2))
    rw [← (SW g).toBase_comm, Function.leftInverse_invFun ((FP).toBase_injective 1)]

/-- The fibre map of `g ∗ ·` on `π̂_{ρ(a)}(F)`. -/
def gwIsoFib_swL (g : Multiplicative (ZMod 2)) (a : ℂ) :
    gwIsoFib_L N δ h0 hmono hβ a →ₗ[ℝ] gwIsoFib_L N δ h0 hmono hβ a :=
  ((SW g 0).toLinearMap.comp (gwIsoFib_L N δ h0 hmono hβ a).subtype).codRestrict _
    fun v => gwIsoFib_swG_mem_L N δ h0 hmono hβ g v.2

/-- **`ℤ/2` acts on `K_D` by strong bundle maps** covering the identity of `D`. -/
theorem gwIsoFib_isStrongBundleMap_act (g : Multiplicative (ZMod 2)) :
    (BD).IsStrongBundleMap BD id (gwIsoFib_actD N δ h0 hmono hβ g) where
  covers _ := rfl
  fiber_linear x := by
    let e := (gwIsoFib_fibEquiv N δ h0 hmono hβ x).linearEquiv ℝ
    have h : fiberRestrict (gwIsoFib_pD N δ h0 hmono hβ) (gwIsoFib_pD N δ h0 hmono hβ) id
        (gwIsoFib_actD N δ h0 hmono hβ g) (fun _ => rfl) x =
        e.symm.toLinearMap.comp ((gwIsoFib_swL N δ h0 hmono hβ g x.down.1).comp e.toLinearMap) := by
      funext v
      apply Subtype.ext; apply Subtype.ext
      exact Prod.ext v.2 rfl
    rw [h]; exact LinearMap.isLinear _
  isScSmoothMap := gwIsoFib_isScSmoothMap_actD N δ h0 hmono hβ g
  mapsTo_oneSet := gwIsoFib_mapsTo_oneSet_actD N δ h0 hmono hβ g
  isScSmoothMap_one := gwIsoFib_isScSmoothMap_one_actD N δ h0 hmono hβ g

end Act

/-! ## 6. The pull-back to the core of the self-node family -/

section Core

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hF : gwIsoKI_Far A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ}
  (hβ : IsCutoff β)

local notation "NE" => Module.finrank ℝ E
local notation "FP" => gwIsoFib_FP (Module.finrank ℝ E) δ h0 hmono
local notation "KD" => gwIsoFib_KD (Module.finrank ℝ E) δ h0 hmono hβ
local notation "BD" => gwIsoFib_bundleD (Module.finrank ℝ E) δ h0 hmono hβ
local notation "PD" => gwIsoFib_pD (Module.finrank ℝ E) δ h0 hmono hβ
local notation "OO" => gwIsoLF_O S j hD hF hδ0 hβ
local notation "SE" => sectionSc A δ h0 hmono hD

/-- **The gluing parameter** `q = (a, v) ↦ a`, from the core `O` to the disc `D`. -/
def gwIsoFib_par (q : OO) : ULift.{1} gwIsoFib_D :=
  ULift.up ⟨q.down.1.1, gwIsoKP_a1_half hF q.down.2.1⟩

local notation "PAR" => gwIsoFib_par S j hD hF hδ0 hβ

/-- `q ↦ a` is sc-smooth: it is the restriction of `(a, v) ↦ a`. -/
theorem gwIsoFib_par_isScSmoothMap :
    (gwIsoLF_poly S j hD hF hδ0 hβ).IsScSmoothMap gwIsoFib_PD PAR :=
  saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
    (((ScBanach.const ℂ).prodFstOp SE).isScSmooth (isScDomain_univ _)) (fun _ _ => trivial)
    fun _ _ => rfl

/-- **The total space** `K = {(q, (a, ξ)) : a = a(q), π̂_{ρ(a)} ξ = ξ}` over the core. -/
abbrev gwIsoFib_K : Type 1 := pullbackSpace PD PAR

local notation "KK" => gwIsoFib_K S j hD hF hδ0 hβ

instance gwIsoFib_paracompact_K : ParacompactSpace KK :=
  (BD).paracompactSpace_pullback (gwIsoLF_poly S j hD hF hδ0 hβ) PAR

/-- **The strong bundle `K → O`**: the pull-back of `K_D → D` along `q ↦ a(q)`; its fibre over
`q = (a, v)` is `π̂_{ρ(a)}(F)`. -/
def gwIsoFib_B : StrongBundle (gwIsoLF_poly S j hD hF hδ0 hβ) (pullbackProj PD PAR) :=
  (BD).pullback (gwIsoFib_par_isScSmoothMap S j hD hF hδ0 hβ)

/-- **`ℤ/2` on `K`**: `g ∗ (q, (a, ξ)) = (g ∗ q, (a, g ξ))`, the pull-back along `R` on the forms
over the action `(a, v) ↦ (a, g v)` on the core. -/
@[reducible] def gwIsoFib_mulAction : MulAction GwIsoUG KK :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  { smul := fun g k => ⟨(g • k.1.1, gwIsoFib_actD (Module.finrank ℝ E) δ h0 hmono hβ g.down k.1.2),
      k.2⟩
    one_smul := fun _ => Subtype.ext (Prod.ext (one_smul _ _) (Subtype.ext (Prod.ext rfl
      (gwIsoFib_swG_one (Module.finrank ℝ E) δ h0 hmono 0 _))))
    mul_smul := fun g h _ => Subtype.ext (Prod.ext (mul_smul _ _ _) (Subtype.ext (Prod.ext rfl
      (gwIsoFib_swG_mul (Module.finrank ℝ E) δ h0 hmono g.down h.down 0 _)))) }

/-- **`ℤ/2` acts on `K` by strong bundle maps** covering its action on `O` (the universal
property of the pull-back, with `gwIsoFib_isStrongBundleMap_act`). -/
theorem gwIsoFib_isStrongBundleMap_smul (g : GwIsoUG) :
    letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
    letI := gwIsoFib_mulAction S j hD hF hδ0 hβ
    (gwIsoFib_B S j hD hF hδ0 hβ).IsStrongBundleMap (gwIsoFib_B S j hD hF hδ0 hβ)
      (fun q => g • q) fun k : KK => g • k := by
  let _ := gwIsoLF_mulAction S j hD hF hδ0 hβ
  have hf := gwIsoFib_par_isScSmoothMap S j hD hF hδ0 hβ
  have h1 := (BD).isStrongBundleMap_pullbackProj' hf
  have h2 := (gwIsoFib_isStrongBundleMap_act (Module.finrank ℝ E) δ h0 hmono hβ g.down).comp h1
  have h3 : (gwIsoFib_B S j hD hF hδ0 hβ).IsStrongBundleMap BD (PAR ∘ fun q => g • q)
      (gwIsoFib_actD (Module.finrank ℝ E) δ h0 hmono hβ g.down ∘ pullbackProj' PD PAR) :=
    h2.congr_base (funext fun _ => rfl)
  exact isStrongBundleMap_pullbackPair BD hf (gwIsoLF_smooth_smul S j hD hF hδ0 hβ g) h3

/-- **The fibre of `K` over `q`** and `L(a(q)) ⊂ F`. -/
def gwIsoFib_fiber (q : OO) :
    (pullbackProj PD PAR ⁻¹' {q}) ≃L[ℝ] gwIsoFib_LU (Module.finrank ℝ E) δ h0 hmono hβ q.down.1.1 :=
  (pullbackFiberCLE q).trans ((gwIsoFib_fibCLE (Module.finrank ℝ E) δ h0 hmono hβ (PAR q)).trans
    (gwIsoFib_upCLE (Module.finrank ℝ E) δ h0 hmono hβ q.down.1.1))

end Core

end GWMemoir
