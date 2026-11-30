import GWMemoir.SaQFredJVHDer

/-!
# The operator `Â` on the core pieces of the nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map
`Â : B_{1/2} ⊕ E^{(N)} ⊕ F^{(K)} → F^{(M)}` (p. 106) and Prop 4.12 (pp. 107, 165–170).

Away from the necks the gluing `⊕_a` is the identity (p. 165): on the core pieces of the
surface, read in the disc charts, `Â(a, u, η) = A(u) η`, independent of `a`.  In the block
space the core pieces are the disc blocks `v_{i,l}` (`discBlock`), with no asymptotic constant.
Here:

* `saQJVI_TCL`, `saQJVI_TC`: `T^c_i(v) = (0, (v_{i,l})_l)`, the disc `i` as an argument of the
  operator family `M` of `SaQFredJVC1N.lean`, with `‖T^c_i‖ ≤ 1` (`saQJVI_norm_TCL_le`).
* **`saQJVI_core`, `saQJVI_core1`**: `Â` on the core pieces, for `i = 0, 1`, all discs and all
  rows: `(a, u, ζ) ↦ (A(u_i)_k ζ_i)_{i,k}` with `ζ_i ∈ F = (H^{2+m,δ_m})^{n ⊕ n}` (resp. `F¹`).
  They are sc-smooth on every sc-domain of `ℂ ⊕ (blocks ⊕ F^{discs})`
  (`saQJVI_core_isScSmooth`, `saQJVI_core1_isScSmooth`), do not depend on `a`
  (`saQJVI_core_indep`), and their level maps are `M_m(T^c_i u) ζ_i`
  (`saQJVI_levelMap_core`, `saQJVI_levelMap_core1`), which represent
  `Σ_j ã_{kj}(u_i) ζ_{i,j}` (`saQJVI_val_core`).
* **`saQJVI_coreD`**: the derivative `(a, u, û, ζ) ↦ (DA(u_i) û_i · ζ_i)_{i,k}`, sc-smooth
  (`saQJVI_coreD_isScSmooth`), with level maps `DM_m(T^c_i u)(T^c_i û) ζ_i`.
* **`saQJVI_core_one`**, **`saQJVI_core_three`**: Prop 4.12 (1), `i = 0, 1`, and (3) on the
  core pieces, with one `ρ` for all section atlases and all `a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Level maps after an sc-operator -/

/-- The level maps of `g ∘ T`, `T` an sc-operator. -/
theorem saQJVI_levelMap_op {X Y Z : ScBanach} (T : ScOperator X Y) (g : Y 0 → Z 0) (m : ℕ)
    (x : X m) : levelMap (g ∘ T 0) m x = levelMap g m (T m x) := by
  unfold levelMap
  rw [ScOperator.toBase_comm]
  rfl

/-! ## 2. `T^c_i(v) = (0, (v_{i,l})_l)` -/

section TC

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-- **`T^c_i(v) = (0, (v_{i,l})_l)`** on level `m`: the disc blocks of the disc `i`, with
asymptotic constant `0`. -/
def saQJVI_TCL (m : ℕ) (i : Fin A.nd) :
    (blocks A δ h0 hmono) m →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) ×
      (Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 3) :=
  (0 : (blocks A δ h0 hmono) m →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).prod
    (ContinuousLinearMap.pi fun l => secProjL δ h0 hmono m (i, l))

/-- `T^c_i` as an sc-operator `blocks → ℝⁿ ⊕ (H^{3+m,δ_m})ⁿ`. -/
def saQJVI_TC (i : Fin A.nd) : ScOperator (blocks A δ h0 hmono) (saQJVB_TS δ h0 hmono E) where
  lvl m := saQJVI_TCL δ h0 hmono m i
  incl_comm _ _ := rfl

lemma saQJVI_TCL_apply (m : ℕ) (i : Fin A.nd) (v : (blocks A δ h0 hmono) m) :
    saQJVI_TCL δ h0 hmono m i v = (0, fun l => v.1 (i, l)) := rfl

/-- `‖T^c_i‖ ≤ 1`. -/
lemma saQJVI_norm_TCL_le (m : ℕ) (i : Fin A.nd) : ‖saQJVI_TCL δ h0 hmono m i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, saQJVI_TCL_apply]
  refine norm_prod_le_iff.2 ⟨by rw [norm_zero]; exact norm_nonneg _, ?_⟩
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_
  exact (norm_le_pi_norm v.1 (i, l)).trans (norm_fst_le v)

end TC

/-! ## 3. The spaces of the core pieces -/

section Spaces

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

/-- The fibre on the core pieces, `i = 0`: one `F = (H^{2+m,δ_m})^{n ⊕ n}` for each disc. -/
abbrev saQJVI_CF : ScBanach := finPiSc fun _ : Fin A.nd => saQJVB_GS δ h0 hmono E

/-- The fibre on the core pieces, `i = 1`: one `F¹` for each disc. -/
abbrev saQJVI_CF1 : ScBanach := finPiSc fun _ : Fin A.nd => saQJVF_GS1 δ h0 hmono E

/-- The target on the core pieces, `i = 0`: one `H^{2+m,δ_m}` for each disc and row. -/
abbrev saQJVI_CR : ScBanach :=
  finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Zs δ h0 hmono 2

/-- The target on the core pieces, `i = 1`. -/
abbrev saQJVI_CR1 : ScBanach :=
  finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => (Zs δ h0 hmono 2).shift

/-- The domain `blocks ⊕ F^{discs}` of `Â` on the core pieces, `i = 0`. -/
abbrev saQJVI_CB : ScBanach := (blocks A δ h0 hmono).prod (saQJVI_CF δ h0 hmono A)

/-- The domain `blocks ⊕ (F¹)^{discs}`, `i = 1`. -/
abbrev saQJVI_CB1 : ScBanach := (blocks A δ h0 hmono).prod (saQJVI_CF1 δ h0 hmono A)

/-- The domain `(blocks ⊕ blocks) ⊕ F^{discs}` of the derivative on the core pieces. -/
abbrev saQJVI_CD : ScBanach :=
  ((blocks A δ h0 hmono).prod (blocks A δ h0 hmono)).prod (saQJVI_CF δ h0 hmono A)

/-- `(a, (u, ζ)) ↦ (T^c_i u, ζ_i)`. -/
def saQJVI_selC (i : Fin A.nd) :
    ScOperator ((ScBanach.const ℂ).prod (saQJVI_CB δ h0 hmono A)) (saQJVB_MS δ h0 hmono (E := E))
    where
  lvl m := ((saQJVI_TCL δ h0 hmono m i).comp
      ((ContinuousLinearMap.fst ℝ ((blocks A δ h0 hmono) m) ((saQJVI_CF δ h0 hmono A) m)).comp
        (ContinuousLinearMap.snd ℝ ℂ ((saQJVI_CB δ h0 hmono A) m)))).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.nd => saQJVB_GS δ h0 hmono E m)
      i).comp
      ((ContinuousLinearMap.snd ℝ ((blocks A δ h0 hmono) m) ((saQJVI_CF δ h0 hmono A) m)).comp
        (ContinuousLinearMap.snd ℝ ℂ ((saQJVI_CB δ h0 hmono A) m))))
  incl_comm _ _ := rfl

/-- `(a, (u, ζ)) ↦ (T^c_i u, ζ_i)`, `ζ_i ∈ F¹`. -/
def saQJVI_selC1 (i : Fin A.nd) :
    ScOperator ((ScBanach.const ℂ).prod (saQJVI_CB1 δ h0 hmono A))
      (saQJVF_MS1 δ h0 hmono (E := E)) where
  lvl m := ((saQJVI_TCL δ h0 hmono m i).comp
      ((ContinuousLinearMap.fst ℝ ((blocks A δ h0 hmono) m) ((saQJVI_CF1 δ h0 hmono A) m)).comp
        (ContinuousLinearMap.snd ℝ ℂ ((saQJVI_CB1 δ h0 hmono A) m)))).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.nd => saQJVF_GS1 δ h0 hmono E m)
      i).comp
      ((ContinuousLinearMap.snd ℝ ((blocks A δ h0 hmono) m) ((saQJVI_CF1 δ h0 hmono A) m)).comp
        (ContinuousLinearMap.snd ℝ ℂ ((saQJVI_CB1 δ h0 hmono A) m))))
  incl_comm _ _ := rfl

/-- `(a, ((u, û), ζ)) ↦ ((T^c_i u, T^c_i û), ζ_i)`. -/
def saQJVI_selD (i : Fin A.nd) :
    ScOperator ((ScBanach.const ℂ).prod (saQJVI_CD δ h0 hmono A))
      (saQJVB_dMS δ h0 hmono (E := E)) where
  lvl m :=
    let p2 := ContinuousLinearMap.snd ℝ ℂ ((saQJVI_CD δ h0 hmono A) m)
    let pB := (ContinuousLinearMap.fst ℝ ((blocks A δ h0 hmono) m × (blocks A δ h0 hmono) m)
      ((saQJVI_CF δ h0 hmono A) m)).comp p2
    let pF := (ContinuousLinearMap.snd ℝ ((blocks A δ h0 hmono) m × (blocks A δ h0 hmono) m)
      ((saQJVI_CF δ h0 hmono A) m)).comp p2
    (((saQJVI_TCL δ h0 hmono m i).comp ((ContinuousLinearMap.fst ℝ ((blocks A δ h0 hmono) m)
        ((blocks A δ h0 hmono) m)).comp pB)).prod
      ((saQJVI_TCL δ h0 hmono m i).comp ((ContinuousLinearMap.snd ℝ ((blocks A δ h0 hmono) m)
        ((blocks A δ h0 hmono) m)).comp pB))).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.nd => saQJVB_GS δ h0 hmono E m)
      i).comp pF)
  incl_comm _ _ := rfl

end Spaces

/-! ## 4. `Â` on the core pieces -/

section Core

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "CB" => saQJVI_CB δ h0 hmono A
local notation "CB1" => saQJVI_CB1 δ h0 hmono A
local notation "CD" => saQJVI_CD δ h0 hmono A
local notation "CR" => saQJVI_CR δ h0 hmono A
local notation "CR1" => saQJVI_CR1 δ h0 hmono A

/-- **`Â` on the core pieces, `i = 0`**: `(a, u, ζ) ↦ (A(u_i)_k ζ_i)_{i,k}`, with `u_i` the disc
blocks of the disc `i` and `A(·)_k` the row `k`; the gluing is the identity there. -/
def saQJVI_core (x : ((ScBanach.const ℂ).prod CB) 0) : CR 0 :=
  fun ik => (saQJVB_Mmap J q δ h0 hmono ik.2 ∘ saQJVI_selC δ h0 hmono A ik.1 0) x

/-- **`Â` on the core pieces, `i = 1`**, `ζ_i ∈ F¹`. -/
def saQJVI_core1 (x : ((ScBanach.const ℂ).prod CB1) 0) : CR1 0 :=
  fun ik => (saQJVF_M1map J q δ h0 hmono ik.2 ∘ saQJVI_selC1 δ h0 hmono A ik.1 0) x

/-- **The derivative on the core pieces**: `(a, u, û, ζ) ↦ (DA(u_i) û_i · ζ_i)_{i,k}`. -/
def saQJVI_coreD (x : ((ScBanach.const ℂ).prod CD) 0) : CR 0 :=
  fun ik => (saQJVB_dMmap J q δ h0 hmono ik.2 ∘ saQJVI_selD δ h0 hmono A ik.1 0) x

/-- **`Â` on the core pieces does not depend on `a`.** -/
lemma saQJVI_core_indep (a a' : ℂ) (y : CB 0) :
    saQJVI_core J q δ h0 hmono A ((a, y) : ((ScBanach.const ℂ).prod CB) 0) =
      saQJVI_core J q δ h0 hmono A ((a', y) : ((ScBanach.const ℂ).prod CB) 0) := rfl

lemma saQJVI_core1_indep (a a' : ℂ) (y : CB1 0) :
    saQJVI_core1 J q δ h0 hmono A ((a, y) : ((ScBanach.const ℂ).prod CB1) 0) =
      saQJVI_core1 J q δ h0 hmono A ((a', y) : ((ScBanach.const ℂ).prod CB1) 0) := rfl

lemma saQJVI_coreD_indep (a a' : ℂ) (y : CD 0) :
    saQJVI_coreD J q δ h0 hmono A ((a, y) : ((ScBanach.const ℂ).prod CD) 0) =
      saQJVI_coreD J q δ h0 hmono A ((a', y) : ((ScBanach.const ℂ).prod CD) 0) := rfl

/-- **`Â` on the core pieces is sc-smooth** on every sc-domain, `i = 0`. -/
theorem saQJVI_core_isScSmooth {U : Set (((ScBanach.const ℂ).prod CB) 0)}
    (hU : IsScDomain _ U) : IsScSmooth U (saQJVI_core J q δ h0 hmono A) :=
  saQJVB_isScSmooth_pi (F := fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Zs δ h0 hmono 2) hU
    fun ik => IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_M_isScSmooth J q δ h0 hmono ik.2)
      ((saQJVI_selC δ h0 hmono A ik.1).isScSmooth hU) (mapsTo_univ _ _)

/-- **`Â` on the core pieces is sc-smooth** on every sc-domain, `i = 1`. -/
theorem saQJVI_core1_isScSmooth {U : Set (((ScBanach.const ℂ).prod CB1) 0)}
    (hU : IsScDomain _ U) : IsScSmooth U (saQJVI_core1 J q δ h0 hmono A) :=
  saQJVB_isScSmooth_pi
    (F := fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => (Zs δ h0 hmono 2).shift) hU
    fun ik => IsScSmooth.comp hU (isScDomain_univ _) (saQJVF_M1_isScSmooth J q δ h0 hmono ik.2)
      ((saQJVI_selC1 δ h0 hmono A ik.1).isScSmooth hU) (mapsTo_univ _ _)

/-- **The derivative on the core pieces is sc-smooth** on every sc-domain. -/
theorem saQJVI_coreD_isScSmooth {U : Set (((ScBanach.const ℂ).prod CD) 0)}
    (hU : IsScDomain _ U) : IsScSmooth U (saQJVI_coreD J q δ h0 hmono A) :=
  saQJVB_isScSmooth_pi (F := fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Zs δ h0 hmono 2) hU
    fun ik => IsScSmooth.comp hU (isScDomain_univ _) (saQJVB_dM_isScSmooth J q δ h0 hmono ik.2)
      ((saQJVI_selD δ h0 hmono A ik.1).isScSmooth hU) (mapsTo_univ _ _)

/-- **The level maps of `Â` on the core pieces**, `i = 0`: `M_m(T^c_i u) ζ_i`, for every `a`. -/
theorem saQJVI_levelMap_core (m : ℕ) (x : ((ScBanach.const ℂ).prod CB) m) :
    levelMap (saQJVI_core J q δ h0 hmono A) m x =
      ((fun ik => saQJV_M J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 x.2.1)
        (x.2.2 ik.1)) : CR m) := by
  have hf : ∀ ik : Fin A.nd × Fin (Module.finrank ℝ E),
      IsScSmooth (univ : Set (((ScBanach.const ℂ).prod CB) 0))
        (saQJVB_Mmap J q δ h0 hmono ik.2 ∘ saQJVI_selC δ h0 hmono A ik.1 0) := fun ik =>
    IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
      (saQJVB_M_isScSmooth J q δ h0 hmono ik.2)
      ((saQJVI_selC δ h0 hmono A ik.1).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
  refine (saQJVG_levelMap_pi
    (F := fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Zs δ h0 hmono 2) hf
    (mem_univ _)).trans ?_
  funext ik
  rw [saQJVI_levelMap_op, saQJVB_levelMap_M]
  rfl

/-- **The level maps of `Â` on the core pieces**, `i = 1`. -/
theorem saQJVI_levelMap_core1 (m : ℕ) (x : ((ScBanach.const ℂ).prod CB1) m) :
    levelMap (saQJVI_core1 J q δ h0 hmono A) m x =
      ((fun ik => saQJVE_M1 J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 x.2.1)
        (x.2.2 ik.1)) : CR1 m) := by
  have hf : ∀ ik : Fin A.nd × Fin (Module.finrank ℝ E),
      IsScSmooth (univ : Set (((ScBanach.const ℂ).prod CB1) 0))
        (saQJVF_M1map J q δ h0 hmono ik.2 ∘ saQJVI_selC1 δ h0 hmono A ik.1 0) := fun ik =>
    IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
      (saQJVF_M1_isScSmooth J q δ h0 hmono ik.2)
      ((saQJVI_selC1 δ h0 hmono A ik.1).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
  refine (saQJVG_levelMap_pi
    (F := fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => (Zs δ h0 hmono 2).shift) hf
    (mem_univ _)).trans ?_
  funext ik
  rw [saQJVI_levelMap_op, saQJVF_levelMap_M1]
  rfl

/-- **The level maps of the derivative on the core pieces**: `DM_m(T^c_i u)(T^c_i û) ζ_i`. -/
theorem saQJVI_levelMap_coreD (m : ℕ) (x : ((ScBanach.const ℂ).prod CD) m) :
    levelMap (saQJVI_coreD J q δ h0 hmono A) m x =
      ((fun ik => saQJV_dM J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 x.2.1.1)
        (saQJVI_TCL δ h0 hmono m ik.1 x.2.1.2) (x.2.2 ik.1)) : CR m) := by
  have hf : ∀ ik : Fin A.nd × Fin (Module.finrank ℝ E),
      IsScSmooth (univ : Set (((ScBanach.const ℂ).prod CD) 0))
        (saQJVB_dMmap J q δ h0 hmono ik.2 ∘ saQJVI_selD δ h0 hmono A ik.1 0) := fun ik =>
    IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
      (saQJVB_dM_isScSmooth J q δ h0 hmono ik.2)
      ((saQJVI_selD δ h0 hmono A ik.1).isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)
  refine (saQJVG_levelMap_pi
    (F := fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Zs δ h0 hmono 2) hf
    (mem_univ _)).trans ?_
  funext ik
  rw [saQJVI_levelMap_op, saQJVB_levelMap_dM]
  rfl

/-- **`Â` on the core pieces represents `A(u) ζ`**: the entry `(i, k)` of the level-`m` map is,
a.e. on `ℝ × S¹`, `Σ_j ã_{kj}(u_i) ζ_{i,j}`, with `u_i = (u_{i,l})_l` the disc blocks of the
disc `i` read as functions; no gluing enters. -/
theorem saQJVI_val_core (m : ℕ) (x : ((ScBanach.const ℂ).prod CB) m) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) :
    (H.val (levelMap (saQJVI_core J q δ h0 hmono A) m x (i, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => ∑ j, saQJV_ent J q k j (fun l => H.val (x.2.1.1 (i, l)) p) *
        H.val (x.2.2 i j) p := by
  rw [saQJVI_levelMap_core]
  filter_upwards [saQJV_val_mulOp (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ 2 + m)
    (by omega : 2 + m ≤ 3 + m) (δ_nonneg δ h0 hmono m) (saQJV_contDiff_ent J q k)
    (saQJVI_TCL δ h0 hmono m i x.2.1) (x.2.2 i)] with p hp
  rw [hp, saQJVI_TCL_apply]
  simp only [zero_add]

end Core

/-! ## 5. Prop 4.12 (1) and (3) on the core pieces -/

section Est

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ)

/-- **The operators on the core pieces are Lipschitz on bounded sets**, uniformly in the
atlas, the disc and the row: `v ↦ M(T^c_i v)`, `v ↦ M¹(T^c_i v)` and `v ↦ DM(T^c_i v) ∘ T^c_i`. -/
theorem saQJVI_core_lip (ρ : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (i : Fin A.nd)
      (k : Fin (Module.finrank ℝ E)) (v v' : (blocks A δ h0 hmono) m), ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ →
      ‖saQJV_M J q δ h0 hmono m k (saQJVI_TCL δ h0 hmono m i v) -
          saQJV_M J q δ h0 hmono m k (saQJVI_TCL δ h0 hmono m i v')‖ ≤ C * ‖v - v'‖ ∧
      ‖saQJVE_M1 J q δ h0 hmono m k (saQJVI_TCL δ h0 hmono m i v) -
          saQJVE_M1 J q δ h0 hmono m k (saQJVI_TCL δ h0 hmono m i v')‖ ≤ C * ‖v - v'‖ ∧
      ‖(saQJV_dM J q δ h0 hmono m k (saQJVI_TCL δ h0 hmono m i v)).comp
            (saQJVI_TCL δ h0 hmono m i) -
          (saQJV_dM J q δ h0 hmono m k (saQJVI_TCL δ h0 hmono m i v')).comp
            (saQJVI_TCL δ h0 hmono m i)‖ ≤ C * ‖v - v'‖ := by
  choose B hB0 hB using fun k : Fin (Module.finrank ℝ E) =>
    saQJV_comp_F_lip (saQJV_hasFDerivAt_M J q δ h0 hmono m k)
      (saQJV_lipB_dM J q δ h0 hmono m k) 1 ρ
  choose L hL0 hL using fun k : Fin (Module.finrank ℝ E) =>
    saQJVE_mulOp_lip (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ 2 + (m + 1))
      (by omega : 2 + (m + 1) ≤ 3 + m) (δ_nonneg δ h0 hmono m)
      (δ_nonneg δ h0 hmono (m + 1)) (saQJV_contDiff_ent J q k) (max 1 0 * max ρ 0)
  choose D hD0 hD using fun k : Fin (Module.finrank ℝ E) =>
    saQJV_comp_lip (saQJV_lipB_dM J q δ h0 hmono m k) 1 ρ
  set c : Fin (Module.finrank ℝ E) → ℝ := fun k => B k + L k * max 1 0 + D k
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    have := hB0 k; have := hL0 k; have := hD0 k; simp only [c]; positivity
  have hcC : ∀ k, c k ≤ ∑ k', c k' := fun k =>
    Finset.single_le_sum (fun k' _ => hc0 k') (Finset.mem_univ k)
  refine ⟨∑ k, c k, Finset.sum_nonneg fun k _ => hc0 k, fun A i k v v' hv hv' => ?_⟩
  have hd := norm_nonneg (v - v')
  have hT := saQJVI_norm_TCL_le δ h0 hmono (A := A) m i
  have hBk : B k ≤ ∑ k', c k' := by
    have := hL0 k; have := hD0 k
    exact le_trans (by simp only [c]; nlinarith [le_max_left (1 : ℝ) 0]) (hcC k)
  have hLk : L k * max 1 0 ≤ ∑ k', c k' := by
    have := hB0 k; have := hD0 k
    exact le_trans (by simp only [c]; linarith) (hcC k)
  have hDk : D k ≤ ∑ k', c k' := by
    have := hB0 k; have := hL0 k
    exact le_trans (by simp only [c]; nlinarith [le_max_left (1 : ℝ) 0]) (hcC k)
  refine ⟨(hB k _ hT v v' hv hv').trans (mul_le_mul_of_nonneg_right hBk hd), ?_,
    (hD k _ hT v v' hv hv').trans (mul_le_mul_of_nonneg_right hDk hd)⟩
  exact (saQJVE_comp_lip (hL0 k) (hL k) _ hT v v' hv hv').trans
    (mul_le_mul_of_nonneg_right hLk hd)

/-- **Prop 4.12 (1) on the core pieces, `i = 0, 1`**: given a level `m`, a bound `ρ₀` and
`ε > 0`, there is `ρ > 0` such that for every section atlas, every `a ∈ ℂ` and all level-`m`
blocks `u₀, u` with `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`, `‖Â(a, u, ζ) - Â(a, u₀, ζ)‖ ≤ ε ‖ζ‖` for
every `ζ ∈ F_m^{discs}`, resp. `ζ ∈ (F¹_m)^{discs}`, with the max norm over discs and rows. -/
theorem saQJVI_core_one (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ ζ : (saQJVI_CF δ h0 hmono A) m,
        ‖levelMap (saQJVI_core J q δ h0 hmono A) m
              ((a, (u, ζ)) : ((ScBanach.const ℂ).prod (saQJVI_CB δ h0 hmono A)) m) -
            levelMap (saQJVI_core J q δ h0 hmono A) m
              ((a, (u₀, ζ)) : ((ScBanach.const ℂ).prod (saQJVI_CB δ h0 hmono A)) m)‖ ≤
          ε * ‖ζ‖) ∧
      (∀ ζ : (saQJVI_CF1 δ h0 hmono A) m,
        ‖levelMap (saQJVI_core1 J q δ h0 hmono A) m
              ((a, (u, ζ)) : ((ScBanach.const ℂ).prod (saQJVI_CB1 δ h0 hmono A)) m) -
            levelMap (saQJVI_core1 J q δ h0 hmono A) m
              ((a, (u₀, ζ)) : ((ScBanach.const ℂ).prod (saQJVI_CB1 δ h0 hmono A)) m)‖ ≤
          ε * ‖ζ‖) := by
  obtain ⟨C, hC0, hC⟩ := saQJVI_core_lip J q δ h0 hmono m (ρ₀ + 1)
  refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity),
    fun A a u₀ u hu₀ hu => ⟨fun ζ => ?_, fun ζ => ?_⟩⟩
  · rw [saQJVI_levelMap_core, saQJVI_levelMap_core]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ik => ?_
    calc _ = ‖(saQJV_M J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 u) -
          saQJV_M J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 u₀)) (ζ ik.1)‖ := rfl
      _ ≤ ε * ‖ζ ik.1‖ := saQJVE_eps_of_lip hC0 hε
          (fun v => saQJV_M J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 v))
          (fun v v' hv hv' => (hC A ik.1 ik.2 v v' hv hv').1) hu₀ hu (ζ ik.1)
      _ ≤ ε * ‖ζ‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm ζ ik.1) hε.le
  · rw [saQJVI_levelMap_core1, saQJVI_levelMap_core1]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ik => ?_
    calc _ = ‖(saQJVE_M1 J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 u) -
          saQJVE_M1 J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 u₀)) (ζ ik.1)‖ := rfl
      _ ≤ ε * ‖ζ ik.1‖ := saQJVE_eps_of_lip hC0 hε
          (fun v => saQJVE_M1 J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 v))
          (fun v v' hv hv' => (hC A ik.1 ik.2 v v' hv hv').2.1) hu₀ hu (ζ ik.1)
      _ ≤ ε * ‖ζ‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm ζ ik.1) hε.le

/-- **Prop 4.12 (3) on the core pieces**: given a level `m`, a bound `ρ₀` and `ε > 0`, there is
`ρ > 0` such that for every section atlas, every `a ∈ ℂ`, all level-`m` blocks `u₀, u` with
`‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`, every `û` and every `ζ ∈ F_m^{discs}`,
`‖DA(u) û · ζ - DA(u₀) û · ζ‖ ≤ ε ‖û‖ ‖ζ‖` on the core pieces. -/
theorem saQJVI_core_three (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (blocks A δ h0 hmono) m) (ζ : (saQJVI_CF δ h0 hmono A) m),
        ‖levelMap (saQJVI_coreD J q δ h0 hmono A) m
              ((a, ((u, û), ζ)) : ((ScBanach.const ℂ).prod (saQJVI_CD δ h0 hmono A)) m) -
            levelMap (saQJVI_coreD J q δ h0 hmono A) m
              ((a, ((u₀, û), ζ)) : ((ScBanach.const ℂ).prod (saQJVI_CD δ h0 hmono A)) m)‖ ≤
          ε * ‖û‖ * ‖ζ‖ := by
  obtain ⟨C, hC0, hC⟩ := saQJVI_core_lip J q δ h0 hmono m (ρ₀ + 1)
  refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity),
    fun A a u₀ u hu₀ hu û ζ => ?_⟩
  rw [saQJVI_levelMap_coreD, saQJVI_levelMap_coreD]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ik => ?_
  have h := saQJVD_eps_of_lip hC0 hε
    (fun v => (saQJV_dM J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 v)).comp
      (saQJVI_TCL δ h0 hmono m ik.1))
    (fun v v' hv hv' => (hC A ik.1 ik.2 v v' hv hv').2.2) hu₀ hu û (ζ ik.1)
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · rfl
  · exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ζ ik.1) (by positivity)

end Est

end GWMemoir
