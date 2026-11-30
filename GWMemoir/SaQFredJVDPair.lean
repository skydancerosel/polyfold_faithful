import GWMemoir.SaQFredJVDThree
import GWMemoir.SaSecLem317

/-!
# Prop 4.12 on the disk `{|a| < 1/2}`: the section scale and the unglued pair at `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map `A(a, u, η)`
(p. 106), Prop 4.12 (2), (3) (p. 107) and their proof (pp. 165–170).

**The unglued pair.**  At `a = 0` the memoir defines `A(0, (u⁺, u⁻), (η⁺, η⁻)) =
(A(u⁺) η⁺, A(u⁻) η⁻)` (p. 106) and `B(0, u, û, η) = ([DA(u⁺) û⁺] η⁺, [DA(u⁻) û⁻] η⁻)`
(p. 168), with `u^± = c + r^±` and `c` the common asymptotic constant (p. 166).  The two halves
of `SaQFredJVCZero.lean` are put side by side here as one map
`(a, u, û, (η⁺, η⁻)) ↦ (DL^x_a(u) û · η⁺, DL^y_a(u) û · η⁻)` (`saQJVD_pairMap`).  It is
sc-smooth on `{|a| < 1/2} ⊕ ((blocks ⊕ blocks) ⊕ ((H^{2+m,δ_m})^{n ⊕ n})²)`
(`saQJVD_pair_disk`).  On the section scale `H^{3,δ₀}_c` its level-`m` map at `a = 0` is the
pair `(DM(u⁺)(û⁺) η⁺, DM(u⁻)(û⁻) η⁻)`, where `u^j = (c_j(u), r_j(u))` is the constant and the
neck block of `u` at the node `j` (`saQJVD_Tnode`).  The `y` half of `SaQFredJVCZero.lean`
uses the constant at the node `x`; on sections the two constants agree (`sa_const_eq`), so the
`y` component at `a = 0` is read entirely at the node `y` (`saQJVD_T_neckY_sec`,
`saQJVD_pair_zero_sec`).

## Main results

* `saQJVD_prop412_L_disk_sec`: `(a, u, η) ↦ L_a(u) η` on `{|a| < 1/2} ⊕ (H^{3,δ₀}_c ⊕ …)`,
  both halves, with level maps; for `a ≠ 0` it is the map of `saQJVC_prop412_LP_joint_sec`.
* `saQJVD_prop412_disk_secScN`: the disk statements for `secScN`, the section scale of
  `LevelsNodesFredholm.lean`, for `DL_a`, `L_a` and `P_a` on both halves.
* **`saQJVD_pair_disk`**: the pair map is sc-smooth on the disk; for `0 < |a| < 1/2` its two
  components are the maps of `saQJVA_prop412_two_joint`; at `a = 0` they are the unglued maps
  built from the neck blocks; level maps on the disk.
* **`saQJVD_pair_disk_sec`**, **`saQJVD_pair_zero_sec`**: the same on the section scale, and at
  `a = 0` the level-`m` map is `(DM(u⁺)(û⁺) η⁺, DM(u⁻)(û⁻) η⁻)` on every level.
* **`saQJVD_prop412_three_pair_sec`**: Prop 4.12 (3) for the pair on the section scale, for all
  `a ∈ B_{1/2}`, `a = 0` included, with the norm `max(‖η⁺‖, ‖η⁻‖)` on the pair.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (famDom isScDomain_famDom glLength glTwist)

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. `L_a` on the section scale and on the disk -/

section LSec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hS : SectionsDense A δ h0 hmono)

local notation "ι" => saQJVC_secIncl δ h0 hmono hS

/-- **`L_a` on the disk, on the section scale, both halves**: `(a, u, η) ↦ L_a(u) η` is
sc-smooth on `{|a| < 1/2} ⊕ (H^{3,δ₀}_c ⊕ (H^{2+m,δ_m})^{n ⊕ n})`; for `0 < |a| < 1/2` it is
the map of `saQJVC_prop412_LP_joint_sec`, and on level `m` it is `saQJV_L … m` at `ι u` with
the extended gluings (the neck blocks at `a = 0`). -/
theorem saQJVD_prop412_L_disk_sec :
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVC_DLS δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) ∧
      (∀ x : ((ScBanach.const ℂ).prod (saQJVC_DLS δ h0 hmono hS)) 0, x.1 ≠ 0 → ‖x.1‖ < 1 / 2 →
        (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) x =
        ((saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) x) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (saQJVC_DLS δ h0 hmono hS)) m),
        levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) m x =
          saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            (ι m x.2.1) x.2.2) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVC_DLS δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
        (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) ∧
      (∀ x : ((ScBanach.const ℂ).prod (saQJVC_DLS δ h0 hmono hS)) 0, x.1 ≠ 0 → ‖x.1‖ < 1 / 2 →
        (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) x =
        ((saQJVB_Lmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) x) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod (saQJVC_DLS δ h0 hmono hS)) m),
        levelMap (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVC_inclDL δ h0 hmono hS) 0) m x =
          saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            (ι m x.2.1) x.2.2) := by
  obtain ⟨⟨hX, hXe, hXl⟩, ⟨hY, hYe, hYl⟩, -, -⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  exact ⟨⟨saQJVC_restrictDisk_isScSmooth _ hX, fun x h1 h2 => hXe _ h1 h2, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hXl m _)⟩,
    ⟨saQJVC_restrictDisk_isScSmooth _ hY, fun x h1 h2 => hYe _ h1 h2, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hYl m _)⟩⟩

end LSec

/-! ## 2. The disk statements for `secScN` -/

section ScN

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (J' : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (k : Fin (Module.finrank ℝ E))

local notation "hSN" => sectionsDense_twoSpheres J' hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SN" => secScN J' hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The disk statements for `secScN`**, the section scale of `LevelsNodesFredholm.lean`: on
`{|a| < 1/2}`, `a = 0` included, `(a, u, û, η) ↦ DL_a(u) û · η`, `(a, u, η) ↦ L_a(u) η` and
`(a, u) ↦ P_a(u)` are sc-smooth on both halves (the density proof is
`sectionsDense_twoSpheres`; the level maps are those of `saQJVC_prop412_two_disk_sec`,
`saQJVD_prop412_L_disk_sec`, `saQJVC_prop412_P_disk_sec`). -/
theorem saQJVD_prop412_disk_secScN :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (((SN).prod SN).prod
        (saQJVB_GS δ h0 hmono E))) 0 | ‖x.1‖ < 1 / 2}
      (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
        saQJVC_parOp (saQJVC_inclDD δ h0 hmono hSN) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod (((SN).prod SN).prod
        (saQJVB_GS δ h0 hmono E))) 0 | ‖x.1‖ < 1 / 2}
      (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
        saQJVC_parOp (saQJVC_inclDD δ h0 hmono hSN) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod ((SN).prod (saQJVB_GS δ h0 hmono E))) 0 |
        ‖x.1‖ < 1 / 2}
      (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
        saQJVC_parOp (saQJVC_inclDL δ h0 hmono hSN) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod ((SN).prod (saQJVB_GS δ h0 hmono E))) 0 |
        ‖x.1‖ < 1 / 2}
      (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
        saQJVC_parOp (saQJVC_inclDL δ h0 hmono hSN) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod SN) 0 | ‖x.1‖ < 1 / 2}
      (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
        saQJVC_parOp (saQJVC_secIncl δ h0 hmono hSN) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod SN) 0 | ‖x.1‖ < 1 / 2}
      (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
        saQJVC_parOp (saQJVC_secIncl δ h0 hmono hSN) 0) := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := saQJVC_prop412_two_disk_sec J q δ h0 hmono k A hSN
  obtain ⟨⟨h3, -, -⟩, ⟨h4, -, -⟩⟩ := saQJVD_prop412_L_disk_sec J q δ h0 hmono k A hSN
  obtain ⟨⟨h5, -⟩, ⟨h6, -⟩⟩ := saQJVC_prop412_P_disk_sec J q δ h0 hmono k A hSN
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end ScN

/-! ## 3. The half-cylinder representatives `u^j = (c_j, r_j)` -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (m : ℕ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-- **The representative `u^j = c_j + r_j` at the node `j`**, on level `m`: the asymptotic
constants `c_{j,l}(v)` and the neck blocks `w_{j,l}(v)` of `v`, `l` the coordinate. -/
def saQJVD_Tnode (j : Fin A.nn) :
    (blocks A δ h0 hmono) m →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) ×
      (Fin (Module.finrank ℝ E) → saQJV_H δ h0 hmono m 3) :=
  (ContinuousLinearMap.pi fun l => neckCL δ h0 hmono m (j, l)).prod
    (ContinuousLinearMap.pi fun l => neckWL δ h0 hmono m (j, l))

/-- With the neck blocks at the node `x`, `T` is the representative at `x`. -/
lemma saQJVD_T_neckX :
    saQJV_T δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeX A, l)) =
      saQJVD_Tnode δ h0 hmono m (glNodeX A) := rfl

/-- **On sections the asymptotic constants at the two nodes agree**, on every level. -/
lemma saQJVD_neckCL_sec {v : (blocks A δ h0 hmono) m}
    (hv : (blocks A δ h0 hmono).toBase m v ∈ sectionSpace A δ h0 hmono)
    (l : Fin (Module.finrank ℝ E)) :
    neckCL δ h0 hmono m (glNodeY A, l) v = neckCL δ h0 hmono m (glNodeX A, l) v := by
  rw [neckCL_eq, neckCL_eq]
  exact sa_const_eq hv l

/-- **With the neck blocks at the node `y`, `T` is the representative at `y` on sections**:
the constant `c_x` that `saQJV_T` uses is `c_y` there. -/
lemma saQJVD_T_neckY_sec {v : (blocks A δ h0 hmono) m}
    (hv : (blocks A δ h0 hmono).toBase m v ∈ sectionSpace A δ h0 hmono) :
    saQJV_T δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v =
      saQJVD_Tnode δ h0 hmono m (glNodeY A) v :=
  Prod.ext (funext fun l => (saQJVD_neckCL_sec δ h0 hmono m hv l).symm) rfl

end Node

/-! ## 4. The pair map across `a = 0` -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "Bk" => blocks A δ h0 hmono
local notation "GS" => saQJVB_GS δ h0 hmono E

/-- The domain `(blocks ⊕ blocks) ⊕ ((H^{2+m,δ_m})^{n ⊕ n} ⊕ (H^{2+m,δ_m})^{n ⊕ n})` of the
pair map: `((u, û), (η⁺, η⁻))`. -/
abbrev saQJVD_PB : ScBanach := ((Bk).prod Bk).prod ((GS).prod GS)

/-- `((u, û), (η⁺, η⁻)) ↦ ((u, û), η⁺)`. -/
def saQJVD_selX : ScOperator (saQJVD_PB δ h0 hmono A) (((Bk).prod Bk).prod GS) where
  lvl _ := (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.fst ℝ _ _)
  incl_comm _ _ := rfl

/-- `((u, û), (η⁺, η⁻)) ↦ ((u, û), η⁻)`. -/
def saQJVD_selY : ScOperator (saQJVD_PB δ h0 hmono A) (((Bk).prod Bk).prod GS) where
  lvl _ := (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.snd ℝ _ _)
  incl_comm _ _ := rfl

/-- **The pair map** `(a, u, û, (η⁺, η⁻)) ↦ (DL^x_a(u) û · η⁺, DL^y_a(u) û · η⁻)`, with the
extended gluings of `SaQFredJVCZero.lean` on the two halves. -/
def saQJVD_pairMap :
    ((ScBanach.const ℂ).prod (saQJVD_PB δ h0 hmono A)) 0 →
      ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) 0 :=
  scPair (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVD_selX δ h0 hmono A) 0)
    (saQJVCZ_dLmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVD_selY δ h0 hmono A) 0)

lemma saQJVD_mem_lvlSet_disk {X : ScBanach} {m : ℕ} {x : ((ScBanach.const ℂ).prod X) m}
    (hx : ‖x.1‖ < 1 / 2) :
    x ∈ ((ScBanach.const ℂ).prod X).lvlSet {y | ‖y.1‖ < 1 / 2} m := by
  rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase, ScBanach.const_toBase]
  exact hx

/-- **The pair map on the disk**: it is sc-smooth on
`{|a| < 1/2} ⊕ ((blocks ⊕ blocks) ⊕ ((H^{2+m,δ_m})^{n ⊕ n})²)`; for `0 < |a| < 1/2` its
components are the maps of `saQJVA_prop412_two_joint` on the two halves; at `a = 0` they are
`DM(u⁺)(û⁺) η⁺` with `u⁺` the representative at the node `x` and `saQJV_dL` with the neck blocks
at the node `y`; on level `m`, inside the disk, they are `saQJV_dL … m` with the extended
gluings. -/
theorem saQJVD_pair_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVD_PB δ h0 hmono A)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVD_pairMap J q δ h0 hmono k A) ∧
    (∀ x : ((ScBanach.const ℂ).prod (saQJVD_PB δ h0 hmono A)) 0, x.1 ≠ 0 → ‖x.1‖ < 1 / 2 →
      saQJVD_pairMap J q δ h0 hmono k A x =
        ((saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutXF δ h0 hmono A) ∘ saQJVB_par)
            (saQJVC_parOp (saQJVD_selX δ h0 hmono A) 0 x),
          (saQJVB_dLmap J q δ h0 hmono k (saQJVB_cutYF δ h0 hmono A) ∘ saQJVB_par)
            (saQJVC_parOp (saQJVD_selY δ h0 hmono A) 0 x))) ∧
    (∀ x : ((ScBanach.const ℂ).prod (saQJVD_PB δ h0 hmono A)) 0, x.1 = 0 →
      saQJVD_pairMap J q δ h0 hmono k A x =
        (saQJV_dM J q δ h0 hmono 0 k (saQJVD_Tnode δ h0 hmono 0 (glNodeX A) x.2.1.1)
            (saQJVD_Tnode δ h0 hmono 0 (glNodeX A) x.2.1.2) x.2.2.1,
          saQJV_dL J q δ h0 hmono 0 k (fun l => neckWL δ h0 hmono 0 (glNodeY A, l))
            x.2.1.1 x.2.1.2 x.2.2.2)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVD_PB δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVD_pairMap J q δ h0 hmono k A) m x =
        ((saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 x.2.2.1,
          saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 x.2.2.2) : ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m) := by
  obtain ⟨⟨hX, hXe, hX0, hXl⟩, ⟨hY, hYe, hY0, hYl⟩⟩ :=
    saQJVCZ_prop412_two_disk J q δ h0 hmono k A
  have hU := saQJVC_isScDomain_disk (saQJVD_PB δ h0 hmono A)
  have hfX := saQJVC_restrictDisk_isScSmooth (saQJVD_selX δ h0 hmono A) hX
  have hfY := saQJVC_restrictDisk_isScSmooth (saQJVD_selY δ h0 hmono A) hY
  refine ⟨hfX.scPair hU hfY, fun x h1 h2 => ?_, fun x h1 => ?_, fun m x hx => ?_⟩
  · exact Prod.ext (hXe _ h1 h2) (hYe _ h1 h2)
  · exact Prod.ext (hX0 _ h1) (hY0 _ h1)
  · rw [saQJVD_pairMap, IsSc0.levelMap_scPair (hfX 0).isSc0 (hfY 0).isSc0
      (saQJVD_mem_lvlSet_disk hx), saQJVC_levelMap_restrict, saQJVC_levelMap_restrict,
      hXl, hYl]
    rfl

/-! ### On the section scale -/

variable (hS : SectionsDense A δ h0 hmono)

local notation "ι" => saQJVC_secIncl δ h0 hmono hS
local notation "SS" => sectionSc A δ h0 hmono hS

/-- The section domain `(H^{3,δ₀}_c ⊕ H^{3,δ₀}_c) ⊕ ((H^{2+m,δ_m})^{n ⊕ n})²`. -/
abbrev saQJVD_PS : ScBanach := ((SS).prod SS).prod ((GS).prod GS)

/-- `((u, û), η) ↦ ((ι u, ι û), η)`. -/
def saQJVD_inclP : ScOperator (saQJVD_PS δ h0 hmono A hS) (saQJVD_PB δ h0 hmono A) where
  lvl m := ((ι m).prodMap (ι m)).prodMap (ContinuousLinearMap.id ℝ _)
  incl_comm _ _ := rfl

/-- **The pair map on the section scale and the disk**: sc-smooth on
`{|a| < 1/2} ⊕ ((H^{3,δ₀}_c ⊕ H^{3,δ₀}_c) ⊕ ((H^{2+m,δ_m})^{n ⊕ n})²)`, with level-`m` map
`(saQJV_dL … m … (ι u) (ι û) η⁺, saQJV_dL … m … (ι u) (ι û) η⁻)` inside the disk. -/
theorem saQJVD_pair_disk_sec :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVD_PS δ h0 hmono A hS)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVD_pairMap J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVD_inclP δ h0 hmono A hS) 0) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVD_PS δ h0 hmono A hS)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVD_pairMap J q δ h0 hmono k A ∘
          saQJVC_parOp (saQJVD_inclP δ h0 hmono A hS) 0) m x =
        ((saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            (ι m x.2.1.1) (ι m x.2.1.2) x.2.2.1,
          saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            (ι m x.2.1.1) (ι m x.2.1.2) x.2.2.2) :
            ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m) := by
  obtain ⟨h, -, -, hl⟩ := saQJVD_pair_disk J q δ h0 hmono k A
  exact ⟨saQJVC_restrictDisk_isScSmooth _ h, fun m x hx =>
    (saQJVC_levelMap_restrict _ _ m x).trans (hl m _ hx)⟩

/-- **The unglued pair at `a = 0` on the section scale** (p. 106, p. 168): for sections
`u, û` and `η = (η⁺, η⁻)`, on every level `m`, the level map of the pair map at `a = 0` is
`(DM(u⁺)(û⁺) η⁺, DM(u⁻)(û⁻) η⁻)`, where `u⁺ = (c_x(u), r_x(u))` and `u⁻ = (c_y(u), r_y(u))` are
the representatives of `u` at the nodes `x` and `y` (`saQJVD_Tnode`), and likewise for `û`. -/
theorem saQJVD_pair_zero_sec (m : ℕ)
    (x : ((ScBanach.const ℂ).prod (saQJVD_PS δ h0 hmono A hS)) m) (hx : x.1 = 0) :
    levelMap (saQJVD_pairMap J q δ h0 hmono k A ∘
        saQJVC_parOp (saQJVD_inclP δ h0 hmono A hS) 0) m x =
      ((saQJV_dM J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeX A) (ι m x.2.1.1))
          (saQJVD_Tnode δ h0 hmono m (glNodeX A) (ι m x.2.1.2)) x.2.2.1,
        saQJV_dM J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeY A) (ι m x.2.1.1))
          (saQJVD_Tnode δ h0 hmono m (glNodeY A) (ι m x.2.1.2)) x.2.2.2) :
          ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m) := by
  have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
  rw [(saQJVD_pair_disk_sec J q δ h0 hmono k A hS).2 m x hx']
  have hX : (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) =
      fun l => neckWL δ h0 hmono m (glNodeX A, l) :=
    funext fun l => saQJVD_cutXF_lvl_of_not δ h0 hmono m A (hx ▸ saQJVD_zero_not_mem) l
  have hY : (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) =
      fun l => neckWL δ h0 hmono m (glNodeY A, l) :=
    funext fun l => saQJVD_cutYF_lvl_of_not δ h0 hmono m A (hx ▸ saQJVD_zero_not_mem) l
  rw [hX, hY]
  refine Prod.ext rfl ?_
  change saQJV_dM J q δ h0 hmono m k
      (saQJV_T δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) (ι m x.2.1.1))
      (saQJV_T δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) (ι m x.2.1.2))
      x.2.2.2 = _
  rw [saQJVD_T_neckY_sec δ h0 hmono m (saQJVC_secIncl_toBase_mem δ h0 hmono hS m _),
    saQJVD_T_neckY_sec δ h0 hmono m (saQJVC_secIncl_toBase_mem δ h0 hmono hS m _)]

end Pair

/-! ## 5. Prop 4.12 (3) for the pair on the section scale -/

section ThreePair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **Prop 4.12 (3) for the pair, on the section scale, for all `a ∈ B_{1/2}`, `a = 0`
included**: given `m`, `ρ₀` and `ε > 0` there is `ρ > 0` such that for every section atlas,
every density proof, every `a` with `|a| < 1/2`, all sections `u₀, u, û` on level `m` with
`‖u₀‖ ≤ ρ₀`, `‖u - u₀‖ < ρ`, and every `η = (η⁺, η⁻)`, the level maps of the pair map satisfy
`‖B(a, u, û, η) - B(a, u₀, û, η)‖ ≤ ε ‖û‖ ‖η‖`. -/
theorem saQJVD_prop412_three_pair_sec (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hS : SectionsDense A δ h0 hmono)
      (a : ℂ), ‖a‖ < 1 / 2 →
      ∀ u₀ u : (sectionSc A δ h0 hmono hS) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (sectionSc A δ h0 hmono hS) m)
        (η : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m),
        ‖levelMap (saQJVD_pairMap J q δ h0 hmono k A ∘
              saQJVC_parOp (saQJVD_inclP δ h0 hmono A hS) 0) m
              ((a, ((u, û), η)) : ((ScBanach.const ℂ).prod (saQJVD_PS δ h0 hmono A hS)) m) -
            levelMap (saQJVD_pairMap J q δ h0 hmono k A ∘
              saQJVC_parOp (saQJVD_inclP δ h0 hmono A hS) 0) m
              ((a, ((u₀, û), η)) : ((ScBanach.const ℂ).prod (saQJVD_PS δ h0 hmono A hS)) m)‖ ≤
          ε * ‖û‖ * ‖η‖ := by
  obtain ⟨ρ, hρ, h⟩ := saQJVD_prop412_three_disk_sec J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A hS a ha u₀ u hu₀ hu û η => ?_⟩
  have hl := (saQJVD_pair_disk_sec J q δ h0 hmono k A hS).2 m
  rw [hl _ ha, hl _ ha]
  obtain ⟨h1, -⟩ := h A hS a u₀ u hu₀ hu û η.1
  obtain ⟨-, h2⟩ := h A hS a u₀ u hu₀ hu û η.2
  have hεu : 0 ≤ ε * ‖û‖ := by positivity
  refine max_le (h1.trans ?_) (h2.trans ?_)
  · exact mul_le_mul_of_nonneg_left (norm_fst_le η) hεu
  · exact mul_le_mul_of_nonneg_left (norm_snd_le η) hεu

end ThreePair

end GWMemoir
