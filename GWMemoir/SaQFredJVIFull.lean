import GWMemoir.SaQFredJVICore

/-!
# `Â` on the whole nodal surface: the core pieces and the neck put together

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map
`Â : B_{1/2} ⊕ E^{(N)} ⊕ F^{(K)} → F^{(M)}` (p. 106) and Prop 4.12 (1)–(3)
(pp. 107, 165–170).

The fibre of the whole surface splits into the core pieces (one `F` for each disc chart) and the
neck (`F ⊕ F` for the two half-cylinders at the nodal pair).  On the core pieces `Â` is the
`a`-independent operator `(A(u_i) ζ_i)_i` of `SaQFredJVICore.lean`; on the neck it is
`(A(g(a, u)) f(a, η), A(g^y(a, u)) f^y(a, η))` with all rows (`saQJVH_rowsAhat`).  Here the two
are put side by side:

* `saQJVI_FB`, `saQJVI_FB1`, `saQJVI_FD`: the domains `blocks ⊕ (F^{discs} ⊕ (F ⊕ F))`, the same
  with `F¹`, and `(blocks ⊕ blocks) ⊕ (F^{discs} ⊕ (F ⊕ F))`.
* **`saQJVI_full`, `saQJVI_full1`** (`i = 0, 1`): `Â(a, u, (ζ, η)) = ((A(u_i)_k ζ_i)_{i,k},
  (A(g(a, u))_k f(a, η), A(g^y(a, u))_k f^y(a, η))_k)`, sc-smooth on `{|a| < 1/2}`, with the level
  maps, and at `a = 0` the neck part is `(A(u⁺) η⁺, A(u⁻) η⁻)` (`saQJVI_full_disk`,
  `saQJVI_full1_disk`); the bundle map `((a, u), (ζ, η)) ↦ ((a, u), Â(a, u, (ζ, η)))` is
  sc-smooth (`saQJVI_full_bundle`).
* **`saQJVI_fullD`**: the derivative `(a, u, û, (ζ, η)) ↦ ((DA(u_i) û_i · ζ_i)_{i,k},
  (DL^x_a(u) û · f(a, η), DL^y_a(u) û · f^y(a, η))_k)` with all rows, sc-smooth on the disk, with
  level maps and the neck blocks at `a = 0` (`saQJVI_rowsBhat_disk`, `saQJVI_fullD_disk`).
* **`saQJVI_full_one`**, **`saQJVI_full_three`**: Prop 4.12 (1), `i = 0, 1`, and (3) for the
  whole operator, one `ρ` for all section atlases and all `|a| < 1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The domains and the selections -/

section Sel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "Bk" => blocks A δ h0 hmono
local notation "GS" => saQJVB_GS δ h0 hmono E
local notation "GS1" => saQJVF_GS1 δ h0 hmono E
local notation "CF" => saQJVI_CF δ h0 hmono A
local notation "CF1" => saQJVI_CF1 δ h0 hmono A

/-- The fibre of the whole surface, `i = 0`: `F^{discs} ⊕ (F ⊕ F)`. -/
abbrev saQJVI_FF : ScBanach := (CF).prod ((GS).prod GS)

/-- The fibre of the whole surface, `i = 1`. -/
abbrev saQJVI_FF1 : ScBanach := (CF1).prod ((GS1).prod GS1)

/-- The domain `blocks ⊕ (F^{discs} ⊕ (F ⊕ F))` of `Â` on the whole surface. -/
abbrev saQJVI_FB : ScBanach := (Bk).prod (saQJVI_FF δ h0 hmono A)

/-- The domain for `i = 1`. -/
abbrev saQJVI_FB1 : ScBanach := (Bk).prod (saQJVI_FF1 δ h0 hmono A)

/-- The domain `(blocks ⊕ blocks) ⊕ (F^{discs} ⊕ (F ⊕ F))` of the derivative. -/
abbrev saQJVI_FD : ScBanach := ((Bk).prod Bk).prod (saQJVI_FF δ h0 hmono A)

/-- The target `(H^{2+m,δ_m})^{discs × rows} ⊕ (F ⊕ F)ⁿ` of `Â` on the whole surface. -/
abbrev saQJVI_FR : ScBanach := (saQJVI_CR δ h0 hmono A).prod (saQJVG_RS δ h0 hmono E)

/-- The target for `i = 1`. -/
abbrev saQJVI_FR1 : ScBanach := (saQJVI_CR1 δ h0 hmono A).prod (saQJVG_RS1 δ h0 hmono E)

/-- `(u, (ζ, η)) ↦ (u, ζ)`. -/
def saQJVI_selFC : ScOperator (saQJVI_FB δ h0 hmono A) (saQJVI_CB δ h0 hmono A) where
  lvl m := (ContinuousLinearMap.id ℝ ((Bk) m)).prodMap
    (ContinuousLinearMap.fst ℝ ((CF) m) (((GS).prod GS) m))
  incl_comm _ _ := rfl

/-- `(u, (ζ, η)) ↦ (u, η)`. -/
def saQJVI_selFN : ScOperator (saQJVI_FB δ h0 hmono A) (saQJVF_LB δ h0 hmono A) where
  lvl m := (ContinuousLinearMap.id ℝ ((Bk) m)).prodMap
    (ContinuousLinearMap.snd ℝ ((CF) m) (((GS).prod GS) m))
  incl_comm _ _ := rfl

/-- `(u, (ζ, η)) ↦ (u, ζ)`, `i = 1`. -/
def saQJVI_selFC1 : ScOperator (saQJVI_FB1 δ h0 hmono A) (saQJVI_CB1 δ h0 hmono A) where
  lvl m := (ContinuousLinearMap.id ℝ ((Bk) m)).prodMap
    (ContinuousLinearMap.fst ℝ ((CF1) m) (((GS1).prod GS1) m))
  incl_comm _ _ := rfl

/-- `(u, (ζ, η)) ↦ (u, η)`, `i = 1`. -/
def saQJVI_selFN1 : ScOperator (saQJVI_FB1 δ h0 hmono A) (saQJVF_LB1 δ h0 hmono A) where
  lvl m := (ContinuousLinearMap.id ℝ ((Bk) m)).prodMap
    (ContinuousLinearMap.snd ℝ ((CF1) m) (((GS1).prod GS1) m))
  incl_comm _ _ := rfl

/-- `((u, û), (ζ, η)) ↦ ((u, û), ζ)`. -/
def saQJVI_selDC : ScOperator (saQJVI_FD δ h0 hmono A) (saQJVI_CD δ h0 hmono A) where
  lvl m := (ContinuousLinearMap.id ℝ (((Bk).prod Bk) m)).prodMap
    (ContinuousLinearMap.fst ℝ ((CF) m) (((GS).prod GS) m))
  incl_comm _ _ := rfl

/-- `((u, û), (ζ, η)) ↦ ((u, û), η)`. -/
def saQJVI_selDN : ScOperator (saQJVI_FD δ h0 hmono A) (saQJVD_PB δ h0 hmono A) where
  lvl m := (ContinuousLinearMap.id ℝ (((Bk).prod Bk) m)).prodMap
    (ContinuousLinearMap.snd ℝ ((CF) m) (((GS).prod GS) m))
  incl_comm _ _ := rfl

/-- `((a, u), (ζ, η)) ↦ (a, u)`. -/
def saQJVI_selAU :
    ScOperator ((ScBanach.const ℂ).prod (saQJVI_FB δ h0 hmono A)) ((ScBanach.const ℂ).prod Bk)
    where
  lvl m := (ContinuousLinearMap.id ℝ ℂ).prodMap
    (ContinuousLinearMap.fst ℝ ((Bk) m) ((saQJVI_FF δ h0 hmono A) m))
  incl_comm _ _ := rfl

end Sel

/-! ## 2. `Â` on the whole surface -/

section Full

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "FB" => saQJVI_FB δ h0 hmono A
local notation "FB1" => saQJVI_FB1 δ h0 hmono A
local notation "FD" => saQJVI_FD δ h0 hmono A
local notation "FR" => saQJVI_FR δ h0 hmono A
local notation "FR1" => saQJVI_FR1 δ h0 hmono A
local notation "Z2" => Zs δ h0 hmono 2
local notation "fXs" => saQJVH_fX δ h0 hmono isCutoff_stdCutoff
local notation "fYs" => saQJVH_fY δ h0 hmono isCutoff_stdCutoff
local notation "fX1s" => saQJVH_fX1 δ h0 hmono isCutoff_stdCutoff
local notation "fY1s" => saQJVH_fY1 δ h0 hmono isCutoff_stdCutoff

/-- **`Â` on the whole surface, `i = 0`**: the core pieces and the neck side by side. -/
def saQJVI_full : ((ScBanach.const ℂ).prod FB) 0 → (FR) 0 :=
  scPair (saQJVI_core J q δ h0 hmono A ∘ saQJVC_parOp (saQJVI_selFC δ h0 hmono A) 0)
    (saQJVH_rowsAhat J q δ h0 hmono A ∘ saQJVC_parOp (saQJVI_selFN δ h0 hmono A) 0)

/-- **`Â` on the whole surface, `i = 1`**. -/
def saQJVI_full1 : ((ScBanach.const ℂ).prod FB1) 0 → (FR1) 0 :=
  scPair (saQJVI_core1 J q δ h0 hmono A ∘ saQJVC_parOp (saQJVI_selFC1 δ h0 hmono A) 0)
    (saQJVH_rowsAhat1 J q δ h0 hmono A ∘ saQJVC_parOp (saQJVI_selFN1 δ h0 hmono A) 0)

/-- The sc-smoothness of the two parts of `Â`, `i = 0`, and the level maps. -/
theorem saQJVI_levelMap_full :
    IsScSmooth {x : ((ScBanach.const ℂ).prod FB) 0 | ‖x.1‖ < 1 / 2}
      (saQJVI_full J q δ h0 hmono A) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod FB) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVI_full J q δ h0 hmono A) m x =
        ((levelMap (saQJVI_core J q δ h0 hmono A) m
            (saQJVC_parOp (saQJVI_selFC δ h0 hmono A) m x),
          levelMap (saQJVH_rowsAhat J q δ h0 hmono A) m
            (saQJVC_parOp (saQJVI_selFN δ h0 hmono A) m x)) : (FR) m) := by
  have hU := saQJVC_isScDomain_disk FB
  have hc := IsScSmooth.comp hU (saQJVC_isScDomain_disk (saQJVI_CB δ h0 hmono A))
    (saQJVI_core_isScSmooth J q δ h0 hmono A (saQJVC_isScDomain_disk _))
    ((saQJVC_parOp (saQJVI_selFC δ h0 hmono A)).isScSmooth hU) fun _ hx => hx
  have hn := saQJVC_restrictDisk_isScSmooth (saQJVI_selFN δ h0 hmono A)
    (saQJVH_rowsAhat_disk J q δ h0 hmono A).1
  refine ⟨hc.scPair hU hn, fun m x hx => ?_⟩
  rw [saQJVI_full, IsSc0.levelMap_scPair (hc 0).isSc0 (hn 0).isSc0 (saQJVD_mem_lvlSet_disk hx),
    saQJVC_levelMap_restrict, saQJVC_levelMap_restrict]

/-- The sc-smoothness of the two parts of `Â`, `i = 1`, and the level maps. -/
theorem saQJVI_levelMap_full1 :
    IsScSmooth {x : ((ScBanach.const ℂ).prod FB1) 0 | ‖x.1‖ < 1 / 2}
      (saQJVI_full1 J q δ h0 hmono A) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod FB1) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVI_full1 J q δ h0 hmono A) m x =
        ((levelMap (saQJVI_core1 J q δ h0 hmono A) m
            (saQJVC_parOp (saQJVI_selFC1 δ h0 hmono A) m x),
          levelMap (saQJVH_rowsAhat1 J q δ h0 hmono A) m
            (saQJVC_parOp (saQJVI_selFN1 δ h0 hmono A) m x)) : (FR1) m) := by
  have hU := saQJVC_isScDomain_disk FB1
  have hc := IsScSmooth.comp hU (saQJVC_isScDomain_disk (saQJVI_CB1 δ h0 hmono A))
    (saQJVI_core1_isScSmooth J q δ h0 hmono A (saQJVC_isScDomain_disk _))
    ((saQJVC_parOp (saQJVI_selFC1 δ h0 hmono A)).isScSmooth hU) fun _ hx => hx
  have hn := saQJVC_restrictDisk_isScSmooth (saQJVI_selFN1 δ h0 hmono A)
    (saQJVH_rowsAhat1_disk J q δ h0 hmono A).1
  refine ⟨hc.scPair hU hn, fun m x hx => ?_⟩
  rw [saQJVI_full1, IsSc0.levelMap_scPair (hc 0).isSc0 (hn 0).isSc0
    (saQJVD_mem_lvlSet_disk hx), saQJVC_levelMap_restrict, saQJVC_levelMap_restrict]

/-- **`Â` on the whole surface, `i = 0`**: sc-smooth on
`{|a| < 1/2} ⊕ (blocks ⊕ (F^{discs} ⊕ (F ⊕ F)))`; inside the disk its level-`m` map is
`((A(u_i)_k ζ_i)_{i,k}, (L^x_a(u)_k f(a, η), L^y_a(u)_k f^y(a, η))_k)`, and at `a = 0` the neck
part is the memoir's `(A(u⁺) η⁺, A(u⁻) η⁻)`, built from the neck blocks. -/
theorem saQJVI_full_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod FB) 0 | ‖x.1‖ < 1 / 2}
      (saQJVI_full J q δ h0 hmono A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod FB) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVI_full J q δ h0 hmono A) m x =
        ((((fun ik => saQJV_M J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 x.2.1)
            (x.2.2.1 ik.1)) : (saQJVI_CR δ h0 hmono A) m),
          ((fun k => ((saQJV_L J q δ h0 hmono m k
              (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2.1 (fXs x.1 m x.2.2.2),
            saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
              x.2.1 (fYs x.1 m x.2.2.2)) : ((Z2).prod Z2) m)) :
            (saQJVG_RS δ h0 hmono E) m)) : (FR) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod FB) m), x.1 = 0 →
      levelMap (saQJVI_full J q δ h0 hmono A) m x =
        ((((fun ik => saQJV_M J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 x.2.1)
            (x.2.2.1 ik.1)) : (saQJVI_CR δ h0 hmono A) m),
          ((fun k => ((saQJV_L J q δ h0 hmono m k
              (fun l => neckWL δ h0 hmono m (glNodeX A, l)) x.2.1 x.2.2.2.1,
            saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
              x.2.1 x.2.2.2.2) : ((Z2).prod Z2) m)) :
            (saQJVG_RS δ h0 hmono E) m)) : (FR) m) := by
  obtain ⟨hs, hl⟩ := saQJVI_levelMap_full J q δ h0 hmono A
  obtain ⟨-, hn, hn0⟩ := saQJVH_rowsAhat_disk J q δ h0 hmono A
  refine ⟨hs, fun m x hx => ?_, fun m x hx => ?_⟩
  · rw [hl m x hx, saQJVI_levelMap_core,
      hn m (saQJVC_parOp (saQJVI_selFN δ h0 hmono A) m x) hx]
    rfl
  · have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    rw [hl m x hx', saQJVI_levelMap_core,
      hn0 m (saQJVC_parOp (saQJVI_selFN δ h0 hmono A) m x) hx]
    rfl

/-- **`Â` on the whole surface, `i = 1`**: the same with `F¹`. -/
theorem saQJVI_full1_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod FB1) 0 | ‖x.1‖ < 1 / 2}
      (saQJVI_full1 J q δ h0 hmono A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod FB1) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVI_full1 J q δ h0 hmono A) m x =
        ((((fun ik => saQJVE_M1 J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 x.2.1)
            (x.2.2.1 ik.1)) : (saQJVI_CR1 δ h0 hmono A) m),
          ((fun k => ((saQJVE_L1 J q δ h0 hmono m k
              (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2.1 (fX1s x.1 m x.2.2.2),
            saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
              x.2.1 (fY1s x.1 m x.2.2.2)) : ((Z2).shift.prod (Z2).shift) m)) :
            (saQJVG_RS1 δ h0 hmono E) m)) : (FR1) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod FB1) m), x.1 = 0 →
      levelMap (saQJVI_full1 J q δ h0 hmono A) m x =
        ((((fun ik => saQJVE_M1 J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 x.2.1)
            (x.2.2.1 ik.1)) : (saQJVI_CR1 δ h0 hmono A) m),
          ((fun k => ((saQJVE_L1 J q δ h0 hmono m k
              (fun l => neckWL δ h0 hmono m (glNodeX A, l)) x.2.1 x.2.2.2.1,
            saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
              x.2.1 x.2.2.2.2) : ((Z2).shift.prod (Z2).shift) m)) :
            (saQJVG_RS1 δ h0 hmono E) m)) : (FR1) m) := by
  obtain ⟨hs, hl⟩ := saQJVI_levelMap_full1 J q δ h0 hmono A
  obtain ⟨-, hn, hn0⟩ := saQJVH_rowsAhat1_disk J q δ h0 hmono A
  refine ⟨hs, fun m x hx => ?_, fun m x hx => ?_⟩
  · rw [hl m x hx, saQJVI_levelMap_core1,
      hn m (saQJVC_parOp (saQJVI_selFN1 δ h0 hmono A) m x) hx]
    rfl
  · have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    rw [hl m x hx', saQJVI_levelMap_core1,
      hn0 m (saQJVC_parOp (saQJVI_selFN1 δ h0 hmono A) m x) hx]
    rfl

/-- **The bundle map on the whole surface**: `((a, u), (ζ, η)) ↦ ((a, u), Â(a, u, (ζ, η)))` is
sc-smooth on `{|a| < 1/2} ⊕ (blocks ⊕ (F^{discs} ⊕ (F ⊕ F)))`. -/
theorem saQJVI_full_bundle :
    IsScSmooth {x : ((ScBanach.const ℂ).prod FB) 0 | ‖x.1‖ < 1 / 2}
      (scPair (saQJVI_selAU δ h0 hmono A 0) (saQJVI_full J q δ h0 hmono A)) := by
  have hU := saQJVC_isScDomain_disk FB
  exact ((saQJVI_selAU δ h0 hmono A).isScSmooth hU).scPair hU
    (saQJVI_full_disk J q δ h0 hmono A).1

end Full

/-! ## 3. The derivative on the whole surface -/

section FullD

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "PB" => saQJVD_PB δ h0 hmono A
local notation "FD" => saQJVI_FD δ h0 hmono A
local notation "FR" => saQJVI_FR δ h0 hmono A
local notation "Z2" => Zs δ h0 hmono 2
local notation "fXs" => saQJVH_fX δ h0 hmono isCutoff_stdCutoff
local notation "fYs" => saQJVH_fY δ h0 hmono isCutoff_stdCutoff

/-- **The derivative pair of `Â` with all rows**:
`(a, u, û, η) ↦ (DL^x_a(u)_k û · f(a, η), DL^y_a(u)_k û · f^y(a, η))_k`. -/
def saQJVI_rowsBhat (x : ((ScBanach.const ℂ).prod PB) 0) : (saQJVG_RS δ h0 hmono E) 0 :=
  fun k => saQJVH_Bhat J q δ h0 hmono k A x

/-- **The derivative pair of `Â` with all rows on the disk**: sc-smooth, with the level maps of
the rows inside the disk, and `(DL(u⁺) û · η⁺, DL(u⁻) û · η⁻)_k` at `a = 0`. -/
theorem saQJVI_rowsBhat_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod PB) 0 | ‖x.1‖ < 1 / 2}
      (saQJVI_rowsBhat J q δ h0 hmono A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod PB) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVI_rowsBhat J q δ h0 hmono A) m x =
        ((fun k => ((saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 (fXs x.1 m x.2.2),
          saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1.1 x.2.1.2 (fYs x.1 m x.2.2)) : ((Z2).prod Z2) m)) :
          (saQJVG_RS δ h0 hmono E) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod PB) m), x.1 = 0 →
      levelMap (saQJVI_rowsBhat J q δ h0 hmono A) m x =
        ((fun k => ((saQJV_dL J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            x.2.1.1 x.2.1.2 x.2.2.1,
          saQJV_dL J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1.1 x.2.1.2 x.2.2.2) : ((Z2).prod Z2) m)) :
          (saQJVG_RS δ h0 hmono E) m) := by
  have hU := saQJVC_isScDomain_disk PB
  have hf := fun k => (saQJVH_Bhat_disk J q δ h0 hmono k A).1
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod PB) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVI_rowsBhat J q δ h0 hmono A) m x =
        ((fun k => levelMap (saQJVH_Bhat J q δ h0 hmono k A) m x) :
          (saQJVG_RS δ h0 hmono E) m) := fun m x hx =>
    saQJVG_levelMap_pi (F := fun _ : Fin (Module.finrank ℝ E) => (Z2).prod Z2) hf
      (saQJVD_mem_lvlSet_disk hx)
  refine ⟨saQJVB_isScSmooth_pi hU hf, fun m x hx => ?_, fun m x hx => ?_⟩
  · rw [hlev m x hx]
    funext k
    exact (saQJVH_Bhat_disk J q δ h0 hmono k A).2.1 m x hx
  · have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
    rw [hlev m x hx']
    funext k
    exact (saQJVH_Bhat_disk J q δ h0 hmono k A).2.2 m x hx

/-- **The derivative on the whole surface**: the core pieces and the neck side by side. -/
def saQJVI_fullD : ((ScBanach.const ℂ).prod FD) 0 → (FR) 0 :=
  scPair (saQJVI_coreD J q δ h0 hmono A ∘ saQJVC_parOp (saQJVI_selDC δ h0 hmono A) 0)
    (saQJVI_rowsBhat J q δ h0 hmono A ∘ saQJVC_parOp (saQJVI_selDN δ h0 hmono A) 0)

/-- **The derivative on the whole surface on the disk**: sc-smooth on
`{|a| < 1/2} ⊕ ((blocks ⊕ blocks) ⊕ (F^{discs} ⊕ (F ⊕ F)))`; inside the disk its level-`m` map is
`((DM_m(T^c_i u)(T^c_i û) ζ_i)_{i,k}, (DL^x_a(u)_k û · f(a, η), DL^y_a(u)_k û · f^y(a, η))_k)`. -/
theorem saQJVI_fullD_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod FD) 0 | ‖x.1‖ < 1 / 2}
      (saQJVI_fullD J q δ h0 hmono A) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod FD) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVI_fullD J q δ h0 hmono A) m x =
        ((((fun ik => saQJV_dM J q δ h0 hmono m ik.2 (saQJVI_TCL δ h0 hmono m ik.1 x.2.1.1)
            (saQJVI_TCL δ h0 hmono m ik.1 x.2.1.2) (x.2.2.1 ik.1)) :
            (saQJVI_CR δ h0 hmono A) m),
          ((fun k => ((saQJV_dL J q δ h0 hmono m k
              (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2.1.1 x.2.1.2
              (fXs x.1 m x.2.2.2),
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
              x.2.1.1 x.2.1.2 (fYs x.1 m x.2.2.2)) : ((Z2).prod Z2) m)) :
            (saQJVG_RS δ h0 hmono E) m)) : (FR) m) := by
  have hU := saQJVC_isScDomain_disk FD
  have hc := IsScSmooth.comp hU (saQJVC_isScDomain_disk (saQJVI_CD δ h0 hmono A))
    (saQJVI_coreD_isScSmooth J q δ h0 hmono A (saQJVC_isScDomain_disk _))
    ((saQJVC_parOp (saQJVI_selDC δ h0 hmono A)).isScSmooth hU) fun _ hx => hx
  obtain ⟨hr, hrl, -⟩ := saQJVI_rowsBhat_disk J q δ h0 hmono A
  have hn := saQJVC_restrictDisk_isScSmooth (saQJVI_selDN δ h0 hmono A) hr
  refine ⟨hc.scPair hU hn, fun m x hx => ?_⟩
  rw [saQJVI_fullD, IsSc0.levelMap_scPair (hc 0).isSc0 (hn 0).isSc0
    (saQJVD_mem_lvlSet_disk hx), saQJVC_levelMap_restrict, saQJVC_levelMap_restrict,
    saQJVI_levelMap_coreD, hrl m (saQJVC_parOp (saQJVI_selDN δ h0 hmono A) m x) hx]
  rfl

end FullD

/-! ## 4. Prop 4.12 (1) and (3) on the whole surface -/

section Est

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ)

/-- **Prop 4.12 (1) for `Â` on the whole surface, `i = 0, 1`**: given a level `m`, a bound `ρ₀`
and `ε > 0`, there is `ρ > 0` such that for every section atlas, every `a` with `|a| < 1/2`
(`a = 0` included) and all level-`m` blocks `u₀, u` with `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`,
`‖Â(a, u, η) - Â(a, u₀, η)‖ ≤ ε ‖η‖` for all `η = (ζ, (η⁺, η⁻))` in `F_m^{discs} ⊕ (F_m ⊕ F_m)`,
resp. with `F¹_m`: the core pieces and the neck with all rows, max norm. -/
theorem saQJVI_full_one (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ), ‖a‖ < 1 / 2 →
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ η : (saQJVI_FF δ h0 hmono A) m,
        ‖levelMap (saQJVI_full J q δ h0 hmono A) m
              ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVI_FB δ h0 hmono A)) m) -
            levelMap (saQJVI_full J q δ h0 hmono A) m
              ((a, (u₀, η)) : ((ScBanach.const ℂ).prod (saQJVI_FB δ h0 hmono A)) m)‖ ≤
          ε * ‖η‖) ∧
      (∀ η : (saQJVI_FF1 δ h0 hmono A) m,
        ‖levelMap (saQJVI_full1 J q δ h0 hmono A) m
              ((a, (u, η)) : ((ScBanach.const ℂ).prod (saQJVI_FB1 δ h0 hmono A)) m) -
            levelMap (saQJVI_full1 J q δ h0 hmono A) m
              ((a, (u₀, η)) : ((ScBanach.const ℂ).prod (saQJVI_FB1 δ h0 hmono A)) m)‖ ≤
          ε * ‖η‖) := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := saQJVI_core_one J q δ h0 hmono m ρ₀ ε hε
  obtain ⟨ρ₂, hρ₂, h₂⟩ := saQJVH_prop412_one J q δ h0 hmono m ρ₀ ε hε
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun A a ha u₀ u hu₀ hu => ⟨fun η => ?_, fun η => ?_⟩⟩
  · have hu1 : ‖u - u₀‖ < ρ₁ := hu.trans_le (min_le_left _ _)
    have hu2 : ‖u - u₀‖ < ρ₂ := hu.trans_le (min_le_right _ _)
    obtain ⟨-, hl⟩ := saQJVI_levelMap_full J q δ h0 hmono A
    rw [hl m _ ha, hl m _ ha]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact ((h₁ A a u₀ u hu₀ hu1).1 η.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le η) hε.le)
    · exact ((h₂ A a ha u₀ u hu₀ hu2).1 η.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le η) hε.le)
  · have hu1 : ‖u - u₀‖ < ρ₁ := hu.trans_le (min_le_left _ _)
    have hu2 : ‖u - u₀‖ < ρ₂ := hu.trans_le (min_le_right _ _)
    obtain ⟨-, hl⟩ := saQJVI_levelMap_full1 J q δ h0 hmono A
    rw [hl m _ ha, hl m _ ha]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact ((h₁ A a u₀ u hu₀ hu1).2 η.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le η) hε.le)
    · exact ((h₂ A a ha u₀ u hu₀ hu2).2 η.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le η) hε.le)

/-- **Prop 4.12 (3) for the derivative on the whole surface**: given a level `m`, a bound `ρ₀`
and `ε > 0`, there is `ρ > 0` such that for every section atlas, every `a` with `|a| < 1/2`,
all level-`m` blocks `u₀, u` with `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`, every `û` and every
`η = (ζ, (η⁺, η⁻))`, `‖B̂(a, u, û, η) - B̂(a, u₀, û, η)‖ ≤ ε ‖û‖ ‖η‖`, with all rows, on the core
pieces and on both halves of the neck. -/
theorem saQJVI_full_three (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ), ‖a‖ < 1 / 2 →
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (blocks A δ h0 hmono) m) (η : (saQJVI_FF δ h0 hmono A) m),
        ‖levelMap (saQJVI_fullD J q δ h0 hmono A) m
              ((a, ((u, û), η)) : ((ScBanach.const ℂ).prod (saQJVI_FD δ h0 hmono A)) m) -
            levelMap (saQJVI_fullD J q δ h0 hmono A) m
              ((a, ((u₀, û), η)) : ((ScBanach.const ℂ).prod (saQJVI_FD δ h0 hmono A)) m)‖ ≤
          ε * ‖û‖ * ‖η‖ := by
  have hk : ∀ k : Fin (Module.finrank ℝ E), ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ),
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      ∀ (û : (blocks A δ h0 hmono) m)
        (η : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m),
        ‖(saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u û -
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) u₀ û)
            (saQJVH_fX δ h0 hmono isCutoff_stdCutoff a m η)‖ ≤ ε * ‖û‖ * ‖η‖ ∧
        ‖(saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u û -
            saQJV_dL J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) u₀ û)
            (saQJVH_fY δ h0 hmono isCutoff_stdCutoff a m η)‖ ≤ ε * ‖û‖ * ‖η‖ := fun k => by
    obtain ⟨ρ, hρ, h⟩ := saQJVH_prop412_three J q δ h0 hmono k m ρ₀ ε hε
    filter_upwards [Ioo_mem_nhdsGT hρ] with ρ' hρ' A a u₀ u hu₀ hu
    exact h A a u₀ u hu₀ (hu.trans hρ'.2)
  obtain ⟨ρ₂, hall, hρ₂⟩ := ((Filter.eventually_all.2 hk).and self_mem_nhdsWithin).exists
  obtain ⟨ρ₁, hρ₁, h₁⟩ := saQJVI_core_three J q δ h0 hmono m ρ₀ ε hε
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun A a ha u₀ u hu₀ hu û η => ?_⟩
  have hu1 : ‖u - u₀‖ < ρ₁ := hu.trans_le (min_le_left _ _)
  have hu2 : ‖u - u₀‖ < ρ₂ := hu.trans_le (min_le_right _ _)
  have hp : 0 ≤ ε * ‖û‖ := by positivity
  obtain ⟨-, hl⟩ := saQJVI_fullD_disk J q δ h0 hmono A
  rw [hl m _ ha, hl m _ ha]
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have e := h₁ A a u₀ u hu₀ hu1 û η.1
    rw [saQJVI_levelMap_coreD, saQJVI_levelMap_coreD] at e
    exact e.trans (mul_le_mul_of_nonneg_left (norm_fst_le η) hp)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    obtain ⟨hX, hY⟩ := hall k A a u₀ u hu₀ hu2 û η.2
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · refine le_trans (le_of_eq ?_) (hX.trans (mul_le_mul_of_nonneg_left (norm_snd_le η) hp))
      rfl
    · refine le_trans (le_of_eq ?_) (hY.trans (mul_le_mul_of_nonneg_left (norm_snd_le η) hp))
      rfl

end Est

end GWMemoir
