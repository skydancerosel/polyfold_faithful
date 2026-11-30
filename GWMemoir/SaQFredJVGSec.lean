import GWMemoir.SaQFredJVFPair

/-!
# Prop 4.12 on the disk, on the section scale: the map for `i = 1` and the pair maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map `Â(a, u, η)`
(p. 106), Prop 4.12 (1) (p. 107) and its proof (pp. 165–168).

The memoir's domain `E` is the space of sections `H^{3,δ₀}_c`; its tuples of local
representatives form the sub-scale `sectionSc A δ h0 hmono hS` of the block scale (`secScN` for
the atlases of `LevelsNodesFredholm.lean`).  `SaQFredJVFOne.lean` and `SaQFredJVFPair.lean`
state the map `(a, u, η) ↦ L¹_a(u) η` for `i = 1` and the three pair maps on the block scale.
Here they are composed with the inclusion of the section scale (`saQJVC_parOp`, as
`saQJVD_pair_disk_sec` does for `DL`):

* `saQJVG_one_disk_sec`: `(a, u, η) ↦ L¹_a(u) η` on `{|a| < 1/2} ⊕ (H^{3,δ₀}_c ⊕ F¹)`, both
  halves, with level maps, and the neck blocks at `a = 0`.
* `saQJVG_pairL_sec`, `saQJVG_pairL1_sec`, `saQJVG_pairP_sec`: the pair maps on the section
  scale.  At `a = 0` their level maps are `(A(u⁺) η⁺, A(u⁻) η⁻)` (resp. `(P(u⁺), P(u⁻))`),
  where `u^j = (c_j(u), r_j(u))` is the representative of `u` at the node `j`
  (`saQJVD_Tnode`): on sections the constant at `y` is the one at `x` (`sa_const_eq`), so the
  `y` component is read entirely at the node `y`.
* **`saQJVG_prop412_one_pair_sec`**: Prop 4.12 (1) for the pair maps on the section scale,
  `i = 0, 1`, with one `ρ` for all `|a| < 1/2`, `a = 0` included.
* `saQJVG_disk_secScN`: the sc-smoothness statements for `secScN`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (Zs famDom isScDomain_famDom glLength glTwist)

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The inclusions of the section scale -/

section Incl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (hS : SectionsDense A δ h0 hmono)

local notation "Bk" => blocks A δ h0 hmono
local notation "SS" => sectionSc A δ h0 hmono hS
local notation "GS" => saQJVB_GS δ h0 hmono E
local notation "GS1" => saQJVF_GS1 δ h0 hmono E
local notation "ι" => saQJVC_secIncl δ h0 hmono hS

/-- `(u, η) ↦ (ι u, η)`, `η ∈ F¹`. -/
def saQJVG_inclDL1 : ScOperator ((SS).prod GS1) ((Bk).prod GS1) where
  lvl m := (ι m).prodMap (ContinuousLinearMap.id ℝ _)
  incl_comm _ _ := rfl

/-- The section domain `H^{3,δ₀}_c ⊕ (F ⊕ F)` of the pair map for `L`. -/
abbrev saQJVG_LS : ScBanach := (SS).prod ((GS).prod GS)

/-- The section domain `H^{3,δ₀}_c ⊕ (F¹ ⊕ F¹)` of the pair map for `L¹`. -/
abbrev saQJVG_LS1 : ScBanach := (SS).prod ((GS1).prod GS1)

/-- `(u, (η⁺, η⁻)) ↦ (ι u, (η⁺, η⁻))`. -/
def saQJVG_inclLB : ScOperator (saQJVG_LS δ h0 hmono hS) (saQJVF_LB δ h0 hmono A) where
  lvl m := (ι m).prodMap (ContinuousLinearMap.id ℝ _)
  incl_comm _ _ := rfl

/-- `(u, (η⁺, η⁻)) ↦ (ι u, (η⁺, η⁻))`, `η^± ∈ F¹`. -/
def saQJVG_inclLB1 : ScOperator (saQJVG_LS1 δ h0 hmono hS) (saQJVF_LB1 δ h0 hmono A) where
  lvl m := (ι m).prodMap (ContinuousLinearMap.id ℝ _)
  incl_comm _ _ := rfl

/-- The inclusion keeps the norm. -/
lemma saQJVG_norm_secIncl (m : ℕ) (u : SS m) : ‖ι m u‖ = ‖u‖ := rfl

end Incl

/-! ## 2. The map for `i = 1` and the pair maps on the section scale -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hS : SectionsDense A δ h0 hmono)

local notation "ι" => saQJVC_secIncl δ h0 hmono hS
local notation "SS" => sectionSc A δ h0 hmono hS
local notation "GS1" => saQJVF_GS1 δ h0 hmono E
local notation "Z2" => Zs δ h0 hmono 2

/-- **Prop 4.12 (1), the map for `i = 1`, on the disk and the section scale, both halves**:
`(a, u, η) ↦ L¹_a(u) η` is sc-smooth on `{|a| < 1/2} ⊕ (H^{3,δ₀}_c ⊕ F¹)`; on level `m` it is
`L¹_a(ι u) η` with the extended gluings, and at `a = 0` it is built from the neck blocks. -/
theorem saQJVG_one_disk_sec :
    (IsScSmooth {x : ((ScBanach.const ℂ).prod ((SS).prod GS1)) 0 | ‖x.1‖ < 1 / 2}
        (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVG_inclDL1 δ h0 hmono hS) 0) ∧
      (∀ m (x : ((ScBanach.const ℂ).prod ((SS).prod GS1)) m),
        levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVG_inclDL1 δ h0 hmono hS) 0) m x =
          saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            (ι m x.2.1) x.2.2) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod ((SS).prod GS1)) m), x.1 = 0 →
        levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVG_inclDL1 δ h0 hmono hS) 0) m x =
          saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            (ι m x.2.1) x.2.2) ∧
    (IsScSmooth {x : ((ScBanach.const ℂ).prod ((SS).prod GS1)) 0 | ‖x.1‖ < 1 / 2}
        (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVG_inclDL1 δ h0 hmono hS) 0) ∧
      (∀ m (x : ((ScBanach.const ℂ).prod ((SS).prod GS1)) m),
        levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVG_inclDL1 δ h0 hmono hS) 0) m x =
          saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            (ι m x.2.1) x.2.2) ∧
      ∀ m (x : ((ScBanach.const ℂ).prod ((SS).prod GS1)) m), x.1 = 0 →
        levelMap (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
          saQJVC_parOp (saQJVG_inclDL1 δ h0 hmono hS) 0) m x =
          saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            (ι m x.2.1) x.2.2) := by
  obtain ⟨⟨hX, hXl, -, -⟩, ⟨hY, hYl, -, -⟩⟩ := saQJVF_prop412_one_sc_disk J q δ h0 hmono k A
  refine ⟨⟨saQJVC_restrictDisk_isScSmooth _ hX, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hXl m _), fun m x hx => ?_⟩,
    ⟨saQJVC_restrictDisk_isScSmooth _ hY, fun m x =>
      (saQJVC_levelMap_restrict _ _ m x).trans (hYl m _), fun m x hx => ?_⟩⟩
  · rw [saQJVC_levelMap_restrict, hXl]
    change saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
      (ι m x.2.1) x.2.2 = _
    rw [hx, (saQJVF_cutF_zero δ h0 hmono A m).1]
  · rw [saQJVC_levelMap_restrict, hYl]
    change saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
      (ι m x.2.1) x.2.2 = _
    rw [hx, (saQJVF_cutF_zero δ h0 hmono A m).2]

/-- **The pair map for `L` on the section scale**: sc-smooth on
`{|a| < 1/2} ⊕ (H^{3,δ₀}_c ⊕ (F ⊕ F))`, with level-`m` map `(L^x_a(ι u) η⁺, L^y_a(ι u) η⁻)`
inside the disk; at `a = 0` it is `(A(u⁺) η⁺, A(u⁻) η⁻)` with `u^j = (c_j(u), r_j(u))` the
representative of `u` at the node `j`. -/
theorem saQJVG_pairL_sec :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVG_LS δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVF_pairL J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVG_inclLB δ h0 hmono hS) 0) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod (saQJVG_LS δ h0 hmono hS)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVF_pairL J q δ h0 hmono k A ∘
          saQJVC_parOp (saQJVG_inclLB δ h0 hmono hS) 0) m x =
        ((saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            (ι m x.2.1) x.2.2.1,
          saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            (ι m x.2.1) x.2.2.2) : ((Z2).prod Z2) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVG_LS δ h0 hmono hS)) m), x.1 = 0 →
      levelMap (saQJVF_pairL J q δ h0 hmono k A ∘
          saQJVC_parOp (saQJVG_inclLB δ h0 hmono hS) 0) m x =
        ((saQJV_M J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeX A) (ι m x.2.1))
            x.2.2.1,
          saQJV_M J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeY A) (ι m x.2.1))
            x.2.2.2) : ((Z2).prod Z2) m) := by
  obtain ⟨h, hl, h0l⟩ := saQJVF_pairL_disk J q δ h0 hmono k A
  refine ⟨saQJVC_restrictDisk_isScSmooth _ h, fun m x hx =>
    (saQJVC_levelMap_restrict _ _ m x).trans (hl m _ hx), fun m x hx => ?_⟩
  rw [saQJVC_levelMap_restrict, h0l m _ hx]
  refine Prod.ext rfl ?_
  change saQJV_M J q δ h0 hmono m k
      (saQJV_T δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) (ι m x.2.1))
      x.2.2.2 = _
  rw [saQJVD_T_neckY_sec δ h0 hmono m (saQJVC_secIncl_toBase_mem δ h0 hmono hS m _)]

/-- **The pair map for `L¹` on the section scale**: sc-smooth on
`{|a| < 1/2} ⊕ (H^{3,δ₀}_c ⊕ (F¹ ⊕ F¹))`, with level-`m` map `(L¹^x_a(ι u) η⁺, L¹^y_a(ι u) η⁻)`
inside the disk; at `a = 0` it is `(A(u⁺) η⁺, A(u⁻) η⁻)` on `F_{m+1}`. -/
theorem saQJVG_pairL1_sec :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVG_LS1 δ h0 hmono hS)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVF_pairL1 J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVG_inclLB1 δ h0 hmono hS) 0) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod (saQJVG_LS1 δ h0 hmono hS)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVF_pairL1 J q δ h0 hmono k A ∘
          saQJVC_parOp (saQJVG_inclLB1 δ h0 hmono hS) 0) m x =
        ((saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            (ι m x.2.1) x.2.2.1,
          saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            (ι m x.2.1) x.2.2.2) : ((Z2).shift.prod (Z2).shift) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVG_LS1 δ h0 hmono hS)) m), x.1 = 0 →
      levelMap (saQJVF_pairL1 J q δ h0 hmono k A ∘
          saQJVC_parOp (saQJVG_inclLB1 δ h0 hmono hS) 0) m x =
        ((saQJVE_M1 J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeX A) (ι m x.2.1))
            x.2.2.1,
          saQJVE_M1 J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeY A) (ι m x.2.1))
            x.2.2.2) : ((Z2).shift.prod (Z2).shift) m) := by
  obtain ⟨h, hl, h0l⟩ := saQJVF_pairL1_disk J q δ h0 hmono k A
  refine ⟨saQJVC_restrictDisk_isScSmooth _ h, fun m x hx =>
    (saQJVC_levelMap_restrict _ _ m x).trans (hl m _ hx), fun m x hx => ?_⟩
  rw [saQJVC_levelMap_restrict, h0l m _ hx]
  refine Prod.ext rfl ?_
  change saQJVE_M1 J q δ h0 hmono m k
      (saQJV_T δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) (ι m x.2.1))
      x.2.2.2 = _
  rw [saQJVD_T_neckY_sec δ h0 hmono m (saQJVC_secIncl_toBase_mem δ h0 hmono hS m _)]

/-- **The pair map for `P` on the section scale**: sc-smooth on `{|a| < 1/2} ⊕ H^{3,δ₀}_c`, with
level-`m` map `(P^x_a(ι u), P^y_a(ι u))` inside the disk; at `a = 0` it is
`(M(u⁺)(D_x u), M(u⁻)(D_y u))`, `M(u^j) = A(u^j)` and `D_j u = (∂_t r_j, ∂_s r_j)` the
derivatives of the neck block at the node `j`. -/
theorem saQJVG_pairP_sec :
    IsScSmooth {x : ((ScBanach.const ℂ).prod SS) 0 | ‖x.1‖ < 1 / 2}
      (saQJVF_pairP J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod SS) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVF_pairP J q δ h0 hmono k A ∘
          saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) m x =
        ((saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) (ι m x.2),
          saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) (ι m x.2)) :
          ((Z2).prod Z2) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod SS) m), x.1 = 0 →
      levelMap (saQJVF_pairP J q δ h0 hmono k A ∘
          saQJVC_parOp (saQJVC_secIncl δ h0 hmono hS) 0) m x =
        ((saQJV_M J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeX A) (ι m x.2))
            (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeX A, l)) (ι m x.2)),
          saQJV_M J q δ h0 hmono m k (saQJVD_Tnode δ h0 hmono m (glNodeY A) (ι m x.2))
            (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) (ι m x.2))) :
          ((Z2).prod Z2) m) := by
  obtain ⟨h, hl, h0l⟩ := saQJVF_pairP_disk J q δ h0 hmono k A
  refine ⟨saQJVC_restrictDisk_isScSmooth _ h, fun m x hx =>
    (saQJVC_levelMap_restrict _ _ m x).trans (hl m _ hx), fun m x hx => ?_⟩
  rw [saQJVC_levelMap_restrict, h0l m _ hx]
  refine Prod.ext rfl ?_
  change saQJV_M J q δ h0 hmono m k
      (saQJV_T δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) (ι m x.2))
      (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) (ι m x.2)) = _
  rw [saQJVD_T_neckY_sec δ h0 hmono m (saQJVC_secIncl_toBase_mem δ h0 hmono hS m _)]

end Main

/-! ## 3. Prop 4.12 (1) for the pair maps on the section scale -/

section One

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **Prop 4.12 (1) for the pair maps on the section scale, `i = 0, 1`**: given a level `m`, a
bound `ρ₀` and `ε > 0`, there is `ρ > 0` such that for every section atlas, every density
proof, every `a` with `|a| < 1/2` (`a = 0` included) and all sections `u₀, u` on level `m` with
`‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`, the level maps of the pair maps satisfy
`‖Â(a, u, η) - Â(a, u₀, η)‖ ≤ ε ‖η‖` for `η ∈ F_m ⊕ F_m` (`i = 0`) and for
`η ∈ F_{m+1} ⊕ F_{m+1}` (`i = 1`), with the norm `max(‖η⁺‖, ‖η⁻‖)` on pairs. -/
theorem saQJVG_prop412_one_pair_sec (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (hS : SectionsDense A δ h0 hmono)
      (a : ℂ), ‖a‖ < 1 / 2 →
      ∀ u₀ u : (sectionSc A δ h0 hmono hS) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ g : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m,
        ‖levelMap (saQJVF_pairL J q δ h0 hmono k A ∘
              saQJVC_parOp (saQJVG_inclLB δ h0 hmono hS) 0) m
              ((a, (u, g)) : ((ScBanach.const ℂ).prod (saQJVG_LS δ h0 hmono hS)) m) -
            levelMap (saQJVF_pairL J q δ h0 hmono k A ∘
              saQJVC_parOp (saQJVG_inclLB δ h0 hmono hS) 0) m
              ((a, (u₀, g)) : ((ScBanach.const ℂ).prod (saQJVG_LS δ h0 hmono hS)) m)‖ ≤
          ε * ‖g‖) ∧
      (∀ g : ((saQJVF_GS1 δ h0 hmono E).prod (saQJVF_GS1 δ h0 hmono E)) m,
        ‖levelMap (saQJVF_pairL1 J q δ h0 hmono k A ∘
              saQJVC_parOp (saQJVG_inclLB1 δ h0 hmono hS) 0) m
              ((a, (u, g)) : ((ScBanach.const ℂ).prod (saQJVG_LS1 δ h0 hmono hS)) m) -
            levelMap (saQJVF_pairL1 J q δ h0 hmono k A ∘
              saQJVC_parOp (saQJVG_inclLB1 δ h0 hmono hS) 0) m
              ((a, (u₀, g)) : ((ScBanach.const ℂ).prod (saQJVG_LS1 δ h0 hmono hS)) m)‖ ≤
          ε * ‖g‖) := by
  obtain ⟨ρ, hρ, h⟩ := saQJVF_prop412_one_pair J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A hS a ha u₀ u hu₀ hu => ?_⟩
  have hu₀' : ‖saQJVC_secIncl δ h0 hmono hS m u₀‖ ≤ ρ₀ := hu₀
  have hu' : ‖saQJVC_secIncl δ h0 hmono hS m u - saQJVC_secIncl δ h0 hmono hS m u₀‖ < ρ := by
    rw [← map_sub]; exact hu
  obtain ⟨h1, h2⟩ := h A a ha _ _ hu₀' hu'
  refine ⟨fun g => ?_, fun g => ?_⟩
  · rw [saQJVC_levelMap_restrict, saQJVC_levelMap_restrict]
    exact h1 g
  · rw [saQJVC_levelMap_restrict, saQJVC_levelMap_restrict]
    exact h2 g

end One

/-! ## 4. The statements for `secScN` -/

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
`{|a| < 1/2}`, `a = 0` included, the map `(a, u, η) ↦ L¹_a(u) η` for `i = 1` (both halves) and
the pair maps for `L`, `L¹` and `P` are sc-smooth (the level maps are those of
`saQJVG_one_disk_sec`, `saQJVG_pairL_sec`, `saQJVG_pairL1_sec`, `saQJVG_pairP_sec` with the
density proof `sectionsDense_twoSpheres`). -/
theorem saQJVG_disk_secScN :
    IsScSmooth {x : ((ScBanach.const ℂ).prod ((SN).prod (saQJVF_GS1 δ h0 hmono E))) 0 |
        ‖x.1‖ < 1 / 2}
      (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
        saQJVC_parOp (saQJVG_inclDL1 δ h0 hmono hSN) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod ((SN).prod (saQJVF_GS1 δ h0 hmono E))) 0 |
        ‖x.1‖ < 1 / 2}
      (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
        saQJVC_parOp (saQJVG_inclDL1 δ h0 hmono hSN) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVG_LS δ h0 hmono hSN)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVF_pairL J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVG_inclLB δ h0 hmono hSN) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVG_LS1 δ h0 hmono hSN)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVF_pairL1 J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVG_inclLB1 δ h0 hmono hSN) 0) ∧
    IsScSmooth {x : ((ScBanach.const ℂ).prod SN) 0 | ‖x.1‖ < 1 / 2}
      (saQJVF_pairP J q δ h0 hmono k A ∘ saQJVC_parOp (saQJVC_secIncl δ h0 hmono hSN) 0) := by
  obtain ⟨⟨h1, -, -⟩, ⟨h2, -, -⟩⟩ := saQJVG_one_disk_sec J q δ h0 hmono k A hSN
  exact ⟨h1, h2, (saQJVG_pairL_sec J q δ h0 hmono k A hSN).1,
    (saQJVG_pairL1_sec J q δ h0 hmono k A hSN).1, (saQJVG_pairP_sec J q δ h0 hmono k A hSN).1⟩

end ScN

end GWMemoir
