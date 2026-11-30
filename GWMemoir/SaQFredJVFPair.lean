import GWMemoir.SaQFredJVFOne
import GWMemoir.SaQFredJVFRead

/-!
# Prop 4.12 on the disk: one pair map for `L_a` (`i = 0, 1`) and one for `P_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map `Â(a, u, η)`
(p. 106) and Prop 4.12 (1) (p. 107), with its proof (pp. 165–168).

At `a = 0` the memoir's `Â(0, u, η)` is the pair `(A(u⁺) η⁺, A(u⁻) η⁻)` on the two halves
(p. 106).  `saQJVD_pairMap` puts the two halves of `DL_a` side by side as one map.  Here the same
is done for

* `L_a`, `i = 0`: `(a, u, (η⁺, η⁻)) ↦ (L^x_a(u) η⁺, L^y_a(u) η⁻)` on
  `{|a| < 1/2} ⊕ (blocks ⊕ (F ⊕ F))` (`saQJVF_pairL`, `saQJVF_pairL_disk`);
* `L¹_a`, `i = 1`: the same on `{|a| < 1/2} ⊕ (blocks ⊕ (F¹ ⊕ F¹))` (`saQJVF_pairL1`,
  `saQJVF_pairL1_disk`);
* `P_a`: `(a, u) ↦ (P^x_a(u), P^y_a(u))` on `{|a| < 1/2} ⊕ blocks` (`saQJVF_pairP`,
  `saQJVF_pairP_disk`).

All three are sc-smooth, with explicit level maps, and at `a = 0` they are built from the neck
blocks.  Prop 4.12 (1) holds for the pair maps with the norm `max(‖η⁺‖, ‖η⁻‖)` on the pair, for
`i = 0, 1` and one `ρ` for all `a` in the disk (`saQJVF_prop412_one_pair`).  At `a = 0` the level
maps of the pair map for `P` read, a.e. on `ℝ × S¹`, as the coordinate `k` of `(P(Ĝ⁺), P(Ĝ⁻))`
(`saQJVF_pairP_read_zero`).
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

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (k : Fin (Module.finrank ℝ E))
  (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E)))

local notation "Bk" => blocks A δ h0 hmono
local notation "GS" => saQJVB_GS δ h0 hmono E
local notation "GS1" => saQJVF_GS1 δ h0 hmono E

/-! ## 1. The pair map for `L_a`, `i = 0` -/

/-- The domain `blocks ⊕ (F ⊕ F)`: `(u, (η⁺, η⁻))`. -/
abbrev saQJVF_LB : ScBanach := (Bk).prod ((GS).prod GS)

/-- `(u, (η⁺, η⁻)) ↦ (u, η⁺)`. -/
def saQJVF_selX : ScOperator (saQJVF_LB δ h0 hmono A) ((Bk).prod GS) where
  lvl _ := (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.fst ℝ _ _)
  incl_comm _ _ := rfl

/-- `(u, (η⁺, η⁻)) ↦ (u, η⁻)`. -/
def saQJVF_selY : ScOperator (saQJVF_LB δ h0 hmono A) ((Bk).prod GS) where
  lvl _ := (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.snd ℝ _ _)
  incl_comm _ _ := rfl

/-- **The pair map for `L`**, `(a, u, (η⁺, η⁻)) ↦ (L^x_a(u) η⁺, L^y_a(u) η⁻)`, with the extended
gluings on the two halves. -/
def saQJVF_pairL :
    ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) 0 →
      ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) 0 :=
  scPair (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVF_selX δ h0 hmono A) 0)
    (saQJVCZ_Lmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVF_selY δ h0 hmono A) 0)

/-- **The pair map for `L` on the disk**: sc-smooth on `{|a| < 1/2} ⊕ (blocks ⊕ (F ⊕ F))`, with
level-`m` map `(L^x_a(u) η⁺, L^y_a(u) η⁻)` built on level `m` inside the disk, and at `a = 0`
built from the neck blocks. -/
theorem saQJVF_pairL_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVF_pairL J q δ h0 hmono k A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVF_pairL J q δ h0 hmono k A) m x =
        ((saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.1,
          saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.2) : ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m), x.1 = 0 →
      levelMap (saQJVF_pairL J q δ h0 hmono k A) m x =
        ((saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            x.2.1 x.2.2.1,
          saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1 x.2.2.2) : ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m) := by
  obtain ⟨⟨hX, -, hXl⟩, ⟨hY, -, hYl⟩, -, -⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  have hU := saQJVC_isScDomain_disk (saQJVF_LB δ h0 hmono A)
  have hfX := saQJVC_restrictDisk_isScSmooth (saQJVF_selX δ h0 hmono A) hX
  have hfY := saQJVC_restrictDisk_isScSmooth (saQJVF_selY δ h0 hmono A) hY
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVF_pairL J q δ h0 hmono k A) m x =
        ((saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.1,
          saQJV_L J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.2) : ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m) := fun m x hx => by
    rw [saQJVF_pairL, IsSc0.levelMap_scPair (hfX 0).isSc0 (hfY 0).isSc0
      (saQJVD_mem_lvlSet_disk hx), saQJVC_levelMap_restrict, saQJVC_levelMap_restrict,
      hXl, hYl]
    rfl
  refine ⟨hfX.scPair hU hfY, hlev, fun m x hx => ?_⟩
  have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
  rw [hlev m x hx', hx, (saQJVF_cutF_zero δ h0 hmono A m).1,
    (saQJVF_cutF_zero δ h0 hmono A m).2]

/-! ## 2. The pair map for `L¹_a`, `i = 1` -/

/-- The domain `blocks ⊕ (F¹ ⊕ F¹)`. -/
abbrev saQJVF_LB1 : ScBanach := (Bk).prod ((GS1).prod GS1)

/-- `(u, (η⁺, η⁻)) ↦ (u, η⁺)`. -/
def saQJVF_selX1 : ScOperator (saQJVF_LB1 δ h0 hmono A) ((Bk).prod GS1) where
  lvl _ := (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.fst ℝ _ _)
  incl_comm _ _ := rfl

/-- `(u, (η⁺, η⁻)) ↦ (u, η⁻)`. -/
def saQJVF_selY1 : ScOperator (saQJVF_LB1 δ h0 hmono A) ((Bk).prod GS1) where
  lvl _ := (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.snd ℝ _ _)
  incl_comm _ _ := rfl

/-- **The pair map for `L¹`**, `(a, u, (η⁺, η⁻)) ↦ (L¹^x_a(u) η⁺, L¹^y_a(u) η⁻)`, with
`η^± ∈ F¹`. -/
def saQJVF_pairL1 :
    ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) 0 →
      ((Zs δ h0 hmono 2).shift.prod (Zs δ h0 hmono 2).shift) 0 :=
  scPair (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVF_selX1 δ h0 hmono A) 0)
    (saQJVF_L1map J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A) ∘
      saQJVC_parOp (saQJVF_selY1 δ h0 hmono A) 0)

/-- **The pair map for `L¹` on the disk**: sc-smooth on `{|a| < 1/2} ⊕ (blocks ⊕ (F¹ ⊕ F¹))`,
with level-`m` map `(L¹^x_a(u) η⁺, L¹^y_a(u) η⁻)` inside the disk, and at `a = 0` built from
the neck blocks. -/
theorem saQJVF_pairL1_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) 0 | ‖x.1‖ < 1 / 2}
      (saQJVF_pairL1 J q δ h0 hmono k A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVF_pairL1 J q δ h0 hmono k A) m x =
        ((saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.1,
          saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.2) : ((Zs δ h0 hmono 2).shift.prod (Zs δ h0 hmono 2).shift) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m), x.1 = 0 →
      levelMap (saQJVF_pairL1 J q δ h0 hmono k A) m x =
        ((saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
            x.2.1 x.2.2.1,
          saQJVE_L1 J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
            x.2.1 x.2.2.2) : ((Zs δ h0 hmono 2).shift.prod (Zs δ h0 hmono 2).shift) m) := by
  obtain ⟨⟨hX, hXl, -, -⟩, ⟨hY, hYl, -, -⟩⟩ := saQJVF_prop412_one_sc_disk J q δ h0 hmono k A
  have hU := saQJVC_isScDomain_disk (saQJVF_LB1 δ h0 hmono A)
  have hfX := saQJVC_restrictDisk_isScSmooth (saQJVF_selX1 δ h0 hmono A) hX
  have hfY := saQJVC_restrictDisk_isScSmooth (saQJVF_selY1 δ h0 hmono A) hY
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVF_pairL1 J q δ h0 hmono k A) m x =
        ((saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.1,
          saQJVE_L1 J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m)
            x.2.1 x.2.2.2) : ((Zs δ h0 hmono 2).shift.prod (Zs δ h0 hmono 2).shift) m) :=
    fun m x hx => by
      rw [saQJVF_pairL1, IsSc0.levelMap_scPair (hfX 0).isSc0 (hfY 0).isSc0
        (saQJVD_mem_lvlSet_disk hx), saQJVC_levelMap_restrict, saQJVC_levelMap_restrict,
        hXl, hYl]
      rfl
  refine ⟨hfX.scPair hU hfY, hlev, fun m x hx => ?_⟩
  have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
  rw [hlev m x hx', hx, (saQJVF_cutF_zero δ h0 hmono A m).1,
    (saQJVF_cutF_zero δ h0 hmono A m).2]

/-! ## 3. The pair map for `P_a` -/

/-- **The pair map for `P`**, `(a, u) ↦ (P^x_a(u), P^y_a(u))`. -/
def saQJVF_pairP :
    ((ScBanach.const ℂ).prod Bk) 0 → ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) 0 :=
  scPair (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A))
    (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A))

/-- **The pair map for `P` on the disk**: sc-smooth on `{|a| < 1/2} ⊕ blocks`, with level-`m`
map `(P^x_a(u), P^y_a(u))` inside the disk, and at `a = 0` built from the neck blocks. -/
theorem saQJVF_pairP_disk :
    IsScSmooth {x : ((ScBanach.const ℂ).prod Bk) 0 | ‖x.1‖ < 1 / 2}
      (saQJVF_pairP J q δ h0 hmono k A) ∧
    (∀ m (x : ((ScBanach.const ℂ).prod Bk) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVF_pairP J q δ h0 hmono k A) m x =
        ((saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2,
          saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2) :
          ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m)) ∧
    ∀ m (x : ((ScBanach.const ℂ).prod Bk) m), x.1 = 0 →
      levelMap (saQJVF_pairP J q δ h0 hmono k A) m x =
        ((saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) x.2,
          saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) x.2) :
          ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m) := by
  obtain ⟨-, -, ⟨hX, -, hXl⟩, ⟨hY, -, hYl⟩⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  have hU := saQJVC_isScDomain_disk Bk
  have hlev : ∀ m (x : ((ScBanach.const ℂ).prod Bk) m), ‖x.1‖ < 1 / 2 →
      levelMap (saQJVF_pairP J q δ h0 hmono k A) m x =
        ((saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A x.1 l m) x.2,
          saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A x.1 l m) x.2) :
          ((Zs δ h0 hmono 2).prod (Zs δ h0 hmono 2)) m) := fun m x hx => by
    rw [saQJVF_pairP, IsSc0.levelMap_scPair (hX 0).isSc0 (hY 0).isSc0
      (saQJVD_mem_lvlSet_disk hx), hXl, hYl]
  refine ⟨hX.scPair hU hY, hlev, fun m x hx => ?_⟩
  have hx' : ‖x.1‖ < 1 / 2 := by rw [hx, norm_zero]; norm_num
  rw [hlev m x hx', hx, (saQJVF_cutF_zero δ h0 hmono A m).1,
    (saQJVF_cutF_zero δ h0 hmono A m).2]

end Pair

/-! ## 4. Prop 4.12 (1) for the pair maps, and the reading of the pair for `P` at `a = 0` -/

section One

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **Prop 4.12 (1) for the pair maps, `i = 0, 1`**: given a level `m`, a bound `ρ₀` and
`ε > 0`, there is `ρ > 0` such that for every section atlas, every `a` with `|a| < 1/2`
(`a = 0` included), all level-`m` blocks `u₀, u` with `‖u₀‖ ≤ ρ₀` and `‖u - u₀‖ < ρ`:
* `i = 0`: for `η = (η⁺, η⁻) ∈ F_m ⊕ F_m`,
  `‖Â(a, u, η) - Â(a, u₀, η)‖ ≤ ε ‖η‖` for the level maps of `saQJVF_pairL`;
* `i = 1`: for `η = (η⁺, η⁻) ∈ F_{m+1} ⊕ F_{m+1}`, the same for the level maps of
  `saQJVF_pairL1`;
with the norm `max(‖η⁺‖, ‖η⁻‖)` on pairs. -/
theorem saQJVF_prop412_one_pair (ρ₀ ε : ℝ) (hε : 0 < ε) : ∃ ρ > 0,
    ∀ (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) (a : ℂ), ‖a‖ < 1 / 2 →
      ∀ u₀ u : (blocks A δ h0 hmono) m, ‖u₀‖ ≤ ρ₀ → ‖u - u₀‖ < ρ →
      (∀ g : ((saQJVB_GS δ h0 hmono E).prod (saQJVB_GS δ h0 hmono E)) m,
        ‖levelMap (saQJVF_pairL J q δ h0 hmono k A) m
              ((a, (u, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m) -
            levelMap (saQJVF_pairL J q δ h0 hmono k A) m
              ((a, (u₀, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB δ h0 hmono A)) m)‖ ≤
          ε * ‖g‖) ∧
      (∀ g : ((saQJVF_GS1 δ h0 hmono E).prod (saQJVF_GS1 δ h0 hmono E)) m,
        ‖levelMap (saQJVF_pairL1 J q δ h0 hmono k A) m
              ((a, (u, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m) -
            levelMap (saQJVF_pairL1 J q δ h0 hmono k A) m
              ((a, (u₀, g)) : ((ScBanach.const ℂ).prod (saQJVF_LB1 δ h0 hmono A)) m)‖ ≤
          ε * ‖g‖) := by
  obtain ⟨ρ, hρ, h⟩ := saQJVE_prop412_one_disk_L1 J q δ h0 hmono m k ρ₀ ε hε
  refine ⟨ρ, hρ, fun A a ha u₀ u hu₀ hu => ⟨fun g => ?_, fun g => ?_⟩⟩
  · obtain ⟨-, hl, -⟩ := saQJVF_pairL_disk J q δ h0 hmono k A
    rw [hl m _ ha, hl m _ ha]
    obtain ⟨h1, -⟩ := h A a u₀ u hu₀ hu
    have hε0 := hε.le
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact ((h1 g.1).1).trans (mul_le_mul_of_nonneg_left (norm_fst_le g) hε0)
    · exact ((h1 g.2).2).trans (mul_le_mul_of_nonneg_left (norm_snd_le g) hε0)
  · obtain ⟨-, hl, -⟩ := saQJVF_pairL1_disk J q δ h0 hmono k A
    rw [hl m _ ha, hl m _ ha]
    obtain ⟨-, h2⟩ := h A a u₀ u hu₀ hu
    have hε0 := hε.le
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact ((h2 g.1).1).trans (mul_le_mul_of_nonneg_left (norm_fst_le g) hε0)
    · exact ((h2 g.2).2).trans (mul_le_mul_of_nonneg_left (norm_snd_le g) hε0)

/-- **The pair map for `P` at `a = 0` on the whole cylinder**: under the hypotheses of
`saQJVE_P_read_zero`, the level-`m` map of `saQJVF_pairP` at `(0, v)` is, a.e. on `ℝ × S¹`, the
coordinate `k` of `(P(Ĝ⁺), P(Ĝ⁻))`, `Ĝ^± = η(x) + β⁺(s) (G^± - η(x))`; this is `(P(G⁺), P(G⁻))`
on `{s ≥ 1}` and `0` on `{s < 0}` (`saQJVF_P_read_strip`). -/
theorem saQJVF_pairP_read_zero : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
      ∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVF_pairP J q δ h0 hmono k A) m
          (((0 : ℂ), v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)).1 x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x) ∧
        H.val (levelMap (saQJVF_pairP J q δ h0 hmono k A) m
          (((0 : ℂ), v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)).2 x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x) := by
  intro A η v hA h1 hc hrep hm hX hY hv
  obtain ⟨-, -, h0l⟩ := saQJVF_pairP_disk J q δ h0 hmono k A
  rw [h0l m _ rfl]
  obtain ⟨eX, eY⟩ := saQJVF_P_read_zero_all J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv
  filter_upwards [eX, eY] with x ex ey
  exact ⟨ex, ey⟩

end One

end GWMemoir
